import ProximityPrize.SubmissionLower.LegacyPart032
import ProximityPrize.SubmissionLower.LegacyPart037
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.RingTheory.Conductor
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace SurfaceInter7000
open IsLocalRing LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000
open scoped Classical WithZero Polynomial
section IntersectionPairing
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
noncomputable def localInter(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  (D₁ D₂:S.toProjModel.PrimeDiv):ℕ:=
 LocalSurface2D7000.localInterLength P.1 (localEq S P D₁) (localEq S P D₂)
lemma localInter_comm(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  (D₁ D₂:S.toProjModel.PrimeDiv):
  localInter S P D₁ D₂=localInter S P D₂ D₁:=
 LocalSurface2D7000.localInterLength_comm P.1 _ _
lemma localInter_eq_zero_of_not_onDiv_left(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  {D₁:S.toProjModel.PrimeDiv}(h:¬ P.onDiv D₁)(D₂:S.toProjModel.PrimeDiv):
  localInter S P D₁ D₂=0:=by
 unfold localInter
 rw[localEq_of_not_onDiv S P D₁ h]
 exact LocalSurface2D7000.localInterLength_unit_left P.1 isUnit_one _
lemma localInter_eq_zero_of_not_onDiv_right(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  (D₁:S.toProjModel.PrimeDiv){D₂:S.toProjModel.PrimeDiv}(h:¬ P.onDiv D₂):
  localInter S P D₁ D₂=0:=by
 rw[localInter_comm]
 exact localInter_eq_zero_of_not_onDiv_left S P h D₁
lemma localInter_eq_one_of_span_maximalIdeal(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  {D₁ D₂:S.toProjModel.PrimeDiv}
  (hspan:Ideal.span ({localEq S P D₁,localEq S P D₂}:Set P.1)=maximalIdeal P.1):
  localInter S P D₁ D₂=1:=
 LocalSurface2D7000.localInterLength_params hspan.symm
lemma localEq_coprime_of_ne(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  {D₁ D₂:S.toProjModel.PrimeDiv}(hne:D₁≠D₂):
  ∀(p:Ideal P.1) [p.IsPrime],p.height=1→ ¬ (localEq S P D₁∈p∧localEq S P D₂∈p):=by
 intro p hp hht ⟨h1,h2⟩
 by_cases hP₁:P.onDiv D₁
 · by_cases hP₂:P.onDiv D₂
   · have⟨hp_bot,hp_max⟩:=(IsSmoothLocal2D.height_eq_one_iff p).mp hht
     have hq₁:=primeDiv_comap_height_one S P D₁ hP₁
     have hq₂:=primeDiv_comap_height_one S P D₂ hP₂
     have:((maximalIdeal D₁.1).comap (Subalgebra.inclusion hP₁).toRingHom).IsPrime:=hq₁.1
     have:((maximalIdeal D₂.1).comap (Subalgebra.inclusion hP₂).toRingHom).IsPrime:=hq₂.1
     have hle₁:(maximalIdeal D₁.1).comap (Subalgebra.inclusion hP₁).toRingHom≤p:=by
      rw[localEq_span_of_onDiv S P D₁ hP₁,Ideal.span_singleton_le_iff_mem];exact h1
     have hle₂:(maximalIdeal D₂.1).comap (Subalgebra.inclusion hP₂).toRingHom≤p:=by
      rw[localEq_span_of_onDiv S P D₂ hP₂,Ideal.span_singleton_le_iff_mem];exact h2
     have hlt:p< maximalIdeal P.1:=lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hp.ne_top) hp_max
     have heq₁:=IsSmoothLocal2D.eq_of_prime_lt_prime hq₁.2.1 hlt hle₁
     have heq₂:=IsSmoothLocal2D.eq_of_prime_lt_prime hq₂.2.1 hlt hle₂
     apply hne;apply Subtype.ext
     rw[hq₁.2.2.2,hq₂.2.2.2]
     exact locSubalgebra_congr (heq₁.trans heq₂.symm)
   · rw[localEq_of_not_onDiv S P D₂ hP₂] at h2
     exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p h2 isUnit_one)
 · rw[localEq_of_not_onDiv S P D₁ hP₁] at h1
   exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one)
lemma localInter_pos_iff(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  {D₁ D₂:S.toProjModel.PrimeDiv}(hne:D₁≠D₂):
  0<localInter S P D₁ D₂↔P.onDiv D₁∧P.onDiv D₂:=by
 constructor
 · intro hpos
   constructor
   · by_contra h;rw[localInter_eq_zero_of_not_onDiv_left S P h D₂] at hpos;omega
   · by_contra h;rw[localInter_eq_zero_of_not_onDiv_right S P D₁ h] at hpos;omega
 · rintro ⟨hP₁,hP₂⟩
   have hfin:=LocalSurface2D7000.length_quotient_span_pair_ne_top
    (localEq_ne_zero S P D₁) (localEq_coprime_of_ne S P hne)
   have hle_max:Ideal.span ({localEq S P D₁,localEq S P D₂}:Set P.1)≤ maximalIdeal P.1:=by
    rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    have hq₁:=primeDiv_comap_height_one S P D₁ hP₁
    have hq₂:=primeDiv_comap_height_one S P D₂ hP₂
    exact⟨IsLocalRing.le_maximalIdeal hq₁.1.ne_top
      ((localEq_span_of_onDiv S P D₁ hP₁).symm ▸ Ideal.subset_span rfl),
     IsLocalRing.le_maximalIdeal hq₂.1.ne_top
      ((localEq_span_of_onDiv S P D₂ hP₂).symm ▸ Ideal.subset_span rfl)⟩
   have hne_top:Ideal.span ({localEq S P D₁,localEq S P D₂}:Set P.1)≠ ⊤ := fun htop=>
    (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (top_le_iff.mp (htop ▸ hle_max))
   have:Nontrivial (P.1 ⧸ Ideal.span ({localEq S P D₁,localEq S P D₂}:Set P.1)):=
    Ideal.Quotient.nontrivial_iff.mpr hne_top
   have hlen_ne0:Module.length P.1 (P.1 ⧸ Ideal.span ({localEq S P D₁,localEq S P D₂}:Set P.1))≠0:=by
    intro h0
    have hsub:=Module.length_eq_zero_iff.mp h0
    exact not_subsingleton (P.1 ⧸ Ideal.span ({localEq S P D₁,localEq S P D₂}:Set P.1)) hsub
   unfold localInter LocalSurface2D7000.localInterLength
   exact Nat.pos_of_ne_zero fun h0=>hlen_ne0 (by
    rw[←ENat.natCast_toNat hfin,h0];rfl)
theorem finite_common_closedPt(S:SmoothProjSurface C K)
  {D₁ D₂:S.toProjModel.PrimeDiv}(hne:D₁≠D₂):
  { P:S.toProjModel.ClosedPt | P.onDiv D₁∧P.onDiv D₂ }.Finite:=by
 have hchart_fin:∀j:Fin (S.numCoords+1),
   { P:S.toProjModel.ClosedPt | S.affineChart j≤P.1∧P.onDiv D₁∧P.onDiv D₂ }.Finite:=by
  intro j
  by_cases hboth:S.affineChart j≤D₁.1∧S.affineChart j≤D₂.1
  · obtain⟨hle₁,hle₂⟩:=hboth
    obtain⟨hp₁,hp₁_bot,_,hD₁⟩:=D₁.eq_locSubalgebra_of_le j hle₁
    obtain⟨hp₂,hp₂_bot,_,hD₂⟩:=D₂.eq_locSubalgebra_of_le j hle₂
    set p₁:=(maximalIdeal D₁.1).comap (Subalgebra.inclusion hle₁).toRingHom
    set p₂:=(maximalIdeal D₂.1).comap (Subalgebra.inclusion hle₂).toRingHom
    have:p₁.IsPrime:=hp₁
    have:p₂.IsPrime:=hp₂
    have hp_ne:p₁≠p₂:=fun heq=>hne (Subtype.ext (by rw[hD₁,hD₂];exact locSubalgebra_congr heq))
    have hnot_le:¬ (p₂≤p₁):=fun hle=>
     hp_ne (SmoothProjSurface.PrimeDiv.no_prime_between_bot S D₁ j hle₁ hp₂_bot hle).symm
    have:IsNoetherianRing (S.affineChart j):=S.affineChart_isNoetherianRing j
    let R:=S.affineChart j ⧸ p₁
    have:IsNoetherianRing R:=isNoetherianRing_of_surjective _ _ _ Ideal.Quotient.mk_surjective
    let I:Ideal R:=p₂.map (Ideal.Quotient.mk p₁)
    have hI_ne0:I≠ ⊥ := by
     intro hbot
     apply hnot_le
     intro a ha
     have h0:Ideal.Quotient.mk p₁ a=0:=by
      have:Ideal.Quotient.mk p₁ a∈I:=Ideal.mem_map_of_mem _ ha
      rwa[hbot,Ideal.mem_bot] at this
     exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hmin_fin:I.minimalPrimes.Finite:=Ideal.finite_minimalPrimes_of_isNoetherianRing R I
    let g:{ P:S.toProjModel.ClosedPt // S.affineChart j≤P.1∧P.onDiv D₁∧P.onDiv D₂ } →
      Ideal R:=fun P=>
     ((maximalIdeal P.1.1).comap (Subalgebra.inclusion P.2.1).toRingHom).map (Ideal.Quotient.mk p₁)
    have hg_mem:∀P,g P∈I.minimalPrimes:=by
     rintro ⟨P,hAj,hPD₁,hPD₂⟩
     obtain⟨hm,hP_loc⟩:=P.eq_locSubalgebra_of_le j hAj
     set m:=(maximalIdeal P.1).comap (Subalgebra.inclusion hAj).toRingHom
     have hp₁_le_m:p₁≤ m:=by
      intro a ha
      have hq₁:=primeDiv_comap_height_one S P D₁ hPD₁
      exact IsLocalRing.le_maximalIdeal hq₁.1.ne_top ha
     have hp₂_le_m:p₂≤ m:=by
      intro a ha
      have hq₂:=primeDiv_comap_height_one S P D₂ hPD₂
      exact IsLocalRing.le_maximalIdeal hq₂.1.ne_top ha
     have hker_le:RingHom.ker (Ideal.Quotient.mk p₁)≤ m:=by
      simpa[Ideal.mk_ker] using hp₁_le_m
     have hcomap_g:(m.map (Ideal.Quotient.mk p₁)).comap (Ideal.Quotient.mk p₁)=m:=
      (Ideal.comap_map_of_surjective (Ideal.Quotient.mk p₁) Ideal.Quotient.mk_surjective m).trans
       (sup_eq_left.mpr (by simpa[←RingHom.ker_eq_comap_bot] using hker_le))
     have hg_prime:(m.map (Ideal.Quotient.mk p₁)).IsPrime:=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker_le
     have hI_le_g:I≤ m.map (Ideal.Quotient.mk p₁):=Ideal.map_mono hp₂_le_m
     refine⟨⟨hg_prime,hI_le_g⟩,fun q ⟨hq_prime,hI_le_q⟩ hq_le=> ?_⟩
     have hq_ne_bot:q≠ ⊥ := fun h0=>hI_ne0 (le_bot_iff.mp (h0 ▸ hI_le_q))
     have hq_max:q.IsMaximal:=SmoothProjSurface.PrimeDiv.quotient_dim1 S D₁ j hle₁ q hq_prime hq_ne_bot
     exact(hq_max.eq_of_le hg_prime.ne_top hq_le).ge
    have hg_inj:Function.Injective g:=by
     rintro ⟨P₁,hA₁,hP₁D₁,_⟩ ⟨P₂,hA₂,hP₂D₁,_⟩ hEq
     obtain⟨hm₁,hloc₁⟩:=P₁.eq_locSubalgebra_of_le j hA₁
     obtain⟨hm₂,hloc₂⟩:=P₂.eq_locSubalgebra_of_le j hA₂
     set m₁:=(maximalIdeal P₁.1).comap (Subalgebra.inclusion hA₁).toRingHom
     set m₂:=(maximalIdeal P₂.1).comap (Subalgebra.inclusion hA₂).toRingHom
     have hker₁:RingHom.ker (Ideal.Quotient.mk p₁)≤ m₁:=by
      simp only[Ideal.mk_ker]
      intro a ha;exact IsLocalRing.le_maximalIdeal (primeDiv_comap_height_one S P₁ D₁ hP₁D₁).1.ne_top ha
     have hker₂:RingHom.ker (Ideal.Quotient.mk p₁)≤ m₂:=by
      simp only[Ideal.mk_ker]
      intro a ha;exact IsLocalRing.le_maximalIdeal (primeDiv_comap_height_one S P₂ D₁ hP₂D₁).1.ne_top ha
     have hm_eq:m₁=m₂:=by
      have h1:=Ideal.comap_map_of_surjective (Ideal.Quotient.mk p₁) Ideal.Quotient.mk_surjective m₁
      have h2:=Ideal.comap_map_of_surjective (Ideal.Quotient.mk p₁) Ideal.Quotient.mk_surjective m₂
      rw[sup_eq_left.mpr (by simpa[←RingHom.ker_eq_comap_bot] using hker₁)] at h1
      rw[sup_eq_left.mpr (by simpa[←RingHom.ker_eq_comap_bot] using hker₂)] at h2
      rw[←h1, ←h2,congr_arg (Ideal.comap (Ideal.Quotient.mk p₁)) hEq]
     apply Subtype.ext;apply Subtype.ext
     rw[hloc₁,hloc₂]
     exact @locSubalgebra_congr C K _ _ _ (S.affineChart j) m₁ m₂ hm₁.isPrime hm₂.isPrime hm_eq
    have:Finite I.minimalPrimes:=hmin_fin.to_subtype
    have:Finite { P:S.toProjModel.ClosedPt // S.affineChart j≤P.1∧P.onDiv D₁∧P.onDiv D₂ }:=
     Finite.of_injective (fun P=>(⟨g P,hg_mem P⟩:I.minimalPrimes))
      (fun P₁ P₂ h=>hg_inj (congr_arg Subtype.val h))
    exact Set.toFinite _
  · suffices h:{ P:S.toProjModel.ClosedPt | S.affineChart j≤P.1∧P.onDiv D₁∧P.onDiv D₂ }= ∅ by
     rw[h];exact Set.finite_empty
    ext P
    simp only[Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_and]
    intro hAj hPD₁ hPD₂
    exact hboth ⟨hAj.trans hPD₁,hAj.trans hPD₂⟩
 have hcover:{ P:S.toProjModel.ClosedPt | P.onDiv D₁∧P.onDiv D₂ } ⊆
   ⋃ j:Fin (S.numCoords+1),
    { P:S.toProjModel.ClosedPt | S.affineChart j≤P.1∧P.onDiv D₁∧P.onDiv D₂ }:=by
  intro P ⟨h1,h2⟩
  obtain⟨j,m,hm,hO⟩:=P.2
  exact Set.mem_iUnion.mpr ⟨j,hO.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) m hm.isPrime,h1,h2⟩
 exact(Set.finite_iUnion hchart_fin).subset hcover
noncomputable def primeInterDistinct(S:SmoothProjSurface C K)
  (D₁ D₂:S.toProjModel.PrimeDiv):ℕ:=
 if h:D₁=D₂ then 0
 else ∑P∈(finite_common_closedPt S h).toFinset,localInter S P D₁ D₂
lemma primeInterDistinct_of_ne(S:SmoothProjSurface C K)
  {D₁ D₂:S.toProjModel.PrimeDiv}(hne:D₁≠D₂):
  primeInterDistinct S D₁ D₂ =
   ∑P∈(finite_common_closedPt S hne).toFinset,localInter S P D₁ D₂:=by
 unfold primeInterDistinct
 exact dite_eq_right_of_eq_false (eq_false hne)
lemma primeInterDistinct_comm(S:SmoothProjSurface C K)(D₁ D₂:S.toProjModel.PrimeDiv):
  primeInterDistinct S D₁ D₂=primeInterDistinct S D₂ D₁:=by
 by_cases h:D₁=D₂
 · subst h;rfl
 · rw[primeInterDistinct_of_ne S h,primeInterDistinct_of_ne S (Ne.symm h)]
   have hset:(finite_common_closedPt S h).toFinset=(finite_common_closedPt S (Ne.symm h)).toFinset:=by
    ext P;simp only[Set.Finite.mem_toFinset,Set.mem_ofPred_eq,and_comm]
   rw[hset]
   exact Finset.sum_congr rfl fun P _=>localInter_comm S P D₁ D₂
lemma primeInterDistinct_eq_sum_of_subset(S:SmoothProjSurface C K)
  {D₁ D₂:S.toProjModel.PrimeDiv}(hne:D₁≠D₂)
  (F:Finset S.toProjModel.ClosedPt)
  (hsub:∀P:S.toProjModel.ClosedPt,P.onDiv D₁→ P.onDiv D₂→ P∈F):
  primeInterDistinct S D₁ D₂= ∑P∈F,localInter S P D₁ D₂:=by
 rw[primeInterDistinct_of_ne S hne]
 refine Finset.sum_subset (fun P hP=> ?_) (fun P _ hnot=> ?_)
 · have⟨h1,h2⟩:=(finite_common_closedPt S hne).mem_toFinset.mp hP
   exact hsub P h1 h2
 · by_contra hnz
   have⟨h1,h2⟩:=(localInter_pos_iff S P hne).mp (Nat.pos_of_ne_zero hnz)
   exact hnot ((finite_common_closedPt S hne).mem_toFinset.mpr ⟨h1,h2⟩)
lemma localInterLength_eq_sum_ordVal(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt)(C₀:S.toProjModel.PrimeDiv)(_hPC₀:P.onDiv C₀)
  {a:P.1}(ha0:a≠0)(ha_ord:S.ordVal C₀ a.1=0)
  (T:Finset S.toProjModel.PrimeDiv)
  (hT:∀D:S.toProjModel.PrimeDiv,P.onDiv D→ S.ordVal D a.1≠0→D∈T):
  (LocalSurface2D7000.localInterLength P.1 a (localEq S P C₀):ℤ) =
   ∑D∈T,S.ordVal D a.1*(localInter S P D C₀:ℤ):=by
 have ha1:a.1≠0:=fun h0=>ha0 (Subtype.ext h0)
 obtain⟨u,hu⟩:=eq_unit_mul_prod_localEq S P ha0
 let supp:Finset S.toProjModel.PrimeDiv:=
  ((S.principalDiv_finite_support ha1).toFinset).filter fun D=>P.onDiv D
 have hC₀_not:C₀∉supp:=fun hmem=>by
  have:=(S.principalDiv_finite_support ha1).mem_toFinset.mp (Finset.mem_filter.mp hmem).1
  exact this ha_ord
 have hsupp_sub:supp⊆T:=fun D hD=>by
  have⟨hord,hPD⟩:=Finset.mem_filter.mp hD
  exact hT D hPD ((S.principalDiv_finite_support ha1).mem_toFinset.mp hord)

 have hcop_pow:∀(D:S.toProjModel.PrimeDiv) (n:ℕ),D≠C₀ →
   ∀(p:Ideal P.1) [p.IsPrime],p.height=1 →
    ¬ (localEq S P D^n∈p∧localEq S P C₀∈p):=by
  intro D n hDC p hp hht ⟨hpow,hC⟩
  exact localEq_coprime_of_ne S P hDC p hht ⟨hp.mem_of_pow_mem n hpow,hC⟩
 have hlen_pow:∀(D:S.toProjModel.PrimeDiv) (n:ℕ),D≠C₀ →
   LocalSurface2D7000.localInterLength P.1 (localEq S P D^n) (localEq S P C₀) =
    n*localInter S P D C₀:=by
  intro D n hDC
  induction n with
  | zero=>
   rw[pow_zero,zero_mul]
   exact LocalSurface2D7000.localInterLength_unit_left P.1 isUnit_one _
  | succ k ih=>
   rw[pow_succ,LocalSurface2D7000.localInterLength_mul_left
    (pow_ne_zero k (localEq_ne_zero S P D)) (localEq_ne_zero S P D) (localEq_ne_zero S P C₀)
    (hcop_pow D k hDC) (localEq_coprime_of_ne S P hDC),ih]
   unfold localInter;ring
 have hprod_prime:∀(s:Finset S.toProjModel.PrimeDiv) (p:Ideal P.1) [p.IsPrime],
   (∏E∈s,localEq S P E^(S.ordVal E a.1).toNat)∈p →
   ∃E∈s,localEq S P E^(S.ordVal E a.1).toNat∈p:=by
  intro s p hp
  induction s using Finset.induction_on with
  | empty=>
   intro hprod;simp only[Finset.prod_empty] at hprod
   exact absurd (Ideal.eq_top_of_isUnit_mem p hprod isUnit_one) hp.ne_top
  | insert E t hEt iht=>
   intro hprod;rw[Finset.prod_insert hEt] at hprod
   rcases hp.mem_or_mem hprod with hE | ht
   · exact⟨E,Finset.mem_insert_self _ _,hE⟩
   · obtain⟨E',hE't,hE'p⟩:=iht ht
     exact⟨E',Finset.mem_insert_of_mem hE't,hE'p⟩
 have hlen_prod:∀(s:Finset S.toProjModel.PrimeDiv),C₀∉s →
   (LocalSurface2D7000.localInterLength P.1
    (∏D∈s,localEq S P D^(S.ordVal D a.1).toNat) (localEq S P C₀):ℕ) =
    ∑D∈s,(S.ordVal D a.1).toNat*localInter S P D C₀:=by
  intro s hs
  induction s using Finset.induction_on with
  | empty=>
   simp only[Finset.prod_empty,Finset.sum_empty]
   exact LocalSurface2D7000.localInterLength_unit_left P.1 isUnit_one _
  | insert D s hDs ih=>
   have hDC:D≠C₀:=fun h=>hs (h ▸ Finset.mem_insert_self _ _)
   have hC_s:C₀∉s:=fun h=>hs (Finset.mem_insert_of_mem h)
   rw[Finset.prod_insert hDs,Finset.sum_insert hDs]
   have hcop_s:∀(p:Ideal P.1) [p.IsPrime],p.height=1 →
     ¬ ((∏E∈s,localEq S P E^(S.ordVal E a.1).toNat)∈p∧localEq S P C₀∈p):=by
    intro p hp hht ⟨hprod,hC⟩
    obtain⟨E,hEs,hEp⟩:=hprod_prime s p hprod
    exact hcop_pow E _ (fun h=>hC_s (h ▸ hEs)) p hht ⟨hEp,hC⟩
   rw[LocalSurface2D7000.localInterLength_mul_left
    (pow_ne_zero _ (localEq_ne_zero S P D))
    (Finset.prod_ne_zero_iff.mpr fun E _=>pow_ne_zero _ (localEq_ne_zero S P E))
    (localEq_ne_zero S P C₀) (hcop_pow D _ hDC) hcop_s,
    hlen_pow D _ hDC,ih hC_s]
 have hcop_u:∀(p:Ideal P.1) [p.IsPrime],p.height=1→ ¬ ((u:P.1)∈p∧localEq S P C₀∈p):=
  fun p hp _ ⟨hup,_⟩=>hp.ne_top (Ideal.eq_top_of_isUnit_mem p hup u.isUnit)
 have hcop_supp:∀(p:Ideal P.1) [p.IsPrime],p.height=1 →
   ¬ ((∏D∈supp,localEq S P D^(S.ordVal D a.1).toNat)∈p∧localEq S P C₀∈p):=by
  intro p hp hht ⟨hprod,hC⟩
  obtain⟨E,hEs,hEp⟩:=hprod_prime supp p hprod
  exact hcop_pow E _ (fun h=>hC₀_not (h ▸ hEs)) p hht ⟨hEp,hC⟩
 have hlen_a:LocalSurface2D7000.localInterLength P.1 a (localEq S P C₀) =
   ∑D∈supp,(S.ordVal D a.1).toNat*localInter S P D C₀:=by
  conv_lhs=>rw[hu]
  rw[LocalSurface2D7000.localInterLength_mul_left u.ne_zero
   (Finset.prod_ne_zero_iff.mpr fun E _=>pow_ne_zero _ (localEq_ne_zero S P E))
   (localEq_ne_zero S P C₀) hcop_u hcop_supp,
   LocalSurface2D7000.localInterLength_unit_left P.1 u.isUnit,zero_add,hlen_prod supp hC₀_not]
 rw[hlen_a,Nat.cast_sum]
 symm
 rw[←Finset.sum_subset hsupp_sub]
 · refine Finset.sum_congr rfl fun D hD=> ?_
   have hPD:P.onDiv D:=(Finset.mem_filter.mp hD).2
   have hnn:0≤S.ordVal D a.1:=(dvrOrd_nonneg_iff D.1 ha1).mpr (hPD a.2)
   rw[Nat.cast_mul,Int.toNat_of_nonneg hnn]
 · intro D _ hnot
   by_cases hPD:P.onDiv D
   · have h0:S.ordVal D a.1=0:=by
      by_contra hne0
      exact hnot (Finset.mem_filter.mpr ⟨(S.principalDiv_finite_support ha1).mem_toFinset.mpr hne0,hPD⟩)
     rw[h0,zero_mul]
   · rw[localInter_eq_zero_of_not_onDiv_left S P hPD C₀,Nat.cast_zero,mul_zero]
end IntersectionPairing
section CurveValuationHelpers
variable{C:Type*} [Field C]
lemma valuationSubring_eq_of_heightOne_comap
  {L R:Type*} [Field L][CommRing R][IsDedekindDomain R][Algebra R L][IsFractionRing R L]
  (V:ValuationSubring L)(p:IsDedekindDomain.HeightOneSpectrum R)
  (hR_le:∀r:R,algebraMap R L r∈V)
  (hR_max:∀r:R,r∈p.asIdeal↔(⟨algebraMap R L r,hR_le r⟩:V)∈maximalIdeal V):
  (p.valuation L).valuationSubring=V:=by
 ext z
 simp only[Valuation.mem_valuationSubring_iff]
 constructor
 · intro hz
   obtain⟨r,s,hs0,rfl⟩:=IsFractionRing.div_surjective (A:=R) z
   have hsL0:algebraMap R L s≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr (nonZeroDivisors.ne_zero hs0)
   by_cases hr0:r=0
   · subst hr0;simp
   · have hle_val:p.intValuation r≤p.intValuation s:=by
      rw[map_div₀,IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
       IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hz
      have hs_pos:(0:ℤᵐ⁰)<p.intValuation s:=
       WithZero.pos_iff_ne_zero.mpr (p.intValuation_ne_zero' ⟨s,hs0⟩)
      exact(div_le_one₀ hs_pos).mp hz
     have hsr:Ideal.span ({r}:Set R)≠ ⊥ := by simp[hr0]
     have hss:Ideal.span ({s}:Set R)≠ ⊥ := by simp[nonZeroDivisors.ne_zero hs0]
     have hcnt_le:(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({s}:Set R))).count p.asIdeal ≤
       (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r}:Set R))).count p.asIdeal:=by
      rw[p.intValuation_if_neg hr0,p.intValuation_if_neg (nonZeroDivisors.ne_zero hs0),
       WithZero.exp_le_exp] at hle_val
      rw[Ideal.count_associates_factors_eq hsr p.isPrime p.ne_bot,
       Ideal.count_associates_factors_eq hss p.isPrime p.ne_bot] at hle_val
      omega
     obtain⟨Q,hQp_sup,hIs_eq⟩:=Ideal.eq_prime_pow_mul_coprime hss p.asIdeal
     set k:=(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({s}:Set R))).count p.asIdeal
     have hIs_eq':Ideal.span ({s}:Set R)=p.asIdeal^k*Q:=by
      have hcnt_s:(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({s}:Set R))).count p.asIdeal =
        (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span ({s}:Set R))).factors:=
       (Ideal.count_associates_factors_eq hss p.isPrime p.ne_bot).symm
      simpa[k,hcnt_s] using hIs_eq
     have hpk_dvd_r:p.asIdeal^k∣Ideal.span ({r}:Set R):=by
      rw[UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k p.ne_bot) hsr,
       UniqueFactorizationMonoid.normalizedFactors_pow,
       UniqueFactorizationMonoid.normalizedFactors_irreducible p.prime.irreducible,
       normalize_eq,Multiset.nsmul_singleton,Multiset.le_iff_count]
      intro q
      by_cases hqp:q=p.asIdeal
      · subst hqp;simp[hcnt_le]
      · rw[Multiset.count_replicate,ite_eq_right (Ne.symm hqp)];exact Nat.zero_le _
     have hQ_not_le:¬ (Q≤p.asIdeal):=fun hle=>
      p.isMaximal.ne_top (top_le_iff.mp (hQp_sup ▸ sup_le le_rfl hle))
     obtain⟨b,hbQ,hbp⟩:∃b∈Q,b∉p.asIdeal:=by
      by_contra h;push Not at h;exact hQ_not_le h
     have hbr_mem:b*r∈Ideal.span ({s}:Set R):=by
      rw[hIs_eq',mul_comm b r]
      exact Ideal.mul_mem_mul (Ideal.dvd_iff_le.mp hpk_dvd_r (Ideal.subset_span (Set.mem_singleton r))) hbQ
     obtain⟨a,ha⟩:=Ideal.mem_span_singleton.mp hbr_mem
     have hbL0:algebraMap R L b≠0:=
      (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr (fun h0=>hbp (h0 ▸ p.asIdeal.zero_mem))
     have heq:algebraMap R L r/algebraMap R L s=algebraMap R L a/algebraMap R L b:=by
      have h1:=congr_arg (algebraMap R L) ha
      rw[map_mul,map_mul] at h1
      rw[div_eq_div_iff hsL0 hbL0];linear_combination h1
     have hb_unit:IsUnit (⟨algebraMap R L b,hR_le b⟩:V):=by
      by_contra hnu;exact hbp ((hR_max b).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
     obtain⟨u,hu⟩:=hb_unit
     have hbinv:(algebraMap R L b)⁻¹∈V:=by
      have h1:algebraMap R L b*(u⁻¹:Vˣ).1.1=1:=
       congr_arg (fun x:V=>x.1)
        (show(⟨algebraMap R L b,hR_le b⟩:V)*(u⁻¹:Vˣ).1=1 by rw[←hu];exact Units.mul_inv u)
      have h2:(algebraMap R L b)⁻¹=(u⁻¹:Vˣ).1.1:=by
       apply mul_left_cancel₀ hbL0;rw[mul_inv_cancel₀ hbL0,h1]
      exact h2 ▸ (u⁻¹:Vˣ).1.2
     rw[heq,div_eq_mul_inv];exact V.toSubring.mul_mem (hR_le a) hbinv
 · intro hz
   by_contra hgt
   push Not at hgt
   have hz0:z≠0:=fun h0=>by rw[h0,map_zero] at hgt;exact not_lt_of_ge zero_le hgt
   have hinv_lt:p.valuation L z⁻¹<1:=by
    rw[map_inv₀];exact(inv_lt_one₀ (lt_trans zero_lt_one hgt)).mpr hgt
   obtain⟨r,s,hs0,hzeq⟩:=IsFractionRing.div_surjective (A:=R) z⁻¹
   have hsL0:algebraMap R L s≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr (nonZeroDivisors.ne_zero hs0)
   have hr0:r≠0:=fun h0=>inv_ne_zero hz0 (by rw[←hzeq,h0,map_zero,zero_div])
   have hlt_val:p.intValuation r<p.intValuation s:=by
    rw[←hzeq,map_div₀,IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
     IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hinv_lt
    have hs_pos:(0:ℤᵐ⁰)<p.intValuation s:=
     WithZero.pos_iff_ne_zero.mpr (p.intValuation_ne_zero' ⟨s,hs0⟩)
    exact(div_lt_one₀ hs_pos).mp hinv_lt
   have hsr:Ideal.span ({r}:Set R)≠ ⊥ := by simp[hr0]
   have hss:Ideal.span ({s}:Set R)≠ ⊥ := by simp[nonZeroDivisors.ne_zero hs0]
   have hcnt_lt:(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({s}:Set R))).count p.asIdeal <
     (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({r}:Set R))).count p.asIdeal:=by
    rw[p.intValuation_if_neg hr0,p.intValuation_if_neg (nonZeroDivisors.ne_zero hs0),
     WithZero.exp_lt_exp] at hlt_val
    rw[Ideal.count_associates_factors_eq hsr p.isPrime p.ne_bot,
     Ideal.count_associates_factors_eq hss p.isPrime p.ne_bot] at hlt_val
    omega
   obtain⟨Q,hQp_sup,hIs_eq⟩:=Ideal.eq_prime_pow_mul_coprime hss p.asIdeal
   set k:=(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({s}:Set R))).count p.asIdeal
   have hIs_eq':Ideal.span ({s}:Set R)=p.asIdeal^k*Q:=by
    have hcnt_s:(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({s}:Set R))).count p.asIdeal =
      (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span ({s}:Set R))).factors:=
     (Ideal.count_associates_factors_eq hss p.isPrime p.ne_bot).symm
    simpa[k,hcnt_s] using hIs_eq
   have hpk1_dvd_r:p.asIdeal^(k+1)∣Ideal.span ({r}:Set R):=by
    rw[UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero (k+1) p.ne_bot) hsr,
     UniqueFactorizationMonoid.normalizedFactors_pow,
     UniqueFactorizationMonoid.normalizedFactors_irreducible p.prime.irreducible,
     normalize_eq,Multiset.nsmul_singleton,Multiset.le_iff_count]
    intro q
    by_cases hqp:q=p.asIdeal
    · subst hqp;simp;omega
    · rw[Multiset.count_replicate,ite_eq_right (Ne.symm hqp)];exact Nat.zero_le _
   have hQ_not_le:¬ (Q≤p.asIdeal):=fun hle=>
    p.isMaximal.ne_top (top_le_iff.mp (hQp_sup ▸ sup_le le_rfl hle))
   obtain⟨b,hbQ,hbp⟩:∃b∈Q,b∉p.asIdeal:=by
    by_contra h;push Not at h;exact hQ_not_le h
   have hbr_mem:b*r∈Ideal.span ({s}:Set R)*p.asIdeal:=by
    rw[hIs_eq',mul_comm b r,mul_right_comm, ←pow_succ]
    exact Ideal.mul_mem_mul (Ideal.dvd_iff_le.mp hpk1_dvd_r (Ideal.subset_span (Set.mem_singleton r))) hbQ
   have ha_ex:∃a∈p.asIdeal,b*r=s*a:=by
    refine Submodule.mul_induction_on hbr_mem ?_ ?_
    · intro x hx y hy
      obtain⟨c,rfl⟩:=Ideal.mem_span_singleton.mp hx
      exact⟨c*y,p.asIdeal.mul_mem_left c hy,by ring⟩
    · rintro x y ⟨u,hu,hux⟩ ⟨v,hv,hvy⟩
      exact⟨u+v,p.asIdeal.add_mem hu hv,by rw[hux,hvy,mul_add]⟩
   obtain⟨a,hap,habr⟩:=ha_ex
   have hbL0:algebraMap R L b≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr (fun h0=>hbp (h0 ▸ p.asIdeal.zero_mem))
   have hinv_eq:z⁻¹=algebraMap R L a/algebraMap R L b:=by
    have h1:=congr_arg (algebraMap R L) habr
    rw[map_mul,map_mul] at h1
    rw[←hzeq,div_eq_div_iff hsL0 hbL0];linear_combination h1
   have hb_unit:IsUnit (⟨algebraMap R L b,hR_le b⟩:V):=by
    by_contra hnu;exact hbp ((hR_max b).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
   obtain⟨u,hu⟩:=hb_unit
   have hbinv:(algebraMap R L b)⁻¹∈V:=by
    have h1:algebraMap R L b*(u⁻¹:Vˣ).1.1=1:=
     congr_arg (fun x:V=>x.1)
      (show(⟨algebraMap R L b,hR_le b⟩:V)*(u⁻¹:Vˣ).1=1 by rw[←hu];exact Units.mul_inv u)
    have h2:(algebraMap R L b)⁻¹=(u⁻¹:Vˣ).1.1:=by
     apply mul_left_cancel₀ hbL0;rw[mul_inv_cancel₀ hbL0,h1]
    exact h2 ▸ (u⁻¹:Vˣ).1.2
   have hzinv_V:z⁻¹∈V:=by rw[hinv_eq,div_eq_mul_inv];exact V.toSubring.mul_mem (hR_le a) hbinv
   have hzinv_m:(⟨z⁻¹,hzinv_V⟩:V)∈maximalIdeal V:=by
    have hEq:(⟨z⁻¹,hzinv_V⟩:V) =
      ⟨algebraMap R L a,hR_le a⟩*⟨(algebraMap R L b)⁻¹,hbinv⟩:=Subtype.ext (by
     change z⁻¹=algebraMap R L a*(algebraMap R L b)⁻¹;rw[hinv_eq,div_eq_mul_inv])
    rw[hEq]
    exact(maximalIdeal V).mul_mem_right _ ((hR_max a).mp hap)
   have hz_unit:IsUnit (⟨z⁻¹,hzinv_V⟩:V):=
    isUnit_iff_exists_inv.mpr ⟨⟨z,hz⟩,Subtype.ext (inv_mul_cancel₀ hz0)⟩
   exact(IsLocalRing.mem_maximalIdeal _).mp hzinv_m hz_unit
lemma mem_valuationSubring_of_isIntegral{L:Type*} [Field L](V:ValuationSubring L)
  {x:L}(hx:IsIntegral V x):x∈V:=by
 by_contra hx_not
 have hx0:x≠0:=fun h0=>hx_not (h0 ▸ V.toSubring.zero_mem)
 have hxinv_V:x⁻¹∈V:=(V.mem_or_inv_mem x).resolve_left hx_not
 have hxinv_m:(⟨x⁻¹,hxinv_V⟩:V)∈maximalIdeal V:=by
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu;obtain⟨u,hu'⟩:=hu
  have h1:x⁻¹*(u⁻¹:Vˣ).1.1=1:=
   congr_arg (fun z:V=>z.1) (show(⟨x⁻¹,hxinv_V⟩:V)*(u⁻¹:Vˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
  have h2:x=(u⁻¹:Vˣ).1.1:=by apply mul_left_cancel₀ (inv_ne_zero hx0);rw[inv_mul_cancel₀ hx0,h1]
  exact hx_not (h2 ▸ (u⁻¹:Vˣ).1.2)
 obtain⟨P,hPm,hPe⟩:=hx
 set d:=P.natDegree
 have hsum:(1:L) + ∑k∈Finset.range d,(P.coeff k).1*(x⁻¹)^(d-k)=0:=by
  have h1:Polynomial.eval₂ (algebraMap V L) x P=x^d + ∑k∈Finset.range d,(P.coeff k).1*x^k:=by
   rw[Polynomial.eval₂_eq_sum_range,Finset.sum_range_succ,hPm.coeff_natDegree,map_one,one_mul,add_comm]
   rfl
  have hmul:=congr_arg ((x⁻¹)^d * ·) hPe
  rw[h1,mul_zero,mul_add,Finset.mul_sum, ←mul_pow,inv_mul_cancel₀ hx0,one_pow] at hmul
  rw[←hmul];congr 1
  refine Finset.sum_congr rfl fun k hk=> ?_
  have hkd:k≤d:=le_of_lt (Finset.mem_range.mp hk)
  rw[mul_left_comm]
  congr 1
  rw[inv_pow,inv_pow,eq_inv_mul_iff_mul_eq₀ (pow_ne_zero d hx0),
   mul_comm,inv_mul_eq_iff_eq_mul₀ (pow_ne_zero (d-k) hx0),
   ←pow_add,Nat.sub_add_cancel hkd]
 have h1_m:(1:V)∈maximalIdeal V:=by
  have hEq:(1:V)= -(∑k∈Finset.range d,P.coeff k*⟨x⁻¹,hxinv_V⟩^(d-k)):=by
   apply Subtype.ext
   change (1:L)= -(V.toSubring.subtype (∑k∈Finset.range d,P.coeff k*⟨x⁻¹,hxinv_V⟩^(d-k)))
   rw[map_sum]
   change (1:L)= -(∑k∈Finset.range d,(P.coeff k).1*(x⁻¹)^(d-k))
   linear_combination hsum
  rw[hEq];apply(maximalIdeal V).neg_mem
  refine(maximalIdeal V).sum_mem fun k hk=> ?_
  have hpos:0<d-k:=by have:=Finset.mem_range.mp hk;omega
  rw[show d-k=(d-k-1)+1 from by omega,pow_succ]
  exact(maximalIdeal V).mul_mem_left _ ((maximalIdeal V).mul_mem_left _ hxinv_m)
 exact(IsLocalRing.maximalIdeal.isMaximal V).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
private lemma heightOne_eq_of_valuationSubring_eq
  {L R:Type*} [Field L][CommRing R][IsDedekindDomain R][Algebra R L][IsFractionRing R L]
  (w₁ w₂:IsDedekindDomain.HeightOneSpectrum R)
  (hEq:(w₁.valuation L).valuationSubring=(w₂.valuation L).valuationSubring):
  w₁=w₂:=by
 apply IsDedekindDomain.HeightOneSpectrum.ext
 ext r
 have hlt_iff:∀w:IsDedekindDomain.HeightOneSpectrum R,r∈w.asIdeal↔
   r=0∨(algebraMap R L r)⁻¹∉(w.valuation L).valuationSubring:=fun w=>by
  by_cases hr0:r=0
  · subst hr0;simp[w.asIdeal.zero_mem]
  · simp only[hr0,false_or,Valuation.mem_valuationSubring_iff,map_inv₀]
    have hrL:w.valuation L (algebraMap R L r)≠0:=
     (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hr0)
    rw[←IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem,
     ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K:=L)]
    constructor
    · intro hlt hle
      exact not_lt_of_ge ((inv_le_one₀ (WithZero.pos_iff_ne_zero.mpr hrL)).mp hle) hlt
    · intro hnot
      exact(one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr hrL)).mp (lt_of_not_ge hnot)
 rw[hlt_iff w₁,hlt_iff w₂,hEq]
private lemma finite_and_separable_of_algEquiv
  {C F₁ F₂:Type*} [Field C][Field F₁][Field F₂][Algebra C F₁][Algebra C F₂]
  (ψ₀:RatFunc C →ₐ[C] F₁)(e:F₁ ≃ₐ[C] F₂)
  (hfin:letI:Algebra (RatFunc C) F₁:=ψ₀.toRingHom.toAlgebra;FiniteDimensional (RatFunc C) F₁)
  (hsep:letI:Algebra (RatFunc C) F₁:=ψ₀.toRingHom.toAlgebra;Algebra.IsSeparable (RatFunc C) F₁):
  letI:Algebra (RatFunc C) F₂:=(e.toAlgHom.comp ψ₀).toRingHom.toAlgebra
  FiniteDimensional (RatFunc C) F₂∧Algebra.IsSeparable (RatFunc C) F₂:=by
 let:Algebra (RatFunc C) F₁:=ψ₀.toRingHom.toAlgebra
 let:Algebra (RatFunc C) F₂:=(e.toAlgHom.comp ψ₀).toRingHom.toAlgebra
 refine⟨?_, ?_⟩
 · let eLin:F₁ ≃ₗ[RatFunc C] F₂:=
    { toEquiv:=e.toEquiv
      map_add':=e.map_add
      map_smul':=fun r x=>by
       change e (ψ₀ r*x)=e (ψ₀ r)*e x
       exact map_mul e (ψ₀ r) x }
   exact Module.Finite.equiv eLin
 · have hcomp:RingHom.comp (algebraMap (RatFunc C) F₂) (RingEquiv.refl (RatFunc C)).toRingHom =
     RingHom.comp e.toRingEquiv.toRingHom (algebraMap (RatFunc C) F₁):=by
    ext r;rfl
   exact Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl (RatFunc C)) e.toRingEquiv hcomp
private lemma integralClosure_finite_of_algEquiv
  {R F₁ F₂:Type*} [CommRing R][CommRing F₁][CommRing F₂][Algebra R F₁][Algebra R F₂]
  (e:F₁ ≃ₐ[R] F₂)[Module.Finite R (integralClosure R F₁)]:
  Module.Finite R (integralClosure R F₂):=by
 let eInt:integralClosure R F₁ ≃ₗ[R] integralClosure R F₂:=
  { toFun:=fun x=>⟨e x.1,by
     obtain⟨F,hFm,hFe⟩:=x.2
     refine⟨F,hFm, ?_⟩
     have h1:=congr_arg e.toRingHom hFe
     rw[map_zero,Polynomial.hom_eval₂] at h1
     have hcomp:e.toRingHom.comp (algebraMap R F₁)=algebraMap R F₂:=by
      ext r;exact e.commutes r
     rwa[hcomp] at h1⟩
    invFun:=fun y=>⟨e.symm y.1,by
     obtain⟨F,hFm,hFe⟩:=y.2
     refine⟨F,hFm, ?_⟩
     have h1:=congr_arg e.symm.toRingHom hFe
     rw[map_zero,Polynomial.hom_eval₂] at h1
     have hcomp:e.symm.toRingHom.comp (algebraMap R F₂)=algebraMap R F₁:=by
      ext r;exact e.symm.commutes r
     rwa[hcomp] at h1⟩
    left_inv:=fun x=>Subtype.ext (e.symm_apply_apply x.1)
    right_inv:=fun y=>Subtype.ext (e.apply_symm_apply y.1)
    map_add':=fun x y=>Subtype.ext (map_add e x.1 y.1)
    map_smul':=fun r x=>Subtype.ext (by
     change e (r•x.1)=r•e x.1
     exact map_smul e r x.1) }
 exact Module.Finite.equiv eInt
private lemma finite_integralClosure_of_loc
    {C R A L: Type*} [Field C][IsAlgClosed C]
    [CommRing R][IsDomain R][Algebra C R][Algebra.FiniteType C R]
    (hR_not_field:∃m: Ideal R, m.IsPrime∧ m≠ ⊥)
    (hR_dim1:∀q: Ideal R, q.IsPrime→ q≠ ⊥ → q.IsMaximal)
    [CommRing A][IsDomain A][Field L]
    [Algebra R L][IsFractionRing R L][Algebra A L]
    (g: R →+* A)(hg:∀r: R, algebraMap A L (g r)= algebraMap R L r)
    (hfrac:∀a: A, ∃r s: R, IsUnit (g s)∧ a * g s= g r):
    Module.Finite A (integralClosure A L):= by
  have h1: Module.Finite R (integralClosure R (FractionRing R)):=
    SurfaceAtlas7000.finite_integralClosure_1D (C:= C) (R:= R) hR_not_field hR_dim1
  let eR: FractionRing R ≃ₐ[R] L:= IsLocalization.algEquiv (nonZeroDivisors R) (FractionRing R) L
  have hR_fin: Module.Finite R (integralClosure R L):=
    @integralClosure_finite_of_algEquiv R (FractionRing R) L _ _ _ _ _ eR h1
  obtain⟨T₀, hT₀⟩:= Module.Finite.fg_top (R:= R) (M:= integralClosure R L)
  have hR_int_sub:∀y: integralClosure R L, y.1∈ integralClosure A L:= fun y=>by
    obtain⟨F, hFm, hFe⟩:= y.2
    refine⟨F.map g, hFm.map g, ?_⟩
    rw[Polynomial.eval₂_map]
    have hcomp: (algebraMap A L).comp g= algebraMap R L:= by ext r;exact hg r
    change Polynomial.eval₂ ((algebraMap A L).comp g) y.1 F= 0
    rw[hcomp];exact hFe
  refine Module.Finite.of_fg_top ⟨T₀.image fun y=>(⟨y.1, hR_int_sub y⟩: integralClosure A L), ?_⟩
  rw[eq_top_iff];rintro ⟨x, hx⟩ _
  have hx':= hx
  obtain⟨F, hFm, hFe⟩:= hx'
  set d:= F.natDegree
  have hcoeff:∀k: Fin d, ∃r s: R, IsUnit (g s)∧ F.coeff k.1 * g s= g r:=
    fun k=>hfrac (F.coeff k.1)
  choose ac sc hsc_u hsc_eq using hcoeff
  let S_prod: R:= ∏k: Fin d, sc k
  have hS_unit: IsUnit (g S_prod):= by
    rw[map_prod]
    exact Finset.prod_induction _ (fun a=>IsUnit a) (fun _ _ h₁ h₂=>h₁.mul h₂) isUnit_one fun k _=>hsc_u k
  let c_R: Fin d→ R:= fun k=>
    (ac k * ∏i∈ Finset.univ.erase k, sc i) * S_prod ^ (d - 1 - k.1)
  have hc_R_eq:∀k: Fin d, g (c_R k)= F.coeff k.1 * g S_prod ^ (d - k.1):= by
    intro k
    have hS_split: S_prod= sc k * ∏i∈ Finset.univ.erase k, sc i:=
      (Finset.mul_prod_erase Finset.univ sc (Finset.mem_univ k)).symm
    have hd_split: d - k.1= 1 + (d - 1 - k.1):= by have:= k.2;omega
    rw[hd_split, pow_add, pow_one, ←mul_assoc]
    dsimp only[c_R]
    rw[map_mul, map_pow, map_mul, hS_split]
    calc g (ac k) * g (∏i∈ Finset.univ.erase k, sc i) *
          g (sc k * ∏i∈ Finset.univ.erase k, sc i) ^ (d - 1 - k.1)
        = F.coeff k.1 * g (sc k) * g (∏i∈ Finset.univ.erase k, sc i) *
            g (sc k * ∏i∈ Finset.univ.erase k, sc i) ^ (d - 1 - k.1):= by rw[hsc_eq k]
      _= F.coeff k.1 * (g (sc k) * g (∏i∈ Finset.univ.erase k, sc i)) *
            g (sc k * ∏i∈ Finset.univ.erase k, sc i) ^ (d - 1 - k.1):= by ring
      _= _:= by rw[←map_mul]
  let G: Polynomial R:= Polynomial.X ^ d + ∑k: Fin d, Polynomial.C (c_R k) * Polynomial.X ^ k.1
  have hG_mon: G.Monic:= by
    have hsum_deg: (∑k: Fin d, Polynomial.C (c_R k) * Polynomial.X ^ k.1).degree <
        (Polynomial.X ^ d: Polynomial R).degree:= by
      rw[Polynomial.degree_X_pow]
      refine(Polynomial.degree_sum_le _ _).trans_lt ?_
      refine(Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k _=> ?_
      exact(Polynomial.degree_C_mul_X_pow_le k.1 (c_R k)).trans_lt (WithBot.coe_lt_coe.mpr k.2)
    exact(Polynomial.monic_X_pow d).add_of_left hsum_deg
  have hSx_int: IsIntegral R (algebraMap R L S_prod * x):= by
    refine⟨G, hG_mon, ?_⟩
    change Polynomial.aeval (algebraMap R L S_prod * x) G= 0
    dsimp only[G]
    rw[map_add, map_pow, Polynomial.aeval_X, map_sum]
    have hF_sum: Polynomial.eval₂ (algebraMap A L) x F =
        x ^ d + ∑k: Fin d, algebraMap A L (F.coeff k.1) * x ^ k.1:= by
      rw[Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hFm.coeff_natDegree, map_one,
        one_mul, add_comm, ←Fin.sum_univ_eq_sum_range]
    have hmul:= congr_arg (algebraMap R L S_prod ^ d * ·) hFe
    rw[hF_sum, mul_zero, mul_add, Finset.mul_sum] at hmul
    rw[←hmul, mul_pow]
    congr 1
    refine Finset.sum_congr rfl fun k _=> ?_
    rw[map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_pow,
      ←hg (c_R k), hc_R_eq k, map_mul, map_pow, hg S_prod]
    have hpow: algebraMap R L S_prod ^ (d - k.1) * algebraMap R L S_prod ^ k.1 =
        algebraMap R L S_prod ^ d:= by rw[←pow_add, Nat.sub_add_cancel (le_of_lt k.2)]
    calc algebraMap A L (F.coeff k.1) * algebraMap R L S_prod ^ (d - k.1) *
          (algebraMap R L S_prod ^ k.1 * x ^ k.1)
        = algebraMap A L (F.coeff k.1) *
            (algebraMap R L S_prod ^ (d - k.1) * algebraMap R L S_prod ^ k.1) * x ^ k.1:= by ring
      _= algebraMap R L S_prod ^ d * (algebraMap A L (F.coeff k.1) * x ^ k.1):= by
          rw[hpow];ring
  have hSx_span: (⟨algebraMap R L S_prod * x, hSx_int⟩: integralClosure R L) ∈
      Submodule.span R (T₀: Set (integralClosure R L)):= hT₀ ▸ Submodule.mem_top
  have hSx_A: (⟨algebraMap R L S_prod * x, hR_int_sub ⟨algebraMap R L S_prod * x, hSx_int⟩⟩: integralClosure A L) ∈
      Submodule.span A ((T₀.image fun y=>(⟨y.1, hR_int_sub y⟩: integralClosure A L)): Set (integralClosure A L)):= by
    refine Submodule.span_induction (p:= fun z _=>
      (⟨z.1, hR_int_sub z⟩: integralClosure A L) ∈
        Submodule.span A ((T₀.image fun y=>(⟨y.1, hR_int_sub y⟩: integralClosure A L)): Set (integralClosure A L)))
      ?_ ?_ ?_ ?_ hSx_span
    · intro y hy;exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
    · exact zero_mem _
    · intro y₁ y₂ _ _ h₁ h₂;exact add_mem h₁ h₂
    · intro r y _ hy
      have heq: (⟨(r • y).1, hR_int_sub (r • y)⟩: integralClosure A L) =
          g r • ⟨y.1, hR_int_sub y⟩:= Subtype.ext (by
        change r • y.1= g r • y.1
        rw[Algebra.smul_def, Algebra.smul_def, hg r])
      rw[heq];exact Submodule.smul_mem _ _ hy
  obtain⟨uS, huS⟩:= hS_unit
  have hx_eq: (⟨x, hx⟩: integralClosure A L)= (uS⁻¹: Aˣ).1 •
      ⟨algebraMap R L S_prod * x, hR_int_sub ⟨algebraMap R L S_prod * x, hSx_int⟩⟩:= Subtype.ext (by
    change x= (uS⁻¹: Aˣ).1 • (algebraMap R L S_prod * x)
    rw[Algebra.smul_def, ←hg S_prod, ←mul_assoc, ←map_mul, ←huS, Units.inv_mul, map_one, one_mul])
  rw[hx_eq];exact Submodule.smul_mem _ _ hSx_A
private lemma dedekind_and_conductor_of_finite_int
  {A L:Type*} [CommRing A][IsDomain A][IsNoetherianRing A][IsLocalRing A]
  [Ring.KrullDimLE 1 A][Field L][Algebra A L][IsFractionRing A L]
  [Module.Finite A (integralClosure A L)]:
  IsFractionRing (integralClosure A L) L∧IsDedekindDomain (integralClosure A L) ∧
   (∃c:A,c≠0∧ ∀b:integralClosure A L, ∃r:A,c•b=algebraMap A _ r):=by
 let Ã:=integralClosure A L
 have hAt_frac:IsFractionRing Ã L:=by
  refine⟨⟨fun s=>isUnit_iff_ne_zero.mpr (fun h0=>nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)),
   fun z=> ?_,fun h=>⟨1,by simp[Subtype.ext h]⟩⟩⟩
  obtain⟨a,s,hs,hz⟩:=IsFractionRing.div_surjective (A:=A) z
  have hs_At:algebraMap A Ã s≠0:=
   (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A Ã)).mpr (nonZeroDivisors.ne_zero hs)
  refine⟨(algebraMap A Ã a,⟨algebraMap A Ã s,mem_nonZeroDivisors_of_ne_zero hs_At⟩), ?_⟩
  change z*algebraMap A L s=algebraMap A L a
  rw[←hz,div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr (nonZeroDivisors.ne_zero hs))]
 have hAt_noeth:IsNoetherianRing Ã:=
  isNoetherianRing_iff.mpr (isNoetherian_of_tower A (isNoetherian_of_isNoetherianRing_of_finite A Ã))
 have hAt_int:Algebra.IsIntegral A Ã:=Algebra.IsIntegral.of_finite A Ã
 have hAt_dim1:Ring.DimensionLEOne Ã:=by
  refine⟨fun {q} hq_ne0 hq_prime=> ?_⟩
  have hcomap_ne0:q.under A≠ ⊥ := fun hbot=>hq_ne0 (Ideal.eq_bot_of_under_eq_bot hbot)
  have hcomap_prime:(q.under A).IsPrime:=Ideal.IsPrime.comap _
  have hcomap_max:(q.under A).IsMaximal:=by
   have hlt_max:¬ (q.under A< maximalIdeal A):=fun hlt=>by
    let hchain:LTSeries (PrimeSpectrum A):=
     { length:=2
       toFun:= ![⟨⊥,Ideal.isPrime_bot⟩,⟨q.under A,hcomap_prime⟩,
        ⟨maximalIdeal A,IsLocalRing.maximalIdeal.isMaximal A |>.isPrime⟩]
       step:=fun i=>by
        fin_cases i
        · exact bot_lt_iff_ne_bot.mpr hcomap_ne0
        · exact hlt }
    have hle1:(2:WithBot ℕ∞)≤1:=by
     have hdim:Order.krullDim (PrimeSpectrum A)≤1:=by
      have h:Order.KrullDimLE 1 (PrimeSpectrum A):=inferInstance
      rwa[Order.krullDimLE_iff] at h
     have hlt':(hchain.length:WithBot ℕ∞)≤ringKrullDim A:=
      le_iSup (fun s:LTSeries (PrimeSpectrum A)=>(s.length:WithBot ℕ∞)) hchain
     exact hlt'.trans hdim
    exact absurd hle1 (by decide)
   have hle:=IsLocalRing.le_maximalIdeal hcomap_prime.ne_top
   exact(eq_of_le_of_not_lt hle hlt_max) ▸ IsLocalRing.maximalIdeal.isMaximal A
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R:=A) (S:=Ã) q hcomap_max
 have hAt_dedekind:IsDedekindDomain Ã:=
  (isDedekindDomain_iff (A:=Ã) L).mpr ⟨inferInstance,hAt_noeth,hAt_dim1,fun {x} hx=>
   ⟨⟨x,isIntegral_trans (R:=A) (A:=Ã) x hx⟩,rfl⟩⟩
 have hcond:∃c:A,c≠0∧ ∀b:Ã, ∃r:A,c•b=algebraMap A Ã r:=by
  obtain⟨T₁,hT₁⟩:=Module.Finite.fg_top (R:=A) (M:=Ã)
  have hex_den:∀y:T₁, ∃(a s:A),s≠0∧algebraMap A L s*y.1.1=algebraMap A L a:=by
   intro y
   obtain⟨a,s,hs,hy⟩:=IsFractionRing.div_surjective (A:=A) y.1.1
   refine⟨a,s,nonZeroDivisors.ne_zero hs, ?_⟩
   rw[←hy,mul_comm,div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr (nonZeroDivisors.ne_zero hs))]
  choose aT sT hsT_ne0 hsT_eq using hex_den
  let c:A:= ∏y:T₁,sT y
  have hc0:c≠0:=Finset.prod_ne_zero_iff.mpr fun y _=>hsT_ne0 y
  refine⟨c,hc0,fun b=> ?_⟩
  have hb_span:b∈Submodule.span A (T₁:Set Ã):=hT₁ ▸ Submodule.mem_top
  refine Submodule.span_induction (p:=fun z _=> ∃r:A,c•z=algebraMap A Ã r)
   ?_ ?_ ?_ ?_ hb_span
  · intro y hy
    refine⟨aT ⟨y,hy⟩ * ∏z∈Finset.univ.erase (⟨y,hy⟩:T₁),sT z,Subtype.ext ?_⟩
    change c•y.1=algebraMap A L (aT ⟨y,hy⟩ * ∏z∈Finset.univ.erase (⟨y,hy⟩:T₁),sT z)
    rw[Algebra.smul_def]
    have hc_split:c=(∏z∈Finset.univ.erase (⟨y,hy⟩:T₁),sT z)*sT ⟨y,hy⟩:=by
     rw[mul_comm];exact(Finset.mul_prod_erase Finset.univ sT (Finset.mem_univ _)).symm
    rw[hc_split,map_mul,mul_assoc,hsT_eq ⟨y,hy⟩,map_mul,mul_comm]
  · exact⟨0,by simp⟩
  · rintro z₁ z₂ _ _ ⟨r₁,hr₁⟩ ⟨r₂,hr₂⟩
    exact⟨r₁+r₂,by rw[smul_add,hr₁,hr₂,map_add]⟩
  · rintro t z _ ⟨r,hr⟩
    exact⟨t*r,by rw[smul_comm,hr,map_mul,Algebra.smul_def]⟩
 exact⟨hAt_frac,hAt_dedekind,hcond⟩
private lemma quot_length_eq_double_quot{R:Type*} [CommRing R](a b:R):
  Module.length R (R ⧸ Ideal.span ({a,b}:Set R)) =
   Module.length (R ⧸ Ideal.span ({b}:Set R))
    ((R ⧸ Ideal.span ({b}:Set R)) ⧸ Ideal.span ({Ideal.Quotient.mk (Ideal.span ({b}:Set R)) a}:Set _)):=by
 let A:=R ⧸ Ideal.span ({b}:Set R)
 let a_bar:A:=Ideal.Quotient.mk (Ideal.span ({b}:Set R)) a
 have hle:Ideal.span ({b}:Set R)≤Ideal.span ({a,b}:Set R):=Ideal.span_mono (by simp)
 have hmap:(Ideal.span ({a,b}:Set R)).map (Ideal.Quotient.mk (Ideal.span ({b}:Set R))) =
   Ideal.span ({a_bar}:Set A):=by
  rw[Ideal.map_span]
  apply le_antisymm
  · rw[Ideal.span_le];rintro _ ⟨x,rfl | rfl,rfl⟩
    · exact Ideal.subset_span rfl
    · rw[Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)];exact zero_mem _
  · rw[Ideal.span_singleton_le_iff_mem];exact Ideal.subset_span ⟨a,by simp,rfl⟩
 let eRing:(R ⧸ Ideal.span ({a,b}:Set R)) ≃+* (A ⧸ Ideal.span ({a_bar}:Set A)):=
  (DoubleQuot.quotQuotEquivQuotOfLE hle).symm.trans (Ideal.quotEquivOfEq hmap)
 let eLin:(R ⧸ Ideal.span ({a,b}:Set R)) ≃ₗ[R] (A ⧸ Ideal.span ({a_bar}:Set A)):=
  { toEquiv:=eRing.toEquiv
    map_add':=eRing.map_add
    map_smul':=fun r q=>by
     obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
     have hsc:r•Ideal.Quotient.mk (Ideal.span ({a,b}:Set R)) x =
       Ideal.Quotient.mk (Ideal.span ({a,b}:Set R)) (r*x):=by
      rw[Algebra.smul_def,Ideal.Quotient.algebraMap_eq, ←map_mul]
     rw[hsc]
     change eRing (Ideal.Quotient.mk _ (r*x)) =
      Ideal.Quotient.mk (Ideal.span ({a_bar}:Set A)) (Ideal.Quotient.mk _ r) *
       eRing (Ideal.Quotient.mk _ x)
     rw[map_mul,map_mul];rfl }
 rw[eLin.length_eq,Module.length_eq_of_surjective (S:=R) (R:=A) Ideal.Quotient.mk_surjective]
lemma exists_unique_place_of_valuationSubring
  {L:Type*} [Field L][Algebra C L][Algebra (RatFunc C) L]
  [IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (CurveRR7000.InftyRing C) L][IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
  [IsScalarTower C (CurveRR7000.InftyRing C) L]
  [FiniteDimensional (RatFunc C) L]
  [Algebra.IsSeparable (RatFunc C) L]
  (V:ValuationSubring L)(hC:∀c:C,algebraMap C L c∈V)
  (hne_top:V≠ ⊤):
  ∃! v:CurveRR7000.Place C L,
   (CurveRR7000.Place.val C L v).valuationSubring=V:=by
 let t:L:=algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)

 have hex:∃v:CurveRR7000.Place C L,(CurveRR7000.Place.val C L v).valuationSubring=V:=by
  by_cases ht:t∈V
  ·
   have hpoly_le:∀f:Polynomial C,algebraMap (Polynomial C) L f∈V:=by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ h₁ h₂=>rw[map_add];exact V.toSubring.add_mem h₁ h₂
    | monomial n c=>
     rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
     have hC':algebraMap (Polynomial C) L (Polynomial.C c)=algebraMap C L c:=by
      rw[←Polynomial.algebraMap_eq, ←IsScalarTower.algebraMap_apply C (Polynomial C) L]
     have hX':algebraMap (Polynomial C) L Polynomial.X=t:=by
      rw[IsScalarTower.algebraMap_apply (Polynomial C) (RatFunc C) L];rfl
     rw[hC',hX']
     exact V.toSubring.mul_mem (hC c) (V.toSubring.pow_mem ht n)
   have hOfin_le:∀r:CurveRR7000.O_fin C L,algebraMap (CurveRR7000.O_fin C L) L r∈V:=by
    intro r
    obtain⟨P,hP_mon,hP_eval⟩:=r.2
    have hV_int:IsIntegral V (algebraMap (CurveRR7000.O_fin C L) L r):=by
     let φ:Polynomial C →+* V:=(algebraMap (Polynomial C) L).codRestrict V.toSubring hpoly_le
     refine⟨P.map φ,hP_mon.map φ, ?_⟩
     rw[Polynomial.eval₂_map]
     have hcomp:(algebraMap V L).comp φ=algebraMap (Polynomial C) L:=RingHom.ext fun _=>rfl
     change Polynomial.eval₂ ((algebraMap V L).comp φ) r.1 P=0
     rw[hcomp];exact hP_eval
    exact mem_valuationSubring_of_isIntegral V hV_int
   let f_Ofin:CurveRR7000.O_fin C L →+* V:=
    (algebraMap (CurveRR7000.O_fin C L) L).codRestrict V.toSubring hOfin_le
   let q:Ideal (CurveRR7000.O_fin C L):=(maximalIdeal V).comap f_Ofin
   have hq_prime:q.IsPrime:=Ideal.IsPrime.comap _
   have hq_ne0:q≠ ⊥ := by
    intro hbot
    apply hne_top
    ext z
    simp only[ValuationSubring.mem_top,iff_true]
    obtain⟨a,b,hb,rfl⟩:=IsFractionRing.div_surjective (A:=CurveRR7000.O_fin C L) z
    have hb_not_q:b∉q:=by rw[hbot,Ideal.mem_bot];exact nonZeroDivisors.ne_zero hb
    have hb_unit:IsUnit (f_Ofin b):=by
     by_contra hnu;exact hb_not_q ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain⟨u,hu⟩:=hb_unit
    have hbinv:(algebraMap (CurveRR7000.O_fin C L) L b)⁻¹∈V:=by
     have h1:algebraMap (CurveRR7000.O_fin C L) L b*(u⁻¹:Vˣ).1.1=1:=
      congr_arg (fun x:V=>x.1)
       (show f_Ofin b*(u⁻¹:Vˣ).1=1 by rw[←hu];exact Units.mul_inv u)
     have hb0:algebraMap (CurveRR7000.O_fin C L) L b≠0:=
      fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
     have h2:(algebraMap (CurveRR7000.O_fin C L) L b)⁻¹=(u⁻¹:Vˣ).1.1:=by
      apply mul_left_cancel₀ hb0;rw[mul_inv_cancel₀ hb0,h1]
     exact h2 ▸ (u⁻¹:Vˣ).1.2
    rw[div_eq_mul_inv];exact V.toSubring.mul_mem (hOfin_le a) hbinv
   refine⟨Sum.inl ⟨q,hq_prime,hq_ne0⟩, ?_⟩
   exact valuationSubring_eq_of_heightOne_comap V ⟨q,hq_prime,hq_ne0⟩ hOfin_le (fun _=>Iff.rfl)
  ·
   have ht0:t≠0:=fun h0=>ht (h0 ▸ V.toSubring.zero_mem)
   have htinv_V:t⁻¹∈V:=(V.mem_or_inv_mem t).resolve_left ht
   have htinv_m:(⟨t⁻¹,htinv_V⟩:V)∈maximalIdeal V:=by
    rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu;obtain⟨u,hu'⟩:=hu
    have h1:t⁻¹*(u⁻¹:Vˣ).1.1=1:=
     congr_arg (fun x:V=>x.1)
      (show(⟨t⁻¹,htinv_V⟩:V)*(u⁻¹:Vˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
    have h2:t=(u⁻¹:Vˣ).1.1:=by apply mul_left_cancel₀ (inv_ne_zero ht0);rw[inv_mul_cancel₀ ht0,h1]
    exact ht (h2 ▸ (u⁻¹:Vˣ).1.2)
   have hInfty_le:∀r:CurveRR7000.InftyRing C,algebraMap (CurveRR7000.InftyRing C) L r∈V:=by
    intro r
    by_cases hr0:(r.1:RatFunc C)=0
    · have:r=0:=Subtype.ext hr0;subst this;rw[map_zero];exact V.toSubring.zero_mem
    · obtain⟨p,q,hq0,heq⟩:=IsFractionRing.div_surjective (A:=Polynomial C) r.1
      have hq_ne0:q≠0:=nonZeroDivisors.ne_zero hq0
      have hp_ne0:p≠0:=fun h0=>hr0 (by rw[←heq,h0,map_zero,zero_div])
      have hdeg_le:p.natDegree≤q.natDegree:=by
       have h1:CurveRR7000.inftyVal C r.1≤1:=r.2
       rw[CurveRR7000.inftyVal_of_ne_zero hr0, ←WithZero.exp_zero,WithZero.exp_le_exp] at h1
       have hpR:algebraMap C[X] (RatFunc C) p≠0:=
        (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hp_ne0
       have hqR:algebraMap C[X] (RatFunc C) q≠0:=
        (map_ne_zero_iff _ (IsFractionRing.injective C[X] (RatFunc C))).mpr hq_ne0
       have h2:r.1.intDegree=(p.natDegree:ℤ)-(q.natDegree:ℤ):=by
        rw[←heq,RatFunc.intDegree_div hpR hqR,RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
       omega
      set n:=q.natDegree
      have hrev:∀(f:Polynomial C),f.natDegree≤n →
        ∃hmem:algebraMap (Polynomial C) L f*(t⁻¹)^n∈V,
         (f≠0→f.natDegree=n →
          IsUnit (⟨algebraMap (Polynomial C) L f*(t⁻¹)^n,hmem⟩:V)):=by
       intro f hf_deg
       have hsum:algebraMap (Polynomial C) L f*(t⁻¹)^n =
         ∑k∈Finset.range (n+1),algebraMap C L (f.coeff k)*(t⁻¹)^(n-k):=by
        conv_lhs=>rw[f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf_deg)]
        rw[map_sum,Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk=> ?_
        have hkn:k≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw[map_mul,map_pow]
        have hC':algebraMap (Polynomial C) L (Polynomial.C (f.coeff k))=algebraMap C L (f.coeff k):=by
         rw[←Polynomial.algebraMap_eq, ←IsScalarTower.algebraMap_apply C (Polynomial C) L]
        have hX':algebraMap (Polynomial C) L Polynomial.X=t:=by
         rw[IsScalarTower.algebraMap_apply (Polynomial C) (RatFunc C) L];rfl
        rw[hC',hX',mul_assoc]
        congr 1
        rw[inv_pow,inv_pow,mul_inv_eq_iff_eq_mul₀ (pow_ne_zero n ht0),
         eq_inv_mul_iff_mul_eq₀ (pow_ne_zero (n-k) ht0), ←pow_add,
         Nat.sub_add_cancel hkn]
       have hmemV:algebraMap (Polynomial C) L f*(t⁻¹)^n∈V:=by
        rw[hsum]
        exact V.toSubring.sum_mem fun k _=>V.toSubring.mul_mem (hC _) (V.toSubring.pow_mem htinv_V _)
       refine⟨hmemV,fun hf0 hfn=> ?_⟩
       by_contra hnu
       have hmV:(⟨algebraMap (Polynomial C) L f*(t⁻¹)^n,hmemV⟩:V)∈maximalIdeal V:=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
       have htailV: ∑k∈Finset.range n,algebraMap C L (f.coeff k)*(t⁻¹)^(n-k)∈V:=
        V.toSubring.sum_mem fun k _=>V.toSubring.mul_mem (hC _) (V.toSubring.pow_mem htinv_V _)
       have htail_m:(⟨∑k∈Finset.range n,algebraMap C L (f.coeff k)*(t⁻¹)^(n-k),htailV⟩:V) ∈
         maximalIdeal V:=by
        have hEq:(⟨∑k∈Finset.range n,algebraMap C L (f.coeff k)*(t⁻¹)^(n-k),htailV⟩:V) =
          ∑k∈Finset.range n,⟨algebraMap C L (f.coeff k),hC _⟩*⟨t⁻¹,htinv_V⟩^(n-k):=by
         apply Subtype.ext
         change ∑k∈Finset.range n,algebraMap C L (f.coeff k)*(t⁻¹)^(n-k) =
          V.toSubring.subtype (∑k∈Finset.range n,_)
         rw[map_sum];rfl
        rw[hEq]
        refine(maximalIdeal V).sum_mem fun k hk=> ?_
        have hpos:0<n-k:=by have:=Finset.mem_range.mp hk;omega
        rw[show n-k=(n-k-1)+1 from by omega,pow_succ]
        exact(maximalIdeal V).mul_mem_left _ ((maximalIdeal V).mul_mem_left _ htinv_m)
       have hlead_m:(⟨algebraMap C L (f.coeff n),hC _⟩:V)∈maximalIdeal V:=by
        have hsplit:(⟨algebraMap (Polynomial C) L f*(t⁻¹)^n,hmemV⟩:V) =
          ⟨∑k∈Finset.range n,algebraMap C L (f.coeff k)*(t⁻¹)^(n-k),htailV⟩ +
          ⟨algebraMap C L (f.coeff n),hC _⟩:=Subtype.ext (by
         change algebraMap (Polynomial C) L f*(t⁻¹)^n =
          (∑k∈Finset.range n,algebraMap C L (f.coeff k)*(t⁻¹)^(n-k))+algebraMap C L (f.coeff n)
         rw[hsum,Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one])
        have hsub:(⟨algebraMap C L (f.coeff n),hC _⟩:V) =
          ⟨algebraMap (Polynomial C) L f*(t⁻¹)^n,hmemV⟩ -
          ⟨∑k∈Finset.range n,algebraMap C L (f.coeff k)*(t⁻¹)^(n-k),htailV⟩:=by
         linear_combination -hsplit
        rw[hsub];exact(maximalIdeal V).sub_mem hmV htail_m
       have hfn_ne0:f.coeff n≠0:=by rw[←hfn];exact Polynomial.leadingCoeff_ne_zero.mpr hf0
       have hu_lead:IsUnit (⟨algebraMap C L (f.coeff n),hC _⟩:V):=
        isUnit_iff_exists_inv.mpr ⟨⟨algebraMap C L (f.coeff n)⁻¹,hC _⟩,Subtype.ext (by
         change algebraMap C L (f.coeff n)*algebraMap C L (f.coeff n)⁻¹=1
         rw[←map_mul,mul_inv_cancel₀ hfn_ne0,map_one])⟩
       exact(IsLocalRing.mem_maximalIdeal _).mp hlead_m hu_lead
      obtain⟨hpV,_⟩:=hrev p hdeg_le
      obtain⟨hqV,hqU_fn⟩:=hrev q le_rfl
      obtain⟨u,hu⟩:=hqU_fn hq_ne0 rfl
      have hqinv:(algebraMap (Polynomial C) L q*(t⁻¹)^n)⁻¹∈V:=by
       have h1:(algebraMap (Polynomial C) L q*(t⁻¹)^n)*(u⁻¹:Vˣ).1.1=1:=
        congr_arg (fun x:V=>x.1)
         (show(⟨_,hqV⟩:V)*(u⁻¹:Vˣ).1=1 by rw[←hu];exact Units.mul_inv u)
       have hqL0:algebraMap (Polynomial C) L q*(t⁻¹)^n≠0:=
        fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
       have h2:(algebraMap (Polynomial C) L q*(t⁻¹)^n)⁻¹=(u⁻¹:Vˣ).1.1:=by
        apply mul_left_cancel₀ hqL0;rw[mul_inv_cancel₀ hqL0,h1]
       exact h2 ▸ (u⁻¹:Vˣ).1.2
      have hr_eq:algebraMap (CurveRR7000.InftyRing C) L r =
        (algebraMap (Polynomial C) L p*(t⁻¹)^n)*(algebraMap (Polynomial C) L q*(t⁻¹)^n)⁻¹:=by
       rw[IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (RatFunc C) L]
       change algebraMap (RatFunc C) L r.1=_
       rw[←heq,map_div₀, ←IsScalarTower.algebraMap_apply (Polynomial C) (RatFunc C) L,
        ←IsScalarTower.algebraMap_apply (Polynomial C) (RatFunc C) L]
       have htn:(t⁻¹)^n≠0:=pow_ne_zero n (inv_ne_zero ht0)
       have hqL0:algebraMap (Polynomial C) L q≠0:=by
        rw[IsScalarTower.algebraMap_apply (Polynomial C) (RatFunc C) L]
        exact(map_ne_zero_iff _ (algebraMap (RatFunc C) L).injective).mpr
         ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial C) (RatFunc C))).mpr hq_ne0)
       field_simp [htn,hqL0]
      rw[hr_eq];exact V.toSubring.mul_mem hpV hqinv
   have hOinf_le:∀r:CurveRR7000.O_inf C L,algebraMap (CurveRR7000.O_inf C L) L r∈V:=by
    intro r
    obtain⟨P,hP_mon,hP_eval⟩:=r.2
    have hV_int:IsIntegral V (algebraMap (CurveRR7000.O_inf C L) L r):=by
     let φ:CurveRR7000.InftyRing C →+* V:=
      (algebraMap (CurveRR7000.InftyRing C) L).codRestrict V.toSubring hInfty_le
     refine⟨P.map φ,hP_mon.map φ, ?_⟩
     rw[Polynomial.eval₂_map]
     have hcomp:(algebraMap V L).comp φ=algebraMap (CurveRR7000.InftyRing C) L:=
      RingHom.ext fun _=>rfl
     change Polynomial.eval₂ ((algebraMap V L).comp φ) r.1 P=0
     rw[hcomp];exact hP_eval
    exact mem_valuationSubring_of_isIntegral V hV_int
   let f_Oinf:CurveRR7000.O_inf C L →+* V:=
    (algebraMap (CurveRR7000.O_inf C L) L).codRestrict V.toSubring hOinf_le
   let q:Ideal (CurveRR7000.O_inf C L):=(maximalIdeal V).comap f_Oinf
   have hq_prime:q.IsPrime:=Ideal.IsPrime.comap _
   have hq_ne0:q≠ ⊥ := by
    intro hbot
    apply hne_top
    ext z
    simp only[ValuationSubring.mem_top,iff_true]
    obtain⟨a,b,hb,rfl⟩:=IsFractionRing.div_surjective (A:=CurveRR7000.O_inf C L) z
    have hb_not_q:b∉q:=by rw[hbot,Ideal.mem_bot];exact nonZeroDivisors.ne_zero hb
    have hb_unit:IsUnit (f_Oinf b):=by
     by_contra hnu;exact hb_not_q ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain⟨u,hu⟩:=hb_unit
    have hbinv:(algebraMap (CurveRR7000.O_inf C L) L b)⁻¹∈V:=by
     have h1:algebraMap (CurveRR7000.O_inf C L) L b*(u⁻¹:Vˣ).1.1=1:=
      congr_arg (fun x:V=>x.1)
       (show f_Oinf b*(u⁻¹:Vˣ).1=1 by rw[←hu];exact Units.mul_inv u)
     have hb0:algebraMap (CurveRR7000.O_inf C L) L b≠0:=
      fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
     have h2:(algebraMap (CurveRR7000.O_inf C L) L b)⁻¹=(u⁻¹:Vˣ).1.1:=by
      apply mul_left_cancel₀ hb0;rw[mul_inv_cancel₀ hb0,h1]
     exact h2 ▸ (u⁻¹:Vˣ).1.2
    rw[div_eq_mul_inv];exact V.toSubring.mul_mem (hOinf_le a) hbinv
   refine⟨Sum.inr ⟨q,hq_prime,hq_ne0⟩, ?_⟩
   exact valuationSubring_eq_of_heightOne_comap V ⟨q,hq_prime,hq_ne0⟩ hOinf_le (fun _=>Iff.rfl)
 obtain⟨v,hv⟩:=hex
 refine⟨v,hv,fun v' hv'=> ?_⟩
 have heqV:(CurveRR7000.Place.val C L v').valuationSubring =
   (CurveRR7000.Place.val C L v).valuationSubring:=hv'.trans hv.symm

 have ht_inl:∀w:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_fin C L),
   t∈(CurveRR7000.Place.val C L (Sum.inl w)).valuationSubring:=fun w=>by
  rw[Valuation.mem_valuationSubring_iff]
  change w.valuation L (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C))≤1
  have hX:(RatFunc.X:RatFunc C)=algebraMap C[X] (RatFunc C) Polynomial.X:=rfl
  rw[hX, ←IsScalarTower.algebraMap_apply C[X] (RatFunc C) L,
   IsScalarTower.algebraMap_apply C[X] (CurveRR7000.O_fin C L) L]
  exact w.valuation_le_one _
 have ht_inr:∀w:IsDedekindDomain.HeightOneSpectrum (CurveRR7000.O_inf C L),
   t∉(CurveRR7000.Place.val C L (Sum.inr w)).valuationSubring:=fun w hmem=>by
  rw[Valuation.mem_valuationSubring_iff] at hmem
  have h1:w.valuation L t⁻¹<1:=by
   have htin:t⁻¹=algebraMap (CurveRR7000.InftyRing C) L (CurveRR7000.tInv C):=by
    rw[IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (RatFunc C) L]
    change (algebraMap (RatFunc C) L (RatFunc.X:RatFunc C))⁻¹ =
     algebraMap (RatFunc C) L (RatFunc.X:RatFunc C)⁻¹
    rw[map_inv₀]
   rw[htin,IsScalarTower.algebraMap_apply (CurveRR7000.InftyRing C) (CurveRR7000.O_inf C L) L,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
   have hlo:=CurveRR7000.inftyPlace_liesOver C L w
   have hmem_inf:CurveRR7000.tInv C∈(CurveRR7000.inftyMaxIdeal C).asIdeal:=by
    rw[←IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem,
     ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K:=RatFunc C),
     CurveRR7000.inftyMaxIdeal_valuation_eq_inftyVal]
    change CurveRR7000.inftyVal C ((RatFunc.X:RatFunc C)⁻¹)<1
    rw[CurveRR7000.inftyVal_X_inv, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega
   exact Ideal.mem_comap.mp
    (show CurveRR7000.tInv C∈w.asIdeal.under (CurveRR7000.InftyRing C) from hlo.over ▸ hmem_inf)
  have h2:w.valuation L t≤1:=hmem
  have hprod:w.valuation L (t*t⁻¹)<1:=by
   rw[map_mul];exact(mul_le_mul_of_nonneg_right h2 zero_le).trans_lt (by simpa using h1)
  have ht0:t≠0:=(map_ne_zero_iff _ (algebraMap (RatFunc C) L).injective).mpr
   ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial C) (RatFunc C))).mpr Polynomial.X_ne_zero)
  rw[mul_inv_cancel₀ ht0,map_one] at hprod
  exact lt_irrefl _ hprod
 cases v' with
 | inl w'=>
  cases v with
  | inl w=>
   change (w'.valuation L).valuationSubring=(w.valuation L).valuationSubring at heqV
   exact congr_arg Sum.inl (heightOne_eq_of_valuationSubring_eq w' w heqV)
  | inr w=>exact absurd (heqV ▸ ht_inl w') (ht_inr w)
 | inr w'=>
  cases v with
  | inl w=>exact absurd (heqV.symm ▸ ht_inl w) (ht_inr w')
  | inr w=>
   change (w'.valuation L).valuationSubring=(w.valuation L).valuationSubring at heqV
   exact congr_arg Sum.inr (heightOne_eq_of_valuationSubring_eq w' w heqV)
lemma valuation_eq_of_valuationSubring_eq
  {L:Type*} [Field L]{R₁ R₂:Type*}
  [CommRing R₁][IsDedekindDomain R₁][Algebra R₁ L][IsFractionRing R₁ L]
  [CommRing R₂][IsDedekindDomain R₂][Algebra R₂ L][IsFractionRing R₂ L]
  (w₁:IsDedekindDomain.HeightOneSpectrum R₁)
  (w₂:IsDedekindDomain.HeightOneSpectrum R₂)
  (hEq:(w₁.valuation L).valuationSubring=(w₂.valuation L).valuationSubring)
  (x:L):
  w₁.valuation L x=w₂.valuation L x:=by
 by_cases hx0:x=0
 · subst hx0;simp
 obtain⟨π₁,hπ₁⟩:=w₁.valuation_exists_uniformizer L
 obtain⟨π₂,hπ₂⟩:=w₂.valuation_exists_uniformizer L
 have hπ₁0:π₁≠0:=fun h0=>by rw[h0,map_zero] at hπ₁;exact WithZero.zero_ne_coe hπ₁
 have hπ₂0:π₂≠0:=fun h0=>by rw[h0,map_zero] at hπ₂;exact WithZero.zero_ne_coe hπ₂
 have hlt1_iff:∀y:L,y≠0→(w₁.valuation L y<1↔w₂.valuation L y<1):=fun y hy=>by
  have h1:w₁.valuation L y<1↔y⁻¹∉(w₁.valuation L).valuationSubring:=by
   rw[Valuation.mem_valuationSubring_iff,map_inv₀,not_le]
   exact(one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy))).symm
  have h2:w₂.valuation L y<1↔y⁻¹∉(w₂.valuation L).valuationSubring:=by
   rw[Valuation.mem_valuationSubring_iff,map_inv₀,not_le]
   exact(one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy))).symm
  rw[h1,h2,hEq]
 have hle1_iff:∀y:L,w₁.valuation L y≤1↔w₂.valuation L y≤1:=fun y=>by
  change y∈(w₁.valuation L).valuationSubring↔y∈(w₂.valuation L).valuationSubring
  rw[hEq]
 have heq1_iff:∀y:L,y≠0→(w₁.valuation L y=1↔w₂.valuation L y=1):=fun y hy=>by
  constructor<;>intro h
  · exact le_antisymm ((hle1_iff y).mp h.le) (not_lt.mp (fun hlt=>(lt_irrefl (1:ℤᵐ⁰))
     (h ▸ (hlt1_iff y hy).mpr hlt)))
  · exact le_antisymm ((hle1_iff y).mpr h.le) (not_lt.mp (fun hlt=>(lt_irrefl (1:ℤᵐ⁰))
     (h ▸ (hlt1_iff y hy).mp hlt)))

 have hπ₁_lt2:w₂.valuation L π₁<1:=(hlt1_iff π₁ hπ₁0).mp (by
  rw[hπ₁, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega)
 have hπ₂_lt1:w₁.valuation L π₂<1:=(hlt1_iff π₂ hπ₂0).mpr (by
  rw[hπ₂, ←WithZero.exp_zero,WithZero.exp_lt_exp];omega)
 have hπ₁_le_exp:w₂.valuation L π₁≤WithZero.exp (-1:ℤ):=by
  have hne:w₂.valuation L π₁≠0:=(Valuation.ne_zero_iff _).mpr hπ₁0
  rw[←WithZero.exp_log hne, ←WithZero.exp_zero,WithZero.exp_lt_exp] at hπ₁_lt2
  rw[←WithZero.exp_log hne,WithZero.exp_le_exp];omega
 have hπ₂_le_exp:w₁.valuation L π₂≤WithZero.exp (-1:ℤ):=by
  have hne:w₁.valuation L π₂≠0:=(Valuation.ne_zero_iff _).mpr hπ₂0
  rw[←WithZero.exp_log hne, ←WithZero.exp_zero,WithZero.exp_lt_exp] at hπ₂_lt1
  rw[←WithZero.exp_log hne,WithZero.exp_le_exp];omega
 have hratio_le1:w₁.valuation L (π₂/π₁)≤1:=by
  rw[map_div₀,hπ₁]
  exact(div_le_one₀ (WithZero.pos_iff_ne_zero.mpr WithZero.coe_ne_zero)).mpr hπ₂_le_exp
 have hratio_le2:w₂.valuation L (π₂/π₁)≤1:=(hle1_iff _).mp hratio_le1
 have hπ₁_ge_exp:WithZero.exp (-1:ℤ)≤w₂.valuation L π₁:=by
  rw[map_div₀,hπ₂] at hratio_le2
  exact(div_le_one₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hπ₁0))).mp hratio_le2
 have hπ₁_val2:w₂.valuation L π₁=WithZero.exp (-1:ℤ):=le_antisymm hπ₁_le_exp hπ₁_ge_exp

 set k:ℤ:= -WithZero.log (w₁.valuation L x)
 let u:L:=x/π₁^k
 have hu0:u≠0:=div_ne_zero hx0 (zpow_ne_zero k hπ₁0)
 have hu1:w₁.valuation L u=1:=by
  rw[map_div₀,map_zpow₀,hπ₁, ←WithZero.exp_zsmul]
  have hne:w₁.valuation L x≠0:=(Valuation.ne_zero_iff _).mpr hx0
  rw[←WithZero.exp_log hne]
  have hk:k•(-1:ℤ)=WithZero.log (w₁.valuation L x):=by simp[k]
  rw[hk,div_self WithZero.coe_ne_zero]
 have hu2:w₂.valuation L u=1:=(heq1_iff u hu0).mp hu1
 have hx_eq:x=u*π₁^k:=by simp[u,div_mul_cancel₀ _ (zpow_ne_zero k hπ₁0)]
 rw[hx_eq,map_mul,map_mul,hu1,hu2,one_mul,one_mul,map_zpow₀,map_zpow₀,hπ₁,hπ₁_val2]
end CurveValuationHelpers
section IntersectionPairingGlobal
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
private lemma primeDiv_chart_embed(S:SmoothProjSurface C K)(C₀:S.toProjModel.PrimeDiv)
  (j:Fin (S.numCoords+1))(hle:S.affineChart j≤C₀.1):
  let pj:=(maximalIdeal C₀.1).comap (Subalgebra.inclusion hle).toRingHom
  ∃ι:(S.affineChart j ⧸ pj) →ₐ[C] IsLocalRing.ResidueField C₀.1,
   Function.Injective ι ∧
   (∀a:S.affineChart j,ι (Ideal.Quotient.mk pj a)=IsLocalRing.residue C₀.1 ⟨a.1,hle a.2⟩) ∧
   (letI:Algebra (S.affineChart j ⧸ pj) (IsLocalRing.ResidueField C₀.1):=ι.toRingHom.toAlgebra;
    IsFractionRing (S.affineChart j ⧸ pj) (IsLocalRing.ResidueField C₀.1)):=by
 obtain⟨hpj,_,_,hC₀_locj⟩:=C₀.eq_locSubalgebra_of_le j hle
 set pj:=(maximalIdeal C₀.1).comap (Subalgebra.inclusion hle).toRingHom
 have:pj.IsPrime:=hpj
 let L:=IsLocalRing.ResidueField C₀.1
 let f_alg:S.affineChart j →ₐ[C] L:=
  (Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hle)
 have hker_f:RingHom.ker f_alg.toRingHom=pj:=by
  ext a;exact Ideal.Quotient.eq_zero_iff_mem
 let ι:(S.affineChart j ⧸ pj) →ₐ[C] L:=
  Ideal.Quotient.liftₐ pj f_alg (fun a ha=>RingHom.mem_ker.mp (hker_f.symm ▸ ha))
 have hι_mk:∀a:S.affineChart j,ι (Ideal.Quotient.mk pj a) =
   IsLocalRing.residue C₀.1 ⟨a.1,hle a.2⟩:=fun _=>rfl
 have hι_inj:Function.Injective ι:=by
  rw[injective_iff_map_eq_zero]
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker_f ▸ RingHom.mem_ker.mpr hx)
 refine⟨ι,hι_inj,hι_mk, ?_⟩
 let:Algebra (S.affineChart j ⧸ pj) L:=ι.toRingHom.toAlgebra
 refine⟨⟨?_, ?_, ?_⟩⟩
 · intro s
   exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ι hι_inj).mpr (nonZeroDivisors.ne_zero s.2))
 · intro z
   obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective z
   have hx_loc:x.1∈locSubalgebra (S.affineChart j) pj:=hC₀_locj ▸ x.2
   obtain⟨a,s,hs,hxe⟩:=hx_loc
   have hs_ne:Ideal.Quotient.mk pj s≠0:=fun h0=>hs (Ideal.Quotient.eq_zero_iff_mem.mp h0)
   refine⟨(Ideal.Quotient.mk pj a,⟨Ideal.Quotient.mk pj s,mem_nonZeroDivisors_of_ne_zero hs_ne⟩), ?_⟩
   change IsLocalRing.residue C₀.1 x*IsLocalRing.residue C₀.1 ⟨s.1,hle s.2⟩ =
    IsLocalRing.residue C₀.1 ⟨a.1,hle a.2⟩
   rw[←map_mul]
   congr 1;apply Subtype.ext
   have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact pj.zero_mem)
   change x.1*s.1=a.1;rw[hxe,div_mul_cancel₀ _ hs0]
 · intro x y h;exact⟨1,by simp[hι_inj h]⟩
private lemma primeDiv_closedPt_embed(S:SmoothProjSurface C K)(C₀:S.toProjModel.PrimeDiv)
  (P:S.toProjModel.ClosedPt)(hP:P.onDiv C₀):
  ∃φ:(P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)) →ₐ[C] IsLocalRing.ResidueField C₀.1,
   Function.Injective φ ∧
   (∀x:P.1,φ (Ideal.Quotient.mk _ x)=IsLocalRing.residue C₀.1 ⟨x.1,hP x.2⟩):=by
 let L:=IsLocalRing.ResidueField C₀.1
 let f_alg:P.1 →ₐ[C] L:=(Ideal.Quotient.mkₐ C (maximalIdeal C₀.1)).comp (Subalgebra.inclusion hP)
 have hker:RingHom.ker f_alg.toRingHom=Ideal.span ({localEq S P C₀}:Set P.1):=by
  rw[←localEq_span_of_onDiv S P C₀ hP]
  ext x;exact Ideal.Quotient.eq_zero_iff_mem
 let φ:(P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)) →ₐ[C] L:=
  Ideal.Quotient.liftₐ _ f_alg (fun x hx=>RingHom.mem_ker.mp (hker.symm ▸ hx))
 refine⟨φ, ?_,fun _=>rfl⟩
 rw[injective_iff_map_eq_zero]
 intro q hq
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
 exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker ▸ RingHom.mem_ker.mpr hq)
private def IsCenterOf(S:SmoothProjSurface C K)(C₀:S.toProjModel.PrimeDiv)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [Algebra C[X] (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField C₀.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  (v:CurveRR7000.Place C (IsLocalRing.ResidueField C₀.1))(P:S.toProjModel.ClosedPt):Prop:=
 ∃hP:P.onDiv C₀,
  (∀x:P.1,IsLocalRing.residue C₀.1 ⟨x.1,hP x.2⟩ ∈
   (CurveRR7000.Place.val C (IsLocalRing.ResidueField C₀.1) v).valuationSubring) ∧
  (∀x:P.1,x∈maximalIdeal P.1 →
   CurveRR7000.Place.val C (IsLocalRing.ResidueField C₀.1) v
    (IsLocalRing.residue C₀.1 ⟨x.1,hP x.2⟩)<1)
private lemma exists_unique_center_of_place(S:SmoothProjSurface C K)(C₀:S.toProjModel.PrimeDiv)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [Algebra C[X] (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField C₀.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  (v:CurveRR7000.Place C (IsLocalRing.ResidueField C₀.1)):
  ∃! P:S.toProjModel.ClosedPt,IsCenterOf S C₀ v P:=by
 let L:=IsLocalRing.ResidueField C₀.1
 let V:=(CurveRR7000.Place.val C L v).valuationSubring
 obtain⟨j₀,p₀_raw,hp₀_raw,_,_,hC₀_O⟩:=C₀.2
 have hle_j₀:S.affineChart j₀≤C₀.1:=
  hC₀_O.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j₀) p₀_raw hp₀_raw
 let IC:Finset (Fin (S.numCoords+1)):=Finset.univ.filter fun i=>S.affineChart i≤C₀.1
 have hj₀_IC:j₀∈IC:=Finset.mem_filter.mpr ⟨Finset.mem_univ j₀,hle_j₀⟩
 have hIC_ne:IC.Nonempty:=⟨j₀,hj₀_IC⟩
 let r:Fin (S.numCoords+1)→ L:=fun i=>
  IsLocalRing.residue C₀.1 ⟨S.coords i/S.coords j₀,hle_j₀ (S.ratio_mem_affineChart i j₀)⟩
 have hr_ne0:∀i∈IC,r i≠0:=by
  intro i hi h0
  have hmem:(⟨S.coords i/S.coords j₀,hle_j₀ (S.ratio_mem_affineChart i j₀)⟩:C₀.1) ∈
    maximalIdeal C₀.1:=Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hinv:S.coords j₀/S.coords i∈C₀.1:=
   (Finset.mem_filter.mp hi).2 (S.ratio_mem_affineChart j₀ i)
  have hu:IsUnit (⟨S.coords i/S.coords j₀,hle_j₀ (S.ratio_mem_affineChart i j₀)⟩:C₀.1):=
   isUnit_iff_exists_inv.mpr ⟨⟨S.coords j₀/S.coords i,hinv⟩,Subtype.ext (by
    change (S.coords i/S.coords j₀)*(S.coords j₀/S.coords i)=1
    field_simp [S.coords_ne_zero i,S.coords_ne_zero j₀])⟩
  exact(IsLocalRing.mem_maximalIdeal _).mp hmem hu
 have hr_eq0:∀i,i∉IC→ r i=0:=by
  intro i hi
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  by_contra hnot
  have hu:IsUnit (⟨S.coords i/S.coords j₀,hle_j₀ (S.ratio_mem_affineChart i j₀)⟩:C₀.1):=by
   by_contra hnu;exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  obtain⟨u,hu'⟩:=hu
  have hinv:S.coords j₀/S.coords i∈C₀.1:=by
   have h1:(S.coords i/S.coords j₀)*(u⁻¹:C₀.1ˣ).1.1=1:=
    congr_arg (fun z:C₀.1=>z.1)
     (show(⟨S.coords i/S.coords j₀,_⟩:C₀.1)*(u⁻¹:C₀.1ˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
   have h2:S.coords j₀/S.coords i=(u⁻¹:C₀.1ˣ).1.1:=by
    apply mul_left_cancel₀ (div_ne_zero (S.coords_ne_zero i) (S.coords_ne_zero j₀))
    rw[h1];field_simp [S.coords_ne_zero i,S.coords_ne_zero j₀]
   exact h2 ▸ (u⁻¹:C₀.1ˣ).1.2
  apply hi;refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  change Algebra.adjoin C (Set.range fun k=>S.coords k/S.coords i)≤C₀.1
  rw[Algebra.adjoin_le_iff]
  rintro _ ⟨k,rfl⟩
  have heq:S.coords k/S.coords i=(S.coords k/S.coords j₀)*(S.coords j₀/S.coords i):=by
   field_simp [S.coords_ne_zero i,S.coords_ne_zero j₀]
  change S.coords k/S.coords i∈C₀.1
  rw[heq];exact C₀.1.mul_mem (hle_j₀ (S.ratio_mem_affineChart k j₀)) hinv
 obtain⟨i₀,hi₀_IC,hi₀_max⟩:=Finset.exists_max_image IC (fun i=>CurveRR7000.Place.val C L v (r i)) hIC_ne
 have hle_i₀:S.affineChart i₀≤C₀.1:=(Finset.mem_filter.mp hi₀_IC).2
 have hAi₀_V:∀x:S.affineChart i₀,IsLocalRing.residue C₀.1 ⟨x.1,hle_i₀ x.2⟩∈V:=by
  rintro ⟨x,hx⟩
  refine Algebra.adjoin_induction
   (p:=fun y hy=>IsLocalRing.residue C₀.1 ⟨y,hle_i₀ hy⟩∈V) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k,rfl⟩
    rw[Valuation.mem_valuationSubring_iff]
    have hratio_eq:IsLocalRing.residue C₀.1 ⟨S.coords k/S.coords i₀,hle_i₀ (S.ratio_mem_affineChart k i₀)⟩ =
      r k/r i₀:=by
     rw[eq_div_iff (hr_ne0 i₀ hi₀_IC), ←map_mul]
     congr 1;apply Subtype.ext
     change (S.coords k/S.coords i₀)*(S.coords i₀/S.coords j₀)=S.coords k/S.coords j₀
     field_simp [S.coords_ne_zero i₀,S.coords_ne_zero j₀]
    change CurveRR7000.Place.val C L v
     (IsLocalRing.residue C₀.1 ⟨S.coords k/S.coords i₀,hle_i₀ (S.ratio_mem_affineChart k i₀)⟩)≤1
    rw[hratio_eq,map_div₀]
    by_cases hk:k∈IC
    · exact(div_le_one₀ (WithZero.pos_iff_ne_zero.mpr
       ((Valuation.ne_zero_iff _).mpr (hr_ne0 i₀ hi₀_IC)))).mpr (hi₀_max k hk)
    · rw[hr_eq0 k hk,map_zero,zero_div];exact zero_le
  · intro c
    rw[Valuation.mem_valuationSubring_iff]
    have hCeq:IsLocalRing.residue C₀.1 ⟨algebraMap C K c,hle_i₀ ((S.affineChart i₀).algebraMap_mem c)⟩ =
      algebraMap C L c:=rfl
    rw[hCeq]
    by_cases hc:c=0
    · subst hc;simp
    · rw[CurveRR7000.Place.val_algebraMap_F C L v hc]
  · intro a b ha hb hVa hVb
    have hsum:IsLocalRing.residue C₀.1 ⟨a+b,hle_i₀ ((S.affineChart i₀).add_mem ha hb)⟩ =
      IsLocalRing.residue C₀.1 ⟨a,hle_i₀ ha⟩+IsLocalRing.residue C₀.1 ⟨b,hle_i₀ hb⟩:=
     map_add (IsLocalRing.residue C₀.1) ⟨a,hle_i₀ ha⟩ ⟨b,hle_i₀ hb⟩
    rw[hsum];exact V.toSubring.add_mem hVa hVb
  · intro a b ha hb hVa hVb
    have hmul:IsLocalRing.residue C₀.1 ⟨a*b,hle_i₀ ((S.affineChart i₀).mul_mem ha hb)⟩ =
      IsLocalRing.residue C₀.1 ⟨a,hle_i₀ ha⟩*IsLocalRing.residue C₀.1 ⟨b,hle_i₀ hb⟩:=
     map_mul (IsLocalRing.residue C₀.1) ⟨a,hle_i₀ ha⟩ ⟨b,hle_i₀ hb⟩
    rw[hmul];exact V.toSubring.mul_mem hVa hVb
 let f_V:S.affineChart i₀ →+* V:=
  ((IsLocalRing.residue C₀.1).comp (Subalgebra.inclusion hle_i₀).toRingHom).codRestrict V.toSubring hAi₀_V
 let m_v:Ideal (S.affineChart i₀):=(maximalIdeal V).comap f_V
 have hm_v_prime:m_v.IsPrime:=Ideal.IsPrime.comap _
 set p_i₀:=(maximalIdeal C₀.1).comap (Subalgebra.inclusion hle_i₀).toRingHom
 obtain⟨hp_i₀,_,_,_⟩:=C₀.eq_locSubalgebra_of_le i₀ hle_i₀
 have:p_i₀.IsPrime:=hp_i₀
 have hp_le_m:p_i₀≤ m_v:=fun a ha=>by
  change f_V a∈maximalIdeal V
  have h0:f_V a=0:=Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  rw[h0];exact Ideal.zero_mem _
 have hm_v_ne_p:m_v≠p_i₀:=by
  intro heq
  obtain⟨π,hπ0,hπ_val⟩:=CurveRR7000.Place.exists_uniformizer C L v
  obtain⟨ι_i₀,hι_inj,hι_mk,hι_frac⟩:=primeDiv_chart_embed S C₀ i₀ hle_i₀
  let:Algebra (S.affineChart i₀ ⧸ p_i₀) L:=ι_i₀.toRingHom.toAlgebra
  have:IsFractionRing (S.affineChart i₀ ⧸ p_i₀) L:=hι_frac
  obtain⟨aq,bq,hbq,hπ_eq⟩:=IsFractionRing.div_surjective (A:=S.affineChart i₀ ⧸ p_i₀) π
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective aq
  obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective bq
  have ha_not:a∉p_i₀:=fun hap=>hπ0 (by
   rw[←hπ_eq];change ι_i₀ (Ideal.Quotient.mk p_i₀ a)/_=0
   rw[Ideal.Quotient.eq_zero_iff_mem.mpr hap,map_zero,zero_div])
  have hb_not:b∉p_i₀:=fun hbp=>nonZeroDivisors.ne_zero hbq (Ideal.Quotient.eq_zero_iff_mem.mpr hbp)
  have ha_u:IsUnit (f_V a):=by
   by_contra hnu;exact ha_not (heq ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hb_u:IsUnit (f_V b):=by
   by_contra hnu;exact hb_not (heq ▸ (IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hval1:∀x:S.affineChart i₀,IsUnit (f_V x) →
    CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨x.1,hle_i₀ x.2⟩)=1:=by
   intro x hu
   have hle1:CurveRR7000.Place.val C L v (f_V x).1≤1:=(f_V x).2
   obtain⟨u,hu'⟩:=hu
   have hinv1:CurveRR7000.Place.val C L v ((u⁻¹:Vˣ).1.1)≤1:=(u⁻¹:Vˣ).1.2
   have hprod:(f_V x).1*(u⁻¹:Vˣ).1.1=1:=
    congr_arg (fun z:V=>z.1) (show f_V x*(u⁻¹:Vˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
   have hge1:1≤CurveRR7000.Place.val C L v (f_V x).1:=by
    have:=congr_arg (CurveRR7000.Place.val C L v) hprod
    rw[map_mul,map_one] at this
    by_contra hlt;push Not at hlt
    have hlt':CurveRR7000.Place.val C L v (f_V x).1*CurveRR7000.Place.val C L v (u⁻¹:Vˣ).1.1<1:=
     (mul_le_mul_of_nonneg_left hinv1 zero_le).trans_lt (by simpa using hlt)
    rw[this] at hlt';exact lt_irrefl _ hlt'
   exact le_antisymm hle1 hge1
  have hπ_1:CurveRR7000.Place.val C L v π=1:=by
   rw[←hπ_eq];change CurveRR7000.Place.val C L v (ι_i₀ (Ideal.Quotient.mk p_i₀ a)/ι_i₀ (Ideal.Quotient.mk p_i₀ b))=1
   rw[hι_mk,hι_mk,map_div₀,hval1 a ha_u,hval1 b hb_u,div_one]
  rw[hπ_val] at hπ_1
  rw[←WithZero.exp_zero,WithZero.exp_inj] at hπ_1;omega
 have hm_v_max:m_v.IsMaximal:=by
  have hker:RingHom.ker (Ideal.Quotient.mk p_i₀)≤ m_v:=by simpa[Ideal.mk_ker] using hp_le_m
  have hq_prime:(m_v.map (Ideal.Quotient.mk p_i₀)).IsPrime:=
   Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hq_ne0:m_v.map (Ideal.Quotient.mk p_i₀)≠ ⊥ := by
   intro hbot;apply hm_v_ne_p
   have h1:=Ideal.comap_map_of_surjective (Ideal.Quotient.mk p_i₀) Ideal.Quotient.mk_surjective m_v
   rw[sup_eq_left.mpr (by simpa[←RingHom.ker_eq_comap_bot] using hker),hbot,
    ←RingHom.ker_eq_comap_bot,Ideal.mk_ker] at h1
   exact h1.symm
  have hq_max:=SmoothProjSurface.PrimeDiv.quotient_dim1 S C₀ i₀ hle_i₀ _ hq_prime hq_ne0
  have hcomap_eq:(m_v.map (Ideal.Quotient.mk p_i₀)).comap (Ideal.Quotient.mk p_i₀)=m_v:=
   (Ideal.comap_map_of_surjective (Ideal.Quotient.mk p_i₀) Ideal.Quotient.mk_surjective m_v).trans
    (sup_eq_left.mpr (by simpa[←RingHom.ker_eq_comap_bot] using hker))
  rw[←hcomap_eq]
  exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
 let P_v:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart i₀) m_v,i₀,m_v,hm_v_max,rfl⟩
 have hP_v_on:P_v.onDiv C₀:=by
  change locSubalgebra (S.affineChart i₀) m_v≤C₀.1
  rintro x ⟨a,s,hs,rfl⟩
  have hsu:IsUnit (⟨s.1,hle_i₀ s.2⟩:C₀.1):=by
   by_contra hnu;exact hs (hp_le_m ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
  obtain⟨u,hu⟩:=hsu
  have hsinv:s.1⁻¹∈C₀.1:=by
   have h1:s.1*(u⁻¹:C₀.1ˣ).1.1=1:=
    congr_arg (fun z:C₀.1=>z.1)
     (show(⟨s.1,hle_i₀ s.2⟩:C₀.1)*(u⁻¹:C₀.1ˣ).1=1 by rw[←hu];exact Units.mul_inv u)
   have hs0:s.1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
   have h2:s.1⁻¹=(u⁻¹:C₀.1ˣ).1.1:=by apply mul_left_cancel₀ hs0;rw[mul_inv_cancel₀ hs0,h1]
   exact h2 ▸ (u⁻¹:C₀.1ˣ).1.2
  rw[div_eq_mul_inv];exact C₀.1.mul_mem (hle_i₀ a.2) hsinv
 have hP_v_center:IsCenterOf S C₀ v P_v:=by
  refine⟨hP_v_on,fun x=> ?_,fun x hx=> ?_⟩
  · obtain⟨a,s,hs,hxe⟩:=x.2
    have hs_u:IsUnit (f_V s):=by
     by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain⟨u,hu⟩:=hs_u
    have hres_eq:IsLocalRing.residue C₀.1 ⟨x.1,hP_v_on x.2⟩=(f_V a).1*(u⁻¹:Vˣ).1.1:=by
     have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact m_v.zero_mem)
     have h1:(f_V s).1*(u⁻¹:Vˣ).1.1=1:=
      congr_arg (fun z:V=>z.1) (show f_V s*(u⁻¹:Vˣ).1=1 by rw[←hu];exact Units.mul_inv u)
     have hfs0:(f_V s).1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
     apply mul_right_cancel₀ hfs0
     have hmul:IsLocalRing.residue C₀.1 ⟨x.1,hP_v_on x.2⟩*(f_V s).1=(f_V a).1:=by
      change IsLocalRing.residue C₀.1 ⟨x.1,hP_v_on x.2⟩*IsLocalRing.residue C₀.1 ⟨s.1,hle_i₀ s.2⟩ =
       IsLocalRing.residue C₀.1 ⟨a.1,hle_i₀ a.2⟩
      rw[←map_mul];congr 1;apply Subtype.ext
      change x.1*s.1=a.1;rw[hxe,div_mul_cancel₀ _ hs0]
     rw[hmul,mul_assoc,mul_comm (u⁻¹:Vˣ).1.1,h1,mul_one]
    rw[hres_eq];exact V.toSubring.mul_mem (f_V a).2 (u⁻¹:Vˣ).1.2
  · obtain⟨a,s,ha,hs,hxe⟩:=(@mem_maximalIdeal_locSubalgebra_iff C K _ _ _
     (S.affineChart i₀) m_v hm_v_max.isPrime x).mp hx
    have hs_u:IsUnit (f_V s):=by
     by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain⟨u,hu⟩:=hs_u
    have hres_eq:IsLocalRing.residue C₀.1 ⟨x.1,hP_v_on x.2⟩=(f_V a).1*(u⁻¹:Vˣ).1.1:=by
     have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact m_v.zero_mem)
     have h1:(f_V s).1*(u⁻¹:Vˣ).1.1=1:=
      congr_arg (fun z:V=>z.1) (show f_V s*(u⁻¹:Vˣ).1=1 by rw[←hu];exact Units.mul_inv u)
     have hfs0:(f_V s).1≠0:=fun h0=>by rw[h0,zero_mul] at h1;exact zero_ne_one h1
     apply mul_right_cancel₀ hfs0
     have hmul:IsLocalRing.residue C₀.1 ⟨x.1,hP_v_on x.2⟩*(f_V s).1=(f_V a).1:=by
      change IsLocalRing.residue C₀.1 ⟨x.1,hP_v_on x.2⟩*IsLocalRing.residue C₀.1 ⟨s.1,hle_i₀ s.2⟩ =
       IsLocalRing.residue C₀.1 ⟨a.1,hle_i₀ a.2⟩
      rw[←map_mul];congr 1;apply Subtype.ext
      change x.1*s.1=a.1;rw[hxe,div_mul_cancel₀ _ hs0]
     rw[hmul,mul_assoc,mul_comm (u⁻¹:Vˣ).1.1,h1,mul_one]
    rw[hres_eq,map_mul]
    have ha_lt:CurveRR7000.Place.val C L v (f_V a).1<1:=by
     by_contra hge;push Not at hge
     have hle1:CurveRR7000.Place.val C L v (f_V a).1≤1:=(f_V a).2
     have heq1:CurveRR7000.Place.val C L v (f_V a).1=1:=le_antisymm hle1 hge
     have ha0:(f_V a).1≠0:=fun h0=>by rw[h0,map_zero] at heq1;exact zero_ne_one heq1
     have hinvV:(f_V a).1⁻¹∈V:=by
      rw[Valuation.mem_valuationSubring_iff,map_inv₀,heq1,inv_one]
     have ha_u:IsUnit (f_V a):=
      isUnit_iff_exists_inv.mpr ⟨⟨(f_V a).1⁻¹,hinvV⟩,Subtype.ext (mul_inv_cancel₀ ha0)⟩
     exact(IsLocalRing.mem_maximalIdeal _).mp ha ha_u
    exact(mul_le_mul_of_nonneg_left (u⁻¹:Vˣ).1.2 zero_le).trans_lt (by simpa using ha_lt)
 refine⟨P_v,hP_v_center,fun P ⟨hP_on,hP_V,hP_m⟩=> ?_⟩
 obtain⟨j,mj,hmj,hPj_O⟩:=P.2
 have hAj_le_P:S.affineChart j≤P.1:=hPj_O.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime
 have hle_j:S.affineChart j≤C₀.1:=hAj_le_P.trans hP_on
 have hj_IC:j∈IC:=Finset.mem_filter.mpr ⟨Finset.mem_univ j,hle_j⟩
 have hratio_P:S.coords i₀/S.coords j∈P.1:=hAj_le_P (S.ratio_mem_affineChart i₀ j)
 have hratio_val_ge:1≤CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨S.coords i₀/S.coords j,hP_on hratio_P⟩):=by
  have heq:IsLocalRing.residue C₀.1 ⟨S.coords i₀/S.coords j,hP_on hratio_P⟩=r i₀/r j:=by
   rw[eq_div_iff (hr_ne0 j hj_IC), ←map_mul]
   congr 1;apply Subtype.ext
   change (S.coords i₀/S.coords j)*(S.coords j/S.coords j₀)=S.coords i₀/S.coords j₀
   field_simp [S.coords_ne_zero j,S.coords_ne_zero j₀]
  rw[heq,map_div₀]
  exact(one_le_div₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr (hr_ne0 j hj_IC)))).mpr
   (hi₀_max j hj_IC)
 have hratio_not_mP:(⟨S.coords i₀/S.coords j,hratio_P⟩:P.1)∉maximalIdeal P.1:=
  fun hm=>not_lt_of_ge hratio_val_ge (hP_m _ hm)
 have hratio_uP:IsUnit (⟨S.coords i₀/S.coords j,hratio_P⟩:P.1):=by
  by_contra hnu;exact hratio_not_mP ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
 obtain⟨u,hu⟩:=hratio_uP
 have hinv_P:S.coords j/S.coords i₀∈P.1:=by
  have h1:(S.coords i₀/S.coords j)*(u⁻¹:P.1ˣ).1.1=1:=
   congr_arg (fun z:P.1=>z.1)
    (show(⟨S.coords i₀/S.coords j,hratio_P⟩:P.1)*(u⁻¹:P.1ˣ).1=1 by rw[←hu];exact Units.mul_inv u)
  have h2:S.coords j/S.coords i₀=(u⁻¹:P.1ˣ).1.1:=by
   apply mul_left_cancel₀ (div_ne_zero (S.coords_ne_zero i₀) (S.coords_ne_zero j))
   rw[h1];field_simp [S.coords_ne_zero i₀,S.coords_ne_zero j]
  exact h2 ▸ (u⁻¹:P.1ˣ).1.2
 have hAi₀_le_P:S.affineChart i₀≤P.1:=by
  change Algebra.adjoin C (Set.range fun k=>S.coords k/S.coords i₀)≤P.1
  rw[Algebra.adjoin_le_iff]
  rintro _ ⟨k,rfl⟩
  have heq:S.coords k/S.coords i₀=(S.coords k/S.coords j)*(S.coords j/S.coords i₀):=by
   field_simp [S.coords_ne_zero i₀,S.coords_ne_zero j]
  change S.coords k/S.coords i₀∈P.1
  rw[heq];exact P.1.mul_mem (hAj_le_P (S.ratio_mem_affineChart k j)) hinv_P
 obtain⟨hmP_max,hP_loc⟩:=P.eq_locSubalgebra_of_le i₀ hAi₀_le_P
 set mP:=(maximalIdeal P.1).comap (Subalgebra.inclusion hAi₀_le_P).toRingHom
 have hmP_le_mv:mP≤ m_v:=fun a ha=>by
  change f_V a∈maximalIdeal V
  have hlt:CurveRR7000.Place.val C L v (f_V a).1<1:=hP_m ⟨a.1,hAi₀_le_P a.2⟩ ha
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu';obtain⟨u',hu''⟩:=hu'
  have h1:(f_V a).1*(u'⁻¹:Vˣ).1.1=1:=
   congr_arg (fun z:V=>z.1) (show f_V a*(u'⁻¹:Vˣ).1=1 by rw[←hu''];exact Units.mul_inv u')
  have h2:=congr_arg (CurveRR7000.Place.val C L v) h1
  rw[map_mul,map_one] at h2
  have hlt':CurveRR7000.Place.val C L v (f_V a).1*CurveRR7000.Place.val C L v (u'⁻¹:Vˣ).1.1<1:=
   (mul_le_mul_of_nonneg_left (u'⁻¹:Vˣ).1.2 zero_le).trans_lt (by simpa using hlt)
  rw[h2] at hlt';exact lt_irrefl _ hlt'
 have hmP_eq:mP=m_v:=hmP_max.eq_of_le hm_v_max.ne_top hmP_le_mv
 apply Subtype.ext
 rw[hP_loc]
 exact @locSubalgebra_congr C K _ _ _ (S.affineChart i₀) mP m_v hmP_max.isPrime hm_v_max.isPrime hmP_eq
private lemma local_curve_basic_props(S:SmoothProjSurface C K)(C₀:S.toProjModel.PrimeDiv)
  (P:S.toProjModel.ClosedPt)(hP:P.onDiv C₀)
  (φP:(P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)) →ₐ[C] IsLocalRing.ResidueField C₀.1)
  (hφP_inj:Function.Injective φP)
  (hφP_mk:∀x:P.1,φP (Ideal.Quotient.mk _ x)=IsLocalRing.residue C₀.1 ⟨x.1,hP x.2⟩):
  let A_P:=P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)
  let L:=IsLocalRing.ResidueField C₀.1
  letI:Algebra A_P L:=φP.toRingHom.toAlgebra
  IsDomain A_P∧IsNoetherianRing A_P∧IsLocalRing A_P∧Ring.KrullDimLE 1 A_P ∧
   IsFractionRing A_P L:=by
 let L:=IsLocalRing.ResidueField C₀.1
 let A_P:=P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)
 let:Algebra A_P L:=φP.toRingHom.toAlgebra
 have:IsScalarTower C A_P L:=⟨fun c r x=>by
  change φP (c•r)*x=c•(φP r*x)
  rw[map_smul,Algebra.smul_mul_assoc]⟩
 obtain⟨j,mj,hmj,hPj_O⟩:=P.2
 have hAj_le_P:S.affineChart j≤P.1:=
  hPj_O.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime
 have hle_j:S.affineChart j≤C₀.1:=hAj_le_P.trans hP
 obtain⟨hmP_max,hP_loc⟩:=P.eq_locSubalgebra_of_le j hAj_le_P
 set mP:=(maximalIdeal P.1).comap (Subalgebra.inclusion hAj_le_P).toRingHom
 obtain⟨hpj,hpj_bot,hpj_nmax,hC₀_locj⟩:=C₀.eq_locSubalgebra_of_le j hle_j
 set pj:=(maximalIdeal C₀.1).comap (Subalgebra.inclusion hle_j).toRingHom
 have:pj.IsPrime:=hpj
 have:mP.IsMaximal:=hmP_max
 let Rj:=S.affineChart j ⧸ pj
 have:Algebra.FiniteType C (S.affineChart j):=S.affineChart_finiteType j
 have:Algebra.FiniteType C Rj:=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C pj) Ideal.Quotient.mk_surjective
 have hRj_not_field:∃m:Ideal Rj,m.IsPrime∧m≠ ⊥ := by
  have hp_le_m:pj≤ mP:=fun x hx=>
   IsLocalRing.le_maximalIdeal (primeDiv_comap_height_one S P C₀ hP).1.ne_top hx
  have hlt:pj< mP:=lt_of_le_of_ne hp_le_m (fun h=>hpj_nmax (h ▸ hmP_max))
  have hker:RingHom.ker (Ideal.Quotient.mk pj)≤ mP:=by simpa[Ideal.mk_ker] using hp_le_m
  refine⟨mP.map (Ideal.Quotient.mk pj),Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker, ?_⟩
  intro hbot;apply hlt.ne
  have h1:=Ideal.comap_map_of_surjective (Ideal.Quotient.mk pj) Ideal.Quotient.mk_surjective mP
  rw[sup_eq_left.mpr (by simpa[←RingHom.ker_eq_comap_bot] using hker),hbot,
   ←RingHom.ker_eq_comap_bot,Ideal.mk_ker] at h1
  exact h1
 have hRj_dim1:∀q:Ideal Rj,q.IsPrime→ q≠ ⊥ → q.IsMaximal:=
  SmoothProjSurface.PrimeDiv.quotient_dim1 S C₀ j hle_j
 obtain⟨ιj,hιj_inj,hιj_mk,hιj_frac⟩:=primeDiv_chart_embed S C₀ j hle_j
 let:Algebra Rj L:=ιj.toRingHom.toAlgebra
 have:IsFractionRing Rj L:=hιj_frac
 have hqC₀:=primeDiv_comap_height_one S P C₀ hP
 have hspan_prime:(Ideal.span ({localEq S P C₀}:Set P.1)).IsPrime:=
  localEq_span_of_onDiv S P C₀ hP ▸ hqC₀.1
 have hAP_dom:IsDomain A_P:=Ideal.Quotient.isDomain _
 have hAP_noeth:IsNoetherianRing A_P:=isNoetherianRing_of_surjective _ _ _ Ideal.Quotient.mk_surjective
 have hAP_local:IsLocalRing A_P:=IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
 have hAP_dim1:Ring.KrullDimLE 1 A_P:=by
  rw[Ring.KrullDimLE,Order.krullDimLE_iff,Order.krullDim,iSup_le_iff]
  intro s
  by_contra hgt
  have h2:2≤ s.length:=by
   have:¬ (s.length≤1):=fun h=>hgt (by exact_mod_cast h)
   omega
  let I0:=(s ⟨0,by omega⟩).asIdeal.comap (Ideal.Quotient.mk (Ideal.span ({localEq S P C₀}:Set P.1)))
  let I1:=(s ⟨1,by omega⟩).asIdeal.comap (Ideal.Quotient.mk (Ideal.span ({localEq S P C₀}:Set P.1)))
  let I2:=(s ⟨2,by omega⟩).asIdeal.comap (Ideal.Quotient.mk (Ideal.span ({localEq S P C₀}:Set P.1)))
  have hI0_p:I0.IsPrime:=Ideal.IsPrime.comap _
  have hI1_p:I1.IsPrime:=Ideal.IsPrime.comap _
  have hI2_p:I2.IsPrime:=Ideal.IsPrime.comap _
  have h01_lt:s ⟨0,by omega⟩<s ⟨1,by omega⟩:=s.step ⟨0,by omega⟩
  have h12_lt:s ⟨1,by omega⟩<s ⟨2,by omega⟩:=s.step ⟨1,by omega⟩
  have h01:I0<I1:=lt_of_le_of_ne (Ideal.comap_mono h01_lt.le) (fun heq=>
   h01_lt.ne (PrimeSpectrum.ext (Ideal.ext fun q=>by
    obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
    exact SetLike.ext_iff.mp heq x)))
  have h12:I1<I2:=lt_of_le_of_ne (Ideal.comap_mono h12_lt.le) (fun heq=>
   h12_lt.ne (PrimeSpectrum.ext (Ideal.ext fun q=>by
    obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
    exact SetLike.ext_iff.mp heq x)))
  have hI0_ne0:I0≠ ⊥ := fun hbot=>by
   have hloc:localEq S P C₀∈I0:=by
    change Ideal.Quotient.mk _ (localEq S P C₀)∈(s ⟨0,by omega⟩).asIdeal
    rw[Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)];exact zero_mem _
   rw[hbot,Ideal.mem_bot] at hloc
   exact localEq_ne_zero S P C₀ hloc
  have hI1_lt_max:I1< maximalIdeal P.1:=
   lt_of_lt_of_le h12 (IsLocalRing.le_maximalIdeal hI2_p.ne_top)
  exact h01.ne (IsSmoothLocal2D.eq_of_prime_lt_prime hI0_ne0 hI1_lt_max h01.le)
 have hAP_frac:IsFractionRing A_P L:=by
  refine⟨⟨fun s=>isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φP hφP_inj).mpr (nonZeroDivisors.ne_zero s.2)),
   fun z=> ?_,fun h=>⟨1,by simp[hφP_inj h]⟩⟩⟩
  obtain⟨aq,bq,hbq,hz_eq⟩:= @IsFractionRing.div_surjective Rj _ L _ ιj.toRingHom.toAlgebra hιj_frac z
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective aq
  obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective bq
  have hb_not:b∉pj:=fun h=>nonZeroDivisors.ne_zero hbq (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hb_AP:Ideal.Quotient.mk (Ideal.span ({localEq S P C₀}:Set P.1)) ⟨b.1,hAj_le_P b.2⟩≠0:=by
   intro h0
   have:=Ideal.Quotient.eq_zero_iff_mem.mp h0
   rw[←localEq_span_of_onDiv S P C₀ hP] at this
   exact hb_not this
  refine⟨(Ideal.Quotient.mk _ ⟨a.1,hAj_le_P a.2⟩,⟨Ideal.Quotient.mk _ ⟨b.1,hAj_le_P b.2⟩,
   mem_nonZeroDivisors_of_ne_zero hb_AP⟩), ?_⟩
  rw[←hz_eq]
  change (ιj (Ideal.Quotient.mk pj a)/ιj (Ideal.Quotient.mk pj b)) *
   φP (Ideal.Quotient.mk _ ⟨b.1,hAj_le_P b.2⟩)=φP (Ideal.Quotient.mk _ ⟨a.1,hAj_le_P a.2⟩)
  rw[hιj_mk,hιj_mk,hφP_mk,hφP_mk]
  have hbL:IsLocalRing.residue C₀.1 ⟨b.1,hle_j b.2⟩≠0:=
   fun h0=>hb_not (show(⟨b.1,hle_j b.2⟩:C₀.1)∈maximalIdeal C₀.1 from Ideal.Quotient.eq_zero_iff_mem.mp h0)
  exact div_mul_cancel₀ _ hbL
 exact⟨hAP_dom,hAP_noeth,hAP_local,hAP_dim1,hAP_frac⟩
private lemma local_curve_norm_props(S:SmoothProjSurface C K)(C₀:S.toProjModel.PrimeDiv)
  (P:S.toProjModel.ClosedPt)(hP:P.onDiv C₀)
  (φP:(P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)) →ₐ[C] IsLocalRing.ResidueField C₀.1)
  (hφP_mk:∀x:P.1,φP (Ideal.Quotient.mk _ x)=IsLocalRing.residue C₀.1 ⟨x.1,hP x.2⟩)
  (hAP_dom:IsDomain (P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)))
  (hAP_noeth:IsNoetherianRing (P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)))
  (hAP_local:IsLocalRing (P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)))
  (hAP_dim1:Ring.KrullDimLE 1 (P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)))
  (hAP_frac:letI:Algebra (P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)) (IsLocalRing.ResidueField C₀.1):=
   φP.toRingHom.toAlgebra;
   IsFractionRing (P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)) (IsLocalRing.ResidueField C₀.1)):
  let A_P:=P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)
  let L:=IsLocalRing.ResidueField C₀.1
  letI:Algebra A_P L:=φP.toRingHom.toAlgebra
  Module.Finite A_P (integralClosure A_P L) ∧
   IsFractionRing (integralClosure A_P L) L∧IsDedekindDomain (integralClosure A_P L) ∧
   (∃c:A_P,c≠0∧ ∀b:integralClosure A_P L, ∃r:A_P,c•b=algebraMap A_P _ r):=by
 let L:=IsLocalRing.ResidueField C₀.1
 let A_P:=P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)
 let:Algebra A_P L:=φP.toRingHom.toAlgebra
 have:IsDomain A_P:=hAP_dom
 have:IsNoetherianRing A_P:=hAP_noeth
 have:IsLocalRing A_P:=hAP_local
 have:Ring.KrullDimLE 1 A_P:=hAP_dim1
 have:IsFractionRing A_P L:=hAP_frac
 have:IsScalarTower C A_P L:=⟨fun c r x=>by
  change φP (c•r)*x=c•(φP r*x)
  rw[map_smul,Algebra.smul_mul_assoc]⟩
 obtain⟨j,mj,hmj,hPj_O⟩:=P.2
 have hAj_le_P:S.affineChart j≤P.1:=
  hPj_O.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime
 have hle_j:S.affineChart j≤C₀.1:=hAj_le_P.trans hP
 obtain⟨hmP_max,hP_loc⟩:=P.eq_locSubalgebra_of_le j hAj_le_P
 set mP:=(maximalIdeal P.1).comap (Subalgebra.inclusion hAj_le_P).toRingHom
 obtain⟨hpj,hpj_bot,hpj_nmax,hC₀_locj⟩:=C₀.eq_locSubalgebra_of_le j hle_j
 set pj:=(maximalIdeal C₀.1).comap (Subalgebra.inclusion hle_j).toRingHom
 have:pj.IsPrime:=hpj
 have:mP.IsMaximal:=hmP_max
 let Rj:=S.affineChart j ⧸ pj
 have:Algebra.FiniteType C (S.affineChart j):=S.affineChart_finiteType j
 have:Algebra.FiniteType C Rj:=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C pj) Ideal.Quotient.mk_surjective
 have hRj_not_field:∃m:Ideal Rj,m.IsPrime∧m≠ ⊥ := by
  have hp_le_m:pj≤ mP:=fun x hx=>
   IsLocalRing.le_maximalIdeal (primeDiv_comap_height_one S P C₀ hP).1.ne_top hx
  have hlt:pj< mP:=lt_of_le_of_ne hp_le_m (fun h=>hpj_nmax (h ▸ hmP_max))
  have hker:RingHom.ker (Ideal.Quotient.mk pj)≤ mP:=by simpa[Ideal.mk_ker] using hp_le_m
  refine⟨mP.map (Ideal.Quotient.mk pj),Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker, ?_⟩
  intro hbot;apply hlt.ne
  have h1:=Ideal.comap_map_of_surjective (Ideal.Quotient.mk pj) Ideal.Quotient.mk_surjective mP
  rw[sup_eq_left.mpr (by simpa[←RingHom.ker_eq_comap_bot] using hker),hbot,
   ←RingHom.ker_eq_comap_bot,Ideal.mk_ker] at h1
  exact h1
 have hRj_dim1:∀q:Ideal Rj,q.IsPrime→ q≠ ⊥ → q.IsMaximal:=
  SmoothProjSurface.PrimeDiv.quotient_dim1 S C₀ j hle_j
 obtain⟨ιj,_,hιj_mk,hιj_frac⟩:=primeDiv_chart_embed S C₀ j hle_j
 let:Algebra Rj L:=ιj.toRingHom.toAlgebra
 have:IsFractionRing Rj L:=hιj_frac
 have hRj_to_AP:∀(a:S.affineChart j),a∈pj →
   ((Ideal.Quotient.mk (Ideal.span ({localEq S P C₀}:Set P.1))).comp
    (Subalgebra.inclusion hAj_le_P).toRingHom) a=0:=fun a ha=>by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw[←localEq_span_of_onDiv S P C₀ hP];exact ha
 let gRP:Rj →+* A_P:=
  Ideal.Quotient.lift pj ((Ideal.Quotient.mk _).comp (Subalgebra.inclusion hAj_le_P).toRingHom) hRj_to_AP
 have hgRP_compat:∀r:Rj,algebraMap A_P L (gRP r)=algebraMap Rj L r:=fun r=>by
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective r
  exact(hφP_mk ⟨a.1,hAj_le_P a.2⟩).trans (hιj_mk a).symm
 have hfrac_AP:∀a:A_P, ∃r s:Rj,IsUnit (gRP s)∧a*gRP s=gRP r:=by
  intro a_q
  obtain⟨y,rfl⟩:=Ideal.Quotient.mk_surjective a_q
  have hy_loc:y.1∈ @locSubalgebra C K _ _ _ (S.affineChart j) mP hmP_max.isPrime:=hP_loc ▸ y.2
  obtain⟨a,s,hs,hye⟩:=hy_loc
  refine⟨Ideal.Quotient.mk pj a,Ideal.Quotient.mk pj s, ?_, ?_⟩
  · have hsu:IsUnit (⟨s.1,hAj_le_P s.2⟩:P.1):=by
     by_contra hnu;exact hs ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    exact hsu.map (Ideal.Quotient.mk (Ideal.span ({localEq S P C₀}:Set P.1)))
  · change Ideal.Quotient.mk (Ideal.span ({localEq S P C₀}:Set P.1)) y *
      Ideal.Quotient.mk (Ideal.span ({localEq S P C₀}:Set P.1)) ⟨s.1,hAj_le_P s.2⟩ =
     Ideal.Quotient.mk (Ideal.span ({localEq S P C₀}:Set P.1)) ⟨a.1,hAj_le_P a.2⟩
    rw[←map_mul];congr 1;apply Subtype.ext
    have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact mP.zero_mem)
    change y.1*s.1=a.1;rw[hye,div_mul_cancel₀ _ hs0]
 have hAP_fin:Module.Finite A_P (integralClosure A_P L):=
  finite_integralClosure_of_loc (C:=C) hRj_not_field hRj_dim1 gRP hgRP_compat hfrac_AP
 obtain⟨hAt_frac,hAt_dedekind,hcond⟩:=dedekind_and_conductor_of_finite_int (A:=A_P) (L:=L)
 exact⟨hAP_fin,hAt_frac,hAt_dedekind,hcond⟩
private lemma surj_residueField_of_quot{C R:Type*} [Field C][CommRing R][IsLocalRing R]
  [Algebra C R](hR:∀x:R, ∃c:C,x-algebraMap C R c∈maximalIdeal R)
  (I:Ideal R)(hI:I≠ ⊤)[IsLocalRing (R ⧸ I)]:
  Function.Surjective (algebraMap C (IsLocalRing.ResidueField (R ⧸ I))):=by
 intro y
 obtain⟨q,rfl⟩:=Ideal.Quotient.mk_surjective y
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
 obtain⟨c,hc⟩:=hR x
 refine⟨c, ?_⟩
 change Ideal.Quotient.mk (maximalIdeal (R ⧸ I)) (Ideal.Quotient.mk I (algebraMap C R c)) =
  Ideal.Quotient.mk (maximalIdeal (R ⧸ I)) (Ideal.Quotient.mk I x)
 rw[←sub_eq_zero, ←map_sub, ←map_sub,Ideal.Quotient.eq_zero_iff_mem]
 have hdiff:algebraMap C R c-x∈maximalIdeal R:=by
  simpa[neg_sub] using (maximalIdeal R).neg_mem hc
 rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
 intro hu;obtain⟨u,hu'⟩:=hu
 obtain⟨y',hy'⟩:=Ideal.Quotient.mk_surjective (u⁻¹:(R ⧸ I)ˣ).1
 have hmul:(algebraMap C R c-x)*y'-1∈I:=by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw[map_sub,map_mul,map_one,hy', ←hu',Units.mul_inv,sub_self]
 have h1m:(1:R)∈maximalIdeal R:=by
  have hle_m:I≤ maximalIdeal R:=IsLocalRing.le_maximalIdeal hI
  have heq:(1:R)=(algebraMap C R c-x)*y'-((algebraMap C R c-x)*y'-1):=by ring
  rw[heq];exact(maximalIdeal R).sub_mem ((maximalIdeal R).mul_mem_right y' hdiff) (hle_m hmul)
 exact(IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
private lemma local_curve_res_and_nonfield(S:SmoothProjSurface C K)(C₀:S.toProjModel.PrimeDiv)
  (P:S.toProjModel.ClosedPt)(hP:P.onDiv C₀)
  (hAP_local:IsLocalRing (P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1))):
  Function.Surjective (algebraMap C (IsLocalRing.ResidueField (P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)))) ∧
   maximalIdeal (P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1))≠ ⊥ := by
 let A_P:=P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)
 have:IsLocalRing A_P:=hAP_local
 have hqC₀:=primeDiv_comap_height_one S P C₀ hP
 have hspan_prime:(Ideal.span ({localEq S P C₀}:Set P.1)).IsPrime:=
  localEq_span_of_onDiv S P C₀ hP ▸ hqC₀.1
 refine⟨surj_residueField_of_quot (fun x=>⟨P.ev x,P.sub_ev_mem_maximalIdeal x⟩) _ hspan_prime.ne_top, ?_⟩
 intro hbot
 have hnot_sub:¬ (maximalIdeal P.1≤Ideal.span ({localEq S P C₀}:Set P.1)):=
  fun hle=>hqC₀.2.2.1 (le_antisymm (IsLocalRing.le_maximalIdeal hqC₀.1.ne_top)
   (localEq_span_of_onDiv S P C₀ hP ▸ hle))
 obtain⟨x,hxm,hxnot⟩:∃x∈maximalIdeal P.1,x∉Ideal.span ({localEq S P C₀}:Set P.1):=by
  by_contra h;push Not at h;exact hnot_sub h
 have hmem:Ideal.Quotient.mk (Ideal.span ({localEq S P C₀}:Set P.1)) x∈maximalIdeal A_P:=by
  rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro hu;obtain⟨u,hu'⟩:=hu
  obtain⟨y,hy⟩:=Ideal.Quotient.mk_surjective (u⁻¹:A_Pˣ).1
  have hmul:x*y-1∈Ideal.span ({localEq S P C₀}:Set P.1):=by
   apply Ideal.Quotient.eq_zero_iff_mem.mp
   rw[map_sub,map_mul,map_one,hy, ←hu',Units.mul_inv,sub_self]
  have h1m:(1:P.1)∈maximalIdeal P.1:=by
   have hle_m:Ideal.span ({localEq S P C₀}:Set P.1)≤ maximalIdeal P.1:=
    IsLocalRing.le_maximalIdeal hspan_prime.ne_top
   have heq:(1:P.1)=x*y-(x*y-1):=by ring
   rw[heq];exact(maximalIdeal P.1).sub_mem ((maximalIdeal P.1).mul_mem_right y hxm) (hle_m hmul)
  exact(IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
 rw[hbot,Ideal.mem_bot] at hmem
 exact hxnot (Ideal.Quotient.eq_zero_iff_mem.mp hmem)
private lemma length_eq_sum_place_ord_abstract
  {A L:Type*} [CommRing A][IsDomain A][IsNoetherianRing A][IsLocalRing A]
  [Ring.KrullDimLE 1 A][Algebra C A]
  (hres:Function.Surjective (algebraMap C (IsLocalRing.ResidueField A)))
  (hA_not_field:maximalIdeal A≠ ⊥)
  [Field L][Algebra C L][Algebra A L][IsScalarTower C A L][IsFractionRing A L]
  [Module.Finite A (integralClosure A L)][IsFractionRing (integralClosure A L) L]
  [IsDedekindDomain (integralClosure A L)]
  (hcond:∃c:A,c≠0∧ ∀b:integralClosure A L, ∃r:A,c•b=algebraMap A _ r)
  [Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [Algebra C[X] L][IsScalarTower C[X] (RatFunc C) L][IsScalarTower C C[X] L]
  [Algebra (CurveRR7000.InftyRing C) L][IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L]
  [IsScalarTower C (CurveRR7000.InftyRing C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  (S_places:Set (CurveRR7000.Place C L))
  (hS_iff:∀v:CurveRR7000.Place C L,v∈S_places↔
   (∀a:A,algebraMap A L a∈(CurveRR7000.Place.val C L v).valuationSubring) ∧
   (∀a:A,a∈maximalIdeal A→ CurveRR7000.Place.val C L v (algebraMap A L a)<1)):
  S_places.Finite ∧
  ∀(a:A),a≠0→ ∀(F:Finset (CurveRR7000.Place C L)),
   (∀v,v∈S_places↔v∈F) →
   ((Module.length A (A ⧸ Ideal.span ({a}:Set A))).toNat:ℤ) =
    ∑v∈F,CurveRR7000.Place.ord C L v (algebraMap A L a):=by
 let Ã:=integralClosure A L
 have hAt_int:Algebra.IsIntegral A Ã:=Algebra.IsIntegral.of_finite A Ã
 have hbij_places:∀w:IsDedekindDomain.HeightOneSpectrum Ã,
   ∃! v:CurveRR7000.Place C L,
    (CurveRR7000.Place.val C L v).valuationSubring=(w.valuation L).valuationSubring:=by
  intro w
  have hC_w:∀c:C,algebraMap C L c∈(w.valuation L).valuationSubring:=fun c=>by
   rw[Valuation.mem_valuationSubring_iff]
   have h1:algebraMap C L c=algebraMap Ã L (algebraMap C Ã c):=rfl
   rw[h1];exact w.valuation_le_one _
  have hne_top_w:(w.valuation L).valuationSubring≠ ⊤ := by
   obtain⟨π,hπ⟩:=w.valuation_exists_uniformizer L
   intro htop
   have hπ0:π≠0:=fun h0=>by rw[h0,map_zero] at hπ;exact WithZero.zero_ne_coe hπ
   have hinv:π⁻¹∈(w.valuation L).valuationSubring:=htop ▸ ValuationSubring.mem_top _
   rw[Valuation.mem_valuationSubring_iff,map_inv₀,hπ, ←WithZero.exp_neg,neg_neg,
    ←WithZero.exp_zero,WithZero.exp_le_exp] at hinv
   omega
  exact exists_unique_place_of_valuationSubring (w.valuation L).valuationSubring hC_w hne_top_w
 let toPlace:IsDedekindDomain.HeightOneSpectrum Ã→ CurveRR7000.Place C L:=
  fun w=>(hbij_places w).choose
 have htoPlace_eq:∀w,(CurveRR7000.Place.val C L (toPlace w)).valuationSubring =
   (w.valuation L).valuationSubring:=fun w=>(hbij_places w).choose_spec.1
 have htoPlace_val:∀w (x:L),CurveRR7000.Place.val C L (toPlace w) x=w.valuation L x:=by
  intro w x
  have hEq:=htoPlace_eq w
  cases hv:toPlace w with
  | inl v₁=>rw[hv] at hEq;exact valuation_eq_of_valuationSubring_eq v₁ w hEq x
  | inr v₂=>rw[hv] at hEq;exact valuation_eq_of_valuationSubring_eq v₂ w hEq x
 have htoPlace_mem:∀w,toPlace w∈S_places:=by
  intro w
  rw[hS_iff]
  refine⟨fun a=> ?_,fun a ha=> ?_⟩
  · rw[htoPlace_eq w,Valuation.mem_valuationSubring_iff]
    have h1:algebraMap A L a=algebraMap Ã L (algebraMap A Ã a):=rfl
    rw[h1];exact w.valuation_le_one _
  · rw[htoPlace_val w]
    have h1:algebraMap A L a=algebraMap Ã L (algebraMap A Ã a):=rfl
    rw[h1,IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
     IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    have hw_max:w.asIdeal.IsMaximal:=w.isMaximal
    have hunder_max:(w.asIdeal.under A).IsMaximal:=
     Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R:=A) (S:=Ã) w.asIdeal
    have hunder_eq:w.asIdeal.under A=maximalIdeal A:=IsLocalRing.eq_maximalIdeal hunder_max
    rw[←hunder_eq] at ha;exact ha
 have htoPlace_inj:Function.Injective toPlace:=by
  intro w₁ w₂ hEq
  have hV:(w₁.valuation L).valuationSubring=(w₂.valuation L).valuationSubring:=
   (htoPlace_eq w₁).symm.trans (by rw[hEq,htoPlace_eq w₂])
  apply IsDedekindDomain.HeightOneSpectrum.ext;ext b
  by_cases hb0:b=0
  · subst hb0;simp[w₁.asIdeal.zero_mem,w₂.asIdeal.zero_mem]
  · rw[←IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem,
     ←IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem,
     ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K:=L),
     ←IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K:=L),
     valuation_eq_of_valuationSubring_eq w₁ w₂ hV]
 have htoPlace_surj:∀v∈S_places, ∃w,toPlace w=v:=by
  intro v hv
  obtain⟨hA_V,_⟩:=(hS_iff v).mp hv
  let V:=(CurveRR7000.Place.val C L v).valuationSubring
  have hAt_V:∀b:Ã,algebraMap Ã L b∈V:=fun b=>by
   obtain⟨F,hFm,hFe⟩:=b.2
   have hV_int:IsIntegral V b.1:=by
    let φ:A →+* V:=(algebraMap A L).codRestrict V.toSubring hA_V
    refine⟨F.map φ,hFm.map φ, ?_⟩
    rw[Polynomial.eval₂_map]
    have hcomp:(algebraMap V L).comp φ=algebraMap A L:=by ext a;rfl
    change Polynomial.eval₂ ((algebraMap V L).comp φ) b.1 F=0
    rw[hcomp];exact hFe
   exact mem_valuationSubring_of_isIntegral V hV_int
  let f_At:Ã →+* V:=(algebraMap Ã L).codRestrict V.toSubring hAt_V
  let q:Ideal Ã:=(maximalIdeal V).comap f_At
  have hq_prime:q.IsPrime:=Ideal.IsPrime.comap _
  have hq_ne0:q≠ ⊥ := by
   intro hbot
   obtain⟨π,hπ0,hπ_val⟩:=CurveRR7000.Place.exists_uniformizer C L v
   obtain⟨a,b,hb,hπ_eq⟩:=IsFractionRing.div_surjective (A:=Ã) π
   have ha_not:a∉q:=fun haq=>hπ0 (by rw[hbot,Ideal.mem_bot] at haq;rw[←hπ_eq,haq,map_zero,zero_div])
   have hb_not:b∉q:=fun hbq=>nonZeroDivisors.ne_zero hb (by rwa[hbot,Ideal.mem_bot] at hbq)
   have ha_u:IsUnit (f_At a):=by by_contra hnu;exact ha_not ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
   have hb_u:IsUnit (f_At b):=by by_contra hnu;exact hb_not ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
   have hval1:∀z:Ã,IsUnit (f_At z)→ CurveRR7000.Place.val C L v (algebraMap Ã L z)=1:=by
    intro z hu
    have hle1:CurveRR7000.Place.val C L v (f_At z).1≤1:=(f_At z).2
    obtain⟨u,hu'⟩:=hu
    have hprod:(f_At z).1*(u⁻¹:Vˣ).1.1=1:=
     congr_arg (fun t:V=>t.1) (show f_At z*(u⁻¹:Vˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
    have hge1:1≤CurveRR7000.Place.val C L v (f_At z).1:=by
     have h1:=congr_arg (CurveRR7000.Place.val C L v) hprod
     rw[map_mul,map_one] at h1
     by_contra hlt;push Not at hlt
     have hlt':CurveRR7000.Place.val C L v (f_At z).1*CurveRR7000.Place.val C L v (u⁻¹:Vˣ).1.1<1:=
      (mul_le_mul_of_nonneg_left (u⁻¹:Vˣ).1.2 zero_le).trans_lt (by simpa using hlt)
     rw[h1] at hlt';exact lt_irrefl _ hlt'
    exact le_antisymm hle1 hge1
   have h1:CurveRR7000.Place.val C L v π=1:=by
    rw[←hπ_eq,map_div₀,hval1 a ha_u,hval1 b hb_u,div_one]
   rw[hπ_val, ←WithZero.exp_zero,WithZero.exp_inj] at h1;omega
  let w:IsDedekindDomain.HeightOneSpectrum Ã:=⟨q,hq_prime,hq_ne0⟩
  have hw_V:(w.valuation L).valuationSubring=V:=
   valuationSubring_eq_of_heightOne_comap V w hAt_V (fun _=>Iff.rfl)
  refine⟨w,((hbij_places w).choose_spec.2 v hw_V.symm).symm⟩
 have hfin_At:Finite (IsDedekindDomain.HeightOneSpectrum Ã):=by
  obtain⟨m₀,hm₀_mem,hm₀_ne0⟩:∃m₀∈maximalIdeal A,m₀≠0:=by
   by_contra h;push Not at h
   exact hA_not_field (eq_bot_iff.mpr fun x hx=>Ideal.mem_bot.mpr (h x hx))
  let I:Ideal Ã:=Ideal.span ({algebraMap A Ã m₀}:Set Ã)
  have hI_ne0:I≠ ⊥ := by
   simp only[I,ne_eq,Ideal.span_singleton_eq_bot]
   exact(map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A Ã)).mpr hm₀_ne0
  let S_fac:=(UniqueFactorizationMonoid.normalizedFactors I).toFinset
  refine Finite.of_injective (f:=fun w:IsDedekindDomain.HeightOneSpectrum Ã=>
   (⟨w.asIdeal, ?_⟩:S_fac)) (fun w₁ w₂ h=>IsDedekindDomain.HeightOneSpectrum.ext (congr_arg Subtype.val h))
  rw[Multiset.mem_toFinset]
  refine(Ideal.mem_normalizedFactors_iff hI_ne0).mpr ⟨w.isPrime, ?_⟩
  rw[Ideal.span_singleton_le_iff_mem]
  have hunder_max:(w.asIdeal.under A).IsMaximal:=
   Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R:=A) (S:=Ã) w.asIdeal
  have hunder_eq:w.asIdeal.under A=maximalIdeal A:=IsLocalRing.eq_maximalIdeal hunder_max
  exact Ideal.mem_comap.mp (show m₀∈w.asIdeal.under A from hunder_eq.symm ▸ hm₀_mem)
 have hfin_S:S_places.Finite:=(Set.finite_range toPlace).subset fun v hv=>htoPlace_surj v hv
 refine⟨hfin_S,fun a ha0 F hF=> ?_⟩
 have hlen_over:=LocalSurface2D7000.length_quotient_eq_length_overring (A:=A) (Ã:=Ã) hcond ha0
 have hab_ne0:algebraMap A Ã a≠0:=
  (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A Ã)).mpr ha0
 have hlen_ded:=LocalSurface2D7000.length_dedekind_quotient_eq_sum_count (C:=C) (A:=A) (Ã:=Ã)
  hres hab_ne0
 have hlen_nat:(Module.length A (A ⧸ Ideal.span ({a}:Set A))).toNat =
   ∑q∈(UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({algebraMap A Ã a}:Set Ã))).toFinset,
    Multiset.count q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({algebraMap A Ã a}:Set Ã))):=by
  rw[hlen_over,hlen_ded, ←Nat.cast_sum,ENat.toNat_natCast]
 rw[hlen_nat,Nat.cast_sum]
 let I_a:Ideal Ã:=Ideal.span ({algebraMap A Ã a}:Set Ã)
 have hIa_ne0:I_a≠ ⊥ := by simp[I_a,hab_ne0]
 let allW:Finset (IsDedekindDomain.HeightOneSpectrum Ã):=Set.Finite.toFinset (Set.toFinite Set.univ)
 have hF_eq:F=allW.image toPlace:=by
  ext v;rw[←hF,Finset.mem_image]
  constructor
  · intro hv;obtain⟨w,rfl⟩:=htoPlace_surj v hv
    exact⟨w,(Set.Finite.mem_toFinset _).mpr trivial,rfl⟩
  · rintro ⟨w,_,rfl⟩;exact htoPlace_mem w
 rw[hF_eq,Finset.sum_image (fun w₁ _ w₂ _ h=>htoPlace_inj h)]
 have hord_w:∀w:IsDedekindDomain.HeightOneSpectrum Ã,
   CurveRR7000.Place.ord C L (toPlace w) (algebraMap A L a) =
    ((UniqueFactorizationMonoid.normalizedFactors I_a).count w.asIdeal:ℤ):=by
  intro w
  have hres_eq:algebraMap A L a=algebraMap Ã L (algebraMap A Ã a):=rfl
  have hres_ne0:algebraMap A L a≠0:=by
   rw[hres_eq];exact(map_ne_zero_iff _ (IsFractionRing.injective Ã L)).mpr hab_ne0
  unfold CurveRR7000.Place.ord
  rw[ite_eq_right hres_ne0,htoPlace_val w,hres_eq,
   IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
   w.intValuation_if_neg hab_ne0,WithZero.log_exp,neg_neg,
   Ideal.count_associates_factors_eq hIa_ne0 w.isPrime w.ne_bot]
 simp_rw [hord_w]
 symm
 refine Finset.sum_bij_ne_zero (fun w _ _=>w.asIdeal) ?_ ?_ ?_ ?_
 · intro w _ hne
   rw[Multiset.mem_toFinset]
   have hpos:0<(UniqueFactorizationMonoid.normalizedFactors I_a).count w.asIdeal:=by omega
   exact Multiset.count_pos.mp hpos
 · intro w₁ _ _ w₂ _ _ h;exact IsDedekindDomain.HeightOneSpectrum.ext h
 · intro q hq hne
   have hq':=Multiset.mem_toFinset.mp hq
   have hq_p:=((Ideal.mem_normalizedFactors_iff hIa_ne0).mp hq').1
   have hq_0:=UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq'
   refine⟨⟨q,hq_p,hq_0⟩,(Set.Finite.mem_toFinset _).mpr trivial,hne,rfl⟩
 · intro _ _ _;rfl
private lemma localInterLength_eq_sum_place_ord(S:SmoothProjSurface C K)(C₀:S.toProjModel.PrimeDiv)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [Algebra C[X] (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField C₀.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  (centerOf:CurveRR7000.Place C (IsLocalRing.ResidueField C₀.1)→ S.toProjModel.ClosedPt)
  (hcenter_spec:∀v,IsCenterOf S C₀ v (centerOf v))
  (hcenter_eq:∀v P,IsCenterOf S C₀ v P→centerOf v=P)
  (P:S.toProjModel.ClosedPt)(hP:P.onDiv C₀):
  { v:CurveRR7000.Place C (IsLocalRing.ResidueField C₀.1) | centerOf v=P }.Finite ∧
  ∀(a:P.1),a≠0→ S.ordVal C₀ a.1=0 →
   ∀(F_P:Finset (CurveRR7000.Place C (IsLocalRing.ResidueField C₀.1))),
    (∀v,centerOf v=P↔v∈F_P) →
    (LocalSurface2D7000.localInterLength P.1 a (localEq S P C₀):ℤ) =
     ∑v∈F_P,CurveRR7000.Place.ord C (IsLocalRing.ResidueField C₀.1) v
      (IsLocalRing.residue C₀.1 ⟨a.1,hP a.2⟩):=by
 let L:=IsLocalRing.ResidueField C₀.1
 let A_P:=P.1 ⧸ Ideal.span ({localEq S P C₀}:Set P.1)
 obtain⟨φP,hφP_inj,hφP_mk⟩:=primeDiv_closedPt_embed S C₀ P hP
 let:Algebra A_P L:=φP.toRingHom.toAlgebra
 have:IsScalarTower C A_P L:=⟨fun c r x=>by
  change φP (c•r)*x=c•(φP r*x)
  rw[map_smul,Algebra.smul_mul_assoc]⟩
 obtain⟨hAP_dom,hAP_noeth,hAP_local,hAP_dim1,hAP_frac⟩:=
  local_curve_basic_props S C₀ P hP φP hφP_inj hφP_mk
 obtain⟨hAP_fin,hAt_frac,hAt_dedekind,hcond⟩:=
  local_curve_norm_props S C₀ P hP φP hφP_mk hAP_dom hAP_noeth hAP_local hAP_dim1 hAP_frac
 obtain⟨hsurj_res_AP,hAP_not_field⟩:=local_curve_res_and_nonfield S C₀ P hP hAP_local
 have hS_iff:∀v:CurveRR7000.Place C L,v∈{ v:CurveRR7000.Place C L | centerOf v=P }↔
   (∀q:A_P,algebraMap A_P L q∈(CurveRR7000.Place.val C L v).valuationSubring) ∧
   (∀q:A_P,q∈maximalIdeal A_P→ CurveRR7000.Place.val C L v (algebraMap A_P L q)<1):=by
  intro v
  constructor
  · intro hv
    obtain⟨_,hP_V,hP_m⟩:=hv ▸ hcenter_spec v
    refine⟨fun q=> ?_,fun q hq=> ?_⟩
    · obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
      change φP (Ideal.Quotient.mk _ x)∈_
      rw[hφP_mk x];exact hP_V x
    · obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective q
      have hxm:x∈maximalIdeal P.1:=by
       by_contra hnot
       have hxu:IsUnit x:=by by_contra hnu;exact hnot ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
       exact(IsLocalRing.mem_maximalIdeal _).mp hq (hxu.map (Ideal.Quotient.mk _))
      change CurveRR7000.Place.val C L v (φP (Ideal.Quotient.mk _ x))<1
      rw[hφP_mk x];exact hP_m x hxm
  · rintro ⟨hV,hm⟩
    apply hcenter_eq v P
    refine⟨hP,fun x=> ?_,fun x hx=> ?_⟩
    · rw[←hφP_mk x];exact hV (Ideal.Quotient.mk _ x)
    · rw[←hφP_mk x]
      refine hm (Ideal.Quotient.mk _ x) ?_
      rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
      intro hu;obtain⟨u,hu'⟩:=hu
      obtain⟨y,hy⟩:=Ideal.Quotient.mk_surjective (u⁻¹:A_Pˣ).1
      have hmul:x*y-1∈Ideal.span ({localEq S P C₀}:Set P.1):=by
       apply Ideal.Quotient.eq_zero_iff_mem.mp
       rw[map_sub,map_mul,map_one,hy, ←hu',Units.mul_inv,sub_self]
      have h1m:(1:P.1)∈maximalIdeal P.1:=by
       have hle_m:Ideal.span ({localEq S P C₀}:Set P.1)≤ maximalIdeal P.1:=
        IsLocalRing.le_maximalIdeal (localEq_span_of_onDiv S P C₀ hP ▸ (primeDiv_comap_height_one S P C₀ hP).1).ne_top
       have heq:(1:P.1)=x*y-(x*y-1):=by ring
       rw[heq];exact(maximalIdeal P.1).sub_mem ((maximalIdeal P.1).mul_mem_right y hx) (hle_m hmul)
      exact(IsLocalRing.maximalIdeal.isMaximal P.1).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
 obtain⟨hfin_P,hlen_abs⟩:=
  @length_eq_sum_place_ord_abstract C _ _ A_P L _ hAP_dom hAP_noeth hAP_local hAP_dim1 _
   hsurj_res_AP hAP_not_field _ _ _ _ hAP_frac hAP_fin hAt_frac hAt_dedekind hcond
   _ _ _ _ _ _ _ _ _ _ { v:CurveRR7000.Place C L | centerOf v=P } hS_iff
 refine⟨hfin_P,fun a ha0 haC₀ F_P hFP=> ?_⟩
 let a_bar:A_P:=Ideal.Quotient.mk (Ideal.span ({localEq S P C₀}:Set P.1)) a
 have ha_bar_ne0:a_bar≠0:=by
  intro h0
  have hmem:=Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw[←localEq_span_of_onDiv S P C₀ hP] at hmem
  have ha1:a.1≠0:=fun h=>ha0 (Subtype.ext h)
  have hpos:0<S.ordVal C₀ a.1:=(dvrOrd_pos_iff C₀.1 ha1).mpr ⟨hP a.2,hmem⟩
  omega
 unfold LocalSurface2D7000.localInterLength
 rw[quot_length_eq_double_quot a (localEq S P C₀)]
 have hres_eq:IsLocalRing.residue C₀.1 ⟨a.1,hP a.2⟩=algebraMap A_P L a_bar:=(hφP_mk a).symm
 rw[hres_eq]
 exact hlen_abs a_bar ha_bar_ne0 F_P hFP
theorem interDistinct_principalDiv_eq_zero(S:SmoothProjSurface C K)
  (C₀:S.toProjModel.PrimeDiv){f:K}(hf0:f≠0)(hfC₀:S.ordVal C₀ f=0):
  ∑D∈(S.principalDiv f).support,S.ordVal D f*(primeInterDistinct S D C₀:ℤ)=0:=by
 let L:=IsLocalRing.ResidueField C₀.1


 obtain⟨j₀,p₀_raw,hp₀_raw,hp₀_bot_raw,hp₀_nmax_raw,hC₀_O⟩:=C₀.2
 have hle_j₀:S.affineChart j₀≤C₀.1:=
  hC₀_O.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j₀) p₀_raw hp₀_raw
 obtain⟨hp₀,hp₀_bot,hp₀_nmax,hC₀_loc₀⟩:=C₀.eq_locSubalgebra_of_le j₀ hle_j₀
 set p₀:=(maximalIdeal C₀.1).comap (Subalgebra.inclusion hle_j₀).toRingHom
 have:p₀.IsPrime:=hp₀
 let R₀:=S.affineChart j₀ ⧸ p₀
 have:Algebra.FiniteType C (S.affineChart j₀):=S.affineChart_finiteType j₀
 have:Algebra.FiniteType C R₀:=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C p₀) Ideal.Quotient.mk_surjective
 have hR₀_not_field:∃m:Ideal R₀,m.IsPrime∧m≠ ⊥ := by
  obtain⟨m,hm,hp₀m⟩:=Ideal.exists_le_maximal p₀ hp₀.ne_top
  have hlt:p₀< m:=lt_of_le_of_ne hp₀m (fun h=>hp₀_nmax (h ▸ hm))
  have hker:RingHom.ker (Ideal.Quotient.mk p₀)≤ m:=by simpa[Ideal.mk_ker] using hp₀m
  refine⟨m.map (Ideal.Quotient.mk p₀),Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker, ?_⟩
  intro hbot
  apply hlt.ne
  have h1:=Ideal.comap_map_of_surjective (Ideal.Quotient.mk p₀) Ideal.Quotient.mk_surjective m
  rw[sup_eq_left.mpr (by simpa[←RingHom.ker_eq_comap_bot] using hker),hbot,
   ←RingHom.ker_eq_comap_bot,Ideal.mk_ker] at h1
  exact h1
 have hR₀_dim1:∀q:Ideal R₀,q.IsPrime→ q≠ ⊥ → q.IsMaximal:=
  SmoothProjSurface.PrimeDiv.quotient_dim1 S C₀ j₀ hle_j₀
 obtain⟨ι₀,hι₀_inj,_,hι₀_frac⟩:=primeDiv_chart_embed S C₀ j₀ hle_j₀
 let:Algebra R₀ L:=ι₀.toRingHom.toAlgebra
 have:IsScalarTower C R₀ L:=⟨fun c r x=>by
  change ι₀ (c•r)*x=c•(ι₀ r*x)
  rw[map_smul,Algebra.smul_mul_assoc]⟩
 have:IsFractionRing R₀ L:=hι₀_frac
 obtain⟨ψ₀,hfin₀,hsep₀⟩:=SurfaceAtlas7000.exists_separating_transcendence_basis_1D (C:=C)
  (R:=R₀) hR₀_not_field hR₀_dim1
 let eR:FractionRing R₀ ≃ₐ[R₀] L:=
  IsLocalization.algEquiv (nonZeroDivisors R₀) (FractionRing R₀) L
 let eL:FractionRing R₀ ≃ₐ[C] L:=
  { toRingEquiv:=eR.toRingEquiv
    commutes':=fun c=>by
     change eR (algebraMap C (FractionRing R₀) c)=algebraMap C L c
     rw[IsScalarTower.algebraMap_apply C R₀ (FractionRing R₀),eR.commutes,
      ←IsScalarTower.algebraMap_apply C R₀ L] }
 let ψ:RatFunc C →ₐ[C] L:=eL.toAlgHom.comp ψ₀
 let:Algebra (RatFunc C) L:=ψ.toRingHom.toAlgebra
 have:IsScalarTower C (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun c=>(ψ.commutes c).symm
 let:Algebra C[X] L:=((algebraMap (RatFunc C) L).comp (algebraMap C[X] (RatFunc C))).toAlgebra
 have:IsScalarTower C[X] (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C C[X] L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c=algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) (algebraMap C C[X] c))
  rw[←IsScalarTower.algebraMap_apply C C[X] (RatFunc C), ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 let:Algebra (CurveRR7000.InftyRing C) L:=
  ((algebraMap (RatFunc C) L).comp (algebraMap (CurveRR7000.InftyRing C) (RatFunc C))).toAlgebra
 have:IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) L:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:IsScalarTower C (CurveRR7000.InftyRing C) L:=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C L c =
   algebraMap (RatFunc C) L (algebraMap (CurveRR7000.InftyRing C) (RatFunc C) (algebraMap C (CurveRR7000.InftyRing C) c))
  rw[←IsScalarTower.algebraMap_apply C (CurveRR7000.InftyRing C) (RatFunc C),
   ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
 obtain⟨hfin_L,hsep_L⟩:=finite_and_separable_of_algEquiv ψ₀ eL hfin₀ hsep₀

 have hex_uniq_center:∀v:CurveRR7000.Place C L, ∃! P:S.toProjModel.ClosedPt,IsCenterOf S C₀ v P:=
  exists_unique_center_of_place S C₀
 let centerOf:CurveRR7000.Place C L→ S.toProjModel.ClosedPt:=fun v=>(hex_uniq_center v).choose
 have hcenter_spec:∀v,IsCenterOf S C₀ v (centerOf v):=fun v=>(hex_uniq_center v).choose_spec.1
 have hcenter_eq:∀v P,IsCenterOf S C₀ v P→centerOf v=P:=fun v P hP=>
  ((hex_uniq_center v).choose_spec.2 P hP).symm
 have hlocal_eq_places:=localInterLength_eq_sum_place_ord S C₀ centerOf hcenter_spec hcenter_eq

 have hf_in_C₀:f∈C₀.1:=(dvrOrd_nonneg_iff C₀.1 hf0).mp (by unfold SmoothProjSurface.ordVal at hfC₀;omega)
 have hf_unit_C₀:IsUnit (⟨f,hf_in_C₀⟩:C₀.1):=
  ((dvrOrd_eq_zero_iff_unit C₀.1 hf0).mp hfC₀).2
 let fbar:L:=IsLocalRing.residue C₀.1 ⟨f,hf_in_C₀⟩
 have hfbar0:fbar≠0:=fun h0=>
  (IsLocalRing.mem_maximalIdeal _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) hf_unit_C₀



 let suppF:Finset S.toProjModel.PrimeDiv:=(S.principalDiv f).support
 have hC₀_not_suppF:C₀∉suppF:=fun hmem=>
  (Finsupp.mem_support_iff.mp hmem) (by rw[S.principalDiv_apply hf0];exact hfC₀)
 let P_inter:Finset S.toProjModel.ClosedPt:=
  suppF.biUnion fun D=>if h:D=C₀ then ∅ else (finite_common_closedPt S h).toFinset
 let P_places:Finset S.toProjModel.ClosedPt:=
  (CurveRR7000.principalDiv C L fbar).support.image centerOf
 let P_all:Finset S.toProjModel.ClosedPt:=
  (P_inter ∪ P_places).filter fun P=>P.onDiv C₀

 have hpoint_eq:∀P∈P_all,
   ∀(F_P:Finset (CurveRR7000.Place C L)),(∀v,centerOf v=P↔v∈F_P) →
    ∑D∈suppF,S.ordVal D f*(localInter S P D C₀:ℤ) =
     ∑v∈F_P,CurveRR7000.Place.ord C L v fbar:=by
  intro P hP_mem F_P hFP
  have hP:P.onDiv C₀:=(Finset.mem_filter.mp hP_mem).2

  obtain⟨⟨a,b⟩,hab⟩:=IsLocalization.surj (nonZeroDivisors P.1) f
  have hb0:b.1≠0:=nonZeroDivisors.ne_zero b.2
  have hb1:b.1.1≠0:=fun h=>hb0 (Subtype.ext h)
  have hf_ab:f=a.1/b.1.1:=eq_div_of_mul_eq hb1 hab
  have ha0:a≠0:=fun h=>hf0 (by rw[hf_ab,show a.1=0 from congr_arg Subtype.val h,zero_div])
  have ha1:a.1≠0:=fun h=>ha0 (Subtype.ext h)
  have hord_eq:S.ordVal C₀ a.1=S.ordVal C₀ b.1.1:=by
   have:=hfC₀;unfold SmoothProjSurface.ordVal at this ⊢
   rw[hf_ab,dvrOrd_div C₀.1 ha1 hb1] at this;omega
  have hnn_k:0≤S.ordVal C₀ a.1:=(dvrOrd_nonneg_iff C₀.1 ha1).mpr (hP a.2)
  set k:ℕ:=(S.ordVal C₀ a.1).toNat
  have hk_eq:(k:ℤ)=S.ordVal C₀ a.1:=Int.toNat_of_nonneg hnn_k
  let π:P.1:=localEq S P C₀
  have hπk_ne0:π^k≠0:=pow_ne_zero k (localEq_ne_zero S P C₀)
  have hπk1:(π^k).1≠0:=fun h=>hπk_ne0 (Subtype.ext h)
  have hord_πk:∀D:S.toProjModel.PrimeDiv,P.onDiv D →
    S.ordVal D (π^k).1=if D=C₀ then (k:ℤ) else 0:=by
   intro D hPD
   have hpow:∀n:ℕ,S.ordVal D (π.1^n)=(n:ℤ)*S.ordVal D π.1:=fun n=>by
    induction n with
    | zero=>simp[SmoothProjSurface.ordVal,dvrOrd_one]
    | succ m ihm=>
     rw[pow_succ,SmoothProjSurface.ordVal,dvrOrd_mul D.1 (pow_ne_zero m (localEq_val_ne_zero S P C₀))
      (localEq_val_ne_zero S P C₀)]
     change S.ordVal D (π.1^m)+S.ordVal D π.1=_
     rw[ihm];push_cast;ring
   have hval:(π^k).1=π.1^k:=P.1.coe_pow π k
   rw[hval,hpow k]
   by_cases hDC:D=C₀
   · subst hDC;rw[ite_eq_left rfl,ordVal_localEq_self S P D hPD,mul_one]
   · rw[ite_eq_right hDC,ordVal_localEq_ne S P hPD (Ne.symm hDC),mul_zero]
  have ha₀_mem:a.1/(π^k).1∈P.1:=div_mem_closedPt_of_ordVal_le S P hπk_ne0 fun D hPD=>by
   rw[hord_πk D hPD];split_ifs with hDC
   · subst hDC;exact hk_eq.le
   · exact(dvrOrd_nonneg_iff D.1 ha1).mpr (hPD a.2)
  have hb₀_mem:b.1.1/(π^k).1∈P.1:=div_mem_closedPt_of_ordVal_le S P hπk_ne0 fun D hPD=>by
   rw[hord_πk D hPD];split_ifs with hDC
   · subst hDC;rw[←hord_eq];exact hk_eq.le
   · exact(dvrOrd_nonneg_iff D.1 hb1).mpr (hPD b.1.2)
  let a₀:P.1:=⟨a.1/(π^k).1,ha₀_mem⟩
  let b₀:P.1:=⟨b.1.1/(π^k).1,hb₀_mem⟩
  have ha₀_ne0:a₀≠0:=fun h=>ha1 (by
   have:=congr_arg Subtype.val h;exact(div_eq_zero_iff.mp this).resolve_right hπk1)
  have hb₀_ne0:b₀≠0:=fun h=>hb1 (by
   have:=congr_arg Subtype.val h;exact(div_eq_zero_iff.mp this).resolve_right hπk1)
  have ha₀1:a₀.1≠0:=fun h=>ha₀_ne0 (Subtype.ext h)
  have hb₀1:b₀.1≠0:=fun h=>hb₀_ne0 (Subtype.ext h)
  have hf_a₀b₀:f=a₀.1/b₀.1:=by
   change f=(a.1/(π^k).1)/(b.1.1/(π^k).1)
   rw[div_div_div_cancel_right₀ hπk1,hf_ab]
  have ha₀C₀:S.ordVal C₀ a₀.1=0:=by
   unfold SmoothProjSurface.ordVal
   change dvrOrd C₀.1 (a.1/(π^k).1)=0
   rw[dvrOrd_div C₀.1 ha1 hπk1]
   have h1:=hord_πk C₀ hP;rw[ite_eq_left rfl] at h1
   unfold SmoothProjSurface.ordVal at h1 hk_eq;omega
  have hb₀C₀:S.ordVal C₀ b₀.1=0:=by
   unfold SmoothProjSurface.ordVal
   change dvrOrd C₀.1 (b.1.1/(π^k).1)=0
   rw[dvrOrd_div C₀.1 hb1 hπk1]
   have h1:=hord_πk C₀ hP;rw[ite_eq_left rfl] at h1
   unfold SmoothProjSurface.ordVal at h1 hord_eq hk_eq;omega

  let T_ab:Finset S.toProjModel.PrimeDiv:=
   suppF ∪ (S.principalDiv a₀.1).support ∪ (S.principalDiv b₀.1).support
  have hT_a:∀D,P.onDiv D→ S.ordVal D a₀.1≠0→D∈T_ab:=fun D _ h=>
   Finset.mem_union_left _ (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by rwa[S.principalDiv_apply ha₀1])))
  have hT_b:∀D,P.onDiv D→ S.ordVal D b₀.1≠0→D∈T_ab:=fun D _ h=>
   Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by rwa[S.principalDiv_apply hb₀1]))
  have hLHS_a:=localInterLength_eq_sum_ordVal S P C₀ hP ha₀_ne0 ha₀C₀ T_ab hT_a
  have hLHS_b:=localInterLength_eq_sum_ordVal S P C₀ hP hb₀_ne0 hb₀C₀ T_ab hT_b
  have hRHS_a:=(hlocal_eq_places P hP).2 a₀ ha₀_ne0 ha₀C₀ F_P hFP
  have hRHS_b:=(hlocal_eq_places P hP).2 b₀ hb₀_ne0 hb₀C₀ F_P hFP
  have hfbar_div:fbar=IsLocalRing.residue C₀.1 ⟨a₀.1,hP a₀.2⟩/IsLocalRing.residue C₀.1 ⟨b₀.1,hP b₀.2⟩:=by
   have hb_res0:IsLocalRing.residue C₀.1 ⟨b₀.1,hP b₀.2⟩≠0:=fun h0=>by
    have hpos:0<S.ordVal C₀ b₀.1:=(dvrOrd_pos_iff C₀.1 hb₀1).mpr ⟨hP b₀.2,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
    omega
   rw[eq_div_iff hb_res0, ←map_mul]
   congr 1;apply Subtype.ext
   change f*b₀.1=a₀.1;rw[hf_a₀b₀,div_mul_cancel₀ _ hb₀1]
  have ha_res0:IsLocalRing.residue C₀.1 ⟨a₀.1,hP a₀.2⟩≠0:=fun h0=>by
   have hpos:0<S.ordVal C₀ a₀.1:=(dvrOrd_pos_iff C₀.1 ha₀1).mpr ⟨hP a₀.2,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
   omega
  have hb_res0:IsLocalRing.residue C₀.1 ⟨b₀.1,hP b₀.2⟩≠0:=fun h0=>by
   have hpos:0<S.ordVal C₀ b₀.1:=(dvrOrd_pos_iff C₀.1 hb₀1).mpr ⟨hP b₀.2,Ideal.Quotient.eq_zero_iff_mem.mp h0⟩
   omega
  have hsub_LHS: ∑D∈suppF,S.ordVal D f*(localInter S P D C₀:ℤ) =
    ∑D∈T_ab,S.ordVal D a₀.1*(localInter S P D C₀:ℤ) -
    ∑D∈T_ab,S.ordVal D b₀.1*(localInter S P D C₀:ℤ):=by
   rw[←Finset.sum_sub_distrib]
   have hsub_supp:suppF⊆T_ab:=Finset.subset_union_left.trans Finset.subset_union_left
   rw[←Finset.sum_subset hsub_supp]
   · refine Finset.sum_congr rfl fun D _=> ?_
     have hord_div:S.ordVal D f=S.ordVal D a₀.1-S.ordVal D b₀.1:=by
      unfold SmoothProjSurface.ordVal;rw[hf_a₀b₀,dvrOrd_div D.1 ha₀1 hb₀1]
     rw[hord_div];ring
   · intro D _ hnot
     have h0:S.ordVal D f=0:=by
      have:=Finsupp.notMem_support_iff.mp hnot;rwa[S.principalDiv_apply hf0] at this
     have hord_div:S.ordVal D f=S.ordVal D a₀.1-S.ordVal D b₀.1:=by
      unfold SmoothProjSurface.ordVal;rw[hf_a₀b₀,dvrOrd_div D.1 ha₀1 hb₀1]
     have heq:S.ordVal D a₀.1=S.ordVal D b₀.1:=by omega
     rw[heq,sub_self]
  rw[hsub_LHS, ←hLHS_a, ←hLHS_b,hRHS_a,hRHS_b, ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _=> ?_
  rw[hfbar_div,CurveRR7000.Place.ord_div C L v ha_res0 hb_res0]

 have hLHS_global: ∑D∈suppF,S.ordVal D f*(primeInterDistinct S D C₀:ℤ) =
   ∑P∈P_all, ∑D∈suppF,S.ordVal D f*(localInter S P D C₀:ℤ):=by
  rw[Finset.sum_comm]
  refine Finset.sum_congr rfl fun D hD=> ?_
  have hDC:D≠C₀:=fun h=>hC₀_not_suppF (h ▸ hD)
  rw[←Finset.mul_sum, ←Nat.cast_sum]
  congr 1;congr 1
  refine primeInterDistinct_eq_sum_of_subset S hDC P_all fun P hPD hPC=> ?_
  refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_,hPC⟩
  refine Finset.mem_biUnion.mpr ⟨D,hD, ?_⟩
  rw[dite_eq_right_of_eq_false (eq_false hDC)]
  exact(finite_common_closedPt S hDC).mem_toFinset.mpr ⟨hPD,hPC⟩

 let F_of:S.toProjModel.ClosedPt→Finset (CurveRR7000.Place C L):=fun P=>
  if hP:P.onDiv C₀ then ((hlocal_eq_places P hP).1).toFinset else ∅
 have hF_spec:∀P∈P_all, ∀v,centerOf v=P↔v∈F_of P:=by
  intro P hP_mem v
  have hP:P.onDiv C₀:=(Finset.mem_filter.mp hP_mem).2
  simp only[F_of,dite_eq_left_of_eq_true (eq_true hP),Set.Finite.mem_toFinset];rfl
 have hRHS_global: ∑P∈P_all, ∑v∈F_of P,CurveRR7000.Place.ord C L v fbar =
   CurveRR7000.Divisor.deg C L (CurveRR7000.principalDiv C L fbar):=by
  have hdisj:(P_all:Set S.toProjModel.ClosedPt).PairwiseDisjoint F_of:=by
   intro P₁ hP₁ P₂ hP₂ hne
   change Disjoint (F_of P₁) (F_of P₂)
   rw[Finset.disjoint_left]
   intro v hv₁ hv₂
   exact hne (((hF_spec P₁ hP₁ v).mpr hv₁).symm.trans ((hF_spec P₂ hP₂ v).mpr hv₂))
  rw[←Finset.sum_biUnion hdisj]
  unfold CurveRR7000.Divisor.deg
  rw[Finsupp.sum]
  have hsupp_sub:(CurveRR7000.principalDiv C L fbar).support⊆P_all.biUnion F_of:=by
   intro v hv
   have hc_on:(centerOf v).onDiv C₀:=(hcenter_spec v).1
   have hc_mem:centerOf v∈P_all:=
    Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem centerOf hv),hc_on⟩
   exact Finset.mem_biUnion.mpr ⟨centerOf v,hc_mem,(hF_spec (centerOf v) hc_mem v).mp rfl⟩
  symm
  rw[←Finset.sum_subset hsupp_sub]
  · refine Finset.sum_congr rfl fun v _=> ?_
    rw[CurveRR7000.principalDiv_apply C L hfbar0,CurveRR7000.Place.deg_eq_one_of_isAlgClosed C L v]
    simp
  · intro v _ hnot
    have h0:=Finsupp.notMem_support_iff.mp hnot
    rw[CurveRR7000.principalDiv_apply C L hfbar0] at h0
    exact h0
 rw[hLHS_global]
 calc ∑P∈P_all, ∑D∈suppF,S.ordVal D f*(localInter S P D C₀:ℤ)
   = ∑P∈P_all, ∑v∈F_of P,CurveRR7000.Place.ord C L v fbar:=
    Finset.sum_congr rfl fun P hP=>hpoint_eq P hP (F_of P) (hF_spec P hP)
  _=CurveRR7000.Divisor.deg C L (CurveRR7000.principalDiv C L fbar):=hRHS_global
  _=0:=CurveRR7000.deg_principalDiv C L hfbar0
lemma exists_ordVal_eq_one(S:SmoothProjSurface C K)(C₀:S.toProjModel.PrimeDiv):
  ∃π:K,π≠0∧S.ordVal C₀ π=1:=by
 obtain⟨P,hP⟩:=C₀.exists_closedPt_onDiv
 exact⟨(localEq S P C₀).1,localEq_val_ne_zero S P C₀,ordVal_localEq_self S P C₀ hP⟩
noncomputable def selfInter(S:SmoothProjSurface C K)(C₀:S.toProjModel.PrimeDiv):ℤ:=
 let π:=(exists_ordVal_eq_one S C₀).choose;
 -(∑D∈(S.principalDiv π).support.erase C₀,S.ordVal D π*(primeInterDistinct S D C₀:ℤ))
theorem ordVal_mul_selfInter_add_sum(S:SmoothProjSurface C K)
  (C₀:S.toProjModel.PrimeDiv){f:K}(hf0:f≠0):
  S.ordVal C₀ f*selfInter S C₀ +
   ∑D∈(S.principalDiv f).support.erase C₀,S.ordVal D f*(primeInterDistinct S D C₀:ℤ)=0:=by
 set π:=(exists_ordVal_eq_one S C₀).choose
 have hπ0:π≠0:=(exists_ordVal_eq_one S C₀).choose_spec.1
 have hπ1:S.ordVal C₀ π=1:=(exists_ordVal_eq_one S C₀).choose_spec.2
 set m:ℤ:=S.ordVal C₀ f
 let g:K:=f*π^(-m)
 have hg0:g≠0:=mul_ne_zero hf0 (zpow_ne_zero (-m) hπ0)
 have hord_zpow:∀(D:S.toProjModel.PrimeDiv) (n:ℤ),
   S.ordVal D (π^n)=n*S.ordVal D π:=by
  intro D n
  induction n using Int.induction_on with
  | zero=>simp[SmoothProjSurface.ordVal,dvrOrd_one]
  | succ k ih=>
   rw[zpow_add_one₀ hπ0,SmoothProjSurface.ordVal,dvrOrd_mul D.1 (zpow_ne_zero k hπ0) hπ0]
   change S.ordVal D (π^(k:ℤ))+S.ordVal D π=_
   rw[ih];ring
  | pred k ih=>
   rw[zpow_sub_one₀ hπ0,SmoothProjSurface.ordVal,
    dvrOrd_mul D.1 (zpow_ne_zero (-k:ℤ) hπ0) (inv_ne_zero hπ0),dvrOrd_inv]
   change S.ordVal D (π^(-k:ℤ)) + -S.ordVal D π=_
   rw[ih];ring
 have hord_g:∀D:S.toProjModel.PrimeDiv,S.ordVal D g=S.ordVal D f-m*S.ordVal D π:=fun D=>by
  have h1:S.ordVal D g=S.ordVal D f+S.ordVal D (π^(-m)):=
   dvrOrd_mul D.1 hf0 (zpow_ne_zero (-m) hπ0)
  rw[h1,hord_zpow D (-m)];ring
 have hgC₀:S.ordVal C₀ g=0:=by rw[hord_g C₀,hπ1];omega
 have h0:=interDistinct_principalDiv_eq_zero S C₀ hg0 hgC₀
 let U:Finset S.toProjModel.PrimeDiv:=
  ((S.principalDiv f).support ∪ (S.principalDiv π).support ∪ (S.principalDiv g).support).erase C₀
 have hsum_g: ∑D∈U,S.ordVal D g*(primeInterDistinct S D C₀:ℤ)=0:=by
  rw[←h0];symm
  refine Finset.sum_subset (fun D hD=>Finset.mem_erase.mpr ⟨fun h=>by
   subst h;exact(Finsupp.mem_support_iff.mp hD) (by rw[S.principalDiv_apply hg0];exact hgC₀),
   Finset.mem_union_right _ hD⟩) fun D hDU hnot=> ?_
  have h0D:=Finsupp.notMem_support_iff.mp hnot
  rw[S.principalDiv_apply hg0] at h0D;rw[h0D,zero_mul]
 have hsum_f: ∑D∈(S.principalDiv f).support.erase C₀,S.ordVal D f*(primeInterDistinct S D C₀:ℤ) =
   ∑D∈U,S.ordVal D f*(primeInterDistinct S D C₀:ℤ):=by
  refine Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_union_left.trans Finset.subset_union_left))
   fun D hDU hnot=> ?_
  have hDC:D≠C₀:=(Finset.mem_erase.mp hDU).1
  have hnot_s:D∉(S.principalDiv f).support:=fun h=>hnot (Finset.mem_erase.mpr ⟨hDC,h⟩)
  have h0D:=Finsupp.notMem_support_iff.mp hnot_s
  rw[S.principalDiv_apply hf0] at h0D;rw[h0D,zero_mul]
 have hsum_π: ∑D∈(S.principalDiv π).support.erase C₀,S.ordVal D π*(primeInterDistinct S D C₀:ℤ) =
   ∑D∈U,S.ordVal D π*(primeInterDistinct S D C₀:ℤ):=by
  refine Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_union_right.trans Finset.subset_union_left))
   fun D hDU hnot=> ?_
  have hDC:D≠C₀:=(Finset.mem_erase.mp hDU).1
  have hnot_s:D∉(S.principalDiv π).support:=fun h=>hnot (Finset.mem_erase.mpr ⟨hDC,h⟩)
  have h0D:=Finsupp.notMem_support_iff.mp hnot_s
  rw[S.principalDiv_apply hπ0] at h0D;rw[h0D,zero_mul]
 have hsplit: ∑D∈U,S.ordVal D g*(primeInterDistinct S D C₀:ℤ) =
   (∑D∈U,S.ordVal D f*(primeInterDistinct S D C₀:ℤ)) -
   m*(∑D∈U,S.ordVal D π*(primeInterDistinct S D C₀:ℤ)):=by
  rw[Finset.mul_sum, ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun D _=>by rw[hord_g D];ring
 rw[hsum_g] at hsplit
 unfold selfInter
 change m*(-(∑D∈(S.principalDiv π).support.erase C₀,S.ordVal D π*(primeInterDistinct S D C₀:ℤ))) +
  ∑D∈(S.principalDiv f).support.erase C₀,S.ordVal D f*(primeInterDistinct S D C₀:ℤ)=0
 rw[hsum_f,hsum_π]
 linarith
noncomputable def primeInter(S:SmoothProjSurface C K)
  (D₁ D₂:S.toProjModel.PrimeDiv):ℤ:=
 if D₁=D₂ then selfInter S D₁ else (primeInterDistinct S D₁ D₂:ℤ)
lemma primeInter_self(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):
  primeInter S D D=selfInter S D:=by simp[primeInter]
lemma primeInter_of_ne(S:SmoothProjSurface C K){D₁ D₂:S.toProjModel.PrimeDiv}(hne:D₁≠D₂):
  primeInter S D₁ D₂=(primeInterDistinct S D₁ D₂:ℤ):=by simp[primeInter,hne]
lemma primeInter_comm(S:SmoothProjSurface C K)(D₁ D₂:S.toProjModel.PrimeDiv):
  primeInter S D₁ D₂=primeInter S D₂ D₁:=by
 by_cases h:D₁=D₂
 · subst h;rfl
 · rw[primeInter_of_ne S h,primeInter_of_ne S (Ne.symm h),primeInterDistinct_comm]
lemma primeInter_nonneg_of_ne(S:SmoothProjSurface C K)
  {D₁ D₂:S.toProjModel.PrimeDiv}(hne:D₁≠D₂):
  0≤primeInter S D₁ D₂:=by
 rw[primeInter_of_ne S hne];exact Nat.cast_nonneg _
noncomputable def inter(S:SmoothProjSurface C K):S.Div →ₗ[ℤ] S.Div →ₗ[ℤ] ℤ:=
 Finsupp.lsum ℤ fun D₁=>
  LinearMap.toSpanSingleton ℤ (S.Div →ₗ[ℤ] ℤ)
   (Finsupp.lsum ℤ fun D₂=>LinearMap.toSpanSingleton ℤ ℤ (primeInter S D₁ D₂))
lemma inter_single_single(S:SmoothProjSurface C K)
  (D₁ D₂:S.toProjModel.PrimeDiv)(n₁ n₂:ℤ):
  inter S (Finsupp.single D₁ n₁) (Finsupp.single D₂ n₂)=n₁*n₂*primeInter S D₁ D₂:=by
 simp only[inter,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply,LinearMap.smul_apply,
  smul_eq_mul]
 ring
lemma inter_single_one_right(S:SmoothProjSurface C K)(E:S.Div)(C₀:S.toProjModel.PrimeDiv):
  inter S E (Finsupp.single C₀ 1)=E.sum fun D n=>n*primeInter S D C₀:=by
 induction E using Finsupp.induction_linear with
 | zero=>simp
 | add E₁ E₂ h₁ h₂=>
  rw[map_add,LinearMap.add_apply,h₁,h₂,
   Finsupp.sum_add_index' (fun _=>zero_mul _) (fun _ _ _=>add_mul _ _ _)]
 | single D n=>
  rw[inter_single_single,mul_one,Finsupp.sum_single_index (zero_mul _)]
lemma inter_comm(S:SmoothProjSurface C K)(E₁ E₂:S.Div):
  inter S E₁ E₂=inter S E₂ E₁:=by
 induction E₁ using Finsupp.induction_linear with
 | zero=>simp
 | add A₁ A₂ h₁ h₂=>simp[map_add,h₁,h₂]
 | single D₁ n₁=>
  induction E₂ using Finsupp.induction_linear with
  | zero=>simp
  | add B₁ B₂ h₁ h₂=>simp[map_add,h₁,h₂]
  | single D₂ n₂=>
   rw[inter_single_single,inter_single_single,primeInter_comm];ring
theorem inter_principalDiv_left(S:SmoothProjSurface C K)(f:K)(E:S.Div):
  inter S (S.principalDiv f) E=0:=by
 by_cases hf0:f=0
 · subst hf0;simp[SmoothProjSurface.principalDiv_zero]
 induction E using Finsupp.induction_linear with
 | zero=>simp
 | add E₁ E₂ h₁ h₂=>rw[map_add,h₁,h₂,add_zero]
 | single C₀ n=>
  rw[show Finsupp.single C₀ n=n•Finsupp.single C₀ 1 by rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_smul,smul_eq_mul]
  suffices h1:inter S (S.principalDiv f) (Finsupp.single C₀ 1)=0 by rw[h1,mul_zero]
  rw[inter_single_one_right,Finsupp.sum]
  have hsum_eq: ∑D∈(S.principalDiv f).support,(S.principalDiv f D)*primeInter S D C₀ =
    S.ordVal C₀ f*selfInter S C₀ +
    ∑D∈(S.principalDiv f).support.erase C₀,S.ordVal D f*(primeInterDistinct S D C₀:ℤ):=by
   by_cases hmem:C₀∈(S.principalDiv f).support
   · rw[←Finset.add_sum_erase _ _ hmem,S.principalDiv_apply hf0,primeInter_self]
     congr 1
     refine Finset.sum_congr rfl fun D hD=> ?_
     rw[S.principalDiv_apply hf0,primeInter_of_ne S (Finset.mem_erase.mp hD).1]
   · have h0:S.ordVal C₀ f=0:=by
      have:=Finsupp.notMem_support_iff.mp hmem;rwa[S.principalDiv_apply hf0] at this
     rw[h0,zero_mul,zero_add,Finset.erase_eq_of_notMem hmem]
     refine Finset.sum_congr rfl fun D hD=> ?_
     have hne:D≠C₀:=fun h=>hmem (h ▸ hD)
     rw[S.principalDiv_apply hf0,primeInter_of_ne S hne]
  rw[hsum_eq]
  exact ordVal_mul_selfInter_add_sum S C₀ hf0
theorem inter_principalDiv_right(S:SmoothProjSurface C K)(E:S.Div)(f:K):
  inter S E (S.principalDiv f)=0:=by
 rw[inter_comm];exact inter_principalDiv_left S f E
theorem inter_poleDiv_single_eq_curve_poleDeg(S:SmoothProjSurface C K)
  (C₀:S.toProjModel.PrimeDiv)
  {f:K}(hf0:f≠0)(hfC₀:S.ordVal C₀ f=0)
  (hnoBase:∀P:S.toProjModel.ClosedPt,f∈P.1∨f⁻¹∈P.1)
  [Algebra (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [Algebra C[X] (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C[X] (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C C[X] (IsLocalRing.ResidueField C₀.1)]
  [Algebra (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower (CurveRR7000.InftyRing C) (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [IsScalarTower C (CurveRR7000.InftyRing C) (IsLocalRing.ResidueField C₀.1)]
  [FiniteDimensional (RatFunc C) (IsLocalRing.ResidueField C₀.1)]
  [Algebra.IsSeparable (RatFunc C) (IsLocalRing.ResidueField C₀.1)]:
  let L:=IsLocalRing.ResidueField C₀.1
  let fbar:L:=IsLocalRing.residue C₀.1
   ⟨f,(dvrOrd_nonneg_iff C₀.1 hf0).mp (by unfold SmoothProjSurface.ordVal at hfC₀;omega)⟩
  ∑D∈(S.principalDiv f).support,max 0 (-S.ordVal D f)*primeInter S D C₀ =
   ∑v∈(CurveRR7000.principalDiv C L fbar).support,
    max 0 (-CurveRR7000.Place.ord C L v fbar):=by
 classical
 let L:=IsLocalRing.ResidueField C₀.1
 have hf_in_C₀:f∈C₀.1:=(dvrOrd_nonneg_iff C₀.1 hf0).mp (by unfold SmoothProjSurface.ordVal at hfC₀;omega)
 have hf_unit_C₀:IsUnit (⟨f,hf_in_C₀⟩:C₀.1):=((dvrOrd_eq_zero_iff_unit C₀.1 hf0).mp hfC₀).2
 let fbar:L:=IsLocalRing.residue C₀.1 ⟨f,hf_in_C₀⟩
 have hfbar0:fbar≠0:=fun h0=>
  (IsLocalRing.mem_maximalIdeal _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) hf_unit_C₀
 have hex_uniq_center:∀v:CurveRR7000.Place C L, ∃! P:S.toProjModel.ClosedPt,IsCenterOf S C₀ v P:=
  exists_unique_center_of_place S C₀
 let centerOf:CurveRR7000.Place C L→ S.toProjModel.ClosedPt:=fun v=>(hex_uniq_center v).choose
 have hcenter_spec:∀v,IsCenterOf S C₀ v (centerOf v):=fun v=>(hex_uniq_center v).choose_spec.1
 have hcenter_eq:∀v P,IsCenterOf S C₀ v P→centerOf v=P:=fun v P hP=>
  ((hex_uniq_center v).choose_spec.2 P hP).symm
 have hlocal_eq_places:=localInterLength_eq_sum_place_ord S C₀ centerOf hcenter_spec hcenter_eq
 let suppF:Finset S.toProjModel.PrimeDiv:=(S.principalDiv f).support
 let suppP:Finset S.toProjModel.PrimeDiv:=suppF.filter fun D=>S.ordVal D f<0
 let suppV:Finset (CurveRR7000.Place C L):=(CurveRR7000.principalDiv C L fbar).support
 let suppVP:Finset (CurveRR7000.Place C L):=suppV.filter fun v=>CurveRR7000.Place.ord C L v fbar<0
 have hLHS_filter: ∑D∈suppF,max 0 (-S.ordVal D f)*primeInter S D C₀ =
   ∑D∈suppP,(-S.ordVal D f)*(primeInterDistinct S D C₀:ℤ):=by
  rw[Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _=> ?_
  by_cases hneg:S.ordVal D f<0
  · have hne:D≠C₀:=fun h=>by rw[h] at hneg;omega
    rw[ite_eq_left hneg,max_eq_right (by omega),primeInter_of_ne S hne]
  · rw[ite_eq_right hneg,max_eq_left (by omega),zero_mul]
 have hRHS_filter: ∑v∈suppV,max 0 (-CurveRR7000.Place.ord C L v fbar) =
   ∑v∈suppVP, -CurveRR7000.Place.ord C L v fbar:=by
  rw[Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _=> ?_
  by_cases hneg:CurveRR7000.Place.ord C L v fbar<0
  · rw[ite_eq_left hneg,max_eq_right (by omega)]
  · rw[ite_eq_right hneg,max_eq_left (by omega)]
 let P_inter:Finset S.toProjModel.ClosedPt:=
  suppP.biUnion fun D=>if h:D=C₀ then ∅ else (finite_common_closedPt S h).toFinset
 let P_places:Finset S.toProjModel.ClosedPt:=suppVP.image centerOf
 let P_pole:Finset S.toProjModel.ClosedPt:=
  (P_inter ∪ P_places).filter fun P=>P.onDiv C₀∧f∉P.1
 let F_of:S.toProjModel.ClosedPt→Finset (CurveRR7000.Place C L):=fun P=>
  if hP:P.onDiv C₀ then ((hlocal_eq_places P hP).1).toFinset else ∅
 have hF_spec:∀P∈P_pole, ∀v,centerOf v=P↔v∈F_of P:=by
  intro P hP_mem v
  have hP:P.onDiv C₀:=(Finset.mem_filter.mp hP_mem).2.1
  simp only[F_of,dite_eq_left_of_eq_true (eq_true hP),Set.Finite.mem_toFinset];rfl
 have hpoint_eq:∀P∈P_pole,
   ∑D∈suppP,(-S.ordVal D f)*(localInter S P D C₀:ℤ) =
    ∑v∈F_of P, -CurveRR7000.Place.ord C L v fbar:=by
  intro P hP_mem
  have hP:P.onDiv C₀:=(Finset.mem_filter.mp hP_mem).2.1
  have hf_notP:f∉P.1:=(Finset.mem_filter.mp hP_mem).2.2
  have hfinv_P:f⁻¹∈P.1:=(hnoBase P).resolve_left hf_notP
  let a:P.1:=⟨f⁻¹,hfinv_P⟩
  have ha0:a≠0:=fun h0=>inv_ne_zero hf0 (congr_arg Subtype.val h0)
  have haC₀:S.ordVal C₀ a.1=0:=by
   change S.ordVal C₀ f⁻¹=0
   unfold SmoothProjSurface.ordVal;rw[dvrOrd_inv C₀.1 f]
   unfold SmoothProjSurface.ordVal at hfC₀;omega
  have hT:∀D:S.toProjModel.PrimeDiv,P.onDiv D→ S.ordVal D a.1≠0→D∈suppP:=by
   intro D hPD hord_ne
   have hnn:0≤S.ordVal D f⁻¹:=(dvrOrd_nonneg_iff D.1 (inv_ne_zero hf0)).mpr (hPD hfinv_P)
   have hinv_eq:S.ordVal D f⁻¹= -S.ordVal D f:=dvrOrd_inv D.1 f
   have hneg:S.ordVal D f<0:=by change S.ordVal D f⁻¹≠0 at hord_ne;omega
   refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_,hneg⟩
   rw[S.principalDiv_apply hf0];omega
  have hLHS:=localInterLength_eq_sum_ordVal S P C₀ hP ha0 haC₀ suppP hT
  have hRHS:=(hlocal_eq_places P hP).2 a ha0 haC₀ (F_of P) (hF_spec P hP_mem)
  have hres_inv:IsLocalRing.residue C₀.1 ⟨a.1,hP a.2⟩=fbar⁻¹:=by
   apply mul_left_cancel₀ hfbar0
   rw[mul_inv_cancel₀ hfbar0, ←map_mul]
   change IsLocalRing.residue C₀.1 (⟨f*f⁻¹,_⟩:C₀.1)=1
   have h1:(⟨f*f⁻¹,C₀.1.mul_mem hf_in_C₀ (hP a.2)⟩:C₀.1)=1:=
    Subtype.ext (mul_inv_cancel₀ hf0)
   rw[h1,map_one]
  have h1: ∑D∈suppP,(-S.ordVal D f)*(localInter S P D C₀:ℤ) =
    ∑D∈suppP,S.ordVal D a.1*(localInter S P D C₀:ℤ):=
   Finset.sum_congr rfl fun D _=>by
    change (-S.ordVal D f)*_=S.ordVal D f⁻¹*_
    unfold SmoothProjSurface.ordVal;rw[dvrOrd_inv D.1 f]
  rw[h1, ←hLHS,hRHS,hres_inv]
  refine Finset.sum_congr rfl fun v _=> ?_
  rw[show fbar⁻¹=(1:L)/fbar by rw[one_div],
   CurveRR7000.Place.ord_div C L v one_ne_zero hfbar0,CurveRR7000.Place.ord_one,zero_sub]
 have hLHS_global: ∑D∈suppP,(-S.ordVal D f)*(primeInterDistinct S D C₀:ℤ) =
   ∑P∈P_pole, ∑D∈suppP,(-S.ordVal D f)*(localInter S P D C₀:ℤ):=by
  rw[Finset.sum_comm]
  refine Finset.sum_congr rfl fun D hD=> ?_
  have hneg:S.ordVal D f<0:=(Finset.mem_filter.mp hD).2
  have hDC:D≠C₀:=fun h=>by rw[h] at hneg;omega
  rw[←Finset.mul_sum, ←Nat.cast_sum]
  congr 1;congr 1
  refine primeInterDistinct_eq_sum_of_subset S hDC P_pole fun P hPD hPC=> ?_
  have hf_notP:f∉P.1:=fun hfP=>by
   have hnn:0≤S.ordVal D f:=(dvrOrd_nonneg_iff D.1 hf0).mpr (hPD hfP)
   omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_,hPC,hf_notP⟩
  refine Finset.mem_biUnion.mpr ⟨D,hD, ?_⟩
  rw[dite_eq_right_of_eq_false (eq_false hDC)]
  exact(finite_common_closedPt S hDC).mem_toFinset.mpr ⟨hPD,hPC⟩
 have hRHS_global: ∑P∈P_pole, ∑v∈F_of P, -CurveRR7000.Place.ord C L v fbar =
   ∑v∈suppVP, -CurveRR7000.Place.ord C L v fbar:=by
  have hdisj:(P_pole:Set S.toProjModel.ClosedPt).PairwiseDisjoint F_of:=by
   intro P₁ hP₁ P₂ hP₂ hne
   change Disjoint (F_of P₁) (F_of P₂)
   rw[Finset.disjoint_left]
   intro v hv₁ hv₂
   exact hne (((hF_spec P₁ hP₁ v).mpr hv₁).symm.trans ((hF_spec P₂ hP₂ v).mpr hv₂))
  rw[←Finset.sum_biUnion hdisj]
  have hbi_eq:P_pole.biUnion F_of=suppVP:=by
   ext v
   simp only[Finset.mem_biUnion]
   constructor
   · rintro ⟨P,hP_mem,hvF⟩
     have hce:centerOf v=P:=(hF_spec P hP_mem v).mpr hvF
     have hP:P.onDiv C₀:=(Finset.mem_filter.mp hP_mem).2.1
     have hf_notP:f∉P.1:=(Finset.mem_filter.mp hP_mem).2.2
     have hfinv_P:f⁻¹∈P.1:=(hnoBase P).resolve_left hf_notP
     have hfinv_m:(⟨f⁻¹,hfinv_P⟩:P.1)∈maximalIdeal P.1:=by
      by_contra hnot
      exact hf_notP (by
       have:=inv_mem_of_notMem_maximalIdeal hfinv_P hnot
       rwa[inv_inv] at this)
     have hcP:IsCenterOf S C₀ v P:=hce ▸ hcenter_spec v
     have hlt1:CurveRR7000.Place.val C L v (IsLocalRing.residue C₀.1 ⟨f⁻¹,hP hfinv_P⟩)<1:=
      hcP.2.2 ⟨f⁻¹,hfinv_P⟩ hfinv_m
     have hres_inv:IsLocalRing.residue C₀.1 ⟨f⁻¹,hP hfinv_P⟩=fbar⁻¹:=by
      apply mul_left_cancel₀ hfbar0
      rw[mul_inv_cancel₀ hfbar0, ←map_mul]
      have h1:(⟨f*f⁻¹,C₀.1.mul_mem hf_in_C₀ (hP hfinv_P)⟩:C₀.1)=1:=
       Subtype.ext (mul_inv_cancel₀ hf0)
      exact(congr_arg (IsLocalRing.residue C₀.1) h1).trans (map_one _)
     rw[hres_inv,map_inv₀] at hlt1
     have hgt1:1<CurveRR7000.Place.val C L v fbar:=
      (inv_lt_one₀ (WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hfbar0))).mp hlt1
     have hneg:CurveRR7000.Place.ord C L v fbar<0:=by
      by_contra hge;push Not at hge
      have hle1:CurveRR7000.Place.val C L v fbar≤1:=by
       have:=(CurveRR7000.Place.val_le_exp_iff C L v hfbar0 0).mpr (by omega)
       simpa using this
      exact not_lt_of_ge hle1 hgt1
     exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by
      rw[CurveRR7000.principalDiv_apply C L hfbar0];omega),hneg⟩
   · intro hv
     have hneg:CurveRR7000.Place.ord C L v fbar<0:=(Finset.mem_filter.mp hv).2
     have hP_on:(centerOf v).onDiv C₀:=(hcenter_spec v).1
     have hf_notP:f∉(centerOf v).1:=fun hfP=>by
      have hle1:CurveRR7000.Place.val C L v fbar≤1:=(hcenter_spec v).2.1 ⟨f,hfP⟩
      have hge0:0≤CurveRR7000.Place.ord C L v fbar:=by
       have:=(CurveRR7000.Place.val_le_exp_iff C L v hfbar0 0).mp (by simpa using hle1)
       omega
      omega
     have hmem:centerOf v∈P_pole:=
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem centerOf hv),hP_on,hf_notP⟩
     exact⟨centerOf v,hmem,(hF_spec (centerOf v) hmem v).mp rfl⟩
  rw[hbi_eq]
 dsimp only
 rw[hLHS_filter,hLHS_global,hRHS_filter, ←hRHS_global]
 exact Finset.sum_congr rfl hpoint_eq
end IntersectionPairingGlobal
section BlowupIntersections
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
lemma strictTransform_ne_excDiv(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt)(D:S.toProjModel.PrimeDiv):
  strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D≠excDiv S P:=by
 intro hEq
 let S':=blowupPoint S P
 let E:=excDiv S P
 have hD_eq:D.1=E.1:=(strictTransform_val S' S (blowupPoint_dominates S P) D).symm.trans
  (congr_arg Subtype.val hEq)
 have hdomPE:=excDiv_dominates_P S P
 have hP_on:P.onDiv D:=show P.1≤D.1 from hD_eq.symm ▸ hdomPE.1
 have hq:=primeDiv_comap_height_one S P D hP_on
 apply hq.2.2.1
 apply le_antisymm (IsLocalRing.le_maximalIdeal hq.1.ne_top)
 intro x hx
 have hxE:=hdomPE.2 x hx
 show(⟨x.1,hP_on x.2⟩:D.1)∈maximalIdeal D.1
 rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff];intro hu
 apply(IsLocalRing.mem_maximalIdeal _).mp hxE
 obtain⟨w,hw⟩:=hu
 refine isUnit_iff_exists_inv.mpr ⟨⟨(w⁻¹:D.1ˣ).1.1,hD_eq ▸ (w⁻¹:D.1ˣ).1.2⟩,Subtype.ext ?_⟩
 exact congr_arg (fun z:D.1=>z.1)
  (show(⟨x.1,hP_on x.2⟩:D.1)*(w⁻¹:D.1ˣ).1=1 by rw[←hw];exact Units.mul_inv w)
omit [IsAlgClosed C] in
lemma exists_primeDiv_of_regular_param(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt){u v:P.1}(hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1)):
  ∃(D_u:S.toProjModel.PrimeDiv) (hPu:P.onDiv D_u),
   (maximalIdeal D_u.1).comap (Subalgebra.inclusion hPu).toRingHom=Ideal.span ({u}:Set P.1):=by
 have⟨hu0,hu_prime,hv_not_u,_,_⟩:=
  IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair (u:=u) (v:=v) hmax
 obtain⟨j,mj,hmj,hPj⟩:=P.2
 have hAj_le_P:S.affineChart j≤P.1:=
  hPj.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime
 have hP_m_comap:(maximalIdeal P.1).comap (Subalgebra.inclusion hAj_le_P).toRingHom=mj:=by
  ext a
  constructor
  · intro ha
    by_contra hnot
    have hau:IsUnit (⟨a.1,hAj_le_P a.2⟩:P.1):=by
     have ha0:a.1≠0:=fun h0=>hnot (by have:a=0:=Subtype.ext h0;rw[this];exact mj.zero_mem)
     have hinv:a.1⁻¹∈P.1:=hPj.symm ▸ ⟨1,a,hnot,by simp[one_div]⟩
     exact isUnit_iff_exists_inv.mpr ⟨⟨a.1⁻¹,hinv⟩,Subtype.ext (mul_inv_cancel₀ ha0)⟩
    exact(IsLocalRing.mem_maximalIdeal _).mp ha hau
  · intro ha
    change (⟨a.1,hAj_le_P a.2⟩:P.1)∈maximalIdeal P.1
    rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    intro hu;obtain⟨w,hw⟩:=hu
    have hwinv:(w⁻¹:P.1ˣ).1.1∈ @locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime:=
     hPj ▸ (w⁻¹:P.1ˣ).1.2
    obtain⟨b,s,hs,hwe⟩:=hwinv
    have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact mj.zero_mem)
    have h1:a.1*(w⁻¹:P.1ˣ).1.1=1:=
     congr_arg (fun z:P.1=>z.1)
      (show(⟨a.1,hAj_le_P a.2⟩:P.1)*(w⁻¹:P.1ˣ).1=1 by rw[←hw];exact Units.mul_inv w)
    have habs:a*b=s:=Subtype.ext (by
     change a.1*b.1=s.1
     have h2:=congr_arg (· * s.1) h1
     rw[one_mul,mul_assoc,hwe,div_mul_cancel₀ _ hs0] at h2
     exact h2)
    exact hs (habs ▸ mj.mul_mem_right b ha)
 let q:Ideal P.1:=Ideal.span ({u}:Set P.1)
 have hq_prime:q.IsPrime:=(Ideal.span_singleton_prime hu0).mpr hu_prime
 have:q.IsPrime:=hq_prime
 have hq_le_m:q≤ maximalIdeal P.1:=IsLocalRing.le_maximalIdeal hq_prime.ne_top
 let qA:Ideal (S.affineChart j):=q.comap (Subalgebra.inclusion hAj_le_P).toRingHom
 have hqA_prime:qA.IsPrime:=Ideal.IsPrime.comap _
 have hqA_le_mj:qA≤ mj:=hP_m_comap ▸ Ideal.comap_mono hq_le_m
 have hqA_ne0:qA≠ ⊥ := by
  have hu_loc:u.1∈ @locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime:=hPj ▸ u.2
  obtain⟨a,s,hs,hue⟩:=hu_loc
  have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact mj.zero_mem)
  have ha_eq:(⟨a.1,hAj_le_P a.2⟩:P.1)=u*⟨s.1,hAj_le_P s.2⟩:=Subtype.ext (by
   change a.1=u.1*s.1;rw[hue,div_mul_cancel₀ _ hs0])
  have ha_qA:a∈qA:=by
   show(⟨a.1,hAj_le_P a.2⟩:P.1)∈q
   rw[ha_eq];exact q.mul_mem_right _ (Ideal.subset_span rfl)
  have ha_ne0:a≠0:=fun h0=>hu0 (Subtype.ext (by
   have h1:a.1=0:=congr_arg Subtype.val h0
   change u.1=0
   rw[hue,h1,zero_div]))
  intro hbot;rw[hbot,Ideal.mem_bot] at ha_qA;exact ha_ne0 ha_qA
 have hqA_nmax:¬ qA.IsMaximal:=by
  intro hqA_max
  have hqA_eq_mj:qA=mj:=hqA_max.eq_of_le hmj.ne_top hqA_le_mj
  have hv_loc:v.1∈ @locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime:=hPj ▸ v.2
  obtain⟨b,t,ht,hve⟩:=hv_loc
  have ht0:t.1≠0:=fun h0=>ht (by have:t=0:=Subtype.ext h0;rw[this];exact mj.zero_mem)
  have hb_eq:(⟨b.1,hAj_le_P b.2⟩:P.1)=v*⟨t.1,hAj_le_P t.2⟩:=Subtype.ext (by
   change b.1=v.1*t.1;rw[hve,div_mul_cancel₀ _ ht0])
  have hb_mj:b∈mj:=by
   rw[←hP_m_comap]
   show(⟨b.1,hAj_le_P b.2⟩:P.1)∈maximalIdeal P.1
   rw[hb_eq];exact(maximalIdeal P.1).mul_mem_right _ (hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hb_q:(⟨b.1,hAj_le_P b.2⟩:P.1)∈q:=show b∈qA from hqA_eq_mj.symm ▸ hb_mj
  rw[hb_eq] at hb_q
  have ht_not_q:(⟨t.1,hAj_le_P t.2⟩:P.1)∉q:=fun htq=>ht (hqA_le_mj htq)
  exact(hq_prime.mem_or_mem hb_q).elim hv_not_u ht_not_q
 let D_u:S.toProjModel.PrimeDiv:=⟨locSubalgebra (S.affineChart j) qA,j,qA,hqA_prime,hqA_ne0,hqA_nmax,rfl⟩
 have hPu:P.onDiv D_u:=by
  change P.1≤locSubalgebra (S.affineChart j) qA
  intro x hx
  obtain⟨a,s,hs,hxe⟩:=hPj ▸ hx
  exact⟨a,s,fun hq=>hs (hqA_le_mj hq),hxe⟩
 refine⟨D_u,hPu, ?_⟩
 ext x
 have hx_loc:x.1∈ @locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime:=hPj ▸ x.2
 obtain⟨a,s,hs,hxe⟩:=hx_loc
 have hs0:s.1≠0:=fun h0=>hs (by have:s=0:=Subtype.ext h0;rw[this];exact mj.zero_mem)
 have hs_not_qA:s∉qA:=fun hq=>hs (hqA_le_mj hq)
 have hx_eq:x=(⟨a.1,hAj_le_P a.2⟩:P.1)*⟨s.1⁻¹,hPj.symm ▸ ⟨1,s,hs,by simp[one_div]⟩⟩:=Subtype.ext (by
  change x.1=a.1*s.1⁻¹;rw[hxe,div_eq_mul_inv])
 have hs_u_P:IsUnit (⟨s.1⁻¹,hPj.symm ▸ ⟨1,s,hs,by simp[one_div]⟩⟩:P.1):=
  isUnit_iff_exists_inv.mpr ⟨⟨s.1,hAj_le_P s.2⟩,Subtype.ext (inv_mul_cancel₀ hs0)⟩
 constructor
 · intro hx_mD
   obtain⟨a',s',ha',hs',hx_eq'⟩:=
    (@mem_maximalIdeal_locSubalgebra_iff C K _ _ _ (S.affineChart j) qA hqA_prime ⟨x.1,hPu x.2⟩).mp hx_mD
   have hs'0:s'.1≠0:=fun h0=>hs' (by have:s'=0:=Subtype.ext h0;rw[this];exact qA.zero_mem)
   have hcross:a*s'=a'*s:=Subtype.ext (by
    change a.1*s'.1=a'.1*s.1
    have h1:a.1/s.1=a'.1/s'.1:=hxe.symm.trans hx_eq'
    exact(div_eq_div_iff hs0 hs'0).mp h1)
   have has'_qA:a*s'∈qA:=hcross ▸ qA.mul_mem_right s ha'
   have ha_qA:a∈qA:=(hqA_prime.mem_or_mem has'_qA).resolve_right hs'
   rw[hx_eq];exact q.mul_mem_right _ ha_qA
 · intro hx_q
   have ha_q:(⟨a.1,hAj_le_P a.2⟩:P.1)∈q:=by
    have hmul:(⟨a.1,hAj_le_P a.2⟩:P.1)=x*⟨s.1,hAj_le_P s.2⟩:=Subtype.ext (by
     change a.1=x.1*s.1;rw[hxe,div_mul_cancel₀ _ hs0])
    rw[hmul];exact q.mul_mem_right _ hx_q
   exact(@mem_maximalIdeal_locSubalgebra_iff C K _ _ _ (S.affineChart j) qA hqA_prime ⟨x.1,hPu x.2⟩).mpr
    ⟨a,s,ha_q,hs_not_qA,hxe⟩
lemma pullbackDiv_single_of_not_onDiv(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt){D:S.toProjModel.PrimeDiv}(hnot:¬ P.onDiv D):
  pullbackDiv (blowupPoint S P) S (Finsupp.single D 1) =
   Finsupp.single (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D) 1:=by
 rw[blowupPoint_pullback_prime S P D,localEq_of_not_onDiv S P D hnot,
  (multAt_eq_zero_iff_isUnit (one_ne_zero:(1:P.1)≠0)).mpr isUnit_one,
  Nat.cast_zero,zero_smul,add_zero]
lemma strictTransform_disjoint_excDiv_of_not_onDiv(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt){D:S.toProjModel.PrimeDiv}(hnot:¬ P.onDiv D)
  (P':(blowupPoint S P).toProjModel.ClosedPt):
  ¬ (P'.onDiv (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D) ∧
    P'.onDiv (excDiv S P)):=by
 rintro ⟨hP'D,hP'E⟩
 have hmap:mapClosedPt (blowupPoint_dominates S P) P'=P:=
  mapClosedPt_eq_of_onDiv_excDiv S P P' hP'E
 have hP_le:P.1≤P'.1:=by
  have h:=mapClosedPt_le (blowupPoint_dominates S P) P'
  rwa[hmap] at h
 have hD_eq:(strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D).1=D.1:=
  strictTransform_val (blowupPoint S P) S (blowupPoint_dominates S P) D
 exact hnot (show P.1≤D.1 from (hP_le.trans hP'D).trans (le_of_eq hD_eq))
omit [IsAlgClosed C] in
lemma ordVal_congr_subalg{S₁ S₂:SmoothProjSurface C K}
  {D₁:S₁.toProjModel.PrimeDiv}{D₂:S₂.toProjModel.PrimeDiv}
  (hD:D₁.1=D₂.1)(f:K):
  S₁.ordVal D₁ f=S₂.ordVal D₂ f:=by
 unfold SmoothProjSurface.ordVal
 have h:∀(R₁ R₂:Subalgebra C K) [IsDiscreteValuationRing R₁] [IsFractionRing R₁ K]
   [IsDiscreteValuationRing R₂][IsFractionRing R₂ K],R₁=R₂→dvrOrd R₁ f=dvrOrd R₂ f:=by
  intro R₁ R₂ _ _ _ _ heq;subst heq;rfl
 exact h D₁.1 D₂.1 hD
lemma localInter_congr_subalg{S₁ S₂:SmoothProjSurface C K}
  {P₁:S₁.toProjModel.ClosedPt}{P₂:S₂.toProjModel.ClosedPt}
  {D₁ E₁:S₁.toProjModel.PrimeDiv}{D₂ E₂:S₂.toProjModel.PrimeDiv}
  (hP:P₁.1=P₂.1)(hD:D₁.1=D₂.1)(hE:E₁.1=E₂.1):
  localInter S₁ P₁ D₁ E₁=localInter S₂ P₂ D₂ E₂:=by
 by_cases h1D:P₁.onDiv D₁
 · by_cases h1E:P₁.onDiv E₁
   · have h2D:P₂.onDiv D₂:=show P₂.1≤D₂.1 from hP ▸ hD ▸ h1D
     have h2E:P₂.onDiv E₂:=show P₂.1≤E₂.1 from hP ▸ hE ▸ h1E
     have hlen:∀(R₁ R₂:Subalgebra C K) (hR:R₁=R₂)
       (f₁ g₁:R₁)(f₂ g₂:R₂),
       (Ideal.span ({f₁}:Set R₁)).map (Subalgebra.equivOfEq R₁ R₂ hR).toRingEquiv.toRingHom =
        Ideal.span ({f₂}:Set R₂) →
       (Ideal.span ({g₁}:Set R₁)).map (Subalgebra.equivOfEq R₁ R₂ hR).toRingEquiv.toRingHom =
        Ideal.span ({g₂}:Set R₂) →
       LocalSurface2D7000.localInterLength R₁ f₁ g₁=LocalSurface2D7000.localInterLength R₂ f₂ g₂:=by
      intro R₁ R₂ hR f₁ g₁ f₂ g₂ hf hg
      subst hR
      unfold LocalSurface2D7000.localInterLength
      have hsp:Ideal.span ({f₁,g₁}:Set R₁)=Ideal.span ({f₂,g₂}:Set R₁):=by
       rw[span_pair_eq_sup,span_pair_eq_sup]
       have hf':Ideal.span ({f₁}:Set R₁)=Ideal.span ({f₂}:Set R₁):=by
        simpa using hf
       have hg':Ideal.span ({g₁}:Set R₁)=Ideal.span ({g₂}:Set R₁):=by
        simpa using hg
       rw[hf',hg']
      rw[hsp]
     have hcomap:∀(R₁ R₂ O₁ O₂:Subalgebra C K) [IsLocalRing O₁] [IsLocalRing O₂]
       (hR:R₁=R₂)(hO:O₁= O₂)(h1:R₁≤O₁)(h2:R₂≤O₂),
       ((maximalIdeal O₁).comap (Subalgebra.inclusion h1).toRingHom).map
        (Subalgebra.equivOfEq R₁ R₂ hR).toRingEquiv.toRingHom =
        (maximalIdeal O₂).comap (Subalgebra.inclusion h2).toRingHom:=by
      intro R₁ R₂ O₁ O₂ _ _ hR hO h1 h2
      subst hR;subst hO
      simp
     unfold localInter
     refine hlen P₁.1 P₂.1 hP (localEq S₁ P₁ D₁) (localEq S₁ P₁ E₁)
      (localEq S₂ P₂ D₂) (localEq S₂ P₂ E₂) ?_ ?_
     · rw[←localEq_span_of_onDiv S₁ P₁ D₁ h1D, ←localEq_span_of_onDiv S₂ P₂ D₂ h2D]
       exact hcomap P₁.1 P₂.1 D₁.1 D₂.1 hP hD h1D h2D
     · rw[←localEq_span_of_onDiv S₁ P₁ E₁ h1E, ←localEq_span_of_onDiv S₂ P₂ E₂ h2E]
       exact hcomap P₁.1 P₂.1 E₁.1 E₂.1 hP hE h1E h2E
   · have h2E:¬ P₂.onDiv E₂:=fun h=>h1E (show P₁.1≤E₁.1 from hP.symm ▸ hE.symm ▸ h)
     rw[localInter_eq_zero_of_not_onDiv_right S₁ P₁ D₁ h1E,
      localInter_eq_zero_of_not_onDiv_right S₂ P₂ D₂ h2E]
 · have h2D:¬ P₂.onDiv D₂:=fun h=>h1D (show P₁.1≤D₁.1 from hP.symm ▸ hD.symm ▸ h)
   rw[localInter_eq_zero_of_not_onDiv_left S₁ P₁ h1D E₁,
    localInter_eq_zero_of_not_onDiv_left S₂ P₂ h2D E₂]
lemma primeInterDistinct_strictTransform_of_not_onDiv(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt){D₁ D₂:S.toProjModel.PrimeDiv}
  (hne:D₁≠D₂)(hnot:¬ P.onDiv D₂):
  let S':=blowupPoint S P
  let Ds:=strictTransform S' S (blowupPoint_dominates S P)
  primeInterDistinct S' (Ds D₁) (Ds D₂)=primeInterDistinct S D₁ D₂:=by
 dsimp only
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 let Ds:=strictTransform S' S hdom
 have hne':Ds D₁≠Ds D₂:=fun h=>hne (strictTransform_injective S' S hdom h)
 rw[primeInterDistinct_of_ne S' hne',primeInterDistinct_of_ne S hne]
 refine Finset.sum_bij (fun Q' _=>mapClosedPt hdom Q') ?_ ?_ ?_ ?_
 · intro Q' hQ'
   obtain⟨hQ'1,hQ'2⟩:=(finite_common_closedPt S' hne').mem_toFinset.mp hQ'
   have hle:=mapClosedPt_le hdom Q'
   have hD1:(Ds D₁).1=D₁.1:=strictTransform_val S' S hdom D₁
   have hD2:(Ds D₂).1=D₂.1:=strictTransform_val S' S hdom D₂
   exact(finite_common_closedPt S hne).mem_toFinset.mpr
    ⟨show(mapClosedPt hdom Q').1≤D₁.1 from (hle.trans hQ'1).trans (le_of_eq hD1),
    show(mapClosedPt hdom Q').1≤D₂.1 from (hle.trans hQ'2).trans (le_of_eq hD2)⟩
 · intro Q₁' hQ₁' Q₂' hQ₂' hmap_eq
   obtain⟨_,hQ₁'2⟩:=(finite_common_closedPt S' hne').mem_toFinset.mp hQ₁'
   have hQ₁_on2:(mapClosedPt hdom Q₁').onDiv D₂:=
    show(mapClosedPt hdom Q₁').1≤D₂.1 from
     ((mapClosedPt_le hdom Q₁').trans hQ₁'2).trans (le_of_eq (strictTransform_val S' S hdom D₂))
   have hQ₁_neP:mapClosedPt hdom Q₁'≠P:=fun h=>hnot (h ▸ hQ₁_on2)
   have h1:=(blowupPoint_iso_off_pt S P (mapClosedPt hdom Q₁') hQ₁_neP).1 Q₁' (mapClosedPt_le hdom Q₁')
   have h2:=(blowupPoint_iso_off_pt S P (mapClosedPt hdom Q₁') hQ₁_neP).1 Q₂' (by
    have h:=mapClosedPt_le hdom Q₂';rwa[←hmap_eq] at h)
   exact Subtype.ext (h1.trans h2.symm)
 · intro Q hQ
   obtain⟨hQ1,hQ2⟩:=(finite_common_closedPt S hne).mem_toFinset.mp hQ
   have hQP:Q≠P:=fun h=>hnot (h ▸ hQ2)
   obtain⟨Q',hQ'_eq⟩:=(blowupPoint_iso_off_pt S P Q hQP).2
   have hD1:(Ds D₁).1=D₁.1:=strictTransform_val S' S hdom D₁
   have hD2:(Ds D₂).1=D₂.1:=strictTransform_val S' S hdom D₂
   refine⟨Q',(finite_common_closedPt S' hne').mem_toFinset.mpr
    ⟨show Q'.1≤(Ds D₁).1 from ((le_of_eq hQ'_eq).trans hQ1).trans (le_of_eq hD1.symm),
    show Q'.1≤(Ds D₂).1 from ((le_of_eq hQ'_eq).trans hQ2).trans (le_of_eq hD2.symm)⟩,
    mapClosedPt_eq_of_le hdom (le_of_eq hQ'_eq.symm)⟩
 · intro Q' hQ'
   obtain⟨_,hQ'2⟩:=(finite_common_closedPt S' hne').mem_toFinset.mp hQ'
   have hQ_on2:(mapClosedPt hdom Q').onDiv D₂:=
    show(mapClosedPt hdom Q').1≤D₂.1 from
     ((mapClosedPt_le hdom Q').trans hQ'2).trans (le_of_eq (strictTransform_val S' S hdom D₂))
   have hQP:mapClosedPt hdom Q'≠P:=fun h=>hnot (h ▸ hQ_on2)
   have hEq:=(blowupPoint_iso_off_pt S P (mapClosedPt hdom Q') hQP).1 Q' (mapClosedPt_le hdom Q')
   exact localInter_congr_subalg hEq (strictTransform_val S' S hdom D₁) (strictTransform_val S' S hdom D₂)
theorem inter_pullback_excDiv(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt)(E:S.Div):
  inter (blowupPoint S P) (pullbackDiv (blowupPoint S P) S E) (Finsupp.single (excDiv S P) 1)=0:=by
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 let exc:=excDiv S P
 induction E using Finsupp.induction_linear with
 | zero=>simp
 | add E₁ E₂ h₁ h₂=>rw[map_add,map_add,LinearMap.add_apply,h₁,h₂,add_zero]
 | single D n=>
  rw[show Finsupp.single D n=n•Finsupp.single D 1 by rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  suffices h1:inter S' (pullbackDiv S' S (Finsupp.single D 1)) (Finsupp.single exc 1)=0 by
   rw[h1,mul_zero]

  let f:K:=(localEq S P D).1
  have hf0:f≠0:=localEq_val_ne_zero S P D
  let D_mov:S.Div:=Finsupp.single D 1-S.principalDiv f
  have hmov_eq:inter S' (pullbackDiv S' S (Finsupp.single D 1)) (Finsupp.single exc 1) =
    inter S' (pullbackDiv S' S D_mov) (Finsupp.single exc 1):=by
   dsimp only[D_mov]
   rw[map_sub,map_sub,LinearMap.sub_apply,pullbackDiv_principalDiv S' S f,
    inter_principalDiv_left S' f,sub_zero]
  rw[hmov_eq]
  have hnot_supp:∀C₀∈D_mov.support, ¬ P.onDiv C₀:=by
   intro C₀ hC₀ hPC₀
   apply Finsupp.mem_support_iff.mp hC₀
   dsimp only[D_mov]
   rw[Finsupp.sub_apply,S.principalDiv_apply hf0]
   by_cases hCD:C₀=D
   · subst hCD;rw[Finsupp.single_eq_same,ordVal_localEq_self S P C₀ hPC₀,sub_self]
   · rw[Finsupp.single_eq_of_ne hCD,ordVal_localEq_ne S P hPC₀ (Ne.symm hCD),sub_self]
  have hsum:D_mov= ∑C₀∈D_mov.support,Finsupp.single C₀ (D_mov C₀):=(Finsupp.sum_single D_mov).symm
  conv_lhs=>rw[hsum]
  rw[map_sum,map_sum,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun C₀ hC₀=> ?_
  have hnot:=hnot_supp C₀ hC₀
  rw[show Finsupp.single C₀ (D_mov C₀)=(D_mov C₀)•Finsupp.single C₀ 1 by
    rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,
   pullbackDiv_single_of_not_onDiv S P hnot,inter_single_single,one_mul,one_mul,
   primeInter_of_ne S' (strictTransform_ne_excDiv S P C₀)]
  have hzero:primeInterDistinct S' (strictTransform S' S hdom C₀) exc =
    ∑P'∈(∅ : Finset S'.toProjModel.ClosedPt),
     localInter S' P' (strictTransform S' S hdom C₀) exc:=
   primeInterDistinct_eq_sum_of_subset S' (strictTransform_ne_excDiv S P C₀) ∅
    fun P' h1 h2=>absurd ⟨h1,h2⟩ (strictTransform_disjoint_excDiv_of_not_onDiv S P hnot P')
  rw[hzero,Finset.sum_empty,Nat.cast_zero,mul_zero]
theorem inter_excDiv_self(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt):
  inter (blowupPoint S P) (Finsupp.single (excDiv S P) 1) (Finsupp.single (excDiv S P) 1)= -1:=by
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 let E:=excDiv S P
 obtain⟨u,v,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P.1)
 obtain⟨D_u,hPu,hDu_eq⟩:=exists_primeDiv_of_regular_param S P hmax
 obtain⟨hmult,P₀,hP₀_uniq,hP₀_span⟩:=strictTransform_param_meets_excDiv_unique S P hmax D_u hPu hDu_eq
 let Ds_u:=strictTransform S' S hdom D_u
 have hDs_E:inter S' (Finsupp.single Ds_u 1) (Finsupp.single E 1)=1:=by
  rw[inter_single_single,one_mul,one_mul,primeInter_of_ne S' (strictTransform_ne_excDiv S P D_u)]
  have hsum:primeInterDistinct S' Ds_u E =
    ∑Q'∈({P₀}:Finset S'.toProjModel.ClosedPt),localInter S' Q' Ds_u E:=
   primeInterDistinct_eq_sum_of_subset S' (strictTransform_ne_excDiv S P D_u) {P₀}
    fun Q' h1 h2=>Finset.mem_singleton.mpr ((hP₀_uniq Q').mp ⟨h1,h2⟩)
  rw[hsum,Finset.sum_singleton,localInter_eq_one_of_span_maximalIdeal S' P₀ hP₀_span]
  rfl
 have h0:=inter_pullback_excDiv S P (Finsupp.single D_u 1)
 rw[blowupPoint_pullback_prime S P D_u,hmult,Nat.cast_one,one_smul,map_add,LinearMap.add_apply,
  hDs_E] at h0
 linarith
theorem inter_strictTransform_excDiv(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt)(D:S.toProjModel.PrimeDiv):
  inter (blowupPoint S P)
   (Finsupp.single (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D) 1)
   (Finsupp.single (excDiv S P) 1)=(multAt P.1 (localEq S P D):ℤ):=by
 have h0:=inter_pullback_excDiv S P (Finsupp.single D 1)
 rw[blowupPoint_pullback_prime S P D,map_add,map_smul,LinearMap.add_apply,
  LinearMap.smul_apply,smul_eq_mul,inter_excDiv_self S P] at h0
 linarith
lemma exists_strictTransform_preimage_of_ne_excDiv(S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt){C':(blowupPoint S P).toProjModel.PrimeDiv}
  (hC'E:C'≠excDiv S P):
  ∃D:S.toProjModel.PrimeDiv,
   strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D=C':=by
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 rcases S.toProjModel.exists_unique_center_of_dvr C'.1 with ⟨Q,hdomQ⟩ | ⟨D,hdomD⟩
 · exact absurd (excDiv_unique_contracted S P C' Q hdomQ).2 hC'E
 · refine⟨D,Subtype.ext ?_⟩
   rw[strictTransform_val S' S hdom D]
   apply le_antisymm hdomD.1
   intro x hx
   by_cases hx0:x=0
   · rw[hx0];exact D.1.zero_mem
   · by_contra hnot
     have hinv:x⁻¹∈D.1:=(dvrValuationSubring D.1).mem_or_inv_mem x |>.resolve_left hnot
     have hinv_m:(⟨x⁻¹,hinv⟩:D.1)∈maximalIdeal D.1:=by
      rw[IsLocalRing.mem_maximalIdeal,mem_nonunits_iff];intro hu;obtain⟨u,hu'⟩:=hu
      have h1:x⁻¹*(u⁻¹:D.1ˣ).1.1=1:=congr_arg (fun z:D.1=>z.1)
       (show(⟨x⁻¹,hinv⟩:D.1)*(u⁻¹:D.1ˣ).1=1 by rw[←hu'];exact Units.mul_inv u)
      have h2:x=(u⁻¹:D.1ˣ).1.1:=by
       apply mul_left_cancel₀ (inv_ne_zero hx0);rw[inv_mul_cancel₀ hx0,h1]
      exact hnot (h2 ▸ (u⁻¹:D.1ˣ).1.2)
     have huC':IsUnit (⟨x⁻¹,hdomD.1 hinv⟩:C'.1):=
      isUnit_iff_exists_inv.mpr ⟨⟨x,hx⟩,Subtype.ext (inv_mul_cancel₀ hx0)⟩
     exact(IsLocalRing.mem_maximalIdeal _).mp (hdomD.2 ⟨x⁻¹,hinv⟩ hinv_m) huC'
theorem inter_pullback(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  (E₁ E₂:S.Div):
  inter (blowupPoint S P) (pullbackDiv (blowupPoint S P) S E₁) (pullbackDiv (blowupPoint S P) S E₂) =
   inter S E₁ E₂:=by
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 let Ds:=strictTransform S' S hdom
 let E:=excDiv S P

 have hprime_not_on:∀(C₁ C₂:S.toProjModel.PrimeDiv), ¬ P.onDiv C₂ →
   inter S' (pullbackDiv S' S (Finsupp.single C₁ 1)) (pullbackDiv S' S (Finsupp.single C₂ 1)) =
    inter S (Finsupp.single C₁ 1) (Finsupp.single C₂ 1):=by
  intro C₁ C₂ hnot2
  rw[pullbackDiv_single_of_not_onDiv S P hnot2,blowupPoint_pullback_prime S P C₁,
   map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
   inter_comm S' (Finsupp.single E 1),
   ←pullbackDiv_single_of_not_onDiv S P hnot2,inter_pullback_excDiv S P,mul_zero,add_zero,
   pullbackDiv_single_of_not_onDiv S P hnot2]
  by_cases h12:C₁=C₂
  · subst h12
    rw[inter_single_single,one_mul,one_mul,inter_single_single,one_mul,one_mul,
     primeInter_self,primeInter_self]

    obtain⟨π,hπ0,hπ1⟩:=exists_ordVal_eq_one S C₁
    have hπ1':S'.ordVal (Ds C₁) π=1:=
     (ordVal_congr_subalg (strictTransform_val S' S hdom C₁) π).trans hπ1
    have hS:=ordVal_mul_selfInter_add_sum S C₁ hπ0
    have hS':=ordVal_mul_selfInter_add_sum S' (Ds C₁) hπ0
    rw[hπ1,one_mul] at hS
    rw[hπ1',one_mul] at hS'
    suffices hsums:
      ∑C'∈(S'.principalDiv π).support.erase (Ds C₁),S'.ordVal C' π*(primeInterDistinct S' C' (Ds C₁):ℤ) =
      ∑D∈(S.principalDiv π).support.erase C₁,S.ordVal D π*(primeInterDistinct S D C₁:ℤ) by
     linarith
    have hpre_of_nz:∀C':S'.toProjModel.PrimeDiv,
      S'.ordVal C' π*(primeInterDistinct S' C' (Ds C₁):ℤ)≠0→ ∃D,Ds D=C':=by
     intro C' hnz
     have hC'E:C'≠E:=by
      intro heq;subst heq;apply hnz
      have hzero:primeInterDistinct S' E (Ds C₁)=0:=by
       rw[primeInterDistinct_comm]
       have h0:primeInterDistinct S' (Ds C₁) E =
         ∑Q'∈(∅ : Finset S'.toProjModel.ClosedPt),localInter S' Q' (Ds C₁) E:=
        primeInterDistinct_eq_sum_of_subset S' (strictTransform_ne_excDiv S P C₁) ∅
         fun Q' h1 h2=>absurd ⟨h1,h2⟩ (strictTransform_disjoint_excDiv_of_not_onDiv S P hnot2 Q')
       rw[h0,Finset.sum_empty]
      rw[hzero,Nat.cast_zero,mul_zero]
     exact exists_strictTransform_preimage_of_ne_excDiv S P hC'E
    refine Finset.sum_bij_ne_zero (fun C' _ _=>
     if h:∃D:S.toProjModel.PrimeDiv,Ds D=C' then h.choose else C₁) ?_ ?_ ?_ ?_
    · intro C' hC' hnz
      have hex:=hpre_of_nz C' hnz
      rw[dite_eq_left_of_eq_true (eq_true hex)]
      set D:=hex.choose
      have hDsD:Ds D=C':=hex.choose_spec
      refine Finset.mem_erase.mpr ⟨fun hEq=>(Finset.mem_erase.mp hC').1 (hDsD.symm.trans (by rw[hEq])), ?_⟩
      rw[Finsupp.mem_support_iff,S.principalDiv_apply hπ0]
      rw[ordVal_congr_subalg ((strictTransform_val S' S hdom D).symm.trans (congr_arg Subtype.val hDsD))]
      have hmem:=(Finset.mem_erase.mp hC').2
      rw[Finsupp.mem_support_iff,S'.principalDiv_apply hπ0] at hmem
      exact hmem
    · intro C₁' _ hnz₁ C₂' _ hnz₂ hEq
      have hex₁:=hpre_of_nz C₁' hnz₁
      have hex₂:=hpre_of_nz C₂' hnz₂
      rw[dite_eq_left_of_eq_true (eq_true hex₁),dite_eq_left_of_eq_true (eq_true hex₂)] at hEq
      rw[←hex₁.choose_spec, ←hex₂.choose_spec,hEq]
    · intro D hD hnz
      have hDC₁:D≠C₁:=(Finset.mem_erase.mp hD).1
      have hD_supp:D∈(S.principalDiv π).support:=(Finset.mem_erase.mp hD).2
      have hord_eq:S'.ordVal (Ds D) π=S.ordVal D π:=
       ordVal_congr_subalg (strictTransform_val S' S hdom D) π
      have hint_eq:primeInterDistinct S' (Ds D) (Ds C₁)=primeInterDistinct S D C₁:=
       primeInterDistinct_strictTransform_of_not_onDiv S P hDC₁ hnot2
      have hex:∃D',Ds D'=Ds D:=⟨D,rfl⟩
      have hmem_supp:Ds D∈(S'.principalDiv π).support:=by
       rw[Finsupp.mem_support_iff,S'.principalDiv_apply hπ0,hord_eq]
       have h:=Finsupp.mem_support_iff.mp hD_supp
       rwa[S.principalDiv_apply hπ0] at h
      refine⟨Ds D,Finset.mem_erase.mpr ⟨fun h=>hDC₁ (strictTransform_injective S' S hdom h),hmem_supp⟩,
       by rw[hord_eq,hint_eq];exact hnz, ?_⟩
      rw[dite_eq_left_of_eq_true (eq_true hex)]
      exact strictTransform_injective S' S hdom hex.choose_spec
    · intro C' hC' hnz
      have hex:=hpre_of_nz C' hnz
      rw[dite_eq_left_of_eq_true (eq_true hex)]
      set D:=hex.choose
      have hDsD:Ds D=C':=hex.choose_spec
      have hDC₁:D≠C₁:=fun h=>(Finset.mem_erase.mp hC').1 (hDsD.symm.trans (by rw[h]))
      rw[←hDsD,ordVal_congr_subalg (strictTransform_val S' S hdom D) π,
       primeInterDistinct_strictTransform_of_not_onDiv S P hDC₁ hnot2]
  · rw[inter_single_single,one_mul,one_mul,inter_single_single,one_mul,one_mul,
     primeInter_of_ne S' (fun h=>h12 (strictTransform_injective S' S hdom h)),
     primeInter_of_ne S h12,
     primeInterDistinct_strictTransform_of_not_onDiv S P h12 hnot2]

 induction E₁ using Finsupp.induction_linear with
 | zero=>simp
 | add A₁ A₂ h₁ h₂=>simp[map_add,h₁,h₂]
 | single C₁ n₁=>
  induction E₂ using Finsupp.induction_linear with
  | zero=>simp
  | add B₁ B₂ h₁ h₂=>simp[map_add,h₁,h₂]
  | single C₂ n₂=>
   rw[show Finsupp.single C₁ n₁=n₁•Finsupp.single C₁ 1 by rw[Finsupp.smul_single,smul_eq_mul,mul_one],
    show Finsupp.single C₂ n₂=n₂•Finsupp.single C₂ 1 by rw[Finsupp.smul_single,smul_eq_mul,mul_one]]
   simp only[map_smul,LinearMap.smul_apply,smul_eq_mul]
   congr 1;congr 1
   let f:K:=(localEq S P C₂).1
   have hf0:f≠0:=localEq_val_ne_zero S P C₂
   let C₂_mov:S.Div:=Finsupp.single C₂ 1-S.principalDiv f
   have hLHS:inter S' (pullbackDiv S' S (Finsupp.single C₁ 1)) (pullbackDiv S' S (Finsupp.single C₂ 1)) =
     inter S' (pullbackDiv S' S (Finsupp.single C₁ 1)) (pullbackDiv S' S C₂_mov):=by
    dsimp only[C₂_mov]
    rw[map_sub,map_sub,pullbackDiv_principalDiv S' S f,inter_principalDiv_right S' _ f,sub_zero]
   have hRHS:inter S (Finsupp.single C₁ 1) (Finsupp.single C₂ 1) =
     inter S (Finsupp.single C₁ 1) C₂_mov:=by
    dsimp only[C₂_mov]
    rw[map_sub,inter_principalDiv_right S _ f,sub_zero]
   rw[hLHS,hRHS]
   have hnot_supp:∀D∈C₂_mov.support, ¬ P.onDiv D:=by
    intro D hD hPD
    apply Finsupp.mem_support_iff.mp hD
    dsimp only[C₂_mov]
    rw[Finsupp.sub_apply,S.principalDiv_apply hf0]
    by_cases hDC:D=C₂
    · subst hDC;rw[Finsupp.single_eq_same,ordVal_localEq_self S P D hPD,sub_self]
    · rw[Finsupp.single_eq_of_ne hDC,ordVal_localEq_ne S P hPD (Ne.symm hDC),sub_self]
   have hsum:C₂_mov= ∑D∈C₂_mov.support,Finsupp.single D (C₂_mov D):=(Finsupp.sum_single C₂_mov).symm
   conv_lhs=>rw[hsum]
   conv_rhs=>rw[hsum]
   rw[map_sum,map_sum,map_sum]
   refine Finset.sum_congr rfl fun D hD=> ?_
   rw[show Finsupp.single D (C₂_mov D)=(C₂_mov D)•Finsupp.single D 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one]]
   simp only[map_smul,smul_eq_mul]
   rw[hprime_not_on C₁ D (hnot_supp D hD)]
theorem inter_strictTransform(S:SmoothProjSurface C K)(P:S.toProjModel.ClosedPt)
  (D₁ D₂:S.toProjModel.PrimeDiv):
  let S':=blowupPoint S P
  let Ds:=strictTransform S' S (blowupPoint_dominates S P)
  inter S' (Finsupp.single (Ds D₁) 1) (Finsupp.single (Ds D₂) 1) =
   inter S (Finsupp.single D₁ 1) (Finsupp.single D₂ 1) -
    (multAt P.1 (localEq S P D₁):ℤ)*(multAt P.1 (localEq S P D₂):ℤ):=by
 dsimp only
 let S':=blowupPoint S P
 let Ds:=strictTransform S' S (blowupPoint_dominates S P)
 let E:=excDiv S P
 let m₁:ℤ:=(multAt P.1 (localEq S P D₁):ℤ)
 let m₂:ℤ:=(multAt P.1 (localEq S P D₂):ℤ)
 have h1:Finsupp.single (Ds D₁) 1=pullbackDiv S' S (Finsupp.single D₁ 1)-m₁•Finsupp.single E 1:=by
  rw[blowupPoint_pullback_prime S P D₁];abel
 have h2:Finsupp.single (Ds D₂) 1=pullbackDiv S' S (Finsupp.single D₂ 1)-m₂•Finsupp.single E 1:=by
  rw[blowupPoint_pullback_prime S P D₂];abel
 rw[h1,h2]
 simp only[map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
 rw[inter_pullback S P,inter_pullback_excDiv S P,inter_comm S' (Finsupp.single E 1),
  inter_pullback_excDiv S P,inter_excDiv_self S P]
 ring
end BlowupIntersections
end SurfaceInter7000
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

namespace SurfaceCanonical7000
set_option autoImplicit false
open LocalSurface2D7000 SurfaceAtlas7000 SurfaceBlowup7000 PointBlowup7000 SurfaceInter7000
open IsLocalRing
open scoped Polynomial
section FieldDerivations
private lemma coeff_sum_monomial{A:Type*} [CommRing A](f:A→ A)(hf0:f 0=0)
  (p:A[X])(i:ℕ):
  (p.sum (fun j a=>Polynomial.monomial j (f a))).coeff i=f (p.coeff i):=by
 rw[Polynomial.sum_def]
 change Polynomial.lcoeff A i (∑j∈p.support,Polynomial.monomial j (f (p.coeff j)))=f (p.coeff i)
 rw[map_sum]
 by_cases hi:i∈p.support
 · rw[Finset.sum_eq_single i]
   · simp[Polynomial.lcoeff_apply]
   · intro j _ hji;simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hji]
   · intro h;exact absurd hi h
 · rw[Polynomial.mem_support_iff,not_not] at hi
   rw[hi,hf0,Finset.sum_eq_zero]
   intro j hj
   have hji:j≠i:=fun h=>(Polynomial.mem_support_iff.mp hj) (h ▸ hi)
   simp[Polynomial.lcoeff_apply,Polynomial.coeff_monomial,hji]
noncomputable def polyCoeffDer{C A:Type*} [CommRing C][CommRing A][Algebra C A]
  (D:Derivation C A A):Derivation C A[X] A[X] where
 toFun p:=p.sum (fun j a=>Polynomial.monomial j (D a))
 map_add' p q:=by
  ext i
  rw[Polynomial.coeff_add,coeff_sum_monomial D (map_zero D),
   coeff_sum_monomial D (map_zero D),coeff_sum_monomial D (map_zero D),
   Polynomial.coeff_add,map_add]
 map_smul' c p:=by
  ext i
  rw[RingHom.id_apply,coeff_sum_monomial D (map_zero D)]
  have h1:(c•p).coeff i=c•p.coeff i:=by
   rw[Algebra.smul_def,Algebra.smul_def]
   change (Polynomial.C (algebraMap C A c)*p).coeff i=algebraMap C A c*p.coeff i
   exact Polynomial.coeff_C_mul p
  have h2:(c•p.sum (fun j a=>Polynomial.monomial j (D a))).coeff i=c•D (p.coeff i):=by
   rw[Algebra.smul_def,Algebra.smul_def]
   change (Polynomial.C (algebraMap C A c) *
    p.sum (fun j a=>Polynomial.monomial j (D a))).coeff i=algebraMap C A c*D (p.coeff i)
   rw[Polynomial.coeff_C_mul,coeff_sum_monomial D (map_zero D)]
  rw[h1,h2,D.map_smul]
 map_one_eq_zero':=by
  ext i
  change ((1:A[X]).sum (fun j a=>Polynomial.monomial j (D a))).coeff i=0
  rw[coeff_sum_monomial D (map_zero D)]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw[AddMonoidAlgebra.coeff_one_zero,D.map_one_eq_zero]
  · simp[Polynomial.coeff_one,hi0]
 leibniz' p q:=by
  ext i
  simp only[LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,Polynomial.coeff_add]
  rw[mul_comm q,coeff_sum_monomial D (map_zero D),
   Polynomial.coeff_mul,Polynomial.coeff_mul,Polynomial.coeff_mul,map_sum,
   ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _=> ?_
  rw[coeff_sum_monomial D (map_zero D),coeff_sum_monomial D (map_zero D),
   D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (q.coeff x.2)]
lemma coeff_polyCoeffDer{C A:Type*} [CommRing C][CommRing A][Algebra C A]
  (D:Derivation C A A)(p:A[X])(i:ℕ):
  (polyCoeffDer D p).coeff i=D (p.coeff i):=
 coeff_sum_monomial D (map_zero D) p i
lemma polyCoeffDer_C{C A:Type*} [CommRing C][CommRing A][Algebra C A]
  (D:Derivation C A A)(a:A):
  polyCoeffDer D (Polynomial.C a)=Polynomial.C (D a):=by
 ext i
 rw[coeff_polyCoeffDer,Polynomial.coeff_C,Polynomial.coeff_C]
 split_ifs<;>simp
lemma polyCoeffDer_X{C A:Type*} [CommRing C][CommRing A][Algebra C A]
  (D:Derivation C A A):
  polyCoeffDer D (Polynomial.X:A[X])=0:=by
 ext i
 rw[coeff_polyCoeffDer,Polynomial.coeff_X,Polynomial.coeff_zero]
 split_ifs<;>simp
lemma polyCoeffDer_map_algebraMap{C A:Type*} [CommRing C][CommRing A][Algebra C A]
  (D:Derivation C A A)(p:C[X]):
  polyCoeffDer D (p.map (algebraMap C A))=0:=by
 ext i
 rw[coeff_polyCoeffDer,Polynomial.coeff_map,D.map_algebraMap,Polynomial.coeff_zero]
lemma derivation_aeval_eq{C A B:Type*} [CommRing C][CommRing A][CommRing B]
  [Algebra C A][Algebra C B][Algebra A B][IsScalarTower C A B]
  (D_A:Derivation C A A)(D_B:Derivation C B B)
  (hext:∀a:A,D_B (algebraMap A B a)=algebraMap A B (D_A a))
  (p:A[X])(x:B):
  D_B (Polynomial.aeval x p) =
   Polynomial.aeval x (polyCoeffDer D_A p)+Polynomial.aeval x p.derivative*D_B x:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  simp only[map_add,hp,hq]
  ring
 | monomial n a=>
  rw[Polynomial.aeval_monomial,Polynomial.derivative_monomial,Polynomial.aeval_monomial]
  have hcoeff:polyCoeffDer D_A (Polynomial.monomial n a)=Polynomial.monomial n (D_A a):=by
   ext i
   rw[coeff_polyCoeffDer,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
   by_cases h:n=i
   · simp[h]
   · simp[h]
  rw[hcoeff,Polynomial.aeval_monomial,D_B.leibniz,hext a,D_B.leibniz_pow]
  simp only[smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast]
  cases n with
  | zero=>simp
  | succ k=>simp;ring
noncomputable def polyDerivDer{C A:Type*} [CommRing C][CommRing A][Algebra C A]:
  Derivation C A[X] A[X] where
 toFun:=Polynomial.derivative
 map_add' _ _:=Polynomial.derivative_add
 map_smul' c p:=by
  rw[Algebra.smul_def,Algebra.smul_def,RingHom.id_apply]
  change Polynomial.derivative (Polynomial.C (algebraMap C A c)*p) =
   Polynomial.C (algebraMap C A c)*Polynomial.derivative p
  rw[Polynomial.derivative_C_mul]
 map_one_eq_zero':=Polynomial.derivative_one
 leibniz' p q:=by
  simp only[LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul]
  rw[Polynomial.derivative_mul]
  ring
private lemma fracDer_well_defined{C A L:Type*} [CommRing C][CommRing A][IsDomain A][Field L]
  [Algebra C A][Algebra C L][Algebra A L][IsScalarTower C A L][IsFractionRing A L]
  (D:Derivation C A A)(a₁ b₁ a₂ b₂:A)(hb₁:b₁≠0)(hb₂:b₂≠0)
  (hEq:algebraMap A L a₁/algebraMap A L b₁=algebraMap A L a₂/algebraMap A L b₂):
  (algebraMap A L (D a₁)*algebraMap A L b₁-algebraMap A L a₁*algebraMap A L (D b₁)) /
   (algebraMap A L b₁)^2 =
  (algebraMap A L (D a₂)*algebraMap A L b₂-algebraMap A L a₂*algebraMap A L (D b₂)) /
   (algebraMap A L b₂)^2:=by
 have hb₁L:algebraMap A L b₁≠0:=(map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₁
 have hb₂L:algebraMap A L b₂≠0:=(map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₂
 have hmul:a₁*b₂=a₂*b₁:=by
  apply IsFractionRing.injective A L
  simp only[map_mul]
  exact(div_eq_div_iff hb₁L hb₂L).mp hEq
 have hder:=congr_arg (algebraMap A L) (congr_arg D hmul)
 have hmulL:=congr_arg (algebraMap A L) hmul
 simp only[D.leibniz,smul_eq_mul,map_add,map_mul] at hder hmulL
 rw[div_eq_div_iff (pow_ne_zero 2 hb₁L) (pow_ne_zero 2 hb₂L)]
 linear_combination algebraMap A L b₁*algebraMap A L b₂*hder -
  (algebraMap A L (D b₁)*algebraMap A L b₂+algebraMap A L b₁*algebraMap A L (D b₂))*hmulL
noncomputable def fracDerSpec{C A L:Type*} [CommRing C][CommRing A][IsDomain A][Field L]
  [Algebra C A][Algebra C L][Algebra A L][IsScalarTower C A L][IsFractionRing A L]
  (D:Derivation C A A):
  { D':Derivation C L L // ∀a:A,D' (algebraMap A L a)=algebraMap A L (D a) }:=by
 let f:L→ L:=fun x=>
  let a:=(IsFractionRing.div_surjective (A:=A) x).choose
  let b:=(IsFractionRing.div_surjective (A:=A) x).choose_spec.choose
  (algebraMap A L (D a)*algebraMap A L b-algebraMap A L a*algebraMap A L (D b)) /
   (algebraMap A L b)^2
 have hf_div:∀(a b:A),b≠0 →
   f (algebraMap A L a/algebraMap A L b) =
    (algebraMap A L (D a)*algebraMap A L b-algebraMap A L a*algebraMap A L (D b)) /
     (algebraMap A L b)^2:=by
  intro a b hb
  dsimp only[f]
  set a₀:=(IsFractionRing.div_surjective (A:=A) (algebraMap A L a/algebraMap A L b)).choose
  set b₀:=(IsFractionRing.div_surjective (A:=A) (algebraMap A L a/algebraMap A L b)).choose_spec.choose
  have hb₀:b₀≠0:=
   nonZeroDivisors.ne_zero (IsFractionRing.div_surjective (A:=A) _).choose_spec.choose_spec.1
  have hspec:algebraMap A L a₀/algebraMap A L b₀=algebraMap A L a/algebraMap A L b:=
   (IsFractionRing.div_surjective (A:=A) _).choose_spec.choose_spec.2
  exact fracDer_well_defined D a₀ b₀ a b hb₀ hb hspec
 refine⟨
  { toFun:=f
    map_add':=fun x y=>by
     obtain⟨a₁,b₁,hb₁',rfl⟩:=IsFractionRing.div_surjective (A:=A) x
     obtain⟨a₂,b₂,hb₂',rfl⟩:=IsFractionRing.div_surjective (A:=A) y
     have hb₁:b₁≠0:=nonZeroDivisors.ne_zero hb₁'
     have hb₂:b₂≠0:=nonZeroDivisors.ne_zero hb₂'
     have hb₁L:algebraMap A L b₁≠0:=(map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₁
     have hb₂L:algebraMap A L b₂≠0:=(map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₂
     have hadd:algebraMap A L a₁/algebraMap A L b₁+algebraMap A L a₂/algebraMap A L b₂ =
       algebraMap A L (a₁*b₂+a₂*b₁)/algebraMap A L (b₁*b₂):=by
      simp only[map_add,map_mul];field_simp [hb₁L,hb₂L]
     rw[hadd,hf_div _ _ (mul_ne_zero hb₁ hb₂),hf_div _ _ hb₁,hf_div _ _ hb₂]
     simp only[map_add,D.leibniz,smul_eq_mul,map_mul]
     field_simp [hb₁L,hb₂L];ring
    map_smul':=fun c x=>by
     obtain⟨a,b,hb',rfl⟩:=IsFractionRing.div_surjective (A:=A) x
     have hb:b≠0:=nonZeroDivisors.ne_zero hb'
     have hbL:algebraMap A L b≠0:=(map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb
     have hsmul:c•(algebraMap A L a/algebraMap A L b) =
       algebraMap A L (c•a)/algebraMap A L b:=by
      rw[Algebra.smul_def,Algebra.smul_def,map_mul,IsScalarTower.algebraMap_apply C A L,mul_div_assoc]
     rw[hsmul,hf_div _ _ hb,hf_div _ _ hb,RingHom.id_apply,D.map_smul,
      Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,
      IsScalarTower.algebraMap_apply C A L]
     field_simp [hbL]
    map_one_eq_zero':=by
     change f 1=0
     have h1:(1:L)=algebraMap A L 1/algebraMap A L 1:=by simp
     rw[h1,hf_div 1 1 one_ne_zero]
     simp
    leibniz':=fun x y=>by
     obtain⟨a₁,b₁,hb₁',rfl⟩:=IsFractionRing.div_surjective (A:=A) x
     obtain⟨a₂,b₂,hb₂',rfl⟩:=IsFractionRing.div_surjective (A:=A) y
     have hb₁:b₁≠0:=nonZeroDivisors.ne_zero hb₁'
     have hb₂:b₂≠0:=nonZeroDivisors.ne_zero hb₂'
     have hb₁L:algebraMap A L b₁≠0:=(map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₁
     have hb₂L:algebraMap A L b₂≠0:=(map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb₂
     have hmul:(algebraMap A L a₁/algebraMap A L b₁)*(algebraMap A L a₂/algebraMap A L b₂) =
       algebraMap A L (a₁*a₂)/algebraMap A L (b₁*b₂):=by
      simp only[map_mul];field_simp [hb₁L,hb₂L]
     simp only[LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul]
     rw[hmul,hf_div _ _ (mul_ne_zero hb₁ hb₂),hf_div _ _ hb₁,hf_div _ _ hb₂]
     simp only[D.leibniz,smul_eq_mul,map_add,map_mul]
     field_simp [hb₁L,hb₂L];ring },
  fun a=>by
   change f (algebraMap A L a)=algebraMap A L (D a)
   have h1:algebraMap A L a=algebraMap A L a/algebraMap A L 1:=by simp
   rw[h1,hf_div a 1 one_ne_zero]
   simp⟩
noncomputable def fracDer{C A L:Type*} [CommRing C][CommRing A][IsDomain A][Field L]
  [Algebra C A][Algebra C L][Algebra A L][IsScalarTower C A L][IsFractionRing A L]
  (D:Derivation C A A):Derivation C L L:=
 (fracDerSpec (L:=L) D).1
lemma fracDer_algebraMap{C A L:Type*} [CommRing C][CommRing A][IsDomain A][Field L]
  [Algebra C A][Algebra C L][Algebra A L][IsScalarTower C A L][IsFractionRing A L]
  (D:Derivation C A A)(a:A):
  fracDer (L:=L) D (algebraMap A L a)=algebraMap A L (D a):=
 (fracDerSpec (L:=L) D).2 a
noncomputable def derRatFuncX(C:Type*)[Field C]:Derivation C (RatFunc C) (RatFunc C):=
 fracDer (C:=C) (A:=C[X]) (L:=RatFunc C) (polyDerivDer (C:=C) (A:=C))
lemma derRatFuncX_X(C:Type*)[Field C]:
  derRatFuncX C (RatFunc.X:RatFunc C)=1:=by
 unfold derRatFuncX
 have hX:(RatFunc.X:RatFunc C)=algebraMap C[X] (RatFunc C) Polynomial.X:=rfl
 rw[hX,fracDer_algebraMap]
 change algebraMap C[X] (RatFunc C) Polynomial.X.derivative=1
 rw[Polynomial.derivative_X,map_one]
private noncomputable def derK0OfPolyDer(C:Type*)[Field C]
  (Dpoly:Derivation C (RatFunc C)[X] (RatFunc C)[X]):
  { D':Derivation C (K0Field C) (K0Field C) //
     ∀p:(RatFunc C)[X],
      D' ((K0Field.equivRatFunc C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) p)) =
       (K0Field.equivRatFunc C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Dpoly p)) }:=by
 let φ:(RatFunc C)[X] →+* K0Field C:=
  (K0Field.equivRatFunc C).symm.toRingHom.comp (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)))
 letI:Algebra (RatFunc C)[X] (K0Field C):=φ.toAlgebra
 haveI:IsScalarTower C (RatFunc C)[X] (K0Field C):=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C (K0Field C) c =
   (K0Field.equivRatFunc C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C))
    (Polynomial.C (algebraMap C (RatFunc C) c)))
  change algebraMap (RatFunc C) (K0Field C) (algebraMap C (RatFunc C) c)=_
  rw[←(K0Field.equivRatFunc C).symm.commutes]
  rfl
 haveI:IsFractionRing (RatFunc C)[X] (K0Field C):=by
  let e:RatFunc (RatFunc C) ≃ₐ[(RatFunc C)[X]] K0Field C:=
   { toRingEquiv:=(K0Field.equivRatFunc C).symm.toRingEquiv
     commutes':=fun _=>rfl }
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (RatFunc C)[X]) e
 exact fracDerSpec (C:=C) (A:=(RatFunc C)[X]) (L:=K0Field C) Dpoly
noncomputable def derX0(C:Type*)[Field C]:Derivation C (K0Field C) (K0Field C):=
 (derK0OfPolyDer C (polyCoeffDer (derRatFuncX C))).1
noncomputable def derZ0(C:Type*)[Field C]:Derivation C (K0Field C) (K0Field C):=
 (derK0OfPolyDer C (polyDerivDer (C:=C) (A:=RatFunc C))).1
lemma derX0_X0(C:Type*)[Field C]:derX0 C (K0Field.X0 C)=1:=by
 have h1:K0Field.X0 C=(K0Field.equivRatFunc C).symm
   (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Polynomial.C (RatFunc.X:RatFunc C))):=rfl
 rw[h1]
 unfold derX0
 rw[(derK0OfPolyDer C (polyCoeffDer (derRatFuncX C))).2,polyCoeffDer_C,derRatFuncX_X,
  map_one,map_one,map_one]
lemma derX0_z0(C:Type*)[Field C]:derX0 C (K0Field.z0 C)=0:=by
 have h1:K0Field.z0 C=(K0Field.equivRatFunc C).symm
   (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) Polynomial.X):=rfl
 rw[h1]
 unfold derX0
 rw[(derK0OfPolyDer C (polyCoeffDer (derRatFuncX C))).2,polyCoeffDer_X,map_zero,map_zero]
lemma derZ0_X0(C:Type*)[Field C]:derZ0 C (K0Field.X0 C)=0:=by
 have h1:K0Field.X0 C=(K0Field.equivRatFunc C).symm
   (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Polynomial.C (RatFunc.X:RatFunc C))):=rfl
 rw[h1]
 unfold derZ0
 rw[(derK0OfPolyDer C (polyDerivDer (C:=C) (A:=RatFunc C))).2]
 change (K0Field.equivRatFunc C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C))
  (Polynomial.C (RatFunc.X:RatFunc C)).derivative)=0
 rw[Polynomial.derivative_C,map_zero,map_zero]
lemma derZ0_z0(C:Type*)[Field C]:derZ0 C (K0Field.z0 C)=1:=by
 have h1:K0Field.z0 C=(K0Field.equivRatFunc C).symm
   (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) Polynomial.X):=rfl
 rw[h1]
 unfold derZ0
 rw[(derK0OfPolyDer C (polyDerivDer (C:=C) (A:=RatFunc C))).2]
 change (K0Field.equivRatFunc C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C))
  (Polynomial.X:(RatFunc C)[X]).derivative)=1
 rw[Polynomial.derivative_X,map_one,map_one]
theorem derivation_ext_unique{C E L:Type*} [Field C][Field E][Field L]
  [Algebra C E][Algebra C L][Algebra E L][IsScalarTower C E L]
  [FiniteDimensional E L][Algebra.IsSeparable E L]
  {D₁ D₂:Derivation C L L}
  (hE:∀e:E,D₁ (algebraMap E L e)=D₂ (algebraMap E L e)):
  D₁=D₂:=by
 ext x
 have hsep:(minpoly E x).Separable:=Algebra.IsSeparable.isSeparable E x
 have hderiv_ne:Polynomial.aeval x (minpoly E x).derivative≠0:=
  hsep.aeval_derivative_ne_zero (minpoly.aeval E x)
 let Ddiff:Derivation C L L:=D₁-D₂
 have hdiffE:∀e:E,Ddiff (algebraMap E L e)=0:=fun e=>by
  change D₁ (algebraMap E L e)-D₂ (algebraMap E L e)=0
  rw[hE e,sub_self]
 have h0:Ddiff (Polynomial.aeval x (minpoly E x))=0:=by rw[minpoly.aeval,map_zero]
 have hchain:=derivation_aeval_eq (0:Derivation C E E) Ddiff (fun e=>by simp[hdiffE e])
  (minpoly E x) x
 have hzero_coeff:polyCoeffDer (0:Derivation C E E) (minpoly E x)=0:=by
  ext i;rw[coeff_polyCoeffDer];simp
 rw[h0,hzero_coeff,map_zero,zero_add] at hchain
 have hdx:Ddiff x=0:=(mul_eq_zero.mp hchain.symm).resolve_left hderiv_ne
 exact sub_eq_zero.mp hdx
noncomputable def extDerivationSpec{C E L:Type*} [Field C][Field E][Field L]
  [Algebra C E][Algebra C L][Algebra E L][IsScalarTower C E L]
  [FiniteDimensional E L][Algebra.IsSeparable E L]
  (D:Derivation C E E):
  { D':Derivation C L L // ∀e:E,D' (algebraMap E L e)=algebraMap E L (D e) }:=by
 classical
 have hprim:=Field.exists_primitive_element E L
 let α:L:=hprim.choose
 have hα_top:IntermediateField.adjoin E ({α}:Set L)= ⊤ := hprim.choose_spec
 have hα_int:IsIntegral E α:=Algebra.IsIntegral.isIntegral α
 have hα_surj:Function.Surjective (Polynomial.aeval α:E[X] →ₐ[E] L):=by
  intro y
  have hy:y∈Algebra.adjoin E ({α}:Set L):=by
   rw[←IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsIntegral.isAlgebraic hα_int)]
   have:y∈(⊤ : IntermediateField E L):=trivial
   rwa[←hα_top] at this
  rw[Algebra.adjoin_singleton_eq_range_aeval] at hy
  exact hy
 let p:E[X]:=minpoly E α
 have hp_deriv:Polynomial.aeval α p.derivative≠0:=
  (Algebra.IsSeparable.isSeparable E α).aeval_derivative_ne_zero (minpoly.aeval E α)
 let dα:L:= - Polynomial.aeval α (polyCoeffDer D p)/Polynomial.aeval α p.derivative
 let Dpoly:E[X]→ L:=fun g=>
  Polynomial.aeval α (polyCoeffDer D g)+Polynomial.aeval α g.derivative*dα
 have hDpoly_p:Dpoly p=0:=by
  dsimp only[Dpoly,dα]
  rw[mul_div_cancel₀ _ hp_deriv]
  ring
 have hDpoly_leibniz:∀f g:E[X],
   Dpoly (f*g)=Polynomial.aeval α f*Dpoly g+Polynomial.aeval α g*Dpoly f:=by
  intro f g
  dsimp only[Dpoly]
  rw[(polyCoeffDer D).leibniz,Polynomial.derivative_mul]
  simp only[smul_eq_mul,map_add,map_mul]
  ring
 have hDpoly_eq:∀f g:E[X],Polynomial.aeval α f=Polynomial.aeval α g→Dpoly f=Dpoly g:=by
  intro f g hfg
  have hsub:Polynomial.aeval α (f-g)=0:=by rw[map_sub,hfg,sub_self]
  obtain⟨q,hq⟩:=minpoly.dvd E α hsub
  have hDsub:Dpoly (f-g)=0:=by
   rw[hq,hDpoly_leibniz,minpoly.aeval E α,zero_mul,zero_add,hDpoly_p,mul_zero]
  have hlin:Dpoly (f-g)=Dpoly f-Dpoly g:=by
   dsimp only[Dpoly];simp only[map_sub];ring
  exact sub_eq_zero.mp (hlin.symm.trans hDsub)
 let lift:L→ L:=fun y=>Dpoly (hα_surj y).choose
 have hlift_aeval:∀g:E[X],lift (Polynomial.aeval α g)=Dpoly g:=fun g=>
  hDpoly_eq _ g (hα_surj (Polynomial.aeval α g)).choose_spec
 refine⟨
  { toFun:=lift
    map_add':=fun x y=>by
     obtain⟨f,rfl⟩:=hα_surj x
     obtain⟨g,rfl⟩:=hα_surj y
     rw[←map_add,hlift_aeval,hlift_aeval,hlift_aeval]
     dsimp only[Dpoly];simp only[map_add];ring
    map_smul':=fun c x=>by
     obtain⟨f,rfl⟩:=hα_surj x
     have hsm:c•Polynomial.aeval α f=Polynomial.aeval α (c•f):=by
      rw[Algebra.smul_def,Algebra.smul_def,map_mul,
       IsScalarTower.algebraMap_apply C E L,
       IsScalarTower.algebraMap_apply C E E[X]]
      change algebraMap E L (algebraMap C E c)*Polynomial.aeval α f =
       Polynomial.aeval α (Polynomial.C (algebraMap C E c))*Polynomial.aeval α f
      rw[Polynomial.aeval_C]
     rw[hsm,hlift_aeval,hlift_aeval,RingHom.id_apply]
     dsimp only[Dpoly]
     have hder_smul:(c•f).derivative=c•f.derivative:=by
      rw[Algebra.smul_def,Algebra.smul_def]
      change (Polynomial.C (algebraMap C E c)*f).derivative =
       Polynomial.C (algebraMap C E c)*f.derivative
      rw[Polynomial.derivative_C_mul]
     have hsm_aeval:∀h:E[X],Polynomial.aeval α (c•h)=c•Polynomial.aeval α h:=fun h=>by
      rw[Algebra.smul_def,Algebra.smul_def,map_mul,
       IsScalarTower.algebraMap_apply C E L,IsScalarTower.algebraMap_apply C E E[X]]
      change Polynomial.aeval α (Polynomial.C (algebraMap C E c))*Polynomial.aeval α h=_
      rw[Polynomial.aeval_C]
     rw[(polyCoeffDer D).map_smul,hder_smul,hsm_aeval,hsm_aeval,smul_add,smul_mul_assoc]
    map_one_eq_zero':=by
     change lift 1=0
     have h1:(1:L)=Polynomial.aeval α (1:E[X]):=by simp
     rw[h1,hlift_aeval]
     dsimp only[Dpoly];simp
    leibniz':=fun x y=>by
     obtain⟨f,rfl⟩:=hα_surj x
     obtain⟨g,rfl⟩:=hα_surj y
     simp only[LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul]
     rw[←map_mul,hlift_aeval,hlift_aeval,hlift_aeval,hDpoly_leibniz] },
  fun e=>by
   change lift (algebraMap E L e)=algebraMap E L (D e)
   rw[←Polynomial.aeval_C α e,hlift_aeval]
   dsimp only[Dpoly]
   rw[polyCoeffDer_C,Polynomial.aeval_C,Polynomial.derivative_C,map_zero,zero_mul,add_zero]⟩
noncomputable def extDerivation{C E L:Type*} [Field C][Field E][Field L]
  [Algebra C E][Algebra C L][Algebra E L][IsScalarTower C E L]
  [FiniteDimensional E L][Algebra.IsSeparable E L]
  (D:Derivation C E E):Derivation C L L:=
 (extDerivationSpec (L:=L) D).1
lemma extDerivation_algebraMap{C E L:Type*} [Field C][Field E][Field L]
  [Algebra C E][Algebra C L][Algebra E L][IsScalarTower C E L]
  [FiniteDimensional E L][Algebra.IsSeparable E L]
  (D:Derivation C E E)(e:E):
  extDerivation (L:=L) D (algebraMap E L e)=algebraMap E L (D e):=
 (extDerivationSpec (L:=L) D).2 e
theorem derivation_eq_smul_derRatFuncX{C L:Type*} [Field C][Field L]
  [Algebra C L][Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  (D:Derivation C L L):
  D=D (algebraMap (RatFunc C) L RatFunc.X)•extDerivation (L:=L) (derRatFuncX C):=by
 let dt:Derivation C L L:=extDerivation (L:=L) (derRatFuncX C)
 let c:L:=D (algebraMap (RatFunc C) L RatFunc.X)
 apply derivation_ext_unique (E:=RatFunc C)
 have hpoly:∀p:C[X],
   D (algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) p)) =
    (c•dt) (algebraMap (RatFunc C) L (algebraMap C[X] (RatFunc C) p)):=by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only[map_add,hp,hq]
  | monomial n a=>
   have hmon:algebraMap C[X] (RatFunc C) (Polynomial.monomial n a) =
     algebraMap C (RatFunc C) a*(RatFunc.X:RatFunc C)^n:=by
    rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
    rfl
   rw[hmon,map_mul,map_pow, ←IsScalarTower.algebraMap_apply C (RatFunc C) L]
   rw[D.leibniz,(c•dt).leibniz]
   simp only[smul_eq_mul,D.map_algebraMap,(c•dt).map_algebraMap,mul_zero,add_zero]
   rw[D.leibniz_pow,(c•dt).leibniz_pow]
   simp only[smul_apply,smul_eq_mul,nsmul_eq_mul]
   have hdtX:dt (algebraMap (RatFunc C) L RatFunc.X)=1:=by
    dsimp only[dt]
    rw[extDerivation_algebraMap,derRatFuncX_X,map_one]
   rw[hdtX,mul_one]
 intro r
 obtain⟨p,q,_,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
 rw[map_div₀,D.leibniz_div,(c•dt).leibniz_div,hpoly p,hpoly q]
noncomputable def derX(C K:Type*)[Field C][Field K][Algebra C K]
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]:
  Derivation C K K:=
 extDerivation (C:=C) (E:=K0Field C) (L:=K) (derX0 C)
noncomputable def derZ(C K:Type*)[Field C][Field K][Algebra C K]
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]:
  Derivation C K K:=
 extDerivation (C:=C) (E:=K0Field C) (L:=K) (derZ0 C)
noncomputable def jac{C K:Type*} [Field C][Field K][Algebra C K]
  [Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
  [FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
  (u v:K):K:=
 derX C K u*derZ C K v-derZ C K u*derX C K v
section JacIdentities
variable{C K:Type*} [Field C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
lemma derX_X0:derX C K (algebraMap (K0Field C) K (K0Field.X0 C))=1:=by
 unfold derX;rw[extDerivation_algebraMap,derX0_X0,map_one]
lemma derX_z0:derX C K (algebraMap (K0Field C) K (K0Field.z0 C))=0:=by
 unfold derX;rw[extDerivation_algebraMap,derX0_z0,map_zero]
lemma derZ_X0:derZ C K (algebraMap (K0Field C) K (K0Field.X0 C))=0:=by
 unfold derZ;rw[extDerivation_algebraMap,derZ0_X0,map_zero]
lemma derZ_z0:derZ C K (algebraMap (K0Field C) K (K0Field.z0 C))=1:=by
 unfold derZ;rw[extDerivation_algebraMap,derZ0_z0,map_one]
lemma jac_self(u:K):jac (C:=C) u u=0:=by unfold jac;ring
lemma jac_add_right(u v₁ v₂:K):jac (C:=C) u (v₁+v₂)=jac (C:=C) u v₁+jac (C:=C) u v₂:=by
 unfold jac;simp only[map_add];ring
lemma jac_sub_right(u v₁ v₂:K):jac (C:=C) u (v₁-v₂)=jac (C:=C) u v₁-jac (C:=C) u v₂:=by
 unfold jac;simp only[map_sub];ring
lemma jac_smul_right(c:C)(u v:K):jac (C:=C) u (c•v)=c•jac (C:=C) u v:=by
 unfold jac;rw[(derX C K).map_smul,(derZ C K).map_smul];simp only[Algebra.smul_def];ring
lemma jac_const_right(u:K)(c:C):jac (C:=C) u (algebraMap C K c)=0:=by
 unfold jac;simp
lemma jac_mul_left(a b v:K):
  jac (C:=C) (a*b) v=a*jac (C:=C) b v+b*jac (C:=C) a v:=by
 unfold jac;simp only[Derivation.leibniz,smul_eq_mul];ring
lemma jac_mul_right(u a b:K):
  jac (C:=C) u (a*b)=a*jac (C:=C) u b+b*jac (C:=C) u a:=by
 unfold jac;simp only[Derivation.leibniz,smul_eq_mul];ring
lemma jac_div_div(a₁ b₁ a₂ b₂:K)(hb₁:b₁≠0)(hb₂:b₂≠0):
  b₁^2*b₂^2*jac (C:=C) (a₁/b₁) (a₂/b₂) =
   b₁*b₂*jac (C:=C) a₁ a₂-b₁*a₂*jac (C:=C) a₁ b₂ -
   a₁*b₂*jac (C:=C) b₁ a₂+a₁*a₂*jac (C:=C) b₁ b₂:=by
 unfold jac
 simp only[Derivation.leibniz_div,smul_eq_mul]
 field_simp [hb₁,hb₂]
 ring
lemma jac_blowup_right(u v:K)(hv:v≠0):
  jac (C:=C) v (u/v)= - jac (C:=C) u v/v:=by
 unfold jac
 simp only[Derivation.leibniz_div,smul_eq_mul]
 field_simp [hv]
 ring
lemma jac_X0_z0:
  jac (C:=C) (algebraMap (K0Field C) K (K0Field.X0 C))
   (algebraMap (K0Field C) K (K0Field.z0 C))=1:=by
 unfold jac;rw[derX_X0,derZ_z0,derZ_X0,derX_z0];ring
lemma jac_inv_X0_z0:
  jac (C:=C) (algebraMap (K0Field C) K (K0Field.X0 C))⁻¹
   (algebraMap (K0Field C) K (K0Field.z0 C)) =
   - (algebraMap (K0Field C) K (K0Field.X0 C))⁻¹^2:=by
 unfold jac
 rw[Derivation.leibniz_inv,Derivation.leibniz_inv,derX_X0,derZ_X0,derZ_z0,derX_z0]
 simp only[smul_eq_mul];ring
lemma jac_X0_inv_z0:
  jac (C:=C) (algebraMap (K0Field C) K (K0Field.X0 C))
   (algebraMap (K0Field C) K (K0Field.z0 C))⁻¹ =
   - (algebraMap (K0Field C) K (K0Field.z0 C))⁻¹^2:=by
 unfold jac
 rw[Derivation.leibniz_inv,Derivation.leibniz_inv,derX_X0,derZ_X0,derZ_z0,derX_z0]
 simp only[smul_eq_mul];ring
lemma jac_inv_X0_inv_z0:
  jac (C:=C) (algebraMap (K0Field C) K (K0Field.X0 C))⁻¹
   (algebraMap (K0Field C) K (K0Field.z0 C))⁻¹ =
   (algebraMap (K0Field C) K (K0Field.X0 C))⁻¹^2 *
    (algebraMap (K0Field C) K (K0Field.z0 C))⁻¹^2:=by
 unfold jac
 rw[Derivation.leibniz_inv,Derivation.leibniz_inv,Derivation.leibniz_inv,Derivation.leibniz_inv,
  derX_X0,derZ_X0,derZ_z0,derX_z0]
 simp only[smul_eq_mul];ring
end JacIdentities
end FieldDerivations
section OrdValHelpers
variable{C K:Type*} [Field C][Field K][Algebra C K]
lemma ordVal_one(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):
  S.ordVal D 1=0:=dvrOrd_one D.1
lemma ordVal_mul(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {f g:K}(hf:f≠0)(hg:g≠0):
  S.ordVal D (f*g)=S.ordVal D f+S.ordVal D g:=dvrOrd_mul D.1 hf hg
lemma ordVal_inv(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {f:K}(_:f≠0):
  S.ordVal D f⁻¹= - S.ordVal D f:=dvrOrd_inv D.1 f
lemma ordVal_div(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {f g:K}(hf:f≠0)(hg:g≠0):
  S.ordVal D (f/g)=S.ordVal D f-S.ordVal D g:=dvrOrd_div D.1 hf hg
lemma ordVal_pow(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)
  {f:K}(hf:f≠0):∀n:ℕ,S.ordVal D (f^n)=(n:ℤ)*S.ordVal D f
 | 0=>by simp[ordVal_one]
 | n+1=>by
   rw[pow_succ,ordVal_mul S D (pow_ne_zero n hf) hf,ordVal_pow S D hf n,Nat.cast_add,Nat.cast_one]
   ring
lemma ordVal_neg(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv)(f:K):
  S.ordVal D (-f)=S.ordVal D f:=by
 by_cases hf:f=0
 · subst hf;simp
 · have hm1:(-1:K)≠0:=neg_ne_zero.mpr one_ne_zero
   have h1:S.ordVal D (-1)=0:=by
    have hsq:(-1:K)*(-1)=1:=by ring
    have h:=ordVal_mul S D hm1 hm1
    rw[hsq,ordVal_one] at h
    omega
   rw[show -f=(-1)*f by ring,ordVal_mul S D hm1 hf,h1,zero_add]
lemma exists_chart_der_denom(A:Subalgebra C K)[Algebra.FiniteType C A][IsFractionRing A K]
  (D₁ D₂:Derivation C K K):
  ∃s:A,s≠0∧(∀a:A,s.1*D₁ a.1∈A)∧(∀a:A,s.1*D₂ a.1∈A):=by
 obtain⟨S,hS⟩:=Algebra.FiniteType.out (R:=C) (A:=A)
 have hden:∀g:A, ∃t:A,t≠0∧t.1*D₁ g.1∈A∧t.1*D₂ g.1∈A:=by
  intro g
  obtain⟨a₁,b₁,hb₁',h1⟩:=IsFractionRing.div_surjective (A:=A) (D₁ g.1)
  obtain⟨a₂,b₂,hb₂',h2⟩:=IsFractionRing.div_surjective (A:=A) (D₂ g.1)
  have hb₁:b₁≠0:=nonZeroDivisors.ne_zero hb₁'
  have hb₂:b₂≠0:=nonZeroDivisors.ne_zero hb₂'
  refine⟨b₁*b₂,mul_ne_zero hb₁ hb₂, ?_, ?_⟩
  · have hb₁0:b₁.1≠0:=fun h0=>hb₁ (Subtype.ext h0)
    have heq:(b₁*b₂).1*D₁ g.1=(a₁*b₂).1:=by
     change b₁.1*b₂.1*D₁ g.1=a₁.1*b₂.1
     rw[←h1];change b₁.1*b₂.1*(a₁.1/b₁.1)=a₁.1*b₂.1;field_simp [hb₁0]
    rw[heq];exact(a₁*b₂).2
  · have hb₂0:b₂.1≠0:=fun h0=>hb₂ (Subtype.ext h0)
    have heq:(b₁*b₂).1*D₂ g.1=(b₁*a₂).1:=by
     change b₁.1*b₂.1*D₂ g.1=b₁.1*a₂.1
     rw[←h2];change b₁.1*b₂.1*(a₂.1/b₂.1)=b₁.1*a₂.1;field_simp [hb₂0]
    rw[heq];exact(b₁*a₂).2
 let t:A→ A:=fun g=>(hden g).choose
 let s:A:= ∏g∈S,t g
 have hs0:s≠0:=Finset.prod_ne_zero_iff.mpr fun g _=>(hden g).choose_spec.1
 let M:Subalgebra C A:=
  { carrier:={ a:A | s.1*D₁ a.1∈A∧s.1*D₂ a.1∈A }
    mul_mem':=fun {a b} ha hb=>by
     refine⟨?_, ?_⟩
     · have h1:s.1*D₁ (a*b).1=a.1*(s.1*D₁ b.1)+b.1*(s.1*D₁ a.1):=by
        change s.1*D₁ (a.1*b.1)=_
        rw[D₁.leibniz,smul_eq_mul,smul_eq_mul];ring
       rw[h1];exact A.add_mem (A.mul_mem a.2 hb.1) (A.mul_mem b.2 ha.1)
     · have h2:s.1*D₂ (a*b).1=a.1*(s.1*D₂ b.1)+b.1*(s.1*D₂ a.1):=by
        change s.1*D₂ (a.1*b.1)=_
        rw[D₂.leibniz,smul_eq_mul,smul_eq_mul];ring
       rw[h2];exact A.add_mem (A.mul_mem a.2 hb.2) (A.mul_mem b.2 ha.2)
    one_mem':=by simp[A.zero_mem]
    add_mem':=fun {a b} ha hb=>by
     refine⟨?_, ?_⟩
     · change s.1*D₁ (a.1+b.1)∈A
       rw[map_add,mul_add];exact A.add_mem ha.1 hb.1
     · change s.1*D₂ (a.1+b.1)∈A
       rw[map_add,mul_add];exact A.add_mem ha.2 hb.2
    zero_mem':=by simp[A.zero_mem]
    algebraMap_mem':=fun c=>by
     have h1:(algebraMap C A c).1=algebraMap C K c:=rfl
     simp[h1,A.zero_mem] }
 have hS_sub:(S:Set A)⊆M:=by
  intro g hg
  obtain⟨q,hq⟩:=Finset.dvd_prod_of_mem t hg
  have hq':s.1=(t g).1*q.1:=congr_arg Subtype.val hq
  refine⟨?_, ?_⟩
  · rw[hq',mul_comm (t g).1 q.1,mul_assoc]
    exact A.mul_mem q.2 (hden g).choose_spec.2.1
  · rw[hq',mul_comm (t g).1 q.1,mul_assoc]
    exact A.mul_mem q.2 (hden g).choose_spec.2.2
 have hM_top:M= ⊤ := eq_top_iff.mpr (hS ▸ Algebra.adjoin_le hS_sub)
 refine⟨s,hs0,fun a=> ?_,fun a=> ?_⟩
 · exact(show a∈M from hM_top ▸ trivial).1
 · exact(show a∈M from hM_top ▸ trivial).2
lemma mul_der_mem_locSubalgebra{A:Subalgebra C K}{p:Ideal A} [p.IsPrime]
  {D:Derivation C K K}{s:A}(hA:∀a:A,s.1*D a.1∈A)
  {x:K}(hx:x∈locSubalgebra A p):
  s.1*D x∈locSubalgebra A p:=by
 obtain⟨a,t,ht,rfl⟩:=hx
 have ht0:t.1≠0:=fun h0=>ht (by have:t=0:=Subtype.ext h0;rw[this];exact p.zero_mem)
 let da:A:=⟨s.1*D a.1,hA a⟩
 let dt:A:=⟨s.1*D t.1,hA t⟩
 refine⟨da*t-a*dt,t*t,Ideal.IsPrime.mul_notMem ‹p.IsPrime› ht ht, ?_⟩
 rw[D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul]
 change s.1*((t.1)⁻¹^2*(t.1*D a.1-a.1*D t.1)) =
  (da.1*t.1-a.1*dt.1)/(t.1*t.1)
 dsimp only[da,dt]
 field_simp [ht0]
noncomputable def eval2UV{R:Type*} [CommRing R][Algebra C R]
  (F:C[X][X])(u v:R):R:=
 Polynomial.eval₂ (Polynomial.aeval u).toRingHom v F
lemma eval2UV_add{R:Type*} [CommRing R][Algebra C R](F G:C[X][X])(u v:R):
  eval2UV (C:=C) (F+G) u v=eval2UV (C:=C) F u v+eval2UV (C:=C) G u v:=by
 unfold eval2UV;exact Polynomial.eval₂_add _ _
lemma eval2UV_monomial{R:Type*} [CommRing R][Algebra C R](i j:ℕ)(c:C)(u v:R):
  eval2UV (C:=C) (Polynomial.monomial j (Polynomial.monomial i c)) u v =
   algebraMap C R c*u^i*v^j:=by
 unfold eval2UV
 rw[Polynomial.eval₂_monomial]
 change Polynomial.aeval u (Polynomial.monomial i c)*v^j=_
 rw[Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
lemma exists_poly_mod_pow_2D[IsAlgClosed C](S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt){u v:P.1}
  (hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1)):
  ∀(n:ℕ) (x:P.1), ∃F:C[X][X],x-eval2UV (C:=C) F u v∈maximalIdeal P.1^n:=by
 classical
 intro n
 induction n with
 | zero=>
  intro x;exact⟨0,by simp[eval2UV]⟩
 | succ n ih=>
  intro x
  obtain⟨F,hF⟩:=ih x
  set r:P.1:=x-eval2UV (C:=C) F u v
  have hpow_le:maximalIdeal P.1^n ≤
    Ideal.span ((Finset.range (n+1)).image (fun i=>u^i*v^(n-i)):Set P.1):=by
   clear ih hF r F x
   induction n with
   | zero=>
    simp
   | succ k ihk=>
    rw[pow_succ]
    refine Ideal.mul_le.mpr fun a ha b hb=> ?_
    have ha':a∈Ideal.span ((Finset.range (k+1)).image (fun i=>u^i*v^(k-i)):Set P.1):=ihk ha
    rw[hmax,Ideal.mem_span_pair] at hb
    obtain⟨c₁,c₂,rfl⟩:=hb
    rw[mul_add]
    have hmul_u:∀z∈Ideal.span ((Finset.range (k+1)).image (fun i=>u^i*v^(k-i)):Set P.1),
      z*u∈Ideal.span ((Finset.range (k+2)).image (fun i=>u^i*v^(k+1-i)):Set P.1):=by
     intro z hz
     refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2=>by rw[add_mul];exact Ideal.add_mem _ h1 h2)
      (fun r _ _ h1=>by rw[smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ r h1) hz
     intro y hy
     rw[Finset.mem_coe,Finset.mem_image] at hy
     rcases hy with ⟨i,hi,rfl⟩
     have hik:i≤k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
     have hmem:u^(i+1)*v^(k+1-(i+1)) ∈
       ((Finset.range (k+2)).image (fun j=>u^j*v^(k+1-j)):Set P.1):=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩)
     have heq:u^i*v^(k-i)*u=u^(i+1)*v^(k+1-(i+1)):=by
      rw[Nat.add_sub_add_right,pow_succ];ring
     rw[heq];exact Ideal.subset_span hmem
    have hmul_v:∀z∈Ideal.span ((Finset.range (k+1)).image (fun i=>u^i*v^(k-i)):Set P.1),
      z*v∈Ideal.span ((Finset.range (k+2)).image (fun i=>u^i*v^(k+1-i)):Set P.1):=by
     intro z hz
     refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2=>by rw[add_mul];exact Ideal.add_mem _ h1 h2)
      (fun r _ _ h1=>by rw[smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ r h1) hz
     intro y hy
     rw[Finset.mem_coe,Finset.mem_image] at hy
     rcases hy with ⟨i,hi,rfl⟩
     have hik:i≤k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
     have hmem:u^i*v^(k+1-i) ∈
       ((Finset.range (k+2)).image (fun j=>u^j*v^(k+1-j)):Set P.1):=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
     have heq:u^i*v^(k-i)*v=u^i*v^(k+1-i):=by
      rw[show k+1-i=(k-i)+1 by omega,pow_succ];ring
     rw[heq];exact Ideal.subset_span hmem
    refine Ideal.add_mem _ ?_ ?_
    · rw[show a*(c₁*u)=c₁*(a*u) by ring]
      exact Ideal.mul_mem_left _ c₁ (hmul_u a ha')
    · rw[show a*(c₂*v)=c₂*(a*v) by ring]
      exact Ideal.mul_mem_left _ c₂ (hmul_v a ha')
  have hr_span:=hpow_le hF
  have hstep:∀z∈Ideal.span ((Finset.range (n+1)).image (fun i=>u^i*v^(n-i)):Set P.1),
    ∃G:C[X][X],z-eval2UV (C:=C) G u v∈maximalIdeal P.1^(n+1):=by
   intro z hz
   refine Submodule.span_induction ?_ ⟨0,by simp[eval2UV]⟩ ?_ ?_ hz
   · intro y hy
     rw[Finset.mem_coe,Finset.mem_image] at hy
     rcases hy with ⟨i,_,rfl⟩
     refine⟨Polynomial.monomial (n-i) (Polynomial.monomial i (1:C)), ?_⟩
     rw[eval2UV_monomial,map_one,one_mul,sub_self]
     exact Ideal.zero_mem _
   · rintro z₁ z₂ _ _ ⟨G₁,hG₁⟩ ⟨G₂,hG₂⟩
     refine⟨G₁+G₂, ?_⟩
     rw[eval2UV_add,show z₁+z₂-(eval2UV (C:=C) G₁ u v+eval2UV (C:=C) G₂ u v) =
      (z₁-eval2UV (C:=C) G₁ u v)+(z₂-eval2UV (C:=C) G₂ u v) by ring]
     exact Ideal.add_mem _ hG₁ hG₂
   · rintro c z₁ hz₁ ⟨G₁,hG₁⟩
     let c₀:C:=P.ev c
     have hc_m:c-algebraMap C P.1 c₀∈maximalIdeal P.1:=
      (ProjModel.ClosedPt.ev_eq_zero_iff P _).mp (by simp[c₀,map_sub,P.ev.commutes])
     have hz₁_m:z₁∈maximalIdeal P.1^n:=by
      refine Submodule.span_induction ?_ (Ideal.zero_mem _)
       (fun _ _ _ _ h1 h2=>Ideal.add_mem _ h1 h2)
       (fun r _ _ h1=>Ideal.mul_mem_left _ r h1) hz₁
      intro y hy
      rw[Finset.mem_coe,Finset.mem_image] at hy
      rcases hy with ⟨i,hi,rfl⟩
      have hi_le:i≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hu_m:u∈maximalIdeal P.1:=hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)
      have hv_m:v∈maximalIdeal P.1:=hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hpow:u^i*v^(n-i)∈maximalIdeal P.1^i*maximalIdeal P.1^(n-i):=
       Ideal.mul_mem_mul (Ideal.pow_mem_pow hu_m i) (Ideal.pow_mem_pow hv_m (n-i))
      rwa[←pow_add,Nat.add_sub_of_le hi_le] at hpow
     refine⟨Polynomial.C (Polynomial.C c₀)*G₁, ?_⟩
     have hev_smul:eval2UV (C:=C) (Polynomial.C (Polynomial.C c₀)*G₁) u v =
       algebraMap C P.1 c₀*eval2UV (C:=C) G₁ u v:=by
      unfold eval2UV
      rw[Polynomial.eval₂_mul,Polynomial.eval₂_C]
      simp
     rw[smul_eq_mul,hev_smul]
     have hdecomp:c*z₁-algebraMap C P.1 c₀*eval2UV (C:=C) G₁ u v =
       (c-algebraMap C P.1 c₀)*z₁+algebraMap C P.1 c₀*(z₁-eval2UV (C:=C) G₁ u v):=by ring
     rw[hdecomp]
     refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hG₁)
     have hmul:=Ideal.mul_mem_mul hc_m hz₁_m
     rwa[pow_succ']
  obtain⟨G,hG⟩:=hstep r hr_span
  refine⟨F+G, ?_⟩
  rw[eval2UV_add,show x-(eval2UV (C:=C) F u v+eval2UV (C:=C) G u v) =
   r-eval2UV (C:=C) G u v by dsimp only[r];ring]
  exact hG
noncomputable def eval2UV_dU{R:Type*} [CommRing R][Algebra C R]
  (F:C[X][X])(u v:R):R:=
 eval2UV (C:=C) (polyCoeffDer (polyDerivDer (C:=C) (A:=C)) F) u v
noncomputable def eval2UV_dV{R:Type*} [CommRing R][Algebra C R]
  (F:C[X][X])(u v:R):R:=
 eval2UV (C:=C) F.derivative u v
lemma derivation_eval2UV{R:Type*} [CommRing R][Algebra C R]
  (D:Derivation C R R)(F:C[X][X])(u v:R):
  D (eval2UV (C:=C) F u v)=eval2UV_dU (C:=C) F u v*D u+eval2UV_dV (C:=C) F u v*D v:=by
 induction F using Polynomial.induction_on' with
 | add F₁ F₂ h₁ h₂=>
  rw[eval2UV_add,map_add,h₁,h₂]
  unfold eval2UV_dU eval2UV_dV
  rw[map_add,Polynomial.derivative_add,eval2UV_add,eval2UV_add]
  ring
 | monomial j p=>
  unfold eval2UV_dU eval2UV_dV
  have hcoeff:polyCoeffDer (polyDerivDer (C:=C) (A:=C)) (Polynomial.monomial j p) =
    Polynomial.monomial j p.derivative:=by
   ext k
   rw[coeff_polyCoeffDer,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
   by_cases h:j=k
   · subst h;simp[polyDerivDer]
   · simp[h]
  rw[hcoeff,Polynomial.derivative_monomial]
  unfold eval2UV
  rw[Polynomial.eval₂_monomial,Polynomial.eval₂_monomial,Polynomial.eval₂_monomial]
  simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
  rw[D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
  have hDp:D (Polynomial.aeval u p)=Polynomial.aeval u p.derivative*D u:=by
   have h:=derivation_aeval_eq (0:Derivation C C C) D (fun c=>by simp) p u
   have h0:polyCoeffDer (0:Derivation C C C) p=0:=by
    ext k;rw[coeff_polyCoeffDer];simp
   rw[h0,map_zero,zero_add] at h
   exact h
  rw[hDp]
  cases j with
  | zero=>simp
  | succ k=>
   simp only[Nat.add_sub_cancel,map_mul,map_natCast]
   ring
lemma derivation_mem_pow_of_mem_pow_succ{R:Type*} [CommRing R][Algebra C R]
  (D:Derivation C R R)(I:Ideal R):
  ∀(n:ℕ) {r:R},r∈I^(n+1)→D r∈I^n:=by
 intro n
 induction n with
 | zero=>intro r _;simp
 | succ k ih=>
  intro r hr
  rw[pow_succ] at hr
  refine Submodule.mul_induction_on hr ?_ ?_
  · intro a ha b hb
    rw[D.leibniz,smul_eq_mul,smul_eq_mul]
    refine Ideal.add_mem _ ?_ ?_
    · have:a*D b∈I^(k+1) * ⊤ := Ideal.mul_mem_mul ha trivial
      simpa using this
    · have hDa:D a∈I^k:=ih ha
      have hmul:=Ideal.mul_mem_mul hDa hb
      rw[←pow_succ] at hmul
      rw[mul_comm]
      exact hmul
  · intro x y hx hy
    rw[map_add];exact Ideal.add_mem _ hx hy
end OrdValHelpers
section SurfaceJacobianCanonical
variable{C K:Type*} [Field C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
theorem jac_params_ne_zero_and_div_mem[IsAlgClosed C](S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt){u v:P.1}
  (hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1)):
  jac (C:=C) u.1 v.1≠0 ∧
   ∀x y:P.1,jac (C:=C) x.1 y.1/jac (C:=C) u.1 v.1∈P.1:=by
 obtain⟨j,mj,hmj,hPj⟩:=P.2
 have:mj.IsPrime:=hmj.isPrime
 have:Algebra.FiniteType C (S.affineChart j):=S.affineChart_finiteType j
 have:IsFractionRing (S.affineChart j) K:=S.affineChart_isFractionRing j
 obtain⟨s,hs0,hsX,hsZ⟩:=exists_chart_der_denom (S.affineChart j) (derX C K) (derZ C K)
 have hAj_le_P:S.affineChart j≤P.1:=
  hPj.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime
 have hs_ne0:s.1≠0:=fun h0=>hs0 (Subtype.ext h0)
 have hP_derX:∀x:P.1,s.1*derX C K x.1∈P.1:=fun x=>by
  have hx:x.1∈locSubalgebra (S.affineChart j) mj:=(SetLike.ext_iff.mp hPj x.1).mp x.2
  exact(SetLike.ext_iff.mp hPj _).mpr (mul_der_mem_locSubalgebra (p:=mj) (D:=derX C K) hsX hx)
 have hP_derZ:∀x:P.1,s.1*derZ C K x.1∈P.1:=fun x=>by
  have hx:x.1∈locSubalgebra (S.affineChart j) mj:=(SetLike.ext_iff.mp hPj x.1).mp x.2
  exact(SetLike.ext_iff.mp hPj _).mpr (mul_der_mem_locSubalgebra (p:=mj) (D:=derZ C K) hsZ hx)
 let D₁:Derivation C P.1 P.1:=
  { toFun:=fun x=>⟨s.1*derX C K x.1,hP_derX x⟩
    map_add':=fun x y=>Subtype.ext (by
     change s.1*derX C K (x.1+y.1)=s.1*derX C K x.1+s.1*derX C K y.1
     rw[map_add,mul_add])
    map_smul':=fun c x=>Subtype.ext (by
     change s.1*derX C K (c•x.1)=c•(s.1*derX C K x.1)
     rw[(derX C K).map_smul,Algebra.smul_def,Algebra.smul_def];ring)
    map_one_eq_zero':=Subtype.ext (by change s.1*derX C K 1=0;simp)
    leibniz':=fun x y=>Subtype.ext (by
     change s.1*derX C K (x.1*y.1)=x.1*(s.1*derX C K y.1)+y.1*(s.1*derX C K x.1)
     rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring) }
 let D₂:Derivation C P.1 P.1:=
  { toFun:=fun x=>⟨s.1*derZ C K x.1,hP_derZ x⟩
    map_add':=fun x y=>Subtype.ext (by
     change s.1*derZ C K (x.1+y.1)=s.1*derZ C K x.1+s.1*derZ C K y.1
     rw[map_add,mul_add])
    map_smul':=fun c x=>Subtype.ext (by
     change s.1*derZ C K (c•x.1)=c•(s.1*derZ C K x.1)
     rw[(derZ C K).map_smul,Algebra.smul_def,Algebra.smul_def];ring)
    map_one_eq_zero':=Subtype.ext (by change s.1*derZ C K 1=0;simp)
    leibniz':=fun x y=>Subtype.ext (by
     change s.1*derZ C K (x.1*y.1)=x.1*(s.1*derZ C K y.1)+y.1*(s.1*derZ C K x.1)
     rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring) }
 let J:P.1→ P.1→ P.1:=fun x y=>D₁ x*D₂ y-D₂ x*D₁ y
 have hJ_val:∀x y:P.1,(J x y).1=s.1^2*jac (C:=C) x.1 y.1:=fun x y=>by
  change (s.1*derX C K x.1)*(s.1*derZ C K y.1) -
   (s.1*derZ C K x.1)*(s.1*derX C K y.1)=_
  unfold jac;ring
 have hJ_dvd:∀x y:P.1, ∃h:P.1,J x y=h*J u v:=by
  intro x y
  let I:Ideal P.1:=Ideal.span ({J u v}:Set P.1)
  suffices hmem:J x y∈I by
   obtain⟨h,hh⟩:=Ideal.mem_span_singleton.mp hmem
   exact⟨h,by rw[hh,mul_comm]⟩
  rw[←Ideal.Quotient.eq_zero_iff_mem]
  have hkrull:(⨅ n:ℕ,(maximalIdeal P.1^n)•(⊤ : Submodule P.1 (P.1 ⧸ I)))= ⊥ :=
   Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal P.1) (IsLocalRing.maximalIdeal.isMaximal P.1).ne_top
  rw[←Submodule.mem_bot (R:=P.1), ←hkrull,Submodule.mem_iInf]
  intro n
  obtain⟨F,hF⟩:=exists_poly_mod_pow_2D S P hmax (n+1) x
  obtain⟨G,hG⟩:=exists_poly_mod_pow_2D S P hmax (n+1) y
  set r₁:P.1:=x-eval2UV (C:=C) F u v
  set r₂:P.1:=y-eval2UV (C:=C) G u v
  have hx_eq:x=eval2UV (C:=C) F u v+r₁:=by dsimp only[r₁];ring
  have hy_eq:y=eval2UV (C:=C) G u v+r₂:=by dsimp only[r₂];ring
  have hDr₁1:D₁ r₁∈maximalIdeal P.1^n:=derivation_mem_pow_of_mem_pow_succ D₁ (maximalIdeal P.1) n hF
  have hDr₁2:D₂ r₁∈maximalIdeal P.1^n:=derivation_mem_pow_of_mem_pow_succ D₂ (maximalIdeal P.1) n hF
  have hDr₂1:D₁ r₂∈maximalIdeal P.1^n:=derivation_mem_pow_of_mem_pow_succ D₁ (maximalIdeal P.1) n hG
  have hDr₂2:D₂ r₂∈maximalIdeal P.1^n:=derivation_mem_pow_of_mem_pow_succ D₂ (maximalIdeal P.1) n hG
  have hJ_poly:J (eval2UV (C:=C) F u v) (eval2UV (C:=C) G u v) =
    (eval2UV_dU (C:=C) F u v*eval2UV_dV (C:=C) G u v -
     eval2UV_dV (C:=C) F u v*eval2UV_dU (C:=C) G u v)*J u v:=by
   dsimp only[J]
   rw[derivation_eval2UV D₁ F u v,derivation_eval2UV D₂ F u v,
    derivation_eval2UV D₁ G u v,derivation_eval2UV D₂ G u v]
   ring
  have hJ_diff:J x y-J (eval2UV (C:=C) F u v) (eval2UV (C:=C) G u v)∈maximalIdeal P.1^n:=by
   have hsplit:J x y-J (eval2UV (C:=C) F u v) (eval2UV (C:=C) G u v) =
     (D₁ r₁*D₂ y-D₂ r₁*D₁ y) +
     (D₁ (eval2UV (C:=C) F u v)*D₂ r₂-D₂ (eval2UV (C:=C) F u v)*D₁ r₂):=by
    dsimp only[J]
    rw[hx_eq,hy_eq,map_add,map_add,map_add,map_add]
    ring
   rw[hsplit]
   refine Ideal.add_mem _
    (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hDr₁1) (Ideal.mul_mem_right _ _ hDr₁2))
    (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hDr₂2) (Ideal.mul_mem_left _ _ hDr₂1))
  set d:P.1:=J x y-J (eval2UV (C:=C) F u v) (eval2UV (C:=C) G u v)
  have hmk_eq:Ideal.Quotient.mk I (J x y)=d•Ideal.Quotient.mk I (1:P.1):=by
   have hI_mem:J (eval2UV (C:=C) F u v) (eval2UV (C:=C) G u v)∈I:=by
    rw[hJ_poly];exact Ideal.mul_mem_left I _ (Ideal.subset_span rfl)
   have h0:Ideal.Quotient.mk I (J (eval2UV (C:=C) F u v) (eval2UV (C:=C) G u v))=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr hI_mem
   have h1:J x y=d+J (eval2UV (C:=C) F u v) (eval2UV (C:=C) G u v):=by dsimp only[d];ring
   rw[h1,map_add,h0,add_zero]
   change Ideal.Quotient.mk I d=Ideal.Quotient.mk I (d*1)
   rw[mul_one]
  rw[hmk_eq]
  exact Submodule.smul_mem_smul hJ_diff trivial
 have hJuv_ne0:J u v≠0:=by
  intro h0
  have hJ0:∀x y:P.1,jac (C:=C) x.1 y.1=0:=fun x y=>by
   obtain⟨h,hh⟩:=hJ_dvd x y
   rw[h0,mul_zero] at hh
   have hv:=congr_arg Subtype.val hh
   rw[hJ_val] at hv
   exact(mul_eq_zero.mp hv).resolve_left (pow_ne_zero 2 hs_ne0)
  obtain⟨a₁,b₁,hb₁',hX0⟩:=IsFractionRing.div_surjective (A:=P.1) (algebraMap (K0Field C) K (K0Field.X0 C))
  obtain⟨a₂,b₂,hb₂',hz0⟩:=IsFractionRing.div_surjective (A:=P.1) (algebraMap (K0Field C) K (K0Field.z0 C))
  have hb₁0:b₁.1≠0:=fun h=>nonZeroDivisors.ne_zero hb₁' (Subtype.ext h)
  have hb₂0:b₂.1≠0:=fun h=>nonZeroDivisors.ne_zero hb₂' (Subtype.ext h)
  have h1:=jac_div_div (C:=C) a₁.1 b₁.1 a₂.1 b₂.1 hb₁0 hb₂0
  have hX0':a₁.1/b₁.1=algebraMap (K0Field C) K (K0Field.X0 C):=hX0
  have hz0':a₂.1/b₂.1=algebraMap (K0Field C) K (K0Field.z0 C):=hz0
  rw[hX0',hz0',jac_X0_z0,mul_one,hJ0 a₁ a₂,hJ0 a₁ b₂,hJ0 b₁ a₂,hJ0 b₁ b₂] at h1
  simp only[mul_zero,sub_zero,add_zero] at h1
  exact mul_ne_zero (pow_ne_zero 2 hb₁0) (pow_ne_zero 2 hb₂0) h1
 have hjac_ne0:jac (C:=C) u.1 v.1≠0:=fun h0=>hJuv_ne0 (Subtype.ext (by
  rw[hJ_val,h0,mul_zero];rfl))
 refine⟨hjac_ne0,fun x y=> ?_⟩
 obtain⟨h,hh⟩:=hJ_dvd x y
 have hv:=congr_arg Subtype.val hh
 change (J x y).1=h.1*(J u v).1 at hv
 rw[hJ_val,hJ_val] at hv
 have hdiv:jac (C:=C) x.1 y.1/jac (C:=C) u.1 v.1=h.1:=by
  rw[div_eq_iff hjac_ne0]
  apply mul_left_cancel₀ (pow_ne_zero 2 hs_ne0)
  linear_combination hv
 rw[hdiv]
 exact h.2
theorem jac_div_jac_params_mem_primeDiv[IsAlgClosed C](S:SmoothProjSurface C K)
  {P:S.toProjModel.ClosedPt}{D:S.toProjModel.PrimeDiv}(hPD:P.onDiv D)
  {u v:P.1}(hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1))
  (x y:D.1):
  jac (C:=C) x.1 y.1/jac (C:=C) u.1 v.1∈D.1:=by
 have⟨hjac_ne0,hP_mem⟩:=jac_params_ne_zero_and_div_mem S P hmax
 obtain⟨j,mj,hmj,hPj⟩:=P.2
 have hAj_le_P:S.affineChart j≤P.1:=
  hPj.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) mj hmj.isPrime
 have hAj_le_D:S.affineChart j≤D.1:=hAj_le_P.trans hPD
 obtain⟨hp,_,_,hD_loc⟩:=D.eq_locSubalgebra_of_le j hAj_le_D
 set p:=(maximalIdeal D.1).comap (Subalgebra.inclusion hAj_le_D).toRingHom
 have:p.IsPrime:=hp
 have hx_loc:x.1∈locSubalgebra (S.affineChart j) p:=hD_loc ▸ x.2
 have hy_loc:y.1∈locSubalgebra (S.affineChart j) p:=hD_loc ▸ y.2
 obtain⟨a₁,b₁,hb₁,hx_eq⟩:=hx_loc
 obtain⟨a₂,b₂,hb₂,hy_eq⟩:=hy_loc
 have hb₁0:b₁.1≠0:=fun h0=>hb₁ (by have:b₁=0:=Subtype.ext h0;rw[this];exact p.zero_mem)
 have hb₂0:b₂.1≠0:=fun h0=>hb₂ (by have:b₂=0:=Subtype.ext h0;rw[this];exact p.zero_mem)
 have hb₁_inv:b₁.1⁻¹∈D.1:=hD_loc.symm ▸ ⟨1,b₁,hb₁,by simp[one_div]⟩
 have hb₂_inv:b₂.1⁻¹∈D.1:=hD_loc.symm ▸ ⟨1,b₂,hb₂,by simp[one_div]⟩
 have hquot:=jac_div_div (C:=C) a₁.1 b₁.1 a₂.1 b₂.1 hb₁0 hb₂0
 have hdiv_eq:jac (C:=C) x.1 y.1/jac (C:=C) u.1 v.1 =
   (b₁.1⁻¹)^2*(b₂.1⁻¹)^2 *
    (b₁.1*b₂.1*(jac (C:=C) a₁.1 a₂.1/jac (C:=C) u.1 v.1) -
     b₁.1*a₂.1*(jac (C:=C) a₁.1 b₂.1/jac (C:=C) u.1 v.1) -
     a₁.1*b₂.1*(jac (C:=C) b₁.1 a₂.1/jac (C:=C) u.1 v.1) +
     a₁.1*a₂.1*(jac (C:=C) b₁.1 b₂.1/jac (C:=C) u.1 v.1)):=by
  rw[hx_eq,hy_eq]
  have h1:=congr_arg (· / (b₁.1^2*b₂.1^2*jac (C:=C) u.1 v.1)) hquot
  field_simp [hb₁0,hb₂0,hjac_ne0] at h1 ⊢
  linear_combination h1
 rw[hdiv_eq]
 refine D.1.mul_mem (D.1.mul_mem (D.1.pow_mem hb₁_inv 2) (D.1.pow_mem hb₂_inv 2)) ?_
 refine D.1.add_mem (D.1.sub_mem (D.1.sub_mem ?_ ?_) ?_) ?_
 · exact D.1.mul_mem (D.1.mul_mem (hAj_le_D b₁.2) (hAj_le_D b₂.2))
    (hPD (hP_mem ⟨a₁.1,hAj_le_P a₁.2⟩ ⟨a₂.1,hAj_le_P a₂.2⟩))
 · exact D.1.mul_mem (D.1.mul_mem (hAj_le_D b₁.2) (hAj_le_D a₂.2))
    (hPD (hP_mem ⟨a₁.1,hAj_le_P a₁.2⟩ ⟨b₂.1,hAj_le_P b₂.2⟩))
 · exact D.1.mul_mem (D.1.mul_mem (hAj_le_D a₁.2) (hAj_le_D b₂.2))
    (hPD (hP_mem ⟨b₁.1,hAj_le_P b₁.2⟩ ⟨a₂.1,hAj_le_P a₂.2⟩))
 · exact D.1.mul_mem (D.1.mul_mem (hAj_le_D a₁.2) (hAj_le_D a₂.2))
    (hPD (hP_mem ⟨b₁.1,hAj_le_P b₁.2⟩ ⟨b₂.1,hAj_le_P b₂.2⟩))
theorem ordVal_jac_params_le[IsAlgClosed C](S:SmoothProjSurface C K)
  {P:S.toProjModel.ClosedPt}{D:S.toProjModel.PrimeDiv}(hPD:P.onDiv D)
  {u v:P.1}(hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1))
  {x y:D.1}(hxy:jac (C:=C) x.1 y.1≠0):
  S.ordVal D (jac (C:=C) u.1 v.1)≤S.ordVal D (jac (C:=C) x.1 y.1):=by
 have hjac_ne0:=(jac_params_ne_zero_and_div_mem S P hmax).1
 have hmem:=jac_div_jac_params_mem_primeDiv S hPD hmax x y
 have hnn:0≤S.ordVal D (jac (C:=C) x.1 y.1/jac (C:=C) u.1 v.1):=
  (dvrOrd_nonneg_iff D.1 (div_ne_zero hxy hjac_ne0)).mpr hmem
 rw[ordVal_div S D hxy hjac_ne0] at hnn
 omega
theorem ordVal_jac_params_indep[IsAlgClosed C](S:SmoothProjSurface C K)
  {D:S.toProjModel.PrimeDiv}
  {P₁ P₂:S.toProjModel.ClosedPt}(hP₁:P₁.onDiv D)(hP₂:P₂.onDiv D)
  {u₁ v₁:P₁.1}(hmax₁:maximalIdeal P₁.1=Ideal.span ({u₁,v₁}:Set P₁.1))
  {u₂ v₂:P₂.1}(hmax₂:maximalIdeal P₂.1=Ideal.span ({u₂,v₂}:Set P₂.1)):
  S.ordVal D (jac (C:=C) u₁.1 v₁.1)=S.ordVal D (jac (C:=C) u₂.1 v₂.1):=by
 have h1:=(jac_params_ne_zero_and_div_mem S P₁ hmax₁).1
 have h2:=(jac_params_ne_zero_and_div_mem S P₂ hmax₂).1
 exact le_antisymm
  (ordVal_jac_params_le S hP₁ hmax₁ (x:=⟨u₂.1,hP₂ u₂.2⟩) (y:=⟨v₂.1,hP₂ v₂.2⟩) h2)
  (ordVal_jac_params_le S hP₂ hmax₂ (x:=⟨u₁.1,hP₁ u₁.2⟩) (y:=⟨v₁.1,hP₁ v₁.2⟩) h1)
noncomputable def canonicalCoeff[IsAlgClosed C](S:SmoothProjSurface C K)
  (D:S.toProjModel.PrimeDiv):ℤ:=
 - S.ordVal D (jac (C:=C)
   (IsSmoothLocal2D.exists_regular_params (R:=D.exists_closedPt_onDiv.choose.1)).choose.1
   (IsSmoothLocal2D.exists_regular_params (R:=D.exists_closedPt_onDiv.choose.1)).choose_spec.choose.1)
lemma canonicalCoeff_eq_neg_ordVal_jac[IsAlgClosed C](S:SmoothProjSurface C K)
  {P:S.toProjModel.ClosedPt}{D:S.toProjModel.PrimeDiv}(hPD:P.onDiv D)
  {u v:P.1}(hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1)):
  canonicalCoeff S D= - S.ordVal D (jac (C:=C) u.1 v.1):=by
 unfold canonicalCoeff
 have hP0:=D.exists_closedPt_onDiv.choose_spec
 have hmax0:=
  (IsSmoothLocal2D.exists_regular_params (R:=D.exists_closedPt_onDiv.choose.1)).choose_spec.choose_spec.2.1
 rw[ordVal_jac_params_indep S hP0 hPD hmax0 hmax]
lemma canonicalCoeff_congr_subalg[IsAlgClosed C]{S₁ S₂:SmoothProjSurface C K}
  {D₁:S₁.toProjModel.PrimeDiv}{D₂:S₂.toProjModel.PrimeDiv}
  (hD:D₁.1=D₂.1):
  canonicalCoeff S₁ D₁=canonicalCoeff S₂ D₂:=by
 obtain⟨P₁,hP₁⟩:=D₁.exists_closedPt_onDiv
 obtain⟨P₂,hP₂⟩:=D₂.exists_closedPt_onDiv
 obtain⟨u₁,v₁,_,hmax₁,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P₁.1)
 obtain⟨u₂,v₂,_,hmax₂,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P₂.1)
 rw[canonicalCoeff_eq_neg_ordVal_jac S₁ hP₁ hmax₁,
  canonicalCoeff_eq_neg_ordVal_jac S₂ hP₂ hmax₂]
 have h1:=(jac_params_ne_zero_and_div_mem S₁ P₁ hmax₁).1
 have h2:=(jac_params_ne_zero_and_div_mem S₂ P₂ hmax₂).1
 have hle1:S₁.ordVal D₁ (jac (C:=C) u₁.1 v₁.1)≤S₁.ordVal D₁ (jac (C:=C) u₂.1 v₂.1):=
  ordVal_jac_params_le S₁ hP₁ hmax₁ (x:=⟨u₂.1,hD.symm ▸ hP₂ u₂.2⟩) (y:=⟨v₂.1,hD.symm ▸ hP₂ v₂.2⟩) h2
 have hle2:S₂.ordVal D₂ (jac (C:=C) u₂.1 v₂.1)≤S₂.ordVal D₂ (jac (C:=C) u₁.1 v₁.1):=
  ordVal_jac_params_le S₂ hP₂ hmax₂ (x:=⟨u₁.1,hD ▸ hP₁ u₁.2⟩) (y:=⟨v₁.1,hD ▸ hP₁ v₁.2⟩) h1
 have h1eq:S₁.ordVal D₁ (jac (C:=C) u₁.1 v₁.1)=S₂.ordVal D₂ (jac (C:=C) u₁.1 v₁.1):=
  ordVal_congr_subalg hD _
 have h2eq:S₁.ordVal D₁ (jac (C:=C) u₂.1 v₂.1)=S₂.ordVal D₂ (jac (C:=C) u₂.1 v₂.1):=
  ordVal_congr_subalg hD _
 omega
lemma finite_support_canonicalCoeff[IsAlgClosed C](S:SmoothProjSurface C K):
  { D:S.toProjModel.PrimeDiv | canonicalCoeff S D≠0 }.Finite:=by
 classical
 have hchart:∀j:Fin (S.numCoords+1),
   ∃F:Finset S.toProjModel.PrimeDiv,
    ∀D:S.toProjModel.PrimeDiv,S.affineChart j≤D.1→D∉F→canonicalCoeff S D=0:=by
  intro j
  have:Algebra.FiniteType C (S.affineChart j):=S.affineChart_finiteType j
  have:IsFractionRing (S.affineChart j) K:=S.affineChart_isFractionRing j
  obtain⟨s,hs0,hsX,hsZ⟩:=exists_chart_der_denom (S.affineChart j) (derX C K) (derZ C K)
  obtain⟨a₁,b₁,hb₁',hX0⟩:=IsFractionRing.div_surjective (A:=S.affineChart j)
   (algebraMap (K0Field C) K (K0Field.X0 C))
  obtain⟨a₂,b₂,hb₂',hz0⟩:=IsFractionRing.div_surjective (A:=S.affineChart j)
   (algebraMap (K0Field C) K (K0Field.z0 C))
  have hs_ne0:s.1≠0:=fun h=>hs0 (Subtype.ext h)
  have hb₁_ne0:b₁.1≠0:=fun h=>nonZeroDivisors.ne_zero hb₁' (Subtype.ext h)
  have hb₂_ne0:b₂.1≠0:=fun h=>nonZeroDivisors.ne_zero hb₂' (Subtype.ext h)
  refine⟨(S.principalDiv s.1).support ∪ (S.principalDiv b₁.1).support ∪ (S.principalDiv b₂.1).support, ?_⟩
  intro D hAj_le_D hnotF
  have hs_ord:S.ordVal D s.1=0:=by
   by_contra hne
   exact hnotF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finsupp.mem_support_iff.mpr (by rw[S.principalDiv_apply hs_ne0];exact hne))))
  have hb₁_ord:S.ordVal D b₁.1=0:=by
   by_contra hne
   exact hnotF (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finsupp.mem_support_iff.mpr (by rw[S.principalDiv_apply hb₁_ne0];exact hne))))
  have hb₂_ord:S.ordVal D b₂.1=0:=by
   by_contra hne
   exact hnotF (Finset.mem_union_right _
    (Finsupp.mem_support_iff.mpr (by rw[S.principalDiv_apply hb₂_ne0];exact hne)))
  obtain⟨hp,_,_,hD_loc⟩:=D.eq_locSubalgebra_of_le j hAj_le_D
  set p:=(maximalIdeal D.1).comap (Subalgebra.inclusion hAj_le_D).toRingHom
  obtain⟨m,hm,hpm⟩:=Ideal.exists_le_maximal p hp.ne_top
  have:m.IsPrime:=hm.isPrime
  let P:S.toProjModel.ClosedPt:=⟨locSubalgebra (S.affineChart j) m,j,m,hm,rfl⟩
  have:IsSmoothLocal2D P.1:=S.smooth_at P
  have hPD:P.onDiv D:=by
   change locSubalgebra (S.affineChart j) m≤D.1
   rw[hD_loc]
   rintro x ⟨a,t,ht,rfl⟩
   exact⟨a,t,fun htp=>ht (hpm htp),rfl⟩
  obtain⟨u,v,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P.1)
  rw[canonicalCoeff_eq_neg_ordVal_jac S hPD hmax]
  have hX0_in:algebraMap (K0Field C) K (K0Field.X0 C)∈D.1:=by
   have hX0_ne:algebraMap (K0Field C) K (K0Field.X0 C)≠0:=
    (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.X0_ne_zero C)
   have ha₁_ne:a₁.1≠0:=fun h0=>hX0_ne (by rw[←hX0];change a₁.1/b₁.1=0;rw[h0,zero_div])
   refine(dvrOrd_nonneg_iff D.1 hX0_ne).mp ?_
   rw[←hX0];change 0≤S.ordVal D (a₁.1/b₁.1)
   rw[ordVal_div S D ha₁_ne hb₁_ne0,hb₁_ord,sub_zero]
   exact(dvrOrd_nonneg_iff D.1 ha₁_ne).mpr (hAj_le_D a₁.2)
  have hz0_in:algebraMap (K0Field C) K (K0Field.z0 C)∈D.1:=by
   have hz0_ne:algebraMap (K0Field C) K (K0Field.z0 C)≠0:=
    (map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.z0_ne_zero C)
   have ha₂_ne:a₂.1≠0:=fun h0=>hz0_ne (by rw[←hz0];change a₂.1/b₂.1=0;rw[h0,zero_div])
   refine(dvrOrd_nonneg_iff D.1 hz0_ne).mp ?_
   rw[←hz0];change 0≤S.ordVal D (a₂.1/b₂.1)
   rw[ordVal_div S D ha₂_ne hb₂_ne0,hb₂_ord,sub_zero]
   exact(dvrOrd_nonneg_iff D.1 ha₂_ne).mpr (hAj_le_D a₂.2)
  have hle0:S.ordVal D (jac (C:=C) u.1 v.1)≤0:=by
   have h:=ordVal_jac_params_le S hPD hmax (x:=⟨_,hX0_in⟩) (y:=⟨_,hz0_in⟩)
    (by rw[jac_X0_z0];exact one_ne_zero)
   rw[jac_X0_z0,ordVal_one] at h
   exact h
  have hs2_jac_in:s.1^2*jac (C:=C) u.1 v.1∈D.1:=by
   have h1:s.1*derX C K u.1∈P.1:=mul_der_mem_locSubalgebra (p:=m) (D:=derX C K) hsX u.2
   have h2:s.1*derZ C K v.1∈P.1:=mul_der_mem_locSubalgebra (p:=m) (D:=derZ C K) hsZ v.2
   have h3:s.1*derZ C K u.1∈P.1:=mul_der_mem_locSubalgebra (p:=m) (D:=derZ C K) hsZ u.2
   have h4:s.1*derX C K v.1∈P.1:=mul_der_mem_locSubalgebra (p:=m) (D:=derX C K) hsX v.2
   have heq:s.1^2*jac (C:=C) u.1 v.1 =
     (s.1*derX C K u.1)*(s.1*derZ C K v.1)-(s.1*derZ C K u.1)*(s.1*derX C K v.1):=by
    unfold jac;ring
   rw[heq]
   exact hPD (P.1.sub_mem (P.1.mul_mem h1 h2) (P.1.mul_mem h3 h4))
  have hjac_ne0:=(jac_params_ne_zero_and_div_mem S P hmax).1
  have hge0:0≤S.ordVal D (jac (C:=C) u.1 v.1):=by
   have h:=(dvrOrd_nonneg_iff D.1 (mul_ne_zero (pow_ne_zero 2 hs_ne0) hjac_ne0)).mpr hs2_jac_in
   change 0≤S.ordVal D (s.1^2*jac (C:=C) u.1 v.1) at h
   rw[ordVal_mul S D (pow_ne_zero 2 hs_ne0) hjac_ne0,ordVal_pow S D hs_ne0 2,hs_ord] at h
   omega
  omega
 let F_all:Finset S.toProjModel.PrimeDiv:=Finset.univ.biUnion fun j=>(hchart j).choose
 refine F_all.finite_toSet.subset fun D hD=> ?_
 obtain⟨j,p,hp,_,_,hD_eq⟩:=D.2
 have hAj_le_D:S.affineChart j≤D.1:=
  hD_eq.symm ▸ @le_locSubalgebra C K _ _ _ (S.affineChart j) p hp
 by_contra hnot
 apply hD
 exact(hchart j).choose_spec D hAj_le_D fun hmem=>
  hnot (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hmem⟩))
noncomputable def canonicalDiv[IsAlgClosed C](S:SmoothProjSurface C K):S.Div:=
  open scoped Classical in
 Finsupp.onFinset (finite_support_canonicalCoeff S).toFinset (canonicalCoeff S)
  (fun _ h=>(Set.Finite.mem_toFinset _).mpr h)
lemma canonicalDiv_eq_neg_ordVal_jac[IsAlgClosed C](S:SmoothProjSurface C K)
  {P:S.toProjModel.ClosedPt}{D:S.toProjModel.PrimeDiv}(hPD:P.onDiv D)
  {u v:P.1}(hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1)):
  canonicalDiv S D= - S.ordVal D (jac (C:=C) u.1 v.1):=
 canonicalCoeff_eq_neg_ordVal_jac S hPD hmax
end SurfaceJacobianCanonical
section PoleDivs
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K][Algebra (K0Field C) K]
noncomputable def poleDivX(S:SmoothProjSurface C K):S.Div:=
 let f:K:=algebraMap (K0Field C) K (K0Field.X0 C)
  open scoped Classical in
 Finsupp.onFinset (S.principalDiv f).support (fun D=>max 0 (- S.ordVal D f))
  (fun D h=>by
   have hf0:f≠0:=(map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.X0_ne_zero C)
   rw[Finsupp.mem_support_iff,S.principalDiv_apply hf0]
   intro h0;exact h (by simp[h0]))
noncomputable def poleDivZ(S:SmoothProjSurface C K):S.Div:=
 let f:K:=algebraMap (K0Field C) K (K0Field.z0 C)
  open scoped Classical in
 Finsupp.onFinset (S.principalDiv f).support (fun D=>max 0 (- S.ordVal D f))
  (fun D h=>by
   have hf0:f≠0:=(map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.z0_ne_zero C)
   rw[Finsupp.mem_support_iff,S.principalDiv_apply hf0]
   intro h0;exact h (by simp[h0]))
lemma poleDivX_apply(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):
  poleDivX S D=max 0 (- S.ordVal D (algebraMap (K0Field C) K (K0Field.X0 C))):=rfl
lemma poleDivZ_apply(S:SmoothProjSurface C K)(D:S.toProjModel.PrimeDiv):
  poleDivZ S D=max 0 (- S.ordVal D (algebraMap (K0Field C) K (K0Field.z0 C))):=rfl
lemma poleDivX_nonneg(S:SmoothProjSurface C K):0≤poleDivX S:=
 fun D=>by rw[Finsupp.zero_apply,poleDivX_apply];exact le_max_left 0 _
end PoleDivs
section SurfaceCanonicalTheorems
variable{C K:Type*} [Field C][Field K][Algebra C K]
variable[Algebra (K0Field C) K][IsScalarTower C (K0Field C) K]
variable[FiniteDimensional (K0Field C) K][Algebra.IsSeparable (K0Field C) K]
theorem effective_different_nonneg[IsAlgClosed C](S:SmoothProjSurface C K):
  0≤canonicalDiv S+(2:ℤ)•poleDivX S+(2:ℤ)•poleDivZ S:=by
 intro D
 rw[Finsupp.zero_apply,Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
  smul_eq_mul,smul_eq_mul,poleDivX_apply,poleDivZ_apply]
 obtain⟨P,hPD⟩:=D.exists_closedPt_onDiv
 obtain⟨u,v,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P.1)
 rw[canonicalDiv_eq_neg_ordVal_jac S hPD hmax]
 let Xk:K:=algebraMap (K0Field C) K (K0Field.X0 C)
 let zk:K:=algebraMap (K0Field C) K (K0Field.z0 C)
 have hXk0:Xk≠0:=(map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.X0_ne_zero C)
 have hzk0:zk≠0:=(map_ne_zero_iff _ (algebraMap (K0Field C) K).injective).mpr (K0Field.z0_ne_zero C)
 by_cases hX:0≤S.ordVal D Xk
 · have hX_in:Xk∈D.1:=(dvrOrd_nonneg_iff D.1 hXk0).mp hX
   by_cases hz:0≤S.ordVal D zk
   · have hz_in:zk∈D.1:=(dvrOrd_nonneg_iff D.1 hzk0).mp hz
     have hle:=ordVal_jac_params_le S hPD hmax (x:=⟨Xk,hX_in⟩) (y:=⟨zk,hz_in⟩)
      (by rw[jac_X0_z0];exact one_ne_zero)
     rw[jac_X0_z0,ordVal_one] at hle
     have hmX:max 0 (- S.ordVal D Xk)=0:=max_eq_left (by omega)
     have hmz:max 0 (- S.ordVal D zk)=0:=max_eq_left (by omega)
     rw[hmX,hmz];omega
   · have hz_inv_in:zk⁻¹∈D.1:=
      (dvrOrd_nonneg_iff D.1 (inv_ne_zero hzk0)).mp (by change 0≤S.ordVal D zk⁻¹;rw[ordVal_inv S D hzk0];omega)
     have hne:jac (C:=C) Xk zk⁻¹≠0:=by rw[jac_X0_inv_z0];exact neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hzk0))
     have hle:=ordVal_jac_params_le S hPD hmax (x:=⟨Xk,hX_in⟩) (y:=⟨zk⁻¹,hz_inv_in⟩) hne
     rw[jac_X0_inv_z0,ordVal_neg,ordVal_pow S D (inv_ne_zero hzk0) 2,ordVal_inv S D hzk0] at hle
     have hmX:max 0 (- S.ordVal D Xk)=0:=max_eq_left (by omega)
     have hmz:max 0 (- S.ordVal D zk)= - S.ordVal D zk:=max_eq_right (by omega)
     rw[hmX,hmz];omega
 · have hX_inv_in:Xk⁻¹∈D.1:=
    (dvrOrd_nonneg_iff D.1 (inv_ne_zero hXk0)).mp (by change 0≤S.ordVal D Xk⁻¹;rw[ordVal_inv S D hXk0];omega)
   by_cases hz:0≤S.ordVal D zk
   · have hz_in:zk∈D.1:=(dvrOrd_nonneg_iff D.1 hzk0).mp hz
     have hne:jac (C:=C) Xk⁻¹ zk≠0:=by rw[jac_inv_X0_z0];exact neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hXk0))
     have hle:=ordVal_jac_params_le S hPD hmax (x:=⟨Xk⁻¹,hX_inv_in⟩) (y:=⟨zk,hz_in⟩) hne
     rw[jac_inv_X0_z0,ordVal_neg,ordVal_pow S D (inv_ne_zero hXk0) 2,ordVal_inv S D hXk0] at hle
     have hmX:max 0 (- S.ordVal D Xk)= - S.ordVal D Xk:=max_eq_right (by omega)
     have hmz:max 0 (- S.ordVal D zk)=0:=max_eq_left (by omega)
     rw[hmX,hmz];omega
   · have hz_inv_in:zk⁻¹∈D.1:=
      (dvrOrd_nonneg_iff D.1 (inv_ne_zero hzk0)).mp (by change 0≤S.ordVal D zk⁻¹;rw[ordVal_inv S D hzk0];omega)
     have hne:jac (C:=C) Xk⁻¹ zk⁻¹≠0:=by
      rw[jac_inv_X0_inv_z0];exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hXk0)) (pow_ne_zero 2 (inv_ne_zero hzk0))
     have hle:=ordVal_jac_params_le S hPD hmax (x:=⟨Xk⁻¹,hX_inv_in⟩) (y:=⟨zk⁻¹,hz_inv_in⟩) hne
     rw[jac_inv_X0_inv_z0,ordVal_mul S D (pow_ne_zero 2 (inv_ne_zero hXk0)) (pow_ne_zero 2 (inv_ne_zero hzk0)),
      ordVal_pow S D (inv_ne_zero hXk0) 2,ordVal_pow S D (inv_ne_zero hzk0) 2,
      ordVal_inv S D hXk0,ordVal_inv S D hzk0] at hle
     have hmX:max 0 (- S.ordVal D Xk)= - S.ordVal D Xk:=max_eq_right (by omega)
     have hmz:max 0 (- S.ordVal D zk)= - S.ordVal D zk:=max_eq_right (by omega)
     rw[hmX,hmz];omega
omit [Algebra (K0Field C) K] [IsScalarTower C (K0Field C) K] [FiniteDimensional (K0Field C) K]
 [Algebra.IsSeparable (K0Field C) K] in
lemma pullbackDiv_apply_strictTransform[IsAlgClosed C](S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt)(E:S.Div)(D:S.toProjModel.PrimeDiv):
  pullbackDiv (blowupPoint S P) S E
   (strictTransform (blowupPoint S P) S (blowupPoint_dominates S P) D)=E D:=by
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 let Ds:=strictTransform S' S hdom
 induction E using Finsupp.induction_linear with
 | zero=>simp
 | add E₁ E₂ h₁ h₂=>simp[map_add,h₁,h₂]
 | single D₀ n=>
  rw[show Finsupp.single D₀ n=n•Finsupp.single D₀ 1 by rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_smul,Finsupp.smul_apply,Finsupp.smul_apply,blowupPoint_pullback_prime S P D₀,
   Finsupp.add_apply,Finsupp.smul_apply,
   Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S P D),smul_zero,add_zero]
  by_cases hEq:D=D₀
  · subst hEq;simp
  · rw[Finsupp.single_eq_of_ne (fun h=>hEq (strictTransform_injective S' S hdom h)),
     Finsupp.single_eq_of_ne hEq]
theorem canonicalDiv_blowupPoint[IsAlgClosed C](S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt):
  canonicalDiv (blowupPoint S P) =
   pullbackDiv (blowupPoint S P) S (canonicalDiv S)+Finsupp.single (excDiv S P) 1:=by
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 let Ds:=strictTransform S' S hdom
 let E:=excDiv S P
 ext D'
 rw[Finsupp.add_apply]
 by_cases hD'E:D'=E
 · subst hD'E
   rw[Finsupp.single_eq_same]
   obtain⟨u,v,_,hmax,_,_⟩:=IsSmoothLocal2D.exists_regular_params (R:=P.1)
   have hmax':maximalIdeal P.1=Ideal.span ({v,u}:Set P.1):=by rw[hmax,Set.pair_comm]
   have⟨hv0,_,_,_,_⟩:=IsSmoothLocal2D.regular_params_of_maximalIdeal_eq_span_pair hmax'
   have hv0K:v.1≠0:=fun h0=>hv0 (Subtype.ext h0)
   have hjac_ne0:=(jac_params_ne_zero_and_div_mem S P hmax).1
   let g:K:=(jac (C:=C) u.1 v.1)⁻¹
   have hg0:g≠0:=inv_ne_zero hjac_ne0
   let K_away:S.Div:=canonicalDiv S-S.principalDiv g
   have haway_not:∀D∈K_away.support, ¬ P.onDiv D:=by
    intro D hD hPD
    apply Finsupp.mem_support_iff.mp hD
    dsimp only[K_away]
    rw[Finsupp.sub_apply,S.principalDiv_apply hg0,ordVal_inv S D hjac_ne0,
     canonicalDiv_eq_neg_ordVal_jac S hPD hmax,sub_self]
   have hpull_away:pullbackDiv S' S K_away E=0:=by
    have hsum:K_away= ∑D∈K_away.support,(K_away D)•Finsupp.single D 1:=by
     conv_lhs=>rw[←Finsupp.sum_single K_away]
     refine Finset.sum_congr rfl fun D _=> ?_
     rw[Finsupp.smul_single,smul_eq_mul,mul_one]
    have hsum_apply:∀(s:Finset S.toProjModel.PrimeDiv) (f:S.toProjModel.PrimeDiv→ S'.Div),
      (∑D∈s,f D) E= ∑D∈s,f D E:=fun s f=>by
     induction s using Finset.cons_induction with
     | empty=>simp
     | cons a s ha ih=>simp
    rw[hsum,map_sum,hsum_apply]
    refine Finset.sum_eq_zero fun D hD=> ?_
    rw[map_smul,Finsupp.smul_apply,pullbackDiv_single_of_not_onDiv S P (haway_not D hD),
     Finsupp.single_eq_of_ne (strictTransform_ne_excDiv S P D).symm,smul_zero]
   have hpull_E:pullbackDiv S' S (canonicalDiv S) E= - S'.ordVal E (jac (C:=C) u.1 v.1):=by
    have hsplit:canonicalDiv S=S.principalDiv g+K_away:=by dsimp only[K_away];abel
    rw[hsplit,map_add,Finsupp.add_apply,hpull_away,add_zero,pullbackDiv_principalDiv S' S g,
     S'.principalDiv_apply hg0,ordVal_inv S' E hjac_ne0]
   obtain⟨P₀,hP₀_le,ht_in,hP₀_E,hmax₀⟩:=excDiv_exists_closedPt_params S P hmax
   rw[canonicalDiv_eq_neg_ordVal_jac S' hP₀_E hmax₀,hpull_E]
   change-S'.ordVal E (jac (C:=C) v.1 (u.1/v.1))= - S'.ordVal E (jac (C:=C) u.1 v.1)+1
   rw[jac_blowup_right u.1 v.1 hv0K,ordVal_div S' E (neg_ne_zero.mpr hjac_ne0) hv0K,
    ordVal_neg,ordVal_excDiv_eq_multAt S P hv0]
   have hv_mult:multAt P.1 v=1:=by
    have hv_in:v∈maximalIdeal P.1:=hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hv_not2:v∉maximalIdeal P.1^2:=by
     intro hv2
     have hsf:(maximalIdeal P.1).spanFinrank=2:=by
      have h:=IsRegularLocalRing.spanFinrank_maximalIdeal (R:=P.1)
      rw[IsSmoothLocal2D.ringKrullDim_eq_two (R:=P.1)] at h
      exact_mod_cast h
     have hle_m:maximalIdeal P.1≤Ideal.span ({u}:Set P.1)⊔maximalIdeal P.1^2:=by
      conv_lhs=>rw[hmax]
      rw[Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
      exact⟨Ideal.mem_sup_left (Ideal.subset_span rfl),Ideal.mem_sup_right hv2⟩
     have heq_u:maximalIdeal P.1=Ideal.span ({u}:Set P.1):=by
      have hle_u:Ideal.span ({u}:Set P.1)≤ maximalIdeal P.1:=
       Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hmax.symm ▸ Ideal.subset_span (Set.mem_insert _ _)))
      have htop:(maximalIdeal P.1:Submodule P.1 P.1) ≤
        Ideal.span ({u}:Set P.1)⊔maximalIdeal P.1•(maximalIdeal P.1:Submodule P.1 P.1):=by
       rwa[smul_eq_mul, ←sq]
      have hfg:(maximalIdeal P.1).FG:=IsNoetherian.noetherian _
      have hle2:=Submodule.le_of_le_smul_of_le_jacobson hfg (IsLocalRing.ringJacobson_eq_maximalIdeal P.1).ge htop
      exact le_antisymm hle2 hle_u
     have hsf1:(maximalIdeal P.1).spanFinrank≤1:=by
      rw[heq_u]
      calc (Ideal.span ({u}:Set P.1)).spanFinrank
        ≤ ({u}:Set P.1).ncard:=Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton u)
       _=1:=Set.ncard_singleton u
     omega
    have hge1:1≤ multAt P.1 v:=(le_multAt_iff hv0 1).mpr (by simpa using hv_in)
    have hlt2:multAt P.1 v<2:=by
     by_contra hge2;push Not at hge2
     exact hv_not2 ((le_multAt_iff hv0 2).mp hge2)
    omega
   rw[hv_mult,Nat.cast_one]
   ring
 · rw[Finsupp.single_eq_of_ne hD'E,add_zero]
   obtain⟨D,rfl⟩:=exists_strictTransform_preimage_of_ne_excDiv S P hD'E
   rw[pullbackDiv_apply_strictTransform S P (canonicalDiv S) D]
   exact canonicalCoeff_congr_subalg (strictTransform_val S' S hdom D)
theorem blowup_adjunction_drop[IsAlgClosed C](S:SmoothProjSurface C K)
  (P:S.toProjModel.ClosedPt)(D:S.toProjModel.PrimeDiv):
  let S':=blowupPoint S P
  let Ds:=strictTransform S' S (blowupPoint_dominates S P)
  let m:ℤ:=(multAt P.1 (localEq S P D):ℤ)
  inter S (canonicalDiv S+Finsupp.single D 1) (Finsupp.single D 1) =
   inter S' (canonicalDiv S'+Finsupp.single (Ds D) 1) (Finsupp.single (Ds D) 1) +
    m*(m-1):=by
 dsimp only
 let S':=blowupPoint S P
 let hdom:=blowupPoint_dominates S P
 let Ds:=strictTransform S' S hdom
 let E:=excDiv S P
 let m:ℤ:=(multAt P.1 (localEq S P D):ℤ)
 have hDs:Finsupp.single (Ds D) 1=pullbackDiv S' S (Finsupp.single D 1)-m•Finsupp.single E 1:=by
  rw[blowupPoint_pullback_prime S P D];abel
 rw[canonicalDiv_blowupPoint S P,hDs]
 simp only[map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
  LinearMap.smul_apply,smul_eq_mul]
 rw[inter_pullback S P,inter_pullback S P,inter_pullback_excDiv S P,inter_pullback_excDiv S P,
  inter_comm S' (Finsupp.single E 1) (pullbackDiv S' S (Finsupp.single D 1)),
  inter_pullback_excDiv S P,inter_excDiv_self S P]
 ring
end SurfaceCanonicalTheorems
end SurfaceCanonical7000
