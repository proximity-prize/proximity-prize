import ProximityPrize.SubmissionLower.PolarValue90
import ProximityPrize.SubmissionLower.PortHighFinish

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (Shape FX Jet L atX seedEmbedding)
open K1_14_2 (Ambient toJet ODE jetMarkHom OnJet)
open K1_14_2_2 (Active sectionDegree RowCaps jetPlaneIncl fixedOn)
open MvPolynomial
variable {I J:Ideal Ambient}
open K1_14_2 (CoordinateRing JetSeedSection SeedField)
open K1_14_2_2_7 (cutComponents cutComponent_curve ConstantSeed movingComponents)
open K1_14_2_2 (weight dot)
open K1_14_2_2_4_1 (ambientToJet toJet_equiv)
lemma jet_universal (f:Ambient) : ∃P:Jet,toJet P=f:= by
  refine ⟨ambientToJet f,?_⟩
  rw [toJet_equiv]
  exact ambientToJet.symm_apply_apply _

lemma fibre_component {s : Polynomial K1.K} {z : K1.K} {G:ODE}
    (act:Active I) (face:FAxis I G) (on:OnJet I z s)
    (F:Jet) (proper:toJet F∉I) (through:toJet F∈fibre I s) :
    ∃J∈movingComponents I F, OnJet J z s ∧ fibre I s≤J := by
  obtain ⟨Y₀,ey⟩:=jet_universal (yo-cX (atX s))
  have small : I ⊔ Ideal.span {toJet Y₀}≤RingHom.ker (jetMarkHom z s):=by
    apply sup_le on
    rw [Ideal.span_singleton_le_iff_mem,ey]
    simp [RingHom.mem_ker,jetMarkHom,yo,cX]
  have ny:toJet Y₀∉I:=ey.symm ▸ y_not act (atX s)
  letI :(RingHom.ker (jetMarkHom z s)).IsPrime:=RingHom.ker_isPrime _
  obtain ⟨J,mj,j⟩:=Ideal.exists_minimalPrimes_le small
  obtain ⟨jp,jd⟩:=cutComponent_curve act ny (Q:=J) (Ideal.mem_minimalPrimesFinset.mpr mj)
  letI : J.IsPrime:=jp
  have iy: I ⊔ Ideal.span {toJet Y₀}≤J:=mj.1.2
  have my:toJet Y₀∈J:=(Ideal.span_singleton_le_iff_mem _).mp (sup_le_iff.mp iy).2
  have inc:=fibre_le_ideal act face (show OnJet J z s from j) (sup_le_iff.mp iy).1 (ey ▸ my)
  have incl:I ⊔ Ideal.span {toJet F}≤J:=sup_le (sup_le_iff.mp iy).1
    ((Ideal.span_singleton_le_iff_mem _).mpr (inc through))
  obtain ⟨L,ml,lj⟩:=Ideal.exists_minimalPrimes_le incl
  have lm:L∈cutComponents I F:=Ideal.mem_minimalPrimesFinset.mpr ml
  obtain ⟨lp,ld⟩:=cutComponent_curve act proper lm
  have eq:L=J:=by
    by_contra bad
    letI : L.IsPrime:=lp
    have d:=Ideal.ringKrullDim_quotient_succ_le_of_lt (lt_of_le_of_ne lj bad)
    change ringKrullDim (CoordinateRing J)+1≤ringKrullDim (CoordinateRing L) at d
    rw [ld,jd] at d
    contradiction
  exact ⟨J,Finset.mem_filter.mpr ⟨eq ▸ lm,nc_ideal jd j inc⟩,j,inc⟩

lemma fibre_card {G:ODE} (act:Active I) (face:FAxis I G)
    {T:Finset K1.K} {Z₀:K1.K→K1.K} {A:K1.K→Polynomial K1.K}
    (on:∀ z∈T,OnJet I (Z₀ z) (A z)) (inj:Set.InjOn A T)
    {F:Jet} {s:Shape} (sj:s.J≤s.B) (w:RowCaps F s) (proper:toJet F∉I)
    (all:∀z∈T,toJet F∈fibre I (A z)) : T.card ≤ dot (weight s 0) (sectionDegree I):= by
  let fam:=movingComponents I F
  let subset (Q:Ideal Ambient):=T.filter fun z=>OnJet Q (Z₀ z) (A z) ∧ fibre I (A z)≤Q
  have sub:T⊆fam.biUnion subset:=by
    intro z hz
    obtain ⟨J,m,j,b⟩:=fibre_component act face (on z hz) F proper (all z hz)
    exact Finset.mem_biUnion.mpr ⟨J,m,Finset.mem_filter.mpr ⟨hz,j,b⟩⟩
  have cap (Q:Ideal Ambient) (h:Q∈fam) : (subset Q).card≤finrank SeedField (JetSeedSection Q):=by
    obtain ⟨mq,nq⟩:=mem_filter.mp h
    obtain ⟨qp,qd⟩:=cutComponent_curve act proper mq
    apply le_trans _ (K1_14_2_2_7_1.proof Q qp qd nq).2.1
    apply Finset.card_le_one.mpr
    intro z hz y hy
    obtain ⟨mz,oz,_⟩:=mem_filter.mp hz
    obtain ⟨my,_,iy⟩:=mem_filter.mp hy
    have e:yo-cX (atX (A y))∈Q:=iy (Ideal.mem_sup_right <| Ideal.subset_span (by simp))
    have v:=RingHom.mem_ker.mp (oz e)
    simp [yo,cX,jetMarkHom] at v
    exact inj mz my (K1_14_3.scalar_atX_injective (sub_eq_zero.mp v))
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum cap).trans (P0_10R.Bridge.cut_seed_mass s I F sj act w proper)))

end Band78A1.Chart90
end

