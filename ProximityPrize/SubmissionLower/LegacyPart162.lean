import ProximityPrize.SubmissionLower.LegacyPart148
import ProximityPrize.SubmissionLower.LegacyPart154
import ProximityPrize.SubmissionLower.PluckerMobius
import ProximityPrize.SubmissionLower.LegacyPart157
import ProximityPrize.SubmissionLower.LegacyPart158
import ProximityPrize.SubmissionLower.LegacyPart182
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
set_option autoImplicit true
section
namespace K1_14_3R_1
noncomputable section
open K1 K1_14 K1_14_3 K1_14_2_6_2
private theorem partial_commute(i j:Fin 4):
  Function.Commute (coordDeriv i) (coordDeriv j):=by
 intro Q
 by_cases hij:i=j
 · subst j
   rfl
 apply MvPolynomial.ext
 intro d
 simp only[coordDeriv,MvPolynomial.coeff_pderiv,Finsupp.add_apply,Finsupp.single_apply,
  ite_eq_right hij,ite_eq_right (Ne.symm hij),add_zero]
 rw[add_right_comm d (Finsupp.single i 1) (Finsupp.single j 1)]
 ring
private theorem reverse_seed_contact{q:Surface}{P:Jet}{k:ℕ}
  {y v:SeedClosure}(hyv:OnSeedFibre q y v)(hk:k<p)
  (h:∀a b:ℕ,a+b<k→seedHasse 1 b (seedHasse 0 a P)∈q.asIdeal):
  K1_14_2_6.HasSeedContact (RingHom.ker (K1_14_2_6.genericSeedPoint y v)) P k:=by
 let T:=K1_14_2.toJet
 let g:=K1_14_2_6.genericSeedPoint y v
 have iter0 (r:ℕ) (Q:Jet):(coordDeriv 0)^[r] (T Q) =
   r.factorial•T (seedHasse 0 r Q):=seed_iter 0 r Q
 have iter1 (r:ℕ) (Q:Jet):(coordDeriv 1)^[r] (T Q) =
   r.factorial•T (seedHasse 1 r Q):=seed_iter 1 r Q
 have scale (i:Fin 4) (n r:ℕ) (Q:K1_14_2.Ambient):
   (coordDeriv i)^[r] (n•Q)=n•(coordDeriv i)^[r] Q:=by
  have hcomm:Function.Commute (coordDeriv i) (fun A:K1_14_2.Ambient=>n•A):=
   fun A=>map_nsmul (MvPolynomial.pderiv (R:=FX) i) n A
  exact(hcomm.iterate_left r) Q
 intro a b hab
 have hforward:T (seedHasse 1 b (seedHasse 0 a P))∈RingHom.ker g:=by
  change seedHasse 1 b (seedHasse 0 a P)∈(RingHom.ker g).comap T
  rw[seed_chart_ker hyv]
  exact h a b hab
 have hcomm:=((partial_commute 0 1).iterate_iterate a b) (T P)
 change (coordDeriv 0)^[a] ((coordDeriv 1)^[b] (T P)) =
  (coordDeriv 1)^[b] ((coordDeriv 0)^[a] (T P)) at hcomm
 have hleft:(coordDeriv 0)^[a] ((coordDeriv 1)^[b] (T P)) =
   b.factorial•a.factorial•T (seedHasse 0 a (seedHasse 1 b P)):=by
  rw[iter1,scale,iter0]
 have hright:(coordDeriv 1)^[b] ((coordDeriv 0)^[a] (T P)) =
   a.factorial•b.factorial•T (seedHasse 1 b (seedHasse 0 a P)):=by
  rw[iter0,scale,iter1]
 have he:=congrArg g (hleft.symm.trans (hcomm.trans hright))
 simp only[map_nsmul,RingHom.mem_ker.mp hforward,nsmul_zero] at he
 let:CharP SeedClosure p:=
  charP_of_injective_ringHom (algebraMap K SeedClosure).injective p
 have hp:=CharP.char_is_prime_of_two_le K p (by decide)
 have hfac (n:ℕ) (hn:n<p):(n.factorial:SeedClosure)≠0:=by
  intro hz
  exact(not_le_of_gt hn)
   (hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff SeedClosure p _).mp hz))
 simp only[nsmul_eq_mul] at he
 exact RingHom.mem_ker.mpr
  ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hfac b (by omega)))).resolve_left
   (hfac a (by omega)))
theorem proof:K1_14_3R.c1:=by
 intro q P k hq hk hP y v hyv
 let I:=RingHom.ker (K1_14_2_6.genericSeedPoint y v)
 have hjet:K1_14_2_6.HasJetContact P y v k:=
  K1_14_2_6_2.proof I (jet_chart hq hyv) P k hk (reverse_seed_contact hyv hk hP) y v rfl
 exact fibre_pow_of_hasse (fibreRow P) y v k hjet
end
end K1_14_3R_1
end
end

section
section Merged_PortHighFinish
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 900000
namespace P0_10R.Bridge
noncomputable section
open Polynomial
open P0 (p)
open K1_14 (Banks Shape Jet Equation Seeds FX seedHasse)
open K1_14_2 (Ambient toJet FibreRing mapGenericSeed mapGenericJets eval_toJet generic)
open K1_14_2_2 (Active dual)
open K1_14_3 (Surface Parent SeedClosure SeedField JetField JetClosure JetPlane seedFibreEval seedGeneric jetGeneric fixedEmbedding OrderAt ProjectedProduct)
open K1_14_2_6 (genericSeedPoint genericJetPoint)
open K1_14_2_2_4_1 (ambientToJet toJet_equiv)
open K1_14_2_6_1 (fibreHom seedMap jetMap seedPoint jetPoint)
open K1_14_3R_1 (seed_chart toJet_C toJet_y toJet_v toJet_seed jetCoordinates fractionCoordinates generic_C generic_Y generic_V seedGeneric_C)
def surfaceOf(I:Ideal Ambient)(hI:I.IsPrime):Surface:=
 ⟨I.comap toJet,hI.comap _⟩
private theorem fixed_chart(a b:SeedClosure):
  (genericJetPoint a b).comp (toJet.comp fixedEmbedding) =
   seedGeneric.comp jetCoordinates.symm.toRingHom:=by
 have hV:((genericJetPoint a b).comp (toJet.comp fixedEmbedding)) (Polynomial.X (R:=(Polynomial FX))) =
   (seedGeneric.comp jetCoordinates.symm.toRingHom) Polynomial.X:=by
  simp[fixedEmbedding,generic_V,toJet_v,genericJetPoint,seedGeneric,generic]
 apply Polynomial.ringHom_ext' _ hV
 have hY:(((genericJetPoint a b).comp (toJet.comp fixedEmbedding)).comp C)
   (Polynomial.X (R:=FX)) =
   ((seedGeneric.comp jetCoordinates.symm.toRingHom).comp C) Polynomial.X:=by
  simp[fixedEmbedding,generic_Y,toJet_y,genericJetPoint,seedGeneric,generic]
 apply Polynomial.ringHom_ext' _ hY
 ext x
 simp[fixedEmbedding,generic_C,toJet_C,genericJetPoint,seedGeneric_C]
private theorem surface_height{I:Ideal Ambient}(hI:I.IsPrime)(hh:I.height=2):
  (surfaceOf I hI).asIdeal.height=2:=by
 change (I.comap toJet).height=2
 rw[toJet_equiv]
 exact(ambientToJet.symm.height_comap I).trans hh
private theorem seed_side_of_active{I:Ideal Ambient}(hI:Active I):
  ∃y v,K1_14_3.OnSeedFibre (surfaceOf I hI.prime) y v ∧
   IsSeparable SeedField y∧IsSeparable SeedField v:=by
 obtain⟨f,hf,hsep⟩:= @fibreHom mapGenericSeed _ seedMap I hI.prime
  hI.seed_finite hI.seed_size.1 hI.seed_size.2
 refine⟨f (MvPolynomial.X 0),f (MvPolynomial.X 1), ?_,hsep _,hsep _⟩
 unfold K1_14_3.OnSeedFibre
 rw[←seed_chart, ←RingHom.comap_ker,seedPoint,hf]
 rfl
private theorem jet_side_transport{I:Ideal Ambient}(hI:I.IsPrime)
  (a b:SeedClosure)(hjker:RingHom.ker (genericJetPoint a b)=I)
  (ha:IsSeparable SeedField a)(hb:IsSeparable SeedField b):
  ∃g:Jet →+* JetClosure,
   g.comp fixedEmbedding=jetGeneric∧RingHom.ker g=(surfaceOf I hI).asIdeal ∧
   ∀i:Fin 2,IsSeparable JetField (g (C (C (MvPolynomial.X i)))):=by
 let e:=fractionCoordinates.symm
 let top:JetField →+* JetClosure:=algebraMap JetField JetClosure
 let:Algebra SeedField JetClosure:=(top.comp e.toRingHom).toAlgebra
 let l:SeedClosure →ₐ[SeedField] JetClosure:=
  IsAlgClosed.lift (R:=SeedField) (S:=SeedClosure) (M:=JetClosure)
 let F:=l.toRingHom.comp ((genericJetPoint a b).comp toJet)
 have hscalar (x:SeedField):
   l (algebraMap SeedField SeedClosure x)=algebraMap JetField JetClosure (e x):=by
  exact l.commutes x
 refine⟨F, ?_, ?_, ?_⟩
 · apply RingHom.ext
   intro x
   change l ((genericJetPoint a b).comp (toJet.comp fixedEmbedding) x)=_
   rw[fixed_chart,RingHom.comp_apply]
   change l (algebraMap SeedField SeedClosure (algebraMap Seeds SeedField
    (jetCoordinates.symm x)))=_
   rw[hscalar]
   change top (e (algebraMap Seeds SeedField (jetCoordinates.symm x))) =
    top (algebraMap JetPlane JetField x)
   apply congrArg top
   apply fractionCoordinates.injective
   rw[RingEquiv.apply_symm_apply]
   exact(IsFractionRing.ringEquivOfRingEquiv_algebraMap (A:=JetPlane)
    (K:=JetField) (B:=Seeds) (L:=SeedField) jetCoordinates.symm x).symm
 · change RingHom.ker (l.toRingHom.comp ((genericJetPoint a b).comp toJet))=_
   rw[RingHom.ker_comp_of_injective _ l.injective, ←RingHom.comap_ker,hjker]
   rfl
 · have hs (x:SeedClosure) (hx:IsSeparable SeedField x):IsSeparable JetField (l x):=by
    have hx':(minpoly SeedField x).Separable:=hx
    apply(hx'.map (f:=e.toRingHom)).of_dvd
    apply minpoly.dvd
    rw[aeval_def,Polynomial.eval₂_map]
    change (minpoly SeedField x).eval₂ (algebraMap SeedField JetClosure) (l x)=0
    rw[←aeval_def,aeval_algHom_apply l,minpoly.aeval,map_zero]
   intro i
   fin_cases i
   · change IsSeparable JetField (l ((genericJetPoint a b) (toJet (C (C (MvPolynomial.X 0))))))
     rw[toJet_seed]
     simpa[genericJetPoint] using hs a ha
   · change IsSeparable JetField (l ((genericJetPoint a b) (toJet (C (C (MvPolynomial.X 1))))))
     rw[toJet_seed]
     simpa[genericJetPoint] using hs b hb
theorem parent_of_dual{I:Ideal Ambient}(hI:Active I)(hh:I.height=2)(hj:dual I):
  Parent (surfaceOf I hI.prime):=by
 obtain⟨g,hg,hsep⟩:= @fibreHom mapGenericJets _ jetMap I hI.prime hI.jet_finite hj hI.jet_lt
 have hker:RingHom.ker (genericJetPoint (g (MvPolynomial.X 0)) (g (MvPolynomial.X 1)))=I:=by
  rw[jetPoint,hg]
 exact⟨surface_height hI.prime hh,seed_side_of_active hI,
  jet_side_transport hI.prime _ _ hker (hsep _) (hsep _)⟩
end
end P0_10R.Bridge
end
namespace P0_10R.Bridge
section
private theorem donor_2_1:K1_14_2_2_7_2.c1:=
 K1_14_2_2_7_2_1.proof
private theorem donor_2_2_1:K1_14_2_2_7_2_2.c1:=
 K1_14_2_2_7_2_2_1.proof
private theorem donor_2_2_2:K1_14_2_2_7_2_2.c2:=
 K1_14_2_2_7_2_2_2.proof
private theorem donor_2_2_3:K1_14_2_2_7_2_2.c3:=
 K1_14_2_2_7_2_2_3.proof
private theorem donor_2_2:K1_14_2_2_7_2.c2:=
 K1_14_2_2_7_2_2.of_children donor_2_2_1 donor_2_2_2 donor_2_2_3
private theorem donor_2_3:K1_14_2_2_7_2.c3:=
 K1_14_2_2_7_2_3.proof
private theorem donor_2_4:K1_14_2_2_7_2.c4:=
 K1_14_2_2_7_2_4.proof
private theorem donor_2_5:K1_14_2_2_7_2.c5:=
 K1_14_2_2_7_2_5.proof
theorem cut_seed_mass:K1_14_2_2_7.c2:=
 K1_14_2_2_7_2.of_children donor_2_1 donor_2_2 donor_2_3 donor_2_4 donor_2_5
private theorem donor_3_1:K1_14_2_2_7_3.c1:=
 K1_14_2_2_7_3_1.proof
private theorem donor_3_2:K1_14_2_2_7_3.c2:=
 K1_14_2_2_7_3_2.proof
private theorem donor_3_3_1_1:K1_14_2_2_7_3_3_1.c1:=
 K1_14_2_2_7_3_3_1_1.proof
private theorem donor_3_3_1_2:K1_14_2_2_7_3_3_1.c2:=
 K1_14_2_2_7_3_3_1_2.proof
private theorem donor_3_3_1_3:K1_14_2_2_7_3_3_1.c3:=
 K1_14_2_2_7_3_3_1_3.proof
private theorem donor_3_3_1_4:K1_14_2_2_7_3_3_1.c4:=
 K1_14_2_2_7_3_3_1_4.proof
private theorem donor_3_3_1:K1_14_2_2_7_3_3.c1:=
 K1_14_2_2_7_3_3_1.of_children donor_3_3_1_1 donor_3_3_1_2 donor_3_3_1_3 donor_3_3_1_4
private theorem donor_3_3_2:K1_14_2_2_7_3_3.c2:=
 K1_14_2_2_7_3_3_2.proof
private theorem donor_3_3:K1_14_2_2_7_3.c3:=
 K1_14_2_2_7_3_3.of_children donor_3_3_1 donor_3_3_2
theorem cut_ordinate_mass:K1_14_2_2_7.c3:=
 K1_14_2_2_7_3.of_children donor_3_1 donor_3_2 donor_3_3
private theorem donor_4_1:K1_14_2_2_7_4.c1:=
 K1_14_2_2_7_4_1.proof
private theorem donor_4_2:K1_14_2_2_7_4.c2:=
 K1_14_2_2_7_4_2.proof
private theorem donor_4_3:K1_14_2_2_7_4.c3:=
 K1_14_2_2_7_4_3.proof
private theorem donor_4_4_1:K1_14_2_2_7_4_4.c1:=
 K1_14_2_2_7_4_4_1.proof
private theorem donor_4_4_2:K1_14_2_2_7_4_4.c2:=
 K1_14_2_2_7_4_4_2.proof
private theorem donor_4_4_3:K1_14_2_2_7_4_4.c3:=
 K1_14_2_2_7_4_4_3.proof
private theorem donor_4_4_4:K1_14_2_2_7_4_4.c4:=
 K1_14_2_2_7_4_4_4.proof
private theorem donor_4_4_5:K1_14_2_2_7_4_4.c5:=
 K1_14_2_2_7_4_4_5.proof
private theorem donor_4_4_6:K1_14_2_2_7_4_4.c6:=
 K1_14_2_2_7_4_4_6.proof
private theorem donor_4_4_7_1:K1_14_2_2_7_4_4_7.c1:=
 K1_14_2_2_7_4_4_7_1.proof
private theorem donor_4_4_7_2:K1_14_2_2_7_4_4_7.c2:=
 K1_14_2_2_7_4_4_7_2.proof
private theorem donor_4_4_7:K1_14_2_2_7_4_4.c7:=
 K1_14_2_2_7_4_4_7.of_children donor_4_4_7_1 donor_4_4_7_2
private theorem donor_4_4_8:K1_14_2_2_7_4_4.c8:=
 K1_14_2_2_7_4_4_8.proof
private theorem donor_4_4:K1_14_2_2_7_4.c4:=
 K1_14_2_2_7_4_4.of_children
  donor_4_4_1 donor_4_4_2 donor_4_4_3 donor_4_4_4 donor_4_4_5 donor_4_4_6 donor_4_4_7 donor_4_4_8
theorem cut_constant_count:K1_14_2_2_7.c4:=
 K1_14_2_2_7_4.of_children donor_4_1 donor_4_2 donor_4_3 donor_4_4
end
section
private theorem donor_1_1_1:K1_14_2_4_1_1.c1:=
 K1_14_2_4_1_1_1.proof
private theorem donor_1_1_2:K1_14_2_4_1_1.c2:=
 K1_14_2_4_1_1_2.proof
theorem donor_1_1:K1_14_2_4_1.c1:=
 K1_14_2_4_1_1.of_children donor_1_1_1 donor_1_1_2
private theorem donor_1_2_1:K1_14_2_4_1_2.c1:=
 K1_14_2_4_1_2_1.proof
private theorem donor_1_2_2:K1_14_2_4_1_2.c2:=
 K1_14_2_4_1_2_2.proof
theorem donor_1_2:K1_14_2_4_1.c2:=
 K1_14_2_4_1_2.of_children donor_1_2_1 donor_1_2_2
private theorem donor_1_3_1:K1_14_2_4_1_3.c1:=
 K1_14_2_4_1_3_1.proof
private theorem donor_1_3_2_1:K1_14_2_4_1_3_2.c1:=
 K1_14_2_4_1_3_2_1.proof
private theorem donor_1_3_2_2:K1_14_2_4_1_3_2.c2:=
 K1_14_2_4_1_3_2_2.proof
private theorem donor_1_3_2:K1_14_2_4_1_3.c2:=
 K1_14_2_4_1_3_2.of_children donor_1_3_2_1 donor_1_3_2_2
private theorem donor_1_3_3_1:K1_14_2_4_1_3_3.c1:=
 K1_14_2_4_1_3_3_1.proof
private theorem donor_1_3_3_2:K1_14_2_4_1_3_3.c2:=
 K1_14_2_4_1_3_3_2.proof
private theorem donor_1_3_3_3:K1_14_2_4_1_3_3.c3:=
 K1_14_2_4_1_3_3_3.proof
private theorem donor_1_3_3:K1_14_2_4_1_3.c3:=
 K1_14_2_4_1_3_3.of_children donor_1_3_3_1 donor_1_3_3_2 donor_1_3_3_3
theorem donor_1_3:K1_14_2_4_1.c3:=
 K1_14_2_4_1_3.of_children donor_1_3_1 donor_1_3_2 donor_1_3_3
private theorem donor_1_4_1:K1_14_2_4_1_4.c1:=
 K1_14_2_4_1_4_1.proof
private theorem donor_1_4_2:K1_14_2_4_1_4.c2:=
 K1_14_2_4_1_4_2.proof
private theorem donor_1_4_3:K1_14_2_4_1_4.c3:=
 K1_14_2_4_1_4_3.proof
theorem donor_1_4:K1_14_2_4_1.c4:=
 K1_14_2_4_1_4.of_children donor_1_4_1 donor_1_4_2 donor_1_4_3
private theorem donor_1_5_1:K1_14_2_4_1_5.c1:=
 K1_14_2_4_1_5_1.proof
private theorem donor_1_5_2:K1_14_2_4_1_5.c2:=
 K1_14_2_4_1_5_2.proof
theorem donor_1_5:K1_14_2_4_1.c5:=
 K1_14_2_4_1_5.of_children donor_1_5_1 donor_1_5_2
private theorem donor_3_1_1:K1_14_2_4_3_1.c1:=
 K1_14_2_4_3_1_1.proof
private theorem donor_3_1_2:K1_14_2_4_3_1.c2:=
 K1_14_2_4_3_1_2.proof
private theorem donor_3_1_P0_10RBridgeRootDonors:K1_14_2_4_3.c1:=
 K1_14_2_4_3_1.of_children donor_3_1_1 donor_3_1_2
private theorem donor_3_2_1:K1_14_2_4_3_2.c1:=
 K1_14_2_4_3_2_1.proof
private theorem donor_3_2_2:K1_14_2_4_3_2.c2:=
 K1_14_2_4_3_2_2.proof
private theorem donor_3_2_P0_10RBridgeRootDonors:K1_14_2_4_3.c2:=
 K1_14_2_4_3_2.of_children donor_3_2_1 donor_3_2_2
theorem root_embedding:K1_14_2_4.c3:=
 K1_14_2_4_3.of_children donor_3_1_P0_10RBridgeRootDonors donor_3_2_P0_10RBridgeRootDonors
end
end P0_10R.Bridge
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1200000
namespace P0_10R_1
noncomputable section
open P0 (K p)
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_2 K1_14_3_2 Polynomial
open K1_14_3 (SeedCover seed_count joinCovers joinCovers_degree joinCovers_points joinCovers_covers scalar_atX_injective)
open scoped BigOperators Classical
open K1_14_2_2_2_3 (jetEquiv jetEquiv_apply)
open K1_14_2_2_2_5_1 (properPair_height)
theorem section_bound:K1_14_2_2_2.c4:=
 K1_14_2_2_2_4.of_children K1_14_2_2_2_4_1.proof K1_14_2_2_2_4_2.proof K1_14_2_2_2_4_3.proof
theorem seed_projection:K1_14_2_2_2.c6:=
 K1_14_2_2_2_6.of_children K1_14_2_2_2_6_1.proof K1_14_2_2_2_6_2.proof
private theorem height_le{I:Ideal Ambient}(hI:I.IsPrime)
  (hdim:ringKrullDim (CoordinateRing I)=2):I.height≤2:=by
 let x:PrimeSpectrum Ambient:=⟨I,hI⟩
 have hc:Order.coheight x=2:=by
  rw[ringKrullDim_quotient] at hdim
  change Order.krullDim (Set.Ici x)=2 at hdim
  rw[←Order.coheight_eq_krullDim_Ici] at hdim
  exact WithBot.coe_injective hdim
 have hd:ringKrullDim Ambient=4:=by simp[ringKrullDim_eq_zero_of_field]
 have hh:(↑(Order.height x+Order.coheight x):WithBot ℕ∞)≤ringKrullDim Ambient:=by
  rw[ringKrullDim,Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun y:PrimeSpectrum Ambient=>
   Order.height y+Order.coheight y) x)
 rw[hc, ←x.height_eq_orderHeight,hd] at hh
 have hh':I.height+2≤(2:ℕ∞)+2:=WithBot.coe_le_coe.mp hh
 exact(ENat.add_le_add_iff_right (by simp:(2:ℕ∞)≠ ⊤)).mp hh'
theorem component_height{P Q:Jet}{I:Ideal Ambient}(hp:ProperPair P Q)
  (hI:I.IsPrime)(hdim:ringKrullDim (CoordinateRing I)=2)
  (hP:toJet P∈I)(hQ:toJet Q∈I):I.height=2:=by
 let J:=I.comap K1_14_2_2_2_3.jetEquiv.toRingHom
 let:J.IsPrime:=hI.comap _
 have hP':P∈J:=by change K1_14_2_2_2_3.jetEquiv P∈I;rwa[jetEquiv_apply]
 have hQ':Q∈J:=by change K1_14_2_2_2_3.jetEquiv Q∈I;rwa[jetEquiv_apply]
 exact le_antisymm (height_le hI hdim)
  ((K1_14_2_2_2_3.jetEquiv.height_comap I) ▸ properPair_height hp J hP' hQ')
theorem ordinary_cover(f:Equation)(hi:Irreducible f)(hd:0<f.natDegree)
  (hp:f.natDegree<p):
  ∃S:Finset (Ideal Ambient),
   (∀I∈S,I.IsPrime∧ringKrullDim (CoordinateRing I)=2∧I.height=2 ∧
    FiniteSections I∧toJet (C f)∈I) ∧
   Fits S (ordinaryBudget (ordinarySeedDegree f) f.natDegree) ∧
   ∀z R,atMark f z R=0→ ∃I∈S,OnJet I z R:=by
 obtain⟨g,a,hclear,hproper,hfCaps,hgCaps⟩:=K1_14_3_4_2.proof f hi hd hp
 obtain⟨S,hS,hcover⟩:=K1_14_2_2_2_3.proof _ _ hproper
 obtain⟨hfinite,hfits⟩:=section_bound _ _ hproper
  ⟨0,f.natDegree,0,ordinarySeedDegree f⟩ ⟨0,f.natDegree,1,ordinarySeedDegree f⟩
  (Nat.zero_le _) hd hfCaps hgCaps S hS
 refine⟨S, ?_, ?_, ?_⟩
 · intro I hI
   obtain⟨hprime,hdim,hrow,hcut⟩:=hS I hI
   exact⟨hprime,hdim,component_height hproper hprime hdim hrow hcut,hfinite I hI,hrow⟩
 · intro k
   have h:=hfits k
   fin_cases k<;>simpa[residualBudget,ordinaryBudget,two_mul,Nat.add_mul] using h
 · intro z R hz
   exact hcover z R (by simpa[jetAt,atMark] using hz) (K1_14_3R.chainCutter_zero hclear hz)
end
end P0_10R_1
end
section
set_option maxHeartbeats 800000
namespace P0_10R_2
noncomputable section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_4 Polynomial
open K1_14_2_2_4_1 (factor_caps natDegree_zero_of_factors dvd_of_dvd_residual toJet_equiv ambientToJet)
structure SharedGcd{P Q:Jet} {s t:Shape} (A:FixedPart P s) (B:FixedPart Q t) where
 ordinary:Equation
 left:Jet
 right:Jet
 ordinary_ne:ordinary≠0
 left_ne:left≠0
 right_ne:right≠0
 left_factor:P=fixedIncl A.equation*(C ordinary*left)
 right_factor:Q=fixedIncl B.equation*(C ordinary*right)
 relativelyPrime:IsRelPrime (toJet left) (toJet right)
 seed_le:seedDegree ordinary≤ s.U
 ordinate_le:ordinary.natDegree≤ s.B
 left_caps:RowCaps left (residualShape s (seedDegree ordinary) ordinary.natDegree)
 right_caps:RowCaps right (residualShape t (seedDegree ordinary) ordinary.natDegree)
theorem sharedGcd{P Q:Jet}{s t:Shape}(A:FixedPart P s)(B:FixedPart Q t)
  (hP:P≠0)(hQ:Q≠0)(hPs:RowCaps P s)(hQs:RowCaps Q t)
  (hno:K1_14_3.NoMovingCommon P Q):Nonempty (SharedGcd A B):=by
 let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 let:UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
 let:UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
 let gcdJet:GCDMonoid Jet:=UniqueFactorizationMonoid.toGCDMonoid Jet
 let D:Jet:=gcdJet.gcd A.residual B.residual
 obtain⟨L,R,hL,hR,hrel⟩:= @extract_gcd Jet _ gcdJet A.residual B.residual
 change A.residual=D*L at hL
 change B.residual=D*R at hR
 have hF:P=fixedIncl A.equation*(D*L):=
  A.factorization.trans (congrArg (fixedIncl A.equation * ·) hL)
 have hG:Q=fixedIncl B.equation*(D*R):=
  B.factorization.trans (congrArg (fixedIncl B.equation * ·) hR)
 have hFL:=right_ne_zero_of_mul (hF ▸ hP)
 have hGR:=right_ne_zero_of_mul (hG ▸ hQ)
 have hDne:=left_ne_zero_of_mul hFL
 have hDdeg:D.natDegree=0:=by
  apply natDegree_zero_of_factors
  intro F hIrr hfd
  by_contra hpos
  have hleft:=hfd.trans (gcdJet.gcd_dvd_left A.residual B.residual)
  have hright:=hfd.trans (gcdJet.gcd_dvd_right A.residual B.residual)
  obtain⟨G,hG⟩:=hno F hIrr (dvd_of_dvd_residual A hleft)
   (dvd_of_dvd_residual B hright) (Nat.pos_of_ne_zero hpos)
  exact A.stripped G (hG ▸ hIrr) (hG ▸ hleft)
 let H:=D.coeff 0
 have hD:D=C H:=eq_C_of_natDegree_eq_zero hDdeg
 have hH:H≠0:=fun hz=>hDne (by rw[hD,hz,map_zero])
 rw[hD] at hF hG
 obtain⟨hFu,hFb,hLc⟩:=factor_caps hP hH hPs hF
 obtain⟨_,_,hRc⟩:=factor_caps hQ hH hQs hG
 have hprime:IsRelPrime (toJet L) (toJet R):=by
  have hr:=(@gcd_isUnit_iff_isRelPrime Jet _ gcdJet L R).mp hrel
  rw[toJet_equiv]
  intro E hEL hER
  have h1:ambientToJet E∣L:=by
   simpa using map_dvd ambientToJet.toRingHom hEL
  have h2:ambientToJet E∣R:=by
   simpa using map_dvd ambientToJet.toRingHom hER
  simpa using (hr h1 h2).map ambientToJet.symm.toRingHom
 exact⟨⟨H,L,R,hH,right_ne_zero_of_mul hFL,right_ne_zero_of_mul hGR,
  hF,hG,hprime,hFu,hFb,hLc,hRc⟩⟩
end
end P0_10R_2
end
end
end Merged_PortHighFinish
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_UpperBranch3
section Merged_UpperBranch3
section Merged_UpperBase
set_option autoImplicit true
namespace P1_7
section
open K1_14 (Shape)
structure Bank where
 shape:Shape
 nodeRows:ℕ
 poleMoment:ℕ
structure Stage where
 reserve:ℕ
 free:Bank
 moving:Bank
end
section
noncomputable section
open Polynomial
open P1 (K p node twist)
open K1_14 (L FX Seeds Equation Shape Jet Banks SeedBound liftPoly graphEval atX atMark jetAt triangle slots shapeSum)
open K1_14_3 (Surface Parent)
open scoped BigOperators
def debit(h:ℕ)(t:Bank):=
 triangle t.shape.U*t.nodeRows+2*h*(t.shape.U+1)*t.poleMoment
end
end
end P1_7
end Merged_UpperBase
section Merged_UpperBranch3
set_option autoImplicit true
namespace P1_7_3
noncomputable section
section
open K1 K1_14 K1_14_2 K1_14_2_4
open K1_14_2_4_1
open scoped Polynomial
open K1_14_2_4_1 (chartEvaluation)
open P0_10R.Bridge (donor_1_1 donor_1_2 donor_1_3 donor_1_4 donor_1_5)
private theorem generic_separability{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g}
  (R:PrimitiveRoot C₀ J g)(hg:0<g)(hgp:g<p):
  (R.equation.map (insertX C₀)).Separable:=by
 let F:=R.equation.map (insertX C₀)
 let:CharP (ConstantSeedX C₀) p:=
  charP_of_injective_ringHom ((extendX C₀).comp seedEmbedding).injective p
 have hdeg:F.natDegree=g:=
  (Polynomial.natDegree_map_eq_of_injective
   (IsFractionRing.injective (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)) _).trans R.degree
 have hgc:(g:ConstantSeedX C₀)≠0:=by
  intro hz
  have hp:=(CharP.cast_eq_zero_iff (ConstantSeedX C₀) p g).mp hz
  exact(not_le_of_gt hgp) (Nat.le_of_dvd hg hp)
 refine(Polynomial.separable_iff_derivative_ne_zero R.irreducible).mpr ?_
 intro hd
 have hz:=congrArg (fun Q:(Polynomial (ConstantSeedX C₀))=>Q.coeff (g-1)) hd
 have hsucc:g-1+1=g:=Nat.sub_add_cancel hg
 have hcast:(↑(g-1)+1:ConstantSeedX C₀)=(g:ConstantSeedX C₀):=by
  simpa only[Nat.cast_add,Nat.cast_one] using
   congrArg (fun k:ℕ=>(k:ConstantSeedX C₀)) hsucc
 rw[Polynomial.coeff_derivative,Polynomial.coeff_zero,hcast,hsucc] at hz
 change F.coeff g*(g:ConstantSeedX C₀)=0 at hz
 rw[show F.coeff g=F.leadingCoeff by rw[←hdeg,Polynomial.coeff_natDegree]] at hz
 exact(mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr R.irreducible.ne_zero) hgc) hz
theorem chartResultant_proper{C₀:ConstantSeeds} [Fact (Irreducible C₀)] {J g n}
  {R:PrimitiveRoot C₀ J g}(A:CoefficientChart R n)(hg:0<g)(hgp:g<p):
  parameterInclusion n (chartResultant A.equation g)∉chartBase A:=by
 let ev:=(chartBaseMap A).comp (parameterInclusion n)
 let F:=R.equation.map (insertX C₀)
 let a:=insertConstant C₀ (A.scale:ConstantSeedField C₀)
 have ha:IsUnit (Polynomial.C a):=
  (show IsUnit (A.scale:ConstantSeedField C₀) from A.scale.isUnit).map
   (Polynomial.C.comp (insertConstant C₀))
 have hFdeg:F.natDegree=g:=
  (Polynomial.natDegree_map_eq_of_injective
   (IsFractionRing.injective (Polynomial (ConstantSeedField C₀)) (ConstantSeedX C₀)) _).trans R.degree
 have hG:(equationAtX A.equation).map ev=Polynomial.C a*F:=by
  rw[equationAtX,Polynomial.map_map,chartEvaluation A, ←Polynomial.map_map,
   A.generic_eq,Polynomial.map_mul,Polynomial.map_C]
  rfl
 have hGdeg:(Polynomial.C a*F).natDegree=g:=
  (Polynomial.natDegree_C_mul (isUnit_iff_ne_zero.mp (Polynomial.isUnit_C.mp ha))).trans hFdeg
 have hsep:=(generic_separability R hg hgp).unit_mul ha
 have hres:=Polynomial.resultant_derivative_ne_zero_of_separable _ hsep
 rw[hGdeg, ←hG,Polynomial.derivative_map,Polynomial.resultant_map_map] at hres
 exact fun h=>hres (RingHom.mem_ker.mp h)
theorem regular_chart(T:Finset K)(z:K→K)(s:K→(Polynomial K))
  (J:Ideal RootAmbient)(g H:ℕ)(hg:0<g)(hgp:g<p)
  (hcurve:SmallRootCurve J g H)(hinj:Set.InjOn z (T:Set K))
  (hmark:∀γ∈T,OnRoot J (z γ) (s γ)):
  ∃U⊆T,(T \ U).card≤taylorPower g*H ∧
   ∃n:ℕ,Nonempty (RegularChart U s g H n):=by
 classical
 obtain⟨hJ,C₀,hC₀,hseed,hsf,hs,hyf,hy⟩:=hcurve
 let:Fact (Irreducible C₀):=⟨hC₀⟩
 obtain⟨R⟩:=donor_1_1 C₀ J g hJ hseed hsf hs hg
 obtain⟨n,A,t,hbase,hpoints,hroots⟩:=donor_1_2 C₀ J g R T z s hmark
 have hheight:=donor_1_3 C₀ J g H n R A hg hyf hy
 obtain⟨hdim,hslices⟩:=donor_1_4 C₀ J g H n R A hheight hyf hy
 let q:=chartResultant A.equation g
 let point (γ:K):=baseMark (z γ) (t γ)
 let U:=T.filter fun γ=>MvPolynomial.aeval (point γ) (parameterInclusion n q)≠0
 have hU:U⊆T:=Finset.filter_subset _ _
 have hpt:Set.InjOn point (T:Set K):=by
  intro γ hγ η hη heq
  apply hinj hγ hη
  apply seedEmbedding.injective
  exact congrFun heq (Sum.inl 0)
 have hbad_inj:Set.InjOn point ((T \ U:Finset K):Set K):=
  hpt.mono (by
   intro γ hγ
   exact(Finset.mem_sdiff.mp hγ).1)
 have hbudget:=donor_1_5 n H (chartBase A) (RingHom.ker_isPrime (chartBaseMap A)) hheight q
  (chartResultant_proper A hg hgp) (T \ U) point hbad_inj (by
   intro γ hγ
   obtain⟨hγT,hγU⟩:=Finset.mem_sdiff.mp hγ
   refine⟨hbase γ hγT, ?_⟩
   by_contra hn
   exact hγU (Finset.mem_filter.mpr ⟨hγT,hn⟩))
 have hsrc:(chartSource A).IsPrime:=
  ((Ideal.span_singleton_prime R.irreducible.ne_zero).mpr
   (UniqueFactorizationMonoid.irreducible_iff_prime.mp R.irreducible)).comap (chartRootMap A)
 refine⟨U,hU,hbudget.trans (Nat.mul_le_mul_right H (chartResultant_degree A.degree hg)),
  n,⟨{
   equation:=A.equation
   equation_degree:=A.degree
   parameter:=t
   source:=chartSource A
   source_prime:=hsrc
   source_dim:=hdim
   slices:=hslices
   lies_on:=fun γ hγ=>hpoints γ (hU hγ)
   root:=fun γ hγ=>hroots γ (hU hγ)
   simple:= ?_ }⟩⟩
 intro γ hγ
 exact simple_of_resultant A.degree hg (hroots γ (hU hγ)) (Finset.mem_filter.mp hγ).2
end
section
open P1 (K I node)
open K1_14 (FX L seedEmbedding)
open K1_14_2_4 hiding specialize
open Polynomial MvPolynomial Finset ProximityPrize.Benchmark
open scoped BigOperators
open K1_14_2_4 (proper_section_card)
def persistentNodes(w:I→K)(U:Finset K)(s:K→(Polynomial K)):Finset I:=by
 classical
 exact univ.filter fun i=> ∀γ∈U,(s γ).eval (node i)=w i
theorem hits_persistent{w U s}{γ:K}(hγ:γ∈U){i:I}
  (hi:i∈persistentNodes w U s):(s γ).eval (node i)=w i:=by
 classical
 exact(mem_filter.mp hi).2 γ hγ
theorem section_bounds{n g H t:ℕ}{U:Finset K}{s:K→(Polynomial K)}{w:I→K}
  (A:RegularChart U s g H n)(ht:0<t)(hdistinct:Set.InjOn s (U:Set K))
  (C:TaylorForms n (ordinateBound t g) (taylorPower t))
  (hrec:∀γ∈U,C.Recovers (A.parameter γ) (s γ)):
  ∀i:I,(∃γ∈U,(s γ).eval (node i)≠w i) →
   (U.filter fun γ=>(s γ).eval (node i)=w i).card ≤
    taylorPower t*(g*H)+ordinateBound t g*H:=by
 classical
 let a:=ordinateBound t g
 let b:=taylorPower t
 let D:=b*(g*H)+a*H
 have ha:0<a:=by simp[a,ordinateBound]
 have hb:0<b:=by dsimp[b,taylorPower];omega
 let P:=linearIdeal a b A.source
 let M:=bidegreeMap (Fin n) FX a b
 let v (γ:K):=markedPoint (A.parameter γ) (s γ)
 let point (γ:K):=monomialPoint (bidegreeExponents (Fin n) a b) (v γ)
 have hP:P.IsPrime:=A.source_prime.comap M
 let _:P.IsPrime:=hP
 have hdim_eq:(affineHilbertPolynomial P).natDegree =
   (affineHilbertPolynomial A.source).natDegree:=
  natDegree_affineHilbertPolynomial_comap_bidegreeMap ha hb _
 have hdim:=hdim_eq.trans_le A.source_dim
 have hdeg (h:(affineHilbertPolynomial P).natDegree=1):affineDegree P≤(D:ℚ):=
  P0_10R.Bridge.root_embedding n a b (g*H) H ha hb A.source A.source_prime (hdim_eq.symm.trans h) A.slices
 have eval_linear (γ:K) (F:LinearRing n a b):
   MvPolynomial.aeval (point γ) F=MvPolynomial.aeval (v γ) (M F):=by
  rw[show M=monomialMap FX (bidegreeExponents (Fin n) a b) from
   bidegreeMap_eq_monomialMap a b]
  exact aeval_monomialPoint _ _
 have hpoints (γ:K) (hγ:γ∈U):point γ∈zeroLocus FX P:=by
  intro F hF
  rw[eval_linear]
  exact A.lies_on γ hγ _ hF
 have hinj:Set.InjOn point (U:Set K):=by
  intro γ hγ η hη heq
  have hv:=(monomialPoint_injective (fun i=>
   single_mem_bidegreeExponents ha hb i):Function.Injective
   (monomialPoint (E:=FX) (bidegreeExponents (Fin n) a b))) heq
  exact hdistinct hγ hη (Polynomial.map_injective _ (algebraMap K L).injective
   (IsFractionRing.injective (Polynomial L) FX (congrFun hv none)))
 have hsection (i:I) (hmiss:∃γ∈U,(s γ).eval (node i)≠w i):
   (U.filter fun γ=>(s γ).eval (node i)=w i).card≤D:=by
  let x:=node i
  let y:=w i
  let q:=C.numerator x-MvPolynomial.C (seedEmbedding y)*C.denominator
  have hq:q∈restrictBidegree (Fin n) FX a b:=by
   refine Submodule.sub_mem _ (C.numerator_bound x) ?_
   rw[←MvPolynomial.smul_eq_C_mul]
   exact Submodule.smul_mem _ _ C.denominator_bound
  let Q:=bidegreeLift q hq
  have hcut (γ:K) (hγ:γ∈U):
    MvPolynomial.aeval (point γ) Q=0↔(s γ).eval x=y:=by
   have hr:=hrec γ hγ
   change MvPolynomial.aeval (v γ) C.denominator≠0 ∧
    (∀x,MvPolynomial.aeval (v γ) (C.numerator x) =
     MvPolynomial.aeval (v γ) C.denominator*seedEmbedding ((s γ).eval x)) at hr
   rw[eval_linear,show M Q=q from bidegreeMap_bidegreeLift q hq]
   dsimp only[q]
   rw[map_sub,map_mul,MvPolynomial.aeval_C,Algebra.algebraMap_self_apply,hr.2 x,
    sub_eq_zero,mul_comm (seedEmbedding y),mul_right_inj' hr.1]
   exact seedEmbedding.injective.eq_iff
  have hproper:Q∉P:=by
   obtain⟨γ,hγ,hγmiss⟩:=hmiss
   exact fun hQ=>hγmiss ((hcut γ hγ).mp (hpoints γ hγ Q hQ))
  refine proper_section_card _ point (hinj.mono (filter_subset _ _)) hproper
   (totalDegree_bidegreeLift_le_one q hq) (fun γ hγ=> ?_) hdim hdeg
  obtain⟨hγU,hγhit⟩:=mem_filter.mp hγ
  exact mem_zeroLocus_sup_span_singleton_iff.mpr ⟨hpoints γ hγU,(hcut γ hγU).mpr hγhit⟩
 exact hsection
end
section
open K1 (K I node)
open K1_14 (FX L seedEmbedding)
open K1_14_2_4_2 (center)
open Polynomial Finset ProximityPrize.Benchmark
open scoped BigOperators
private theorem mapped_node_ne_center(x:K):seedEmbedding x≠center:=by
 intro h
 exact(Polynomial.X_ne_C (algebraMap K L x))
  ((IsFractionRing.injective (Polynomial L) FX) h.symm)
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem linear_interpolation_weights{E:Type} [Field E]
  (nodes:I→E)(hnodesInj:Function.Injective nodes)
  (ξ:E)(hne:∀i,nodes i≠ξ)
  (sites:Finset I)(d t:ℕ)(hdt:d≤ sites.card+t)
  (w:I→E)(x:E):
  ∃c:E, ∃a:Fin (t+1)→E, ∀P:(Polynomial E),P.natDegree≤d →
   (∀i∈sites,P.eval (nodes i)=w i) →
   P.eval (x)=c + ∑j,a j*(taylor ξ P).coeff j:=by
 classical
 let V:=degreeLE E (d:WithBot ℕ)
 let evalAtNodes:V →ₗ[E] (sites→E):=LinearMap.pi fun i=>
  (leval (nodes i)).comp V.subtype
 let jets:V →ₗ[E] (Fin (t+1)→E):=LinearMap.pi fun j=>
  ((lcoeff E (j:ℕ)).comp (taylor ξ)).comp V.subtype
 let data:V →ₗ[E] (sites→E)×(Fin (t+1)→E):=evalAtNodes.prod jets
 have hker:LinearMap.ker data= ⊥ := by
  rw[LinearMap.ker_eq_bot']
  intro P hP
  have hn (i:sites):P.1.eval (nodes i)=0:=by
   exact congrFun (congrArg Prod.fst hP) i
  have hj (j:Fin (t+1)):(taylor ξ P.1).coeff j=0:=by
   exact congrFun (congrArg Prod.snd hP) j
  have hdvd:Polynomial.X^(t+1)∣taylor ξ P.1:=
   X_pow_dvd_iff.mpr fun j hj'=>hj ⟨j,hj'⟩
  obtain⟨Q,hQ⟩:=hdvd
  by_cases hQ0:Q=0
  · apply Subtype.ext
    have hz:taylor ξ P.1=0:=by rw[hQ,hQ0,mul_zero]
    rw[←taylor_zero P.1, ←neg_add_cancel ξ, ←taylor_taylor,hz,map_zero]
    rfl
  · have hdeg:t+1+Q.natDegree≤d:=by
     have hd:=natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp P.2)
     rwa[←natDegree_taylor P.1 ξ,hQ,natDegree_mul (pow_ne_zero _ X_ne_zero) hQ0,
      natDegree_X_pow] at hd
    let site (i:I):=nodes i-ξ
    have hinj:Function.Injective site:=fun i j h=>
     hnodesInj (sub_left_inj.mp h)
    have hroots (i:I) (hi:i∈sites):Q.eval (site i)=0:=by
     have h:=hn ⟨i,hi⟩
     rw[←sub_add_cancel (nodes i) ξ, ←taylor_eval,hQ,
      eval_mul,eval_pow,eval_X] at h
     exact(mul_eq_zero.mp h).resolve_left
      (pow_ne_zero _ (sub_ne_zero.mpr (hne i)))
    have hc:=FrobeniusLocator.Strata.root_nodes_card_le site hinj Q hQ0 sites hroots
    omega
 have hleft:∃lift:((sites→E)×(Fin (t+1)→E)) →ₗ[E] V,
   lift.comp data=LinearMap.id:=by
  apply LinearMap.exists_leftInverse_of_injective
  exact hker
 obtain⟨lift,hlift⟩:=hleft
 let value:=((leval (x)).comp V.subtype).comp lift
 let fixed:sites→E:=fun i=>w i
 let unit (j:Fin (t+1)):Fin (t+1)→E:=Pi.single j 1
 refine⟨value (fixed,0),(fun j=>value (0,unit j)), ?_⟩
 intro P hP hnodes
 let P':V:=⟨P,mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hP)⟩
 let v:=jets P'
 have hdata:data P'=(fixed,0) + ∑j,v j•((0:sites→E),unit j):=by
  have hsum:(∑j,v j•unit j)=v:=by
   funext i
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   rw[Finset.sum_eq_single i]
   · simp[unit]
   · intro j _ hji
     simp[unit,Pi.single_eq_of_ne hji.symm]
   · simp
  have hpairs:(∑j,v j•((0:sites→E),unit j))=((0:sites→E),v):=by
   apply Prod.ext
   · change (LinearMap.fst E (sites→E) (Fin (t+1)→E))
       (∑j,v j•((0:sites→E),unit j))=0
     rw[map_sum]
     simp
   · change (LinearMap.snd E (sites→E) (Fin (t+1)→E))
       (∑j,v j•((0:sites→E),unit j))=v
     rw[map_sum]
     exact hsum
  rw[hpairs]
  change (evalAtNodes P',v)=_
  rw[show evalAtNodes P'=fixed from funext fun i=>hnodes i i.property]
  simp
 have hval:value (data P')=P.eval (x):=by
  change (lift (data P')).1.eval (x)=_
  rw[show lift (data P')=P' from DFunLike.congr_fun hlift P']
 rw[hdata,map_add,map_sum] at hval
 rw[←hval]
 congr 1
 apply sum_congr rfl
 intro j _
 rw[map_smul,smul_eq_mul,mul_comm]
 rfl
theorem interpolation_weights(sites:Finset I)(d t:ℕ)(hdt:d≤ sites.card+t)
  (w:I→K)(x:K):
  ∃c:FX, ∃a:Fin (t+1)→FX, ∀P:(Polynomial FX),P.natDegree≤d →
   (∀i∈sites,P.eval (seedEmbedding (node i))=seedEmbedding (w i)) →
   P.eval (seedEmbedding x)=c + ∑j,a j*(taylor center P).coeff j:=
 linear_interpolation_weights (seedEmbedding ∘ node)
  (seedEmbedding.injective.comp IRSProfile.domain.injective) center
  (fun i=>mapped_node_ne_center (node i)) sites d t hdt (seedEmbedding ∘ w) (seedEmbedding x)
end
section
open K1 (K I node p)
open K1_14 (L FX seedEmbedding liftPoly atX)
open K1_14_2_4 K1_14_2_4_2 MvPolynomial
open K1_14_6_1 (derivativeAt)
open scoped Polynomial BigOperators
open K1_14_2_4_2 (eval_center factorial_ne_zero)
private def jetNumerator{n:ℕ}(f:SourceRing n)(t:ℕ):
  Fin (t+1)→ SourceRing n:=
 Fin.cases (separant f^taylorPower t*ordinate) fun i=>
  (((i.val+1).factorial:FX)⁻¹) •
   (separant f^(taylorPower t-(2*i.val+1))*cleared f i.val)
private theorem jet_pad{t:ℕ}(i:Fin t):
  taylorPower t-(2*i.val+1)+(2*i.val+1)=taylorPower t:=by
 have hi:=i.isLt
 unfold taylorPower
 omega
private theorem jet_bound{n g t:ℕ}{f:SourceRing n}(hg:0<g)
  (hf:f∈box n g 1)(j:Fin (t+1)):
  jetNumerator f t j∈box n (ordinateBound t g) (taylorPower t):=by
 have hsep:=separant_bound hf
 refine Fin.cases ?_ (fun i=> ?_) j
 · simpa only[jetNumerator,Fin.cases_zero,ordinateBound,Nat.add_comm,Nat.add_zero,
    Nat.mul_one] using
    mul_mem_restrictBidegree (box_pow hsep (taylorPower t)) (ordinate_mem (n:=n))
 · simp only[jetNumerator,Fin.cases_succ]
   apply(box _ _ _).smul_mem
   have hpad:=jet_pad i
   have h:=mul_mem_restrictBidegree (box_pow hsep (taylorPower t-(2*i.val+1)))
    (cleared_bound hg hf i.val)
   have hy:(taylorPower t-(2*i.val+1))*(g-1)+(1+(2*i.val+1)*(g-1)) =
     ordinateBound t g:=by
    calc
     _=1+(taylorPower t-(2*i.val+1)+(2*i.val+1))*(g-1):=by ring
     _=_:=by rw[hpad,ordinateBound]
   rwa[hy, ←Nat.add_mul,hpad,Nat.mul_one] at h
private theorem jet_eval{n t:ℕ}(htp:t<p)(f:SourceRing n)
  (v:Fin n→ L)(S:(Polynomial K))(hroot:markEval v S f=0)(j:Fin (t+1)):
  markEval v S (jetNumerator f t j) =
   markEval v S (separant f^taylorPower t) *
    (Polynomial.taylor center (S.map seedEmbedding)).coeff j:=by
 refine Fin.cases ?_ (fun i=> ?_) j
 · simp only[jetNumerator,Fin.cases_zero,map_mul,Fin.val_zero,
    Polynomial.taylor_coeff_zero,eval_center]
   rw[show markEval v S ordinate=atX S from eval_X _]
 · let a:=markEval v S (separant f)
   let j':=i.val+1
   have hjp:j'<p:=(Nat.succ_le_of_lt i.isLt).trans_lt htp
   have hfactor:derivativeAt S j' =
     (j'.factorial:FX)*(Polynomial.taylor center (S.map seedEmbedding)).coeff j':=by
    rw[Polynomial.taylor_coeff,Polynomial.hasseDeriv_map,eval_center]
    have h:=congrFun (Polynomial.factorial_smul_hasseDeriv (R:=K) j') S
    dsimp only[derivativeAt]
    rw[←h,LinearMap.smul_apply]
    simp only[nsmul_eq_mul,atX,liftPoly,Polynomial.map_mul,
     Polynomial.map_natCast,map_mul,map_natCast]
   simp only[jetNumerator,Fin.cases_succ,MvPolynomial.smul_eq_C_mul,map_mul,map_pow,
    MvPolynomial.eval_C,eval_cleared _ _ _ hroot,Fin.val_succ]
   change (j'.factorial:FX)⁻¹ *
    (a^(taylorPower t-(2*i.val+1))*(a^(2*i.val+1)*derivativeAt S j')) =
     a^taylorPower t*_
   rw[hfactor]
   calc
    _=((j'.factorial:FX)*(j'.factorial:FX)⁻¹) *
      (a^(taylorPower t-(2*i.val+1))*a^(2*i.val+1)) *
      (Polynomial.taylor center (S.map seedEmbedding)).coeff j':=by ring
    _=_:=by rw[mul_inv_cancel₀ (factorial_ne_zero hjp),one_mul, ←pow_add,jet_pad i]
theorem persistent_taylor{n d t g:ℕ}(sites:Finset I)(w:I→K)
  (hdt:d≤ sites.card+t)(htp:t<p)(hg:0<g)
  (f:FamilyEquation n)(hf:FamilyDegree f g):
  ∃C:TaylorForms n (ordinateBound t g) (taylorPower t),
   ∀(v:Fin n→ L) (S:(Polynomial K)),S.natDegree≤d →
    (∀i∈sites,S.eval (node i)=w i) →
    (specialize f v).eval (liftPoly S)=0 →
    (specialize f v).derivative.eval (liftPoly S)≠0→ C.Recovers v S:=by
 classical
 choose c a hweights using fun x=>interpolation_weights sites d t hdt w x
 let F:=flatten f
 let D:=separant F^taylorPower t
 have hF:=flatten_bound hf
 have hD:D∈box n (ordinateBound t g) (taylorPower t):=by
  have hb:=box_pow (separant_bound hF) (taylorPower t)
  rw[Nat.mul_one] at hb
  exact mem_restrictBidegree_mono hb (Nat.le_add_left _ _) le_rfl
 let N (x:K):=c x•D + ∑j,a x j•jetNumerator F t j
 have hN (x:K):N x∈box n (ordinateBound t g) (taylorPower t):=by
  apply Submodule.add_mem _ (Submodule.smul_mem _ _ hD)
  exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (jet_bound hg hF j)
 refine⟨⟨D,N,hD,hN⟩, ?_⟩
 intro v S hS hnodes hroot hsep
 have hroot':markEval v S F=0:=by rw[eval_flatten,hroot,map_zero]
 constructor
 · change markEval v S (separant F^taylorPower t)≠0
   rw[map_pow,eval_separant]
   exact pow_ne_zero _ (by
    simpa only[map_zero] using (IsFractionRing.injective (Polynomial L) FX).ne hsep)
 · intro x
   change markEval v S (N x)=markEval v S D*seedEmbedding (S.eval x)
   have hv:=hweights x (S.map seedEmbedding) (Polynomial.natDegree_map_le.trans hS)
    (fun i hi=>by rw[Polynomial.eval_map_apply,hnodes i hi])
   rw[Polynomial.eval_map_apply] at hv
   rw[hv,mul_add,Finset.mul_sum]
   simp only[N,map_add,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,
    MvPolynomial.eval_C,jet_eval htp F v S hroot']
   rw[mul_comm (c x)]
   congr 1
   exact Finset.sum_congr rfl fun j _=>by dsimp only[D];ring
end
end
end P1_7_3
end Merged_UpperBranch3
end Merged_UpperBranch3
end Merged_UpperBranch3
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_UpperBranch5
section Merged_UpperBranch5
set_option autoImplicit true
namespace P1_7_5
section
open K1_14 (Shape slots shapeSum)
def kept(U v g r:ℕ):ℕ:=
 if r≤g then slots U (r*v) else 0
end
section
open Finset
open K1_14 (Shape shapeSum slots triangle)
open K1_14_4 (slots_antitone sum_slot_drops sum_interval power_threshold)
theorem position_sum(top step t j U v g:ℕ)(hj:j≤t)(hs:0<step):
  (∑W∈range top,if t≤W+j then
   kept U v g (1+(top-1-W)/step-j) else 0) +
  ((∑a∈range g,(slots U (a*v)-slots U ((a+1)*v))*(top+j-t-step*(j+a))) +
   slots U (g*v)*(top+j-t-step*(j+g))) =
  triangle U*(top+j-t):=by
 let A:=kept U v g
 let L W:=1+(top-1-W)/step-j
 have hmono:Antitone A:=by
  intro a b hab
  by_cases hb:b≤g
  · simpa only[A,kept,ite_eq_left hb,ite_eq_left (hab.trans hb)] using
     slots_antitone U (Nat.mul_le_mul_right v hab)
  · simp[A,kept,hb]
 have hmin (l:ℕ):A (min (g+1) l)=A l:=by
  by_cases hl:l≤g+1
  · rw[min_eq_right hl]
  · rw[min_eq_left (by omega)]
    simp[A,kept,show ¬ g+1≤g by omega,show ¬ l≤g by omega]
 have hsplit:
   (∑a∈range (g+1),(A a-A (a+1))*(top+j-t-step*(j+a))) =
    (∑a∈range g,(slots U (a*v)-slots U ((a+1)*v))*(top+j-t-step*(j+a))) +
    slots U (g*v)*(top+j-t-step*(j+g)):=by
  rw[sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro a ha
    simp[A,kept,(mem_range.mp ha).le,Nat.succ_le_of_lt (mem_range.mp ha)]
  · simp[A,kept,show ¬ g+1≤g by omega]
 rw[←hsplit]
 change (∑W∈range top,if t≤W+j then A (L W) else 0)+_=_
 have hzero:A 0=triangle U:=by simp[A,kept,slots]
 rw[←hzero]
 simp_rw [←sum_interval top j t _ _ hj]
 rw[sum_comm (s:=range (g+1)), ←sum_add_distrib]
 have hbase:=sum_interval top j t 0 (A 0) hj
 rw[Nat.sub_zero] at hbase
 rw[←hbase]
 apply sum_congr rfl
 intro W hW
 have hWt:=mem_range.mp hW
 by_cases h:t≤W+j
 · simp only[h,true_and,Nat.add_zero,hWt,ite_true]
   have hsum:=sum_slot_drops A hmono (g+1) (L W)
   rw[hmin,add_comm] at hsum
   rw[←hsum]
   congr 1
   apply sum_congr rfl
   intro a _
   simp only[show a<L W↔W+step*(j+a)<top from power_threshold _ _ _ _ _ hWt hs]
 · simp[h]
end
end P1_7_5
end Merged_UpperBranch5
end Merged_UpperBranch5
section Merged_KoalaRectPoleBalance
section Merged_UpperBranch1
set_option autoImplicit true
section
namespace P1_7_1
open K1_14 (Shape shapeSum)
open scoped BigOperators
def poleRows(s:Shape):ℕ:=
 shapeSum s (fun q _=>s.B+s.J-q)
def nodeRows(s:Shape):ℕ:=
 262144*shapeSum s (fun q j=>s.m+min q s.J-(q+2*j))
def columnCount(B J t q:ℕ):ℕ:=
 let low:=J-t
 let high:=min J (B+2*J-1-t)
 min q high+1-low
def pivotCount(B J t q:ℕ):ℕ:=
 min (columnCount B J t q) (B+2*J-(t+q))
def largestGradeSum(B J t R:ℕ):ℕ:=
 (Finset.range (B+1)).inf' Finset.nonempty_range_add_one fun k=>
  R*k + ∑q∈Finset.range (B+1),(q-k)*columnCount B J t q
def offsetMoment(B J t:ℕ):ℕ:=
 let R:= ∑q∈Finset.range (B+1),pivotCount B J t q
 largestGradeSum B J t R - ∑q∈Finset.range (B+1),q*pivotCount B J t q
def groupedPoleMoment(B J:ℕ):ℕ:=
 ∑t∈Finset.range (B+2*J),offsetMoment B J t
end P1_7_1
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace P1_7_1
noncomputable section
section
open K1 (I)
open K1_14 (L FX Shape)
open K1_14_1 Polynomial
open scoped Polynomial BigOperators
open K1_14_1_8 (leading_forward)
open K1_14_1_8 (boundaryMap boundary_rank_le strict_of_ker ker_step_le)
theorem zero_of_strict_cutoff{h}(hhi:h≤131070){D:PoleData h}
  (Crt:CRTLift D)(s:Shape)(P:Source)(hp:P∈poleSpace Crt s)
  (hs:∀j i a e,coeffAt P j i a e≠0 →
   a+(i+j)*(131071+h)<(s.B+s.J)*(2*h)+j):P=0:=by
 by_contra hP
 let j:=P.natDegree
 let i:=P.leadingCoeff.natDegree
 let g:=P.leadingCoeff.leadingCoeff
 have hg:g≠0:=leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
 obtain⟨e,he⟩:∃e,g.leadingCoeff.coeff e≠0:=by
  by_contra! hh
  exact(leadingCoeff_ne_zero.mpr hg) (MvPolynomial.eq_zero_iff.mpr hh)
 have hcoeff:coeffAt P j i g.natDegree e≠0:=by
  simpa[coeffAt,j,i,g,coeff_natDegree] using he
 have hlt:=hs j i g.natDegree e hcoeff
 let H:=rawBlock D
 have hm:H.Monic:=((D.monic 0).mul (D.monic 1)).map _
 have hd:H.natDegree=2*h:=K1_14_1_4.rawBlock_degree D
 have hinj:Function.Injective (algebraMap SeedPoly SeedField):=
  IsFractionRing.injective SeedPoly SeedField
 have hg':genericCoefficients g≠0:=Polynomial.map_ne_zero_iff hinj |>.2 hg
 have hdeg:(genericCoefficients g).natDegree=g.natDegree:=Polynomial.natDegree_map_eq_of_injective hinj g
 obtain⟨Q,hQ⟩:=hp
 have hdvd:H^(s.B+s.J)∣genericCoefficients g*H^(i+j):=by
  refine⟨(Q.coeff j).coeff i, ?_⟩
  have hc:=congrArg (fun R:RawSource=>(R.coeff j).coeff i) hQ
  change ((forward Crt P).coeff j).coeff i=_ at hc
  have hlead:=leading_forward Crt P
  dsimp only at hlead
  rw[show j=P.natDegree from rfl,show i=P.leadingCoeff.natDegree from rfl,hlead] at hc
  simpa only[jetConstant,RingHom.comp_apply,coeff_C_mul,H,i,j,g] using hc
 have hlo:=natDegree_le_of_dvd hdvd (mul_ne_zero hg' (pow_ne_zero _ hm.ne_zero))
 rw[natDegree_mul hg' (pow_ne_zero _ hm.ne_zero),hdeg,natDegree_pow,natDegree_pow,hd] at hlo
 have hweights:(i+j)*(131071+h)=(i+j)*(2*h)+(i+j)*(131071-h):=by
  rw[←Nat.mul_add]
  congr 1
  omega
 have hj:j≤(i+j)*(131071-h):=(Nat.le_add_left j i).trans
  (by simpa using Nat.mul_le_mul_left (i+j) (show 1≤131071-h by omega))
 rw[hweights] at hlt
 omega
private theorem ker_zero{h}(hhi:h≤131070){D:PoleData h}(Crt:CRTLift D)
  (word:I→ L)(s:Shape):(boundaryMap Crt word s 0).ker= ⊥ := by
 apply bot_unique
 intro P hP
 rw[Submodule.mem_bot]
 apply Subtype.ext
 apply zero_of_strict_cutoff hhi Crt s P P.property.2
 intro j i a e hn
 simpa only[zero_add] using strict_of_ker ⟨P,hP⟩ hn
theorem telescope{h:ℕ}(hraw:h≤131070){D:PoleData h}
  (Crt:CRTLift D)(word:I→ L)(s:Shape)(W:ℕ):
  Module.finrank L (complete Crt word s W) ≤
   ∑t∈Finset.range (W+1),Module.finrank FX (evaluated Crt word s t):=by
 induction W with
 | zero=>
  have hr:=(boundaryMap Crt word s 0).finrank_range_add_finrank_ker
  rw[ker_zero hraw Crt word s,finrank_bot,add_zero] at hr
  simpa[←hr] using boundary_rank_le Crt word s 0
 | succ W ih=>
  rw[Finset.sum_range_succ]
  have hr:=(boundaryMap Crt word s (W+1)).finrank_range_add_finrank_ker
  have ha:=boundary_rank_le Crt word s (W+1)
  have hb:=ker_step_le Crt word s W
  omega
end
section
open Polynomial
open K1_14 (L FX Shape liftPoly triangle)
open K1_14_1 K1_14_1_7 K1_14_1_7_3
open P1 (K I)
open scoped BigOperators Polynomial
open K1_14_1_7 (poleTest_of_local)
open P0_10_1_1 (regular_deformation)
def c1:Prop:=
 ∀(F:Type) [Field F] [CharP F K1.p] (s:Shape),
  s.B<K1.p →
  ∀(H:(Polynomial F)) (lift:(Polynomial (SeedFrac F)))
   (α:F)(side:Fin 2)(a b c:F),
   H.eval α=0→H.derivative.eval α≠0→ b≠0 →
   lift.eval (algebraMap F (SeedFrac F) α)=residue side a b c →
   ∃d:Fin (poleRows s)→ℕ,
    (∑r,d r)≤groupedPoleMoment s.B s.J ∧
    ∃tests:Fin (poleRows s)→TrueSource F →ₗ[F] Seed F,
     (∀r P,Shaped s P→ SeedWindow s.U (d r) side (tests r P)) ∧
     ∀P,Shaped s P→(∀r,tests r P=0) →
      (jetConstant ((Polynomial.X (R:=SeedFrac F) -
        Polynomial.C (algebraMap F (SeedFrac F) α))^(s.B+s.J)):
       JetPolys (SeedFrac F))∣forward H lift P
private abbrev ScalarRow{h:ℕ}(s:Shape)(d:Fin (2*h)→Fin (poleRows s)→ℕ):=
 Σ t:Fin (2*h),Σ r:Fin (poleRows s),Fin (triangle s.U+(s.U+1)*d t r)
private theorem scalarRow_card_le{h:ℕ}(s:Shape)
  (d:Fin (2*h)→Fin (poleRows s)→ℕ)(hd:∀t,(∑r,d t r)≤groupedPoleMoment s.B s.J):
  Fintype.card (ScalarRow s d)≤poleCredit h s+2*h*(s.U+1)*groupedPoleMoment s.B s.J:=by
 classical
 simp only[ScalarRow,Fintype.card_sigma,Fintype.card_fin]
 calc
  (∑t:Fin (2*h), ∑r:Fin (poleRows s),(triangle s.U+(s.U+1)*d t r)) ≤
    ∑_:Fin (2*h),(poleRows s*triangle s.U+(s.U+1)*groupedPoleMoment s.B s.J):=by
   apply Finset.sum_le_sum
   intro t _
   rw[Finset.sum_add_distrib, ←Finset.mul_sum]
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd t)) _
  _=poleCredit h s+2*h*(s.U+1)*groupedPoleMoment s.B s.J:=by
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   change (2*h)*(poleRows s*triangle s.U+(s.U+1)*groupedPoleMoment s.B s.J)=_
   unfold poleCredit poleRows
   ring
private theorem simple_rank_le(hlocal:c1)
  {F ι:Type} [Field F][CharP F K1.p][Fintype ι]{h:ℕ}
  {H:(Polynomial F)}{lift:(Polynomial (SeedFrac F))}
  (G:SimplePoles h H lift)(s:Shape)(hs:s.B<K1.p)(P:ι→TrueSource F)
  (hP:∀k,Shaped s (P k)){n:ℕ}(M:Matrix (Fin n) ι F)
  (hM:∀v,M.mulVec v=0↔PoleTest s H lift (Fintype.linearCombination F P v)):
  M.rank≤poleCredit h s+2*h*(s.U+1)*groupedPoleMoment s.B s.J:=by
 classical
 have ht (t:Fin (2*h)):=hlocal F s hs H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
  (G.vanishes t) (G.simple t) (G.b_ne t) (G.centre t)
 choose d hd tests hwindow htest using ht
 have hread (t:Fin (2*h)) (r:Fin (poleRows s)):=seedWindow_read F s.U (d t r) (G.side t)
 choose read hread using hread
 let f:(ι→F) →ₗ[F] (ScalarRow s d→F):=
  LinearMap.pi fun r=>
   ((LinearMap.proj r.2.2).comp (read r.1 r.2.1)).comp
    ((tests r.1 r.2.1).comp (Fintype.linearCombination F P))
 have hker:LinearMap.ker f≤LinearMap.ker M.mulVecLin:=by
  intro v hv
  apply LinearMap.mem_ker.mpr
  apply(hM v).mpr
  apply poleTest_of_local s G
  intro t
  have hv':=shaped_combination hP v
  apply htest t _ hv'
  intro r
  apply hread t r _ (hwindow t r _ hv')
  funext k
  exact congrFun (LinearMap.mem_ker.mp hv) ⟨t,r,k⟩
 have hn:=Submodule.finrank_mono hker
 have hr:Module.finrank F (LinearMap.range f) ≤
   poleCredit h s+2*h*(s.U+1)*groupedPoleMoment s.B s.J:=by
  refine(LinearMap.range f).finrank_le.trans ?_
  rw[Module.finrank_pi]
  exact scalarRow_card_le s d hd
 have hf:=f.finrank_range_add_finrank_ker
 have hm:=M.mulVecLin.finrank_range_add_finrank_ker
 unfold Matrix.rank
 omega
theorem pole_bound(hlocal:c1){h:ℕ}(hpos:0<h)(hchar:h<K1.p)
  {D:PoleData h}(Crt:CRTLift D)(word:I→ L)(s:Shape)(hs:s.B<K1.p)(W:ℕ):
  Module.finrank L (contacted h word s W) ≤
   poleCredit h s+2*h*(s.U+1)*groupedPoleMoment s.B s.J +
    Module.finrank L (complete Crt word s W):=by
 classical
 obtain⟨E⟩:=regular_deformation hpos hchar D Crt
 let A:=contacted h word s W
 let _:Module.Finite L A:=contacted_finite h word s W
 let d:=Module.finrank L A
 let basis:=Module.finBasis L A
 let P:Fin d→ Source:=fun k=>basis k
 have hP (k:Fin d):Shaped s (P k):=contacted_shaped (basis k).property
 obtain⟨n,M,hspecial,hg⟩:=K1_14_1_7_4.proof E s (Fin d) P hP
 let embed:=genericPoint.comp (Polynomial.C (R:=L))
 let _:CharP L K1.p:=charP_of_injective_ringHom (algebraMap K L).injective K1.p
 let _:CharP GenericField K1.p:=
  charP_of_injective_ringHom (f:=embed) (generic_injective.comp Polynomial.C_injective) K1.p
 have hgen:=simple_rank_le hlocal E.genericPoles s hs _
  (fun k=>shaped_map embed (hP k)) _ hg
 have hrank:=(specialization_rank_le M).trans hgen
 let f:=(M.map specialPoint).mulVecLin
 have hf:∀v:Fin d→ L,
   Fintype.linearCombination L P v=((basis.equivFun.symm v:A):Source):=by
  intro v
  rw[Fintype.linearCombination_apply,Module.Basis.equivFun_symm_apply]
  symm
  simpa only[map_smul,Submodule.subtype_apply,P] using
   map_sum A.subtype (fun k=>v k•basis k) Finset.univ
 have hk (v:LinearMap.ker f):
   ((basis.equivFun.symm (v:Fin d→ L):A):Source)∈complete Crt word s W:=by
  have hv:=(hspecial v.val).mp (LinearMap.mem_ker.mp v.property)
  rw[hf] at hv
  exact⟨(basis.equivFun.symm v.val).property,hv⟩
 let g:LinearMap.ker f →ₗ[L] complete Crt word s W:=
  LinearMap.codRestrict _ ((A.subtype.comp basis.equivFun.symm.toLinearMap).comp
   (LinearMap.ker f).subtype) hk
 let _:Module.Finite L (complete Crt word s W):=
  Module.Finite.of_injective (Submodule.inclusion inf_le_left)
   (Submodule.inclusion_injective _)
 have hginj:Function.Injective g:=by
  intro v w hvw
  apply Subtype.ext
  apply basis.equivFun.symm.injective
  apply Subtype.ext
  exact congrArg (fun x:complete Crt word s W=>(x:Source)) hvw
 have hkd:=LinearMap.finrank_le_finrank_of_injective hginj
 have hdf:=f.finrank_range_add_finrank_ker
 rw[Module.finrank_pi,Fintype.card_fin] at hdf
 change Module.finrank L (LinearMap.range f)≤_ at hrank
 change d≤_
 omega
end
end
end P1_7_1
end
section
set_option autoImplicit false
namespace P1_7_1_1
noncomputable section
section
open Polynomial
open K1_14 (Shape)
open K1_14_1_7 K1_14_1_7_2
open P1_7_1 (columnCount pivotCount)
open scoped BigOperators Polynomial
abbrev Offset(s:Shape):=Fin (s.B+2*s.J)
def firstJet(s:Shape)(t:Offset s):ℕ:=s.J-t.val
def outputLength(s:Shape)(t:Offset s)(q:Grade s):ℕ:=
 s.B+2*s.J-(t.val+q.val)
abbrev Column(s:Shape) (t:Offset s):=
 Σ q:Grade s,Fin (columnCount s.B s.J t.val q.val)
abbrev Pivot(s:Shape) (t:Offset s):=
 Σ q:Grade s,Fin (pivotCount s.B s.J t.val q.val)
def columnJet{s:Shape}{t:Offset s}(u:Column s t):ℕ:=
 firstJet s t+u.2.val
def columnOrder{s:Shape}{t:Offset s}(u:Column s t):ℕ:=
 t.val+columnJet u-s.J
def pascal{R:Type} [Semiring R](l n h:ℕ):
  Matrix (Fin (min n h)) (Fin n) R:=
 fun i j=>((l+j.val).choose i.val:R)
def PascalSpans(F:Type)[Field F](l n h:ℕ):Prop:=
 ∀i<h, ∃w:Fin (min n h)→F, ∀j:Fin n,
  ((l+j.val).choose i:F)= ∑r,w r*pascal l n h r j
def PascalMinor(F:Type)[Field F](l n h:ℕ):Prop:=
 ∃e:Fin (min n h) ↪ Fin n,
  ((pascal (R:=F) l n h).submatrix id e).det≠0
def poleMatrix{R:Type} [CommSemiring R](s:Shape)(t:Offset s)(z:R):
  Matrix (Pivot s t) (Column s t) R:=
 fun r u=>
  let j:=columnJet u
  if r.1.val≤u.1.val∧j≤r.1.val then
   ((j.choose r.2.val:R)*((u.1.val-j).choose (r.1.val-j):R)) *
    z^(u.1.val-r.1.val)
  else 0
def input{F:Type} [Field F](α:F){s:Shape}{t:Offset s}(u:Column s t):
  TrueSource F →ₗ[F] Seed F:=
 inputTaylorCoeff α (columnJet u) (u.1.val-columnJet u) (columnOrder u)
def oneResidue{F:Type} [Field F](a b c:F):OneSeedFrac F:=
 let z:=algebraMap (Polynomial F) (OneSeedFrac F) Polynomial.X
 algebraMap F (OneSeedFrac F) a*z /
  (algebraMap F (OneSeedFrac F) b+algebraMap F (OneSeedFrac F) c*z)
def BoundedMinors{F ι κ:Type} [Field F][Fintype ι][DecidableEq ι]
  (M:Matrix ι κ (OneSeedFrac F))(D:ℕ):Prop:=
 (∃e:ι ↪ κ,(M.submatrix id e).det≠0) ∧
 ∃scale:OneSeedFrac F,scale≠0 ∧
  ∀e:ι ↪ κ, ∃g:(Polynomial F),g.natDegree≤D ∧
   algebraMap (Polynomial F) (OneSeedFrac F) g=scale*(M.submatrix id e).det
end
section
open K1_14 (Shape shapeSum)
open K1_14_1_7 (Grade GradeSlot LocalRow)
open P1_7_1 (columnCount pivotCount poleRows groupedPoleMoment)
open scoped BigOperators
theorem jet_bounds(s:Shape)(t:Offset s)(q:Grade s)(i:ℕ)
  (hi:i<columnCount s.B s.J t.val q.val):
  firstJet s t+i≤ min q.val s.J ∧
   t.val+(firstJet s t+i)-s.J<s.B+s.J:=by
 change i< min q.val (min s.J (s.B+2*s.J-1-t.val))+1 -
  (s.J-t.val) at hi
 have hq:min q.val (min s.J (s.B+2*s.J-1-t.val))≤q.val:=min_le_left ..
 have hj:=(min_le_right q.val _).trans (min_le_left s.J (s.B+2*s.J-1-t.val))
 have ht:=(min_le_right q.val _).trans (min_le_right s.J (s.B+2*s.J-1-t.val))
 have htl:t.val<s.B+2*s.J:=t.isLt
 unfold firstJet
 rw[le_min_iff]
 omega
private abbrev AllPivots(s:Shape):=Σ t:Offset s,Pivot s t
private abbrev AllLocalRows(s:Shape):=Σ q:Grade s,LocalRow s q.val
private def toLocal(s:Shape)(r:AllPivots s):AllLocalRows s:=
 let t:=r.1
 let q:=r.2.1
 let i:=r.2.2.val
 let j:=firstJet s t+i
 let x:=t.val+j-s.J
 have hi:i< min (columnCount s.B s.J t.val q.val) (outputLength s t q):=r.2.2.isLt
 have hj:=(jet_bounds s t q i (hi.trans_le (min_le_left ..))).1
 have hrow:x<s.B+s.J-q.val:=by
  have h:=hi.trans_le (min_le_right _ _)
  have hjJ:=hj.trans (min_le_right _ _)
  have hq:=q.isLt
  dsimp[x,j,firstJet,outputLength] at *
  omega
 ⟨q,⟨x,hrow⟩,⟨j,Nat.lt_succ_of_le hj⟩⟩
private theorem toLocal_injective(s:Shape):Function.Injective (toLocal s):=by
 rintro ⟨t,q,i⟩ ⟨t',q',i'⟩ h
 have hq:q=q':=congrArg Sigma.fst h
 have hx:=congrArg (fun y:AllLocalRows s=>y.2.1.val) h
 have hj:=congrArg (fun y:AllLocalRows s=>y.2.2.val) h
 change t.val+(firstJet s t+i.val)-s.J =
  t'.val+(firstJet s t'+i'.val)-s.J at hx
 change firstJet s t+i.val=firstJet s t'+i'.val at hj
 have ht:t=t':=by
  apply Fin.ext
  unfold firstJet at hx hj
  omega
 subst t'
 subst q'
 have hi:i=i':=Fin.ext (by omega)
 subst i'
 rfl
private theorem toLocal_surjective(s:Shape):Function.Surjective (toLocal s):=by
 rintro ⟨q,x,j⟩
 have hq:=q.isLt
 have hx:=x.isLt
 have hj:j.val≤ min q.val s.J:=Nat.lt_succ_iff.mp j.isLt
 have hjq:=hj.trans (min_le_left _ _)
 have hjJ:=hj.trans (min_le_right _ _)
 let t:Offset s:=⟨x.val+s.J-j.val,by omega⟩
 have ht:t.val+j.val=x.val+s.J:=by dsimp[t];omega
 have hfirst:firstJet s t≤j.val:=by unfold firstJet;omega
 let i:=j.val-firstJet s t
 have hji:firstJet s t+i=j.val:=by dsimp[i];omega
 have hhigh:j.val≤ s.B+2*s.J-1-t.val:=by omega
 have hcol:i<columnCount s.B s.J t.val q.val:=by
  unfold columnCount
  change i< min q.val (min s.J (s.B+2*s.J-1-t.val))+1-firstJet s t
  have hmin:=le_min hjq (le_min hjJ hhigh)
  omega
 have hrow:i<outputLength s t q:=by
  unfold outputLength
  unfold firstJet at hji
  omega
 let r:AllPivots s:=⟨t,q,⟨i,lt_min hcol hrow⟩⟩
 refine⟨r,Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))⟩
 · change t.val+(firstJet s t+i)-s.J=x.val
   omega
 · exact hji
private theorem allPivots_card(s:Shape):
  Fintype.card (AllPivots s)=poleRows s:=by
 classical
 rw[Fintype.card_congr (Equiv.ofBijective _ ⟨toLocal_injective s,toLocal_surjective s⟩)]
 simp only[AllLocalRows,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,
  poleRows,shapeSum]
 rw[Fin.sum_univ_eq_sum_range (fun q=>(s.B+s.J-q)*(min q s.J+1)) (s.B+1)]
 apply Finset.sum_congr rfl
 intro q _
 simp[Nat.mul_comm]
def rowIndex(s:Shape):Fin (poleRows s) ≃ AllPivots s:=
 (Fintype.equivFinOfCardEq (allPivots_card s)).symm
theorem rowIndex_sum(s:Shape)(d:∀t:Offset s,Pivot s t→ℕ)
  (hd:∀t,(∑r,d t r)≤P1_7_1.offsetMoment s.B s.J t.val):
  (∑k,d (rowIndex s k).1 (rowIndex s k).2)≤groupedPoleMoment s.B s.J:=by
 calc
  _= ∑k:AllPivots s,d k.1 k.2:=
   Fintype.sum_equiv (rowIndex s) _ _ (fun _=>rfl)
  _= ∑t:Offset s, ∑r,d t r:=Fintype.sum_sigma _
  _≤ ∑t:Offset s,P1_7_1.offsetMoment s.B s.J t.val:=
   Finset.sum_le_sum fun t _=>hd t
  _=_:=Fin.sum_univ_eq_sum_range _ _
end
section
open Matrix
open scoped BigOperators Matrix
private def consecutive{R:Type} [Semiring R](l m:ℕ):Matrix (Fin m) (Fin m) R:=
 fun i j=>((l+j.val).choose i.val:R)
private theorem consecutive_det{R:Type} [CommRing R](l m:ℕ):
  (consecutive (R:=R) l m).det=1:=by
 let L:Matrix (Fin m) (Fin m) R:=fun i k=>
  if k.val≤ i.val then (l.choose (i.val-k.val):R) else 0
 let U:Matrix (Fin m) (Fin m) R:=fun k j=>(j.val.choose k.val:R)
 have hLU:consecutive l m=L*U:=by
  ext i j
  rw[Matrix.mul_apply]
  change ((l+j.val).choose i.val:R) =
   ∑k:Fin m,
    (if k.val≤ i.val then (l.choose (i.val-k.val):R) else 0) *
     (j.val.choose k.val:R)
  rw[Nat.add_comm l j.val,Nat.add_choose_eq,
   Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum,
   Fin.sum_univ_eq_sum_range (fun k=>
    (if k≤ i.val then (l.choose (i.val-k):R) else 0)*(j.val.choose k:R)) m]
  calc
   _= ∑k∈Finset.range (i.val+1),
     (if k≤ i.val then (l.choose (i.val-k):R) else 0)*(j.val.choose k:R):=by
    apply Finset.sum_congr rfl
    intro k hk
    simp[Nat.lt_succ_iff.mp (Finset.mem_range.mp hk),mul_comm]
   _=_:=by
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt))
    intro k _ hk
    have hki:¬ k≤ i.val:=fun h=>hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp[hki]
 have hL:L.IsLowerTriangular:=by
  intro i k hik
  change (if k.val≤ i.val then (l.choose (i.val-k.val):R) else 0)=0
  exact ite_eq_right (not_le_of_gt (show i.val<k.val from hik))
 have hU:U.IsUpperTriangular:=by
  intro i j hij
  change (j.val.choose i.val:R)=0
  rw[Nat.choose_eq_zero_of_lt (show j.val< i.val from hij),Nat.cast_zero]
 rw[hLU,Matrix.det_mul,Matrix.det_of_isLowerTriangular L hL,Matrix.det_of_isUpperTriangular hU]
 simp[L,U]
theorem pascal_minor(F:Type)[Field F](l n h:ℕ):PascalMinor F l n h:=by
 let e:Fin (min n h) ↪ Fin n:=Fin.castLEEmb (min_le_left n h)
 refine⟨e, ?_⟩
 change (consecutive (R:=F) l (min n h)).det≠0
 rw[consecutive_det]
 exact one_ne_zero
theorem pascal_spans(F:Type)[Field F](l n h:ℕ):PascalSpans F l n h:=by
 classical
 intro i hi
 unfold pascal
 by_cases hle:h≤n
 · rw[min_eq_right hle]
   let k:Fin h:=⟨i,hi⟩
   refine⟨fun r=>if r=k then 1 else 0,fun j=> ?_⟩
   rw[Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
   · simp[k]
   · intro r _ hne
     simp[hne]
 · rw[min_eq_left (le_of_not_ge hle)]
   let B:=consecutive (R:=F) l n
   have hB:B.det=1:=consecutive_det l n
   let:Invertible B:=B.invertibleOfIsUnitDet (hB.symm ▸ isUnit_one)
   let v:Fin n→F:=fun j=>((l+j.val).choose i:F)
   refine⟨v ᵥ* ⅟B,fun j=> ?_⟩
   change v j=((v ᵥ* ⅟B) ᵥ* B) j
   rw[Matrix.vecMul_vecMul,invOf_mul_self,Matrix.vecMul_one]
end
end
end P1_7_1_1
section
set_option backward.isDefEq.respectTransparency false
namespace P1_7_1_1
noncomputable section
open Polynomial Matrix
open K1_14 (Shape)
section
open K1_14_1_7 (Grade)
open P1_7_1 (columnCount pivotCount largestGradeSum offsetMoment)
open scoped BigOperators Matrix Polynomial
private def minorGrade{s:Shape}{t:Offset s}(e:Pivot s t ↪ Column s t):ℕ:=
 (∑r,(e r).1.val) - ∑r:Pivot s t,r.1.val
private theorem minorGrade_le{s:Shape}{t:Offset s}(e:Pivot s t ↪ Column s t):
  minorGrade e≤offsetMoment s.B s.J t.val:=by
 classical
 have hpivot:(∑r:Pivot s t,r.1.val) =
   ∑q∈Finset.range (s.B+1),q*pivotCount s.B s.J t.val q:=by
  simp only[Pivot,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
   nsmul_eq_mul,Nat.cast_id]
  rw[Fin.sum_univ_eq_sum_range (fun q=>pivotCount s.B s.J t.val q*q) (s.B+1)]
  simp only[Nat.mul_comm (pivotCount s.B s.J t.val _) _]
 unfold minorGrade offsetMoment
 rw[hpivot]
 apply Nat.sub_le_sub_right
 unfold largestGradeSum
 apply Finset.le_inf'
 intro k _
 have hexcess:
   (∑r,((e r).1.val-k))≤ ∑u:Column s t,(u.1.val-k):=by
  calc
   _= ∑u∈Finset.univ.map e,(u.1.val-k):=
    (Finset.sum_map (Finset.univ:Finset (Pivot s t)) e (fun u=>u.1.val-k)).symm
   _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
    intros
    positivity)
 calc
  (∑r,(e r).1.val)≤ ∑r,(k+((e r).1.val-k)):=
   Finset.sum_le_sum fun r _=>by omega
  _≤Fintype.card (Pivot s t)*k + ∑u:Column s t,(u.1.val-k):=by
   rw[Finset.sum_add_distrib]
   simp only[Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
   exact Nat.add_le_add_left hexcess _
  _=_:=by
   simp only[Pivot,Column,Fintype.sum_sigma,Fintype.card_sigma,Fintype.card_fin,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
   rw[Fin.sum_univ_eq_sum_range (fun q=>pivotCount s.B s.J t.val q) (s.B+1),
    Fin.sum_univ_eq_sum_range (fun q=>columnCount s.B s.J t.val q*(q-k)) (s.B+1)]
   simp only[Nat.mul_comm (columnCount s.B s.J t.val _) (_-_)]
private theorem minor_power{R:Type} [CommRing R]{s:Shape}{t:Offset s}
  (e:Pivot s t ↪ Column s t)(z:R):
  ((poleMatrix s t z).submatrix id e).det =
   ((poleMatrix s t (1:R)).submatrix id e).det*z^minorGrade e:=by
 classical
 rw[Matrix.det_apply',Matrix.det_apply',Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro σ _
 simp only[Matrix.submatrix_apply,id_eq,mul_assoc]
 congr 1
 by_cases hgood:∀i,(σ i).1.val≤(e i).1.val
 · have he (i:Pivot s t):
     poleMatrix s t z (σ i) (e i)=poleMatrix s t (1:R) (σ i) (e i) *
      z^((e i).1.val-(σ i).1.val):=by
    by_cases hj:columnJet (e i)≤(σ i).1.val<;>simp[poleMatrix,hgood i,hj]
   have hw:(∑i,((e i).1.val-(σ i).1.val))=minorGrade e:=by
    rw[Finset.sum_tsub_distrib _ (fun i _=>hgood i),minorGrade,
     Equiv.sum_comp σ (fun r:Pivot s t=>r.1.val)]
   simp only[he,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hw]
 · push Not at hgood
   obtain⟨i,hi⟩:=hgood
   have hz (v:R):poleMatrix s t v (σ i) (e i)=0:=by
    simp[poleMatrix,not_le_of_gt hi]
   rw[Finset.prod_eq_zero (Finset.mem_univ i) (hz z),
    Finset.prod_eq_zero (Finset.mem_univ i) (hz 1),zero_mul]
private theorem nonzero_minor{R:Type} [Field R](s:Shape)(t:Offset s)(z:R):
  ∃e:Pivot s t ↪ Column s t,((poleMatrix s t z).submatrix id e).det≠0:=by
 classical
 have h (q:Grade s):=pascal_minor R (firstJet s t) (columnCount s.B s.J t.val q.val)
  (outputLength s t q)
 choose eq hEq using h
 let e:Pivot s t ↪ Column s t:=⟨fun r=>⟨r.1,eq r.1 r.2⟩,by
  rintro ⟨q,i⟩ ⟨q',j⟩ hh
  have hq:q=q':=congrArg Sigma.fst hh
  subst q'
  have heq:eq q i=eq q j:=eq_of_heq ((Sigma.mk.inj_iff.mp hh).2)
  exact congrArg (Sigma.mk q) ((eq q).injective heq)⟩
 let A:=(poleMatrix s t z).submatrix id e
 have htri:A.BlockTriangular (fun r=>r.1):=by
  intro i j hij
  change poleMatrix s t z i (e j)=0
  have hlt:(e j).1.val< i.1.val:=hij
  simp[poleMatrix,not_le_of_gt hlt]
 refine⟨e, ?_⟩
 change A.det≠0
 rw[htri.det_fintype]
 apply Finset.prod_ne_zero_iff.mpr
 intro q _
 let f:Fin (pivotCount s.B s.J t.val q.val) ≃ {r:Pivot s t // r.1=q}:=
  Equiv.ofBijective (fun j=>⟨⟨q,j⟩,rfl⟩) (by
   constructor
   · intro i j hh
     exact eq_of_heq ((Sigma.mk.inj_iff.mp (congrArg Subtype.val hh)).2)
   · rintro ⟨⟨q',j⟩,hq⟩
     change q'=q at hq
     subst q'
     exact⟨j,rfl⟩)
 rw[←Matrix.det_submatrix_equiv_self f]
 have hblock:((A.toSquareBlock (fun r=>r.1) q).submatrix f f) =
   (pascal (R:=R) (firstJet s t) (columnCount s.B s.J t.val q.val)
    (outputLength s t q)).submatrix id (eq q):=by
  ext i j
  have hj:=((jet_bounds s t q (eq q j).val (eq q j).isLt).1).trans (min_le_left _ _)
  change poleMatrix s t z ⟨q,i⟩ ⟨q,eq q j⟩ =
   ((firstJet s t+(eq q j).val).choose i.val:R)
  simp[poleMatrix,columnJet,hj]
 rw[hblock]
 exact hEq q
set_option maxHeartbeats 600000 in
theorem bounded_pole_minors(F:Type)[Field F](s:Shape)(t:Offset s)(a b c:F)
  (hb:b≠0):
  BoundedMinors (poleMatrix s t (oneResidue a b c)) (offsetMoment s.B s.J t.val):=by
 let δ:=offsetMoment s.B s.J t.val
 let N:(Polynomial F):=C a*Polynomial.X
 let D:(Polynomial F):=C b+C c*Polynomial.X
 let f:=algebraMap (Polynomial F) (OneSeedFrac F)
 have hc (u:F):f (C u)=algebraMap F (OneSeedFrac F) u:=
  (IsScalarTower.algebraMap_apply F (Polynomial F) (OneSeedFrac F) u).symm
 have hD:D≠0:=by
  intro hz
  apply hb
  simpa[D] using congrArg (fun p:(Polynomial F)=>p.coeff 0) hz
 have hDf:f D≠0:=by
  simpa only[f,map_zero] using (IsFractionRing.injective (Polynomial F) (OneSeedFrac F)).ne hD
 have hz:oneResidue a b c=f N/f D:=by
  simp only[oneResidue,N,D,map_mul,map_add,hc]
  rfl
 have hNdeg:N.natDegree≤1:=
  (Polynomial.natDegree_mul_le (p:=C a) (q:=Polynomial.X)).trans (by simp)
 have hDdeg:D.natDegree≤1:=by
  unfold D
  rw[Polynomial.natDegree_C_add]
  exact Polynomial.natDegree_mul_le.trans (by simp)
 refine⟨nonzero_minor s t _,f D^δ,pow_ne_zero _ hDf, ?_⟩
 intro e
 let d:=minorGrade e
 let m:=((poleMatrix s t (1:F)).submatrix id e).det
 have hd:d≤δ:=minorGrade_le e
 let g:=C m*N^d*D^(δ-d)
 refine⟨g, ?_, ?_⟩
 · have hNd:(N^d).natDegree≤d:=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left d hNdeg)
   have hDd:(D^(δ-d)).natDegree≤δ-d:=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (δ-d) hDdeg)
   have hg:=Polynomial.natDegree_mul_le (p:=C m*N^d) (q:=D^(δ-d))
   have hm:=Polynomial.natDegree_mul_le (p:=C m) (q:=N^d)
   rw[Polynomial.natDegree_C,zero_add] at hm
   change (C m*N^d*D^(δ-d)).natDegree≤δ
   omega
 · have hmapped:((poleMatrix s t (1:F)).submatrix id e).map (algebraMap F (OneSeedFrac F)) =
     (poleMatrix s t (1:OneSeedFrac F)).submatrix id e:=by
    ext i j
    simp only[Matrix.map_apply,Matrix.submatrix_apply,poleMatrix,apply_ite,map_zero,
     map_mul,map_natCast,map_pow,map_one]
    split_ifs<;>rfl
   have hm:f (C m)=((poleMatrix s t (1:OneSeedFrac F)).submatrix id e).det:=by
    rw[hc]
    change (algebraMap F (OneSeedFrac F)) ((poleMatrix s t (1:F)).submatrix id e).det=_
    rw[RingHom.map_det]
    exact congrArg Matrix.det hmapped
   have hpow:f D^δ*(f N/f D)^d=f N^d*f D^(δ-d):=by
    calc
     _=f N^d*(f D^δ/f D^d):=by rw[div_pow];ring
     _=_:=by
      congr 1
      apply(div_eq_iff (pow_ne_zero _ hDf)).2
      rw[←pow_add,Nat.sub_add_cancel hd]
   rw[minor_power,hz]
   change f (C m*N^d*D^(δ-d)) =
    f D^δ*(((poleMatrix s t (1:OneSeedFrac F)).submatrix id e).det*(f N/f D)^d)
   rw[map_mul,map_mul,map_pow,map_pow,hm,mul_left_comm (f D^δ),hpow]
   ac_rfl
end
section
open K1_14_1 (otherBlock)
open K1_14_1_7 K1_14_1_7_2
open scoped BigOperators Matrix Polynomial
open K1_14_1_7_2 (taylor_seed_degree seedWeight_add window_sum)
private def seedMap(F:Type)[Field F](side:Fin 2):(Polynomial F) →+* SeedFrac F:=
 (algebraMap (Seed F) (SeedFrac F)).comp (Polynomial.toMvPolynomial side).toRingHom
private def fractionSeedMap(F:Type)[Field F](side:Fin 2):
  OneSeedFrac F →+* SeedFrac F:=
 IsFractionRing.lift (g:=seedMap F side)
  ((IsFractionRing.injective (Seed F) (SeedFrac F)).comp
   (Polynomial.toMvPolynomial_injective side))
private theorem fractionSeedMap_polynomial{F:Type} [Field F](side:Fin 2)(g:(Polynomial F)):
  fractionSeedMap F side (algebraMap (Polynomial F) (OneSeedFrac F) g) =
   algebraMap (Seed F) (SeedFrac F) (g.toMvPolynomial side):=by
 rw[fractionSeedMap,IsFractionRing.lift_algebraMap]
 rfl
private theorem fractionSeedMap_scalar{F:Type} [Field F](side:Fin 2)(a:F):
  fractionSeedMap F side (algebraMap F (OneSeedFrac F) a) =
   algebraMap F (SeedFrac F) a:=by
 rw[IsScalarTower.algebraMap_apply F (Polynomial F) (OneSeedFrac F),fractionSeedMap_polynomial]
 change algebraMap (Seed F) (SeedFrac F) ((Polynomial.C a).toMvPolynomial side)=_
 rw[Polynomial.toMvPolynomial_C]
 exact(IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F) a).symm
private theorem fractionSeedMap_residue{F:Type} [Field F](side:Fin 2)(a b c:F):
  fractionSeedMap F side (oneResidue a b c)=residue side a b c:=by
 simp only[oneResidue,residue,map_div₀,map_add,map_mul,fractionSeedMap_scalar,
  fractionSeedMap_polynomial,Polynomial.toMvPolynomial_X]
def polynomialTest{F:Type} [Field F]{s:Shape}{t:Offset s}
  (α:F)(side:Fin 2)(v:Column s t→(Polynomial F)):TrueSource F →ₗ[F] Seed F:=
 ∑u,(v u).toMvPolynomial side•input α u
theorem polynomialTest_apply{F:Type} [Field F]{s:Shape}{t:Offset s}
  (α:F)(side:Fin 2)(v:Column s t→(Polynomial F))(P:TrueSource F):
  polynomialTest α side v P= ∑u,(v u).toMvPolynomial side*input α u P:=by
 simp only[polynomialTest,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
theorem side_degrees{F:Type} [Field F](side:Fin 2)(p:(Polynomial F)):
  (p.toMvPolynomial side).degreeOf (otherBlock side)≤0 ∧
  (p.toMvPolynomial side).totalDegree≤p.natDegree:=by
 classical
 have hsum:p.toMvPolynomial side =
   ∑k∈p.support,MvPolynomial.C (p.coeff k)*MvPolynomial.X side^k:=by
  conv_lhs=>rw[p.as_sum_support_C_mul_X_pow]
  simp only[map_sum,map_mul,map_pow,Polynomial.toMvPolynomial_C,
   Polynomial.toMvPolynomial_X]
 have hne:otherBlock side≠side:=by fin_cases side<;>decide
 rw[hsum]
 constructor
 · refine(MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _=> ?_)
   refine(MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
   simpa[MvPolynomial.degreeOf_X_of_ne hne] using
    MvPolynomial.degreeOf_pow_le (otherBlock side) (MvPolynomial.X (R:=F) side) k
 · apply MvPolynomial.totalDegree_finsetSum_le
   intro k hk
   refine(MvPolynomial.totalDegree_mul _ _).trans ?_
   rw[MvPolynomial.totalDegree_C,zero_add]
   exact((MvPolynomial.totalDegree_pow (MvPolynomial.X (R:=F) side) k).trans
    (by simp)).trans (Polynomial.le_natDegree_of_mem_supp k hk)
theorem polynomialTest_window{F:Type} [Field F]{s:Shape}{t:Offset s}
  (α:F)(side:Fin 2)(v:Column s t→(Polynomial F)){d:ℕ}
  (hd:∀u,(v u).natDegree≤d){P:TrueSource F}(hP:Shaped s P):
  SeedWindow s.U d side (polynomialTest α side v P):=by
 rw[polynomialTest_apply]
 apply window_sum
 intro u
 let f:=(v u).toMvPolynomial side
 let g:=input α u P
 have hf:=side_degrees side (v u)
 have hg:g.totalDegree≤ s.U:=taylor_seed_degree s α P hP _ _ _
 have hother:(f*g).degreeOf (otherBlock side)≤ s.U:=by
  refine(MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  exact(Nat.add_le_add hf.1 ((MvPolynomial.degreeOf_le_totalDegree g _).trans hg)).trans_eq
   (Nat.zero_add _)
 have htotal:(f*g).totalDegree≤ s.U+d:=
  (MvPolynomial.totalDegree_mul _ _).trans
   ((Nat.add_le_add (hf.2.trans (hd u)) hg).trans_eq (Nat.add_comm _ _))
 intro e he
 have hMem:e∈(f*g).support:=MvPolynomial.mem_support_iff.mpr he
 refine⟨(MvPolynomial.le_degreeOf_of_mem_support _ hMem).trans hother, ?_⟩
 rw[←seedWeight_add side e]
 exact(show K1_14_1.seedWeight e≤_ from MvPolynomial.le_totalDegree hMem).trans htotal
theorem polynomialTests_to_poleMatrix{F:Type} [Field F]{s:Shape}(t:Offset s)
  (α:F)(side:Fin 2)(a b c:F)(P:TrueSource F)
  (Q:Matrix (Pivot s t) (Column s t) (Polynomial F))
  (L:Matrix (Pivot s t) (Pivot s t) (OneSeedFrac F))
  (hL:poleMatrix s t (oneResidue a b c)=L*Q.map (algebraMap (Polynomial F) (OneSeedFrac F)))
  (hz:∀r,polynomialTest α side (Q r) P=0):
  poleMatrix s t (residue side a b c) *ᵥ
   (fun u=>algebraMap (Seed F) (SeedFrac F) (input α u P))=0:=by
 let f:=fractionSeedMap F side
 let V:Column s t→ SeedFrac F:=fun u=>algebraMap (Seed F) (SeedFrac F) (input α u P)
 let Q':Matrix (Pivot s t) (Column s t) (SeedFrac F):=Q.map (seedMap F side)
 have hM:(poleMatrix s t (oneResidue a b c)).map f=poleMatrix s t (residue side a b c):=by
  ext r u
  simp only[Matrix.map_apply,poleMatrix,f,apply_ite,map_zero,map_mul,map_natCast,
   map_pow,fractionSeedMap_residue]
  split_ifs<;>rfl
 have hQ:(Q.map (algebraMap (Polynomial F) (OneSeedFrac F))).map f=Q':=by
  ext r u
  exact fractionSeedMap_polynomial side (Q r u)
 have hV:Q' *ᵥ V=0:=by
  funext r
  change (∑u,algebraMap (Seed F) (SeedFrac F) ((Q r u).toMvPolynomial side) *
   algebraMap (Seed F) (SeedFrac F) (input α u P))=0
  have hh:=congrArg (algebraMap (Seed F) (SeedFrac F)) (hz r)
  simpa only[polynomialTest_apply,map_sum,map_mul,map_zero] using hh
 change poleMatrix s t (residue side a b c) *ᵥ V=0
 rw[←hM,hL,Matrix.map_mul,hQ, ←Matrix.mulVec_mulVec,hV,Matrix.mulVec_zero]
end
section
open K1_14_1_7 K1_14_1_7_2
open P1_7_1 (columnCount)
open scoped BigOperators Matrix Polynomial
def c1:Prop:=
 ∀(F:Type) [Field F] (s:Shape) (α:F) (z:SeedFrac F),
  (∀(t:Offset s)(q:Grade s),
   PascalSpans (SeedFrac F) (firstJet s t) (columnCount s.B s.J t.val q.val)
    (outputLength s t q)) →
  ∀P:TrueSource F,Shaped s P →
   (∀t:Offset s,poleMatrix s t z *ᵥ
    (fun u=>algebraMap (Seed F) (SeedFrac F) (input α u P))=0) →
   ∀(q:Grade s) (k:GradeSlot s q.val),
    (Polynomial.X (R:=SeedFrac F))^(s.B+s.J) ∣
     zeroGrade s q.val (localSlots s α z P q) k
def c2:Prop:=
 ∀(F ι κ:Type) [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
  (M:Matrix ι κ (OneSeedFrac F))(D:ℕ),BoundedMinors M D →
  ∃(Q:Matrix ι κ (Polynomial F)) (L:Matrix ι ι (OneSeedFrac F)) (d:ι→ℕ),
   M=L*Q.map (algebraMap (Polynomial F) (OneSeedFrac F)) ∧
   (∀r u,(Q r u).natDegree≤d r)∧(∑r,d r)≤D
theorem of_children(hLocal:c1)(hBasis:c2):
  P1_7_1.c1:=by
 classical
 intro F _ _ s _ H lift α side a b c hH _ hb hz
 have hRows (t:Offset s):=
  hBasis F (Pivot s t) (Column s t) _ _ (bounded_pole_minors F s t a b c hb)
 choose Q L d hL hdeg hsum using hRows
 let tests (t:Offset s) (r:Pivot s t):=polynomialTest α side (Q t r)
 let e:=rowIndex s
 refine⟨fun k=>d (e k).1 (e k).2,rowIndex_sum s d hsum,
  fun k=>tests (e k).1 (e k).2, ?_, ?_⟩
 · intro k P hP
   exact polynomialTest_window α side _ (hdeg _ _) hP
 · intro P hP hzero
   have ht (t:Offset s) (r:Pivot s t):tests t r P=0:=by
    let testAt (k:Σ t:Offset s,Pivot s t):=tests k.1 k.2 P
    have hk:testAt (e (e.symm ⟨t,r⟩))=0:=hzero (e.symm ⟨t,r⟩)
    rw[e.apply_symm_apply] at hk
    exact hk
   let z:=residue side a b c
   have hslots:=hLocal F s α z
    (fun t q=>pascal_spans (SeedFrac F) (firstJet s t)
     (columnCount s.B s.J t.val q.val) (outputLength s t q)) P hP
    (fun t=>polynomialTests_to_poleMatrix t α side a b c P (Q t) (L t) (hL t) (ht t))
   have hd:=K1_14_1_7_2_2.proof F s (localSlots s α z P) hslots
   rw[←K1_14_1_7_2_1.proof F s α z P hP] at hd
   exact transfer_dvd H lift α z (s.B+s.J) P hH hz
    (linear_pole_dvd α z (s.B+s.J) P hd)
end
end
end P1_7_1_1
section
namespace P1_7_1_1_1
noncomputable section
open Polynomial Matrix
open K1_14 (Shape)
open K1_14_1_7 K1_14_1_7_2 P1_7_1_1
open P1_7_1 (columnCount pivotCount)
open scoped BigOperators Matrix Polynomial
open K1_14_1_7_1 (coeff_zeroGrade)
private abbrev JetIndex(s:Shape)(t:Offset s)(q:Grade s):=
 Fin (columnCount s.B s.J t.val q.val)
private theorem sum_embedding{A D M:Type} [Fintype A][Fintype D][AddCommMonoid M]
  (e:A ↪ D)(f:D→M)(h:∀d,(∀a,e a≠d)→f d=0):
  ∑d,f d= ∑a,f (e a):=by
 classical
 rw[←Finset.sum_map Finset.univ e]
 symm
 apply Finset.sum_subset (Finset.subset_univ _)
 intro d _ hd
 exact h d fun a ha=>hd (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,ha⟩)
private theorem column_index(s:Shape)(t:Offset s)(q:Grade s)(j:ℕ)
  (hj:j≤ min q.val s.J)(hfirst:firstJet s t≤j)
  (hx:t.val+j-s.J<s.B+s.J):
  j-firstJet s t<columnCount s.B s.J t.val q.val:=by
 have ht:=t.isLt
 have hhigh:j≤ s.B+2*s.J-1-t.val:=by omega
 have hmin:=le_min (hj.trans (min_le_left _ _))
  (le_min (hj.trans (min_le_right _ _)) hhigh)
 change j-firstJet s t< min q.val (min s.J (s.B+2*s.J-1-t.val))+1 -
  firstJet s t
 omega
private theorem columnCount_le(s:Shape)(t:Offset s){q q':Grade s}
  (h:q.val≤q'.val):
  columnCount s.B s.J t.val q.val≤columnCount s.B s.J t.val q'.val:=by
 unfold columnCount
 exact Nat.sub_le_sub_right (Nat.add_le_add_right (min_le_min_right _ h) 1) _
private def gradeShift(s:Shape)(q:Grade s):Shift s q ↪ Grade s where
 toFun p:=⟨q.val+p.val,by
  have hq:=q.isLt
  have hp:=p.isLt
  omega⟩
 inj' _ _ h:=Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private def slotEmbedding(s:Shape)(t:Offset s)(q:Grade s):
  JetIndex s t q ↪ GradeSlot s q.val where
 toFun a:=⟨firstJet s t+a.val,
  Nat.lt_succ_of_le (jet_bounds s t q a.val a.isLt).1⟩
 inj' _ _ h:=Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private def translatedCoeff{F:Type} [Field F]{s:Shape}
  (α:F)(z:SeedFrac F)(P:TrueSource F)(q:Grade s)(j x:ℕ):SeedFrac F:=
 ∑p:Shift s q,
  (((q.val-j+p.val).choose (q.val-j):SeedFrac F)*z^p.val) *
   algebraMap (Seed F) (SeedFrac F) (inputTaylorCoeff α j (q.val-j+p.val) x P)
private theorem localSlots_coeff{F:Type} [Field F](s:Shape)
  (α:F)(z:SeedFrac F)(P:TrueSource F)(q:Grade s)(j:GradeSlot s q.val)
  (x:ℕ):
  (localSlots s α z P q j).coeff x=translatedCoeff α z P q j.val x:=by
 simp only[localSlots,finsetSum_coeff,coeff_C_mul,coeff_map,inputOrdinate,
  translatedCoeff,inputTaylorCoeff_apply]
private theorem pivot_read{F:Type} [Field F](s:Shape)(t:Offset s)
  (α:F)(z:SeedFrac F)(P:TrueSource F)(q:Grade s)
  (i:Fin (pivotCount s.B s.J t.val q.val)):
  (poleMatrix s t z *ᵥ
    (fun u=>algebraMap (Seed F) (SeedFrac F) (input α u P))) ⟨q,i⟩ =
   ∑a:JetIndex s t q,((firstJet s t+a.val).choose i.val:SeedFrac F) *
    translatedCoeff α z P q (firstJet s t+a.val)
     (t.val+(firstJet s t+a.val)-s.J):=by
 classical
 rw[Matrix.mulVec,dotProduct,Fintype.sum_sigma]
 let f (q':Grade s) (a:JetIndex s t q'):=
  poleMatrix s t z ⟨q,i⟩ ⟨q',a⟩ *
   algebraMap (Seed F) (SeedFrac F) (input α ⟨q',a⟩ P)
 change (∑q', ∑a,f q' a)=_
 rw[sum_embedding (gradeShift s q) (fun q'=> ∑a,f q' a)]
 · simp only[translatedCoeff,Finset.mul_sum]
   rw[Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro p _
   let q':=gradeShift s q p
   have hqq:q.val≤q'.val:=Nat.le_add_right _ _
   let e:JetIndex s t q ↪ JetIndex s t q':=
    Fin.castLEEmb (columnCount_le s t hqq)
   change (∑a,f q' a)=_
   rw[sum_embedding e (f q')]
   · apply Finset.sum_congr rfl
     intro a _
     let j:=firstJet s t+a.val
     have hj:j≤q.val:=(jet_bounds s t q a.val a.isLt).1.trans (min_le_left _ _)
     have hp:q'.val-q.val=p.val:=by
      change q.val+p.val-q.val=p.val
      omega
     have hOrd:q'.val-j=q.val-j+p.val:=by
      change q.val+p.val-j=q.val-j+p.val
      omega
     change (if q.val≤q'.val∧j≤q.val then
      ((j.choose i.val:SeedFrac F)*((q'.val-j).choose (q.val-j):SeedFrac F)) *
       z^(q'.val-q.val) else 0) *
       algebraMap (Seed F) (SeedFrac F)
        (inputTaylorCoeff α j (q'.val-j) (t.val+j-s.J) P)=_
     rw[ite_eq_left ⟨hqq,hj⟩,hp,hOrd]
     simp only[j,mul_assoc]
   · intro a ha
     have hj:¬ firstJet s t+a.val≤q.val:=by
      intro hj
      have hb:=jet_bounds s t q' a.val a.isLt
      have hi:=column_index s t q (firstJet s t+a.val)
       (le_min hj (hb.1.trans (min_le_right _ _))) (Nat.le_add_right _ _) hb.2
      have ha':a.val<columnCount s.B s.J t.val q.val:=by omega
      exact ha ⟨a.val,ha'⟩ (Fin.ext rfl)
     simp[f,poleMatrix,columnJet,hj]
 · intro q' h
   have hl:¬ q.val≤q'.val:=by
    intro hqq
    have hq':=q'.isLt
    let p:Shift s q:=⟨q'.val-q.val,by omega⟩
    exact h p (Fin.ext (by change q.val+(q'.val-q.val)=q'.val;omega))
   apply Finset.sum_eq_zero
   intro a _
   have hz:poleMatrix s t z ⟨q,i⟩ ⟨q',a⟩=0:=by
    unfold poleMatrix
    exact ite_eq_right (fun h=>hl h.1)
   simp only[f,hz,zero_mul]
private theorem coeff_read{F:Type} [Field F](s:Shape)(t:Offset s)
  (α:F)(z:SeedFrac F)(P:TrueSource F)(q:Grade s)
  (k:GradeSlot s q.val)(l:ℕ)(hl:l<s.B+s.J)
  (ht:t.val+q.val+k.val=l+s.J):
  (zeroGrade s q.val (localSlots s α z P q) k).coeff l =
   ∑a:JetIndex s t q,((firstJet s t+a.val).choose k.val:SeedFrac F) *
    translatedCoeff α z P q (firstJet s t+a.val)
     (t.val+(firstJet s t+a.val)-s.J):=by
 classical
 rw[coeff_zeroGrade,sum_embedding (slotEmbedding s t q)]
 · apply Finset.sum_congr rfl
   intro a _
   let j:=firstJet s t+a.val
   have hj:=(jet_bounds s t q a.val a.isLt).1.trans (min_le_left _ _)
   have hshift:q.val-j+k.val≤l:=by
    have hfirst:s.J≤t.val+j:=by
     dsimp[j,firstJet]
     omega
    omega
   have hx:l-(q.val-j+k.val)=t.val+j-s.J:=by omega
   change (if k.val≤j∧q.val-j+k.val≤l then
    (j.choose k.val:SeedFrac F)*(localSlots s α z P q (slotEmbedding s t q a)).coeff
     (l-(q.val-j+k.val)) else 0)=_
   by_cases hk:k.val≤j
   · rw[ite_eq_left ⟨hk,hshift⟩,hx,localSlots_coeff]
     rfl
   · change _=(j.choose k.val:SeedFrac F) *
      translatedCoeff α z P q j (t.val+j-s.J)
     rw[ite_eq_right (fun h=>hk h.1),Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
      Nat.cast_zero,zero_mul]
 · intro j hj
   split_ifs with h
   · exfalso
     have hjmin:j.val≤ min q.val s.J:=Nat.lt_succ_iff.mp j.isLt
     have hjq:=hjmin.trans (min_le_left _ _)
     have hshift:=h.2
     have hfirst:firstJet s t≤j.val:=by unfold firstJet;omega
     have hx:t.val+j.val-s.J<s.B+s.J:=by omega
     let a:JetIndex s t q:=⟨j.val-firstJet s t,column_index s t q j.val hjmin hfirst hx⟩
     apply hj a
     apply Fin.ext
     change firstJet s t+(j.val-firstJet s t)=j.val
     omega
   · rfl
private theorem pascal_sum_zero{E:Type} [Field E]{a n h:ℕ}
  (hs:PascalSpans E a n h)(v:Fin n→E)
  (hv:∀r,(∑j,pascal a n h r j*v j)=0)(k:ℕ)(hk:k<h):
  (∑j:Fin n,((a+j.val).choose k:E)*v j)=0:=by
 obtain⟨w,hw⟩:=hs k hk
 simp only[hw,Finset.sum_mul,mul_assoc]
 rw[Finset.sum_comm]
 simp only[←Finset.mul_sum,hv,mul_zero,Finset.sum_const_zero]
theorem proof:P1_7_1_1.c1:=by
 intro F _ s α z hs P _ hm q k
 apply Polynomial.X_pow_dvd_iff.mpr
 intro l hl
 by_cases ht:q.val+k.val≤l+s.J
 · let t:Offset s:=⟨l+s.J-(q.val+k.val),by omega⟩
   have ht':t.val+q.val+k.val=l+s.J:=by dsimp[t];omega
   have hk:k.val<outputLength s t q:=by unfold outputLength;omega
   rw[coeff_read s t α z P q k l hl ht']
   let v (j:JetIndex s t q):=
    translatedCoeff α z P q (firstJet s t+j.val) (t.val+(firstJet s t+j.val)-s.J)
   apply pascal_sum_zero (hs t q) v _ k.val hk
   intro r
   have hr:=congrFun (hm t) (⟨q,r⟩:Pivot s t)
   rw[pivot_read] at hr
   exact hr
 · rw[coeff_zeroGrade]
   apply Finset.sum_eq_zero
   intro j _
   have hj:j.val≤ min q.val s.J:=Nat.lt_succ_iff.mp j.isLt
   have hjq:=hj.trans (min_le_left _ _)
   have hjJ:=hj.trans (min_le_right _ _)
   have hn:¬ q.val-j.val+k.val≤l:=by omega
   simp[hn]
end
end P1_7_1_1_1
end
section
namespace P1_7_1_1_2
noncomputable section
open Polynomial Matrix
open scoped Polynomial BigOperators
variable{F ι κ:Type} [Field F][Fintype ι][DecidableEq ι][Fintype κ]
local notation "K" => P1_7_1_1.OneSeedFrac F
local notation "φ" => algebraMap (Polynomial F) K
private theorem det_rectangular_mul{R:Type} [CommRing R]
  (Q:Matrix ι κ R)(T:Matrix κ ι R):
  (Q*T).det= ∑f:ι→κ,(∏j,T (f j) j)*(Q.submatrix id f).det:=by
 classical
 calc
  (Q*T).det= ∑f:ι→κ, ∑σ:Equiv.Perm ι,
    (↑↑(Equiv.Perm.sign σ):R) * ∏i,Q (σ i) (f i)*T (f i) i:=by
   simp only[Matrix.det_apply',Matrix.mul_apply,Finset.prod_univ_sum,
    Finset.mul_sum,Fintype.piFinset_univ]
   rw[Finset.sum_comm]
  _=_:=by
   apply Finset.sum_congr rfl
   intro f _
   simp only[Matrix.det_apply',Finset.mul_sum,Matrix.submatrix_apply,id_eq,
    Finset.prod_mul_distrib,mul_comm,mul_assoc]
private theorem scale_polynomial(Q:Matrix ι κ (Polynomial F))(T:Matrix κ ι (Polynomial F))
  (hQT:Q*T=1)(t:K)
  (h:∀f:ι→κ, ∃g:(Polynomial F),φ g=t*φ (Q.submatrix id f).det):
  ∃g:(Polynomial F),φ g=t:=by
 classical
 choose g hg using h
 refine⟨∑f:ι→κ,(∏j,T (f j) j)*g f, ?_⟩
 have hh:=det_rectangular_mul Q T
 rw[hQT,Matrix.det_one] at hh
 have he:=congrArg φ hh
 simp only[map_one,map_sum,map_mul] at he
 simp only[map_sum,map_mul,hg]
 calc
  _=t * ∑f:ι→κ,φ (∏j,T (f j) j)*φ (Q.submatrix id f).det:=by
   rw[Finset.mul_sum]
   exact Finset.sum_congr rfl fun f _=>mul_left_comm _ _ _
  _=t:=by rw[←he,mul_one]
theorem minor_degree_le(M:Matrix ι κ K)(D:ℕ)
  (Q:Matrix ι κ (Polynomial F))(T:Matrix κ ι (Polynomial F))(L:Matrix ι ι K)
  (hQT:Q*T=1)(hM:M=L*Q.map φ)(hb:P1_7_1_1.BoundedMinors M D)
  (e:ι ↪ κ)(he:(Q.submatrix id e).det≠0):
  (Q.submatrix id e).det.natDegree≤D:=by
 classical
 obtain⟨⟨e₀,he₀⟩,scale,hscale,hminors⟩:=hb
 have hdet (f:ι→κ):
   (M.submatrix id f).det=L.det*φ (Q.submatrix id f).det:=by
  rw[hM,Matrix.submatrix_mul _ _ id id f Function.bijective_id,
   Matrix.submatrix_id_id,Matrix.det_mul,RingHom.map_det]
  rfl
 have hL:L.det≠0:=by
  intro hz
  exact he₀ (by rw[hdet,hz,zero_mul])
 have hall (f:ι→κ):∃g:(Polynomial F),φ g=(scale*L.det)*φ (Q.submatrix id f).det:=by
  by_cases hf:Function.Injective f
  · let e':ι ↪ κ:=⟨f,hf⟩
    obtain⟨g,_,hg⟩:=hminors e'
    change φ g=scale*(M.submatrix id f).det at hg
    rw[hdet, ←mul_assoc] at hg
    exact⟨g,hg⟩
  · obtain⟨i,j,hij,hne⟩:=Function.not_injective_iff.mp hf
    have hz:(Q.submatrix id f).det=0:=
     Matrix.det_zero_of_column_eq hne (fun u=>congrArg (Q u) hij)
    exact⟨0,by rw[hz,map_zero,mul_zero]⟩
 obtain⟨p,hp⟩:=scale_polynomial Q T hQT (scale*L.det) hall
 have hp0:p≠0:=by
  intro hz
  exact(mul_ne_zero hscale hL) (by rw[←hp,hz,map_zero])
 obtain⟨g,hg,hge⟩:=hminors e
 have hmul:g=p*(Q.submatrix id e).det:=by
  apply IsFractionRing.injective (Polynomial F) K
  rw[hge,hdet,map_mul,hp,mul_assoc]
 rw[hmul,Polynomial.natDegree_mul hp0 he] at hg
 exact(Nat.le_add_left _ _).trans hg
end
end P1_7_1_1_2
end
end
section
namespace P1_7_1_1_2
open scoped BigOperators
theorem proof:P1_7_1_1.c2:=by
 intro F ι κ _ _ _ _ M D hM
 obtain⟨Q,T,L,d,hQT,hL,hdeg,hlead⟩:=
  exists_reduced_rows M (exists_split_rows M hM.1)
 obtain⟨e,he,hd⟩:=exists_minor_of_degree_sum Q d hdeg hlead
 exact⟨Q,L,d,hL,hdeg,hd.trans (minor_degree_le M D Q T L hQT hL hM e he)⟩
end P1_7_1_1_2
end
end
section
namespace P1_7_1_2
open Finset
open K1_14 (Shape shapeSum)
open P1_7_1 (nodeRows)
open scoped BigOperators
open K1_14_5 (shape_sum_flip)
private def atNode(m J q j:ℕ):ℕ:=m+min q J-(q+2*j)
private def twiceGrade(k i:ℕ):ℕ:=
 k*(k+1)+(6*k+2)*i+8*i*i
def sixPerNode(k J:ℕ):ℕ:=
 3*(J+1)*k*(k+1)+3*(3*k+1)*J*(J+1)+4*J*(J+1)*(2*J+1)
private theorem twice_descending(d:ℕ):
  2*(∑i∈range d,(d-i))=d*(d+1):=by
 induction d with
 | zero=>simp
 | succ d ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,mul_add,ih]
  ring
private theorem three_grade_sum(k J:ℕ):
  3*(∑i∈range (J+1),twiceGrade k i)=sixPerNode k J:=by
 induction J with
 | zero=>simp[twiceGrade,sixPerNode,mul_assoc]
 | succ J ih=>
  rw[sum_range_succ,mul_add,ih]
  unfold twiceGrade sixPerNode
  ring
private theorem twice_at_derivative{m B J j:ℕ}(hm:2*J≤ m)
  (hB:m+J≤B+1)(hj:j≤J):
  2*(∑q∈Ico j (B+1),atNode m J q j)=twiceGrade (m-2*J) (J-j):=by
 let d:=m-2*j
 have hhead:(∑q∈Ico j J,atNode m J q j)=(J-j)*d:=by
  calc
   _= ∑_q∈Ico j J,d:=by
    apply sum_congr rfl
    intro q hq
    unfold atNode
    rw[min_eq_left (mem_Ico.mp hq).2.le]
    dsimp[d]
    omega
   _=_:=by simp[Nat.card_Ico]
 have htail:(∑q∈Ico J (B+1),atNode m J q j) =
   ∑i∈range d,(d-i):=by
  rw[sum_Ico_eq_sum_range]
  calc
   _= ∑i∈range (B+1-J),(d-i):=by
    apply sum_congr rfl
    intro i _
    unfold atNode
    rw[min_eq_right (by omega:J≤J+i)]
    dsimp[d]
    omega
   _=_:=by
    symm
    apply sum_subset (range_mono (show d≤B+1-J by dsimp[d];omega))
    intro i _ hi
    have hdi:d≤ i:=by simpa only[mem_range,not_lt] using hi
    exact Nat.sub_eq_zero_of_le hdi
 rw[←sum_Ico_consecutive (atNode m J · j) hj (show J≤B+1 by omega),
  hhead,htail,mul_add,twice_descending]
 have hd:d=(m-2*J)+2*(J-j):=by dsimp[d];omega
 rw[hd]
 unfold twiceGrade
 ring
theorem six_nodeRows(s:Shape)(hm:2*s.J≤ s.m)(hB:s.m+s.J≤ s.B+1):
  6*nodeRows s=262144*sixPerNode (s.m-2*s.J) s.J:=by
 change 6*(262144*shapeSum s (fun q j=>atNode s.m s.J q j))=_
 unfold shapeSum
 rw[shape_sum_flip]
 let f (j:ℕ):= ∑q∈Ico j (s.B+1),atNode s.m s.J q j
 let k:=s.m-2*s.J
 change 6*(262144*(∑j∈range (s.J+1),f j))=262144*sixPerNode k s.J
 calc
  _=262144*(3*(2 * ∑j∈range (s.J+1),f j)):=by ring
  _=262144*(3 * ∑j∈range (s.J+1),twiceGrade k (s.J-j)):=by
   rw[mul_sum]
   refine congrArg (fun n:ℕ=>262144*(3*n)) (sum_congr rfl fun j hj=> ?_)
   exact twice_at_derivative hm hB (Nat.lt_succ_iff.mp (mem_range.mp hj))
  _=_:=by
   have hreflect:(∑j∈range (s.J+1),twiceGrade k (s.J-j)) =
     ∑j∈range (s.J+1),twiceGrade k j:=by
    simpa only[Nat.add_sub_cancel] using sum_range_reflect (twiceGrade k) (s.J+1)
   rw[hreflect,three_grade_sum]
end P1_7_1_2
end
namespace P1_7_1_3
section
open P1_7 (Bank)
def ramp(a q:ℕ):ℕ:=q+1-a
def low(J t:ℕ):ℕ:=J-t
def high(B J t:ℕ):ℕ:=min J (B+2*J-1-t)
def width(B J t:ℕ):ℕ:=high B J t+1-low J t
def edge(B J t:ℕ):ℕ:=B+2*J-t
def peak(B J t:ℕ):ℕ:=
 min (width B J t) ((edge B J t-low J t+1)/2)
def productSum6(n a b:ℕ):ℕ:=
 6*n*a*b+3*(a+b)*n*(n-1)+n*(n-1)*(2*(n-1)+1)
def rampCount6(N a:ℕ):ℕ:=
 let n:=N-a
 3*n*(n+1)
def rampWeight6(N a:ℕ):ℕ:=productSum6 (N-a) a 1
def rampExcess6(N k a:ℕ):ℕ:=
 let s:=max (k+1) a
 productSum6 (N-s) (s-k) (s+1-a)
def pivotVolume6(B J t:ℕ)(stat:ℕ→ℕ):ℕ:=
 let a:=low J t
 let e:=edge B J t
 let h:=peak B J t
 stat a+stat (e+1)-(stat (a+h)+stat (e+1-h))
def columnVolume6(B J t:ℕ)(stat:ℕ→ℕ):ℕ:=
 let a:=low J t
 stat a-stat (a+width B J t)
def pivotRank6(B J t:ℕ):ℕ:=pivotVolume6 B J t (rampCount6 (B+1))
def pivotWeight6(B J t:ℕ):ℕ:=pivotVolume6 B J t (rampWeight6 (B+1))
def excess6(B J t k:ℕ):ℕ:=columnVolume6 B J t (rampExcess6 (B+1) k)
def triangularCut(omitted:ℕ):ℕ→ℕ→ℕ→ℕ
 | 0,lo,_=>lo
 | fuel+1,lo,hi=>
  if lo+1<hi then
   let mid:=(lo+hi)/2
   if mid*(mid+1)≤2*omitted then triangularCut omitted fuel mid hi
   else triangularCut omitted fuel lo mid
  else lo
def threshold(B J t:ℕ):ℕ:=
 let R:=pivotRank6 B J t/6
 let w:=width B J t
 let h:=high B J t
 if R≤w*(B+1-h) then B-(R-1)/w else
  let omitted:=columnVolume6 B J t (rampCount6 (B+1))/6-R
  min B (low J t+triangularCut omitted 16 0 (w+1))
def offsetEstimate(B J t:ℕ):ℕ:=
 let k:=threshold B J t
 (pivotRank6 B J t*k+excess6 B J t k-pivotWeight6 B J t)/6
def evaluate(f:ℕ→ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>evaluate f n+f n
def blockEstimate(B J start length:ℕ):ℕ:=
 evaluate (fun i=>offsetEstimate B J (start+i)) length
def momentEstimate(B J:ℕ):ℕ:=blockEstimate B J J (B+J)
end
section
open Finset P1_7_1
private theorem product_sum(n a b:ℕ):
  6*(∑i∈range n,(a+i)*(b+i))=productSum6 n a b:=by
 induction n with
 | zero=>simp[productSum6]
 | succ n ih=>
  rw[sum_range_succ,Nat.mul_add,ih]
  cases n with
  | zero=>simp[productSum6,Nat.mul_assoc]
  | succ m=>simp only[productSum6,Nat.succ_sub_one];ring
private theorem count_sum(n:ℕ):
  6*(∑i∈range n,(i+1))=3*n*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[sum_range_succ,Nat.mul_add,ih];ring
theorem sum_after(f:ℕ→ℕ)(N s:ℕ)(hz:∀q<s,f q=0):
  (∑q∈range N,f q)= ∑i∈range (N-s),f (s+i):=by
 by_cases h:s≤N
 · conv_lhs=>rw[←Nat.add_sub_of_le h,sum_range_add]
   rw[sum_eq_zero (fun q hq=>hz q (mem_range.mp hq)),zero_add]
 · rw[Nat.sub_eq_zero_of_le (by omega:N≤ s),sum_range_zero]
   exact sum_eq_zero fun q hq=>hz q (by have:=mem_range.mp hq;omega)
theorem ramp_count(N a:ℕ):
  6*(∑q∈range N,ramp a q)=rampCount6 N a:=by
 rw[sum_after (ramp a) N a (fun q hq=>by unfold ramp;omega)]
 unfold rampCount6
 rw[←count_sum]
 congr 1
 exact sum_congr rfl fun i _=>by unfold ramp;omega
private theorem ramp_weight(N a:ℕ):
  6*(∑q∈range N,q*ramp a q)=rampWeight6 N a:=by
 rw[sum_after (fun q=>q*ramp a q) N a
  (fun q hq=>by rw[show ramp a q=0 by unfold ramp;omega,mul_zero])]
 unfold rampWeight6
 rw[←product_sum]
 congr 1
 exact sum_congr rfl fun i _=>by
  rw[show ramp a (a+i)=1+i by unfold ramp;omega]
private theorem ramp_excess(N k a:ℕ):
  6*(∑q∈range N,(q-k)*ramp a q)=rampExcess6 N k a:=by
 let s:=max (k+1) a
 have hs₁:k+1≤ s:=le_max_left _ _
 have hs₂:a≤ s:=le_max_right _ _
 have hz (q:ℕ) (hq:q<s):(q-k)*ramp a q=0:=by
  by_cases h:q≤k
  · rw[Nat.sub_eq_zero_of_le h,zero_mul]
  · rw[show ramp a q=0 by dsimp[s,ramp] at *;omega,mul_zero]
 rw[sum_after _ N s hz]
 change _=productSum6 (N-s) (s-k) (s+1-a)
 rw[←product_sum]
 congr 1
 exact sum_congr rfl fun i _=>by
  rw[show s+i-k=s-k+i by omega,show ramp a (s+i)=s+1-a+i by unfold ramp;omega]
private theorem column_row(B J t q:ℕ):
  columnCount B J t q+ramp (low J t+width B J t) q=ramp (low J t) q:=by
 unfold columnCount ramp width low high
 dsimp only
 omega
private theorem pivot_row(B J t q:ℕ):
  pivotCount B J t q+ramp (low J t+peak B J t) q +
   ramp (edge B J t+1-peak B J t) q =
    ramp (low J t) q+ramp (edge B J t+1) q:=by
 have hc:=column_row B J t q
 let a:=low J t
 let e:=edge B J t
 let w:=width B J t
 let h:=peak B J t
 change columnCount B J t q+ramp (a+w) q=ramp a q at hc
 have hae:a≤e:=by dsimp[a,e,low,edge];omega
 have hh:h=min w ((e-a+1)/2):=rfl
 have hp:pivotCount B J t q=min (columnCount B J t q) (e-q):=by
  unfold pivotCount
  rw[show B+2*J-(t+q)=e-q by dsimp[e,edge];omega]
 change pivotCount B J t q+ramp (a+h) q+ramp (e+1-h) q =
  ramp a q+ramp (e+1) q
 simp only[ramp] at hc ⊢
 by_cases hq:q<a+h
 · omega
 · by_cases hq':q<e+1-h
   · omega
   · omega
private theorem pivot_volume(B J t:ℕ)(f stat:ℕ→ℕ)
  (hs:∀a,stat a=6*(∑q∈range (B+1),f q*ramp a q)):
  6*(∑q∈range (B+1),f q*pivotCount B J t q)=pivotVolume6 B J t stat:=by
 unfold pivotVolume6
 simp only[hs]
 have heq:
   (∑q∈range (B+1),(f q*pivotCount B J t q+f q*ramp (low J t+peak B J t) q +
    f q*ramp (edge B J t+1-peak B J t) q)) =
   ∑q∈range (B+1),(f q*ramp (low J t) q+f q*ramp (edge B J t+1) q):=by
  apply sum_congr rfl
  intro q _
  simp only[←Nat.mul_add,pivot_row]
 simp only[sum_add_distrib] at heq
 omega
theorem column_volume(B J t:ℕ)(f stat:ℕ→ℕ)
  (hs:∀a,stat a=6*(∑q∈range (B+1),f q*ramp a q)):
  6*(∑q∈range (B+1),f q*columnCount B J t q)=columnVolume6 B J t stat:=by
 unfold columnVolume6
 simp only[hs]
 have heq:
   (∑q∈range (B+1),(f q*columnCount B J t q+f q*ramp (low J t+width B J t) q)) =
   ∑q∈range (B+1),f q*ramp (low J t) q:=by
  apply sum_congr rfl
  intro q _
  rw[←Nat.mul_add,column_row]
 simp only[sum_add_distrib] at heq
 omega
theorem pivot_rank(B J t:ℕ):
  6*(∑q∈range (B+1),pivotCount B J t q)=pivotRank6 B J t:=by
 simpa only[one_mul,pivotRank6] using
  pivot_volume B J t (fun _=>1) (rampCount6 (B+1))
   (fun a=>by simpa only[one_mul] using (ramp_count (B+1) a).symm)
theorem pivot_weight(B J t:ℕ):
  6*(∑q∈range (B+1),q*pivotCount B J t q)=pivotWeight6 B J t:=
 pivot_volume B J t id (rampWeight6 (B+1)) (fun a=>(ramp_weight (B+1) a).symm)
theorem column_excess(B J t k:ℕ):
  6*(∑q∈range (B+1),(q-k)*columnCount B J t q)=excess6 B J t k:=
 column_volume B J t (fun q=>q-k) (rampExcess6 (B+1) k)
  (fun a=>(ramp_excess (B+1) k a).symm)
private theorem threshold_le(B J t:ℕ):threshold B J t≤B:=by
 dsimp only[threshold]
 split
 · exact Nat.sub_le _ _
 · exact min_le_left _ _
theorem offset_bound(B J t:ℕ):offsetMoment B J t≤offsetEstimate B J t:=by
 let k:=threshold B J t
 let R:= ∑q∈range (B+1),pivotCount B J t q
 let W:= ∑q∈range (B+1),q*pivotCount B J t q
 let E:= ∑q∈range (B+1),(q-k)*columnCount B J t q
 have hk:k∈range (B+1):=mem_range.mpr (Nat.lt_succ_of_le (threshold_le B J t))
 have htop:largestGradeSum B J t R≤R*k+E:=by
  unfold largestGradeSum
  exact inf'_le _ hk
 change largestGradeSum B J t R-W ≤
  (pivotRank6 B J t*k+excess6 B J t k-pivotWeight6 B J t)/6
 rw[←pivot_rank, ←pivot_weight, ←column_excess]
 change largestGradeSum B J t R-W≤(6*R*k+6*E-6*W)/6
 rw[Nat.mul_assoc, ←Nat.mul_add, ←Nat.mul_sub_left_distrib,Nat.mul_div_cancel_left _ (by decide)]
 exact Nat.sub_le_sub_right htop W
theorem evaluate_eq(f:ℕ→ℕ)(n:ℕ):evaluate f n= ∑t∈range n,f t:=by
 induction n with
 | zero=>simp[evaluate]
 | succ n ih=>rw[evaluate,sum_range_succ,ih]
private theorem offset_zero(B J t:ℕ)(ht:t<J):offsetMoment B J t=0:=by
 have hp (q:ℕ) (hq:q∈range (B+1)):pivotCount B J t q=columnCount B J t q:=by
  have hq':=mem_range.mp hq
  have hc:columnCount B J t q≤t+1:=by
   dsimp only[columnCount]
   omega
  exact min_eq_left (hc.trans (by omega))
 unfold offsetMoment
 dsimp only
 apply Nat.sub_eq_zero_of_le
 calc
  _≤(∑q∈range (B+1),pivotCount B J t q)*0 +
    ∑q∈range (B+1),(q-0)*columnCount B J t q:=by
   unfold largestGradeSum
   exact inf'_le _ (mem_range.mpr (Nat.zero_lt_succ B))
  _=_:=by
   simp only[mul_zero,Nat.sub_zero,zero_add]
   exact sum_congr rfl fun q hq=>congrArg (q * ·) (hp q hq).symm
theorem grouped_bound(B J:ℕ):groupedPoleMoment B J≤ momentEstimate B J:=by
 rw[momentEstimate,blockEstimate,evaluate_eq,groupedPoleMoment,
  show B+2*J=J+(B+J) by omega,sum_range_add,
  sum_eq_zero (fun t ht=>offset_zero B J t (mem_range.mp ht)),zero_add]
 exact sum_le_sum fun t _=>offset_bound B J (J+t)
theorem evaluate_append{f:ℕ→ℕ}{a b n x y z:ℕ}
  (ha:evaluate f a=x)(hb:evaluate (fun t=>f (a+t)) b=y)
  (hn:a+b=n)(hz:x+y=z):evaluate f n=z:=by
 rw[←hn, ←hz]
 have h:=sum_range_add f a b
 simp only[←evaluate_eq] at h
 exact h.trans (congrArg₂ (· + ·) ha hb)
theorem block_append{B J start next a b n x y z:ℕ}
  (ha:blockEstimate B J start a=x)(hb:blockEstimate B J next b=y)
  (hs:start+a=next)(hn:a+b=n)(hz:x+y=z):
  blockEstimate B J start n=z:=by
 unfold blockEstimate at *
 rw[←hs] at hb
 exact evaluate_append ha (by simpa only[Nat.add_assoc] using hb) hn hz
end
end P1_7_1_3
section
namespace P1_7_1_3_2
open P1_7_1_3 (blockEstimate block_append momentEstimate)
def CheckedBlocks(B J:ℕ):ℕ→ List (ℕ×ℕ)→ Prop
 | _,[]=>True
 | start,(length,total) :: rest=>
  blockEstimate B J start length=total∧CheckedBlocks B J (start+length) rest
private theorem block_total{B J:ℕ}(blocks:List (ℕ×ℕ))(start:ℕ)
  (checked:CheckedBlocks B J start blocks):
  blockEstimate B J start (blocks.map Prod.fst).sum=(blocks.map Prod.snd).sum:=by
 induction blocks generalizing start with
 | nil=>rfl
 | cons head tail ih=>
  obtain⟨length,total⟩:=head
  exact block_append checked.1 (ih _ checked.2) rfl rfl rfl
theorem moment_from_blocks{B J total:ℕ}(blocks:List (ℕ×ℕ))
  (checked:CheckedBlocks B J J blocks)
  (length_eq:(blocks.map Prod.fst).sum=B+J)
  (total_eq:(blocks.map Prod.snd).sum=total):
  momentEstimate B J=total:=by
 rw[momentEstimate, ←length_eq, ←total_eq]
 exact block_total blocks J checked
end P1_7_1_3_2
end
end Merged_UpperBranch1
section Merged_KoalaRectPoleBalance
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace KoalaRectPole
noncomputable section
open Polynomial
open K1_14_1 K1_14_1_7 K1_14_1_7_3
open scoped BigOperators Polynomial
open K1_14_1_7_3 (deriv_eval_ne_zero other_eval_ne_zero constant_eval_ne_zero generic_den generic_centre)
def Balanced{F:Type} [Field F]{h:ℕ}{H:(Polynomial F)}{lift:(Polynomial (SeedFrac F))}
  (G:SimplePoles h H lift):Prop:=
 ∃e:Fin (2*h) ≃ Fin 2×Fin h, ∀t,G.side t=(e t).1
private theorem balanced_simple_poles{h:ℕ}(hlo:0<h)(hhi:h<K1.p)(D:PoleData h)
  (lift:(Polynomial (SeedFrac GenericField)))
  (hcentre:∀i α,(genericBlock D i).eval α=0 →
   ((D.constant i).map constGeneric).eval α≠0 →
   lift.eval (algebraMap GenericField (SeedFrac GenericField) α) =
    residue i (-((D.offset i).map constGeneric).eval α)
     (((D.constant i).map constGeneric).eval α) (((D.slope i).map constGeneric).eval α)):
  ∃G:SimplePoles h ((movingProduct D).map genericPoint) lift,Balanced G:=by
 classical
 let H:=(movingProduct D).map genericPoint
 have hblocks:H=genericBlock D 0*genericBlock D 1:=by
  simp only[H,movingProduct,Polynomial.map_mul]
 have hmonic (i:Fin 2):(genericBlock D i).Monic:=(movingBlock_degree hlo D i).monic.map _
 have hdegree (i:Fin 2):(genericBlock D i).natDegree=h:=
  ((movingBlock_degree hlo D i).monic.natDegree_map _).trans (movingBlock_degree hlo D i).natDegree_eq
 have hsep (i:Fin 2):(genericBlock D i).Separable:=by
  apply(isCoprime_iff_aeval_ne_zero_of_isAlgClosed GenericField GenericField _ _).mpr
  intro α
  by_cases he:(genericBlock D i).eval α=0
  · exact Or.inr (by simpa using deriv_eval_ne_zero hlo hhi D i he)
  · exact Or.inl (by simpa using he)
 let roots (i:Fin 2):=(genericBlock D i).roots.toFinset
 have hcard (i:Fin 2):Fintype.card (roots i)=h:=by
  rw[Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots (hsep i)),
   ←(IsAlgClosed.splits (genericBlock D i)).natDegree_eq_card_roots,hdegree]
 let e (i:Fin 2):Fin h ≃ ↥(roots i):=(Fintype.equivFinOfCardEq (hcard i)).symm
 let α (i:Fin 2) (k:Fin h):GenericField:=(e i k).val
 have hroot (i:Fin 2) (k:Fin h):(genericBlock D i).eval (α i k)=0:=
  (mem_roots (hmonic i).ne_zero).mp (Multiset.mem_toFinset.mp (e i k).property)
 let index:Fin (2*h) ≃ Fin 2×Fin h:=finProdFinEquiv.symm
 let side (t:Fin (2*h)):=(index t).1
 let root (t:Fin (2*h)):=α (side t) (index t).2
 have hinj:Function.Injective root:=by
  intro t u htu
  apply index.injective
  have hs:side t=side u:=by
   by_contra hne
   have he:side u= otherBlock (side t):=by
    generalize side t=i at hne ⊢
    generalize side u=j at hne ⊢
    fin_cases i<;>fin_cases j<;>simp_all[otherBlock]
   have ht:=other_eval_ne_zero hlo D (side t) (hroot (side t) (index t).2)
   change (genericBlock D (otherBlock (side t))).eval (root t)≠0 at ht
   rw[htu, ←he] at ht
   exact ht (hroot (side u) (index u).2)
  refine Prod.ext hs ?_
  apply(e (side t)).injective
  apply Subtype.ext
  change α (side t) (index t).2=α (side t) (index u).2
  exact htu.trans (by change α (side u) (index u).2=_;rw[hs])
 have hprod (i:Fin 2):genericBlock D i= ∏k,(Polynomial.X-C (α i k)):=by
  rw[(e i).prod_comp (fun x=>Polynomial.X-C x.val)]
  rw[Finset.prod_coe_sort (roots i) (fun x=>Polynomial.X-C x)]
  have he:(roots i).val=(genericBlock D i).roots:=
   (Multiset.toFinset_val _).trans (nodup_roots (hsep i)).dedup
  simpa only[Finset.prod,he] using (IsAlgClosed.splits (genericBlock D i)).eq_prod_roots_of_monic (hmonic i)
 have hvan (t:Fin (2*h)):H.eval (root t)=0:=by
  have he:=hroot (side t) (index t).2
  change (genericBlock D (side t)).eval (root t)=0 at he
  rw[hblocks,eval_mul]
  rcases (show ∀i:Fin 2,i=0∨i=1 by decide) (side t) with hz | hz
  · rw[hz] at he
    rw[he,zero_mul]
  · rw[hz] at he
    rw[he,mul_zero]
 have hsimple (t:Fin (2*h)):H.derivative.eval (root t)≠0:=by
  have he:=hroot (side t) (index t).2
  change (genericBlock D (side t)).eval (root t)=0 at he
  have hn:=deriv_eval_ne_zero hlo hhi D (side t) he
  have ho:=other_eval_ne_zero hlo D (side t) he
  rw[hblocks,derivative_mul,eval_add,eval_mul,eval_mul]
  rcases (show ∀i:Fin 2,i=0∨i=1 by decide) (side t) with hz | hz
  · rw[hz] at he hn ho
    change (genericBlock D 1).eval (root t)≠0 at ho
    rw[he,zero_mul,add_zero]
    exact mul_ne_zero hn ho
  · rw[hz] at he hn ho
    change (genericBlock D 0).eval (root t)≠0 at ho
    rw[he,mul_zero,zero_add]
    exact mul_ne_zero ho hn
 have hfac:H= ∏t,(Polynomial.X-C (root t)):=by
  have h2: ∏t,((Polynomial.X:Polynomial GenericField)-C (root t)) =
    ∏p:Fin 2×Fin h,((Polynomial.X:Polynomial GenericField)-C (α p.1 p.2)):=
   Fintype.prod_equiv index _ _ (fun t=>rfl)
  rw[h2,Fintype.prod_prod_type,Fin.prod_univ_two,hblocks,hprod 0,hprod 1]
  try rfl
 let G:SimplePoles h H lift:={
  root:=root
  side:=side
  a:=fun t=> -((D.offset (side t)).map constGeneric).eval (root t)
  b:=fun t=>((D.constant (side t)).map constGeneric).eval (root t)
  c:=fun t=>((D.slope (side t)).map constGeneric).eval (root t)
  distinct:=hinj
  factorization:=hfac
  vanishes:=hvan
  simple:=hsimple
  b_ne:=fun t=>constant_eval_ne_zero hlo D (side t) (hroot (side t) (index t).2)
  centre:=fun t=>hcentre _ _ (hroot (side t) (index t).2)
   (constant_eval_ne_zero hlo D (side t) (hroot (side t) (index t).2)) }
 exact⟨G,index,fun _=>rfl⟩
theorem balanced_deformation{h:ℕ}(hh:0<h)(hp:h<K1.p)
  (D:PoleData h)(Crt:CRTLift D):
  ∃E:RegularDeformation D Crt,Balanced E.genericPoles:=by
 let B:∀i,BlockLift D Crt i:=blockLift hh D Crt
 let den:=(B 0).den*(B 1).den
 let num:=C (B 1).den*(B 0).num+C (B 0).den*(B 1).num
 have hden:specialSeed den≠0:=by
  dsimp only[den]
  rw[map_mul]
  exact mul_ne_zero (B 0).specialDen (B 1).specialDen
 have hmonic:(movingProduct D).Monic:=
  (movingBlock_degree hh D 0).monic.mul (movingBlock_degree hh D 1).monic
 obtain⟨G,hG⟩:=balanced_simple_poles hh hp D (liftAt genericPoint num den) (by
  intro i α hr hb
  dsimp only[num,den]
  rw[liftAt_add _ _ _ _ _ (generic_den (B 0).specialDen) (generic_den (B 1).specialDen)]
  simpa only[Fin.sum_univ_two] using generic_centre B i α hr hb)
 refine⟨⟨movingProduct D,num,den,hmonic, ?_,hden, ?_,generic_den hden,G⟩,hG⟩
 · rw[movingProduct,Polynomial.map_mul,movingBlock_spec,movingBlock_spec,poleProduct]
 · dsimp only[num,den]
   rw[liftAt_add _ _ _ _ _ (B 0).specialDen (B 1).specialDen,
    (B 0).specialLift,(B 1).specialLift,crtPolynomial,Fin.sum_univ_two]
end
end KoalaRectPole
end Merged_KoalaRectPoleBalance
end Merged_KoalaRectPoleBalance
section Merged_KoalaRectCutoff
section Merged_KoalaRectPosition
section Merged_KoalaRectSource
namespace KoalaRect
noncomputable section
open Polynomial K1_14 K1_14_1 K1_14_1_7
open K1 (I)
open scoped BigOperators
open K1_14_1 (centerCoeff centerCoeff_eval)
def rectShaped{F:Type} [Field F](U:Fin 2→ℕ)(P:TrueSource F):Prop:=
 ∀j i a e,sourceCoeff P j i a e≠0→ ∀z,e z≤U z
def seedSupport{F:Type} [Field F](U:Fin 2→ℕ):Submodule F (TrueSource F) where
 carrier:={P | rectShaped U P}
 zero_mem':=by simp[rectShaped,sourceCoeff]
 add_mem':=by
  intro P Q hP hQ j i a e hne z
  by_contra hb
  have hP0:sourceCoeff P j i a e=0:=by
   by_contra hz
   exact hb (hP j i a e hz z)
  have hQ0:sourceCoeff Q j i a e=0:=by
   by_contra hz
   exact hb (hQ j i a e hz z)
  apply hne
  change ((((P+Q).coeff j).coeff i).coeff a).coeff e=0
  simp only[Polynomial.coeff_add,AddMonoidAlgebra.coeff_add]
  change sourceCoeff P j i a e+sourceCoeff Q j i a e=0
  rw[hP0,hQ0,add_zero]
 smul_mem':=by
  intro c P hP j i a e hne z
  apply hP j i a e _ z
  intro hz
  apply hne
  simp[sourceCoeff,Polynomial.coeff_smul,show(((P.coeff j).coeff i).coeff a).coeff e=0 from hz]
abbrev rectAmbient(h:ℕ) (s:Shape) (W:ℕ) (U:Fin 2→ℕ):Submodule L Source:=
 ambient h s W⊓seedSupport U
abbrev rectContacted(h:ℕ) (word:I→ L) (s:Shape) (W:ℕ) (U:Fin 2→ℕ):Submodule L Source:=
 contacted h word s W⊓seedSupport U
abbrev rectComplete{h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):Submodule L Source:=
 complete Crt word s W⊓seedSupport U
def rectEvaluated{h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):Submodule FX Jet:=
 Submodule.span FX (centerEval '' (rectComplete Crt word s W U:Set Source))
theorem rectEvaluated_le{h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):rectEvaluated Crt word s W U≤evaluated Crt word s W:=
 Submodule.span_mono (Set.image_mono inf_le_left)
theorem rectEvaluated_axis{h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:I→ L)
  {s:Shape}{W:ℕ}{U:Fin 2→ℕ}{P:Jet}(hP:P∈rectEvaluated Crt word s W U)
  (j i:ℕ)(z:Fin 2):((P.coeff j).coeff i).degreeOf z≤U z:=by
 classical
 rw[MvPolynomial.degreeOf_eq_sup]
 apply Finset.sup_le
 intro e he
 by_contra hb
 have hsub:rectEvaluated Crt word s W U≤LinearMap.ker (centerCoeff j i e):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨Q,hQ,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply centerCoeff_eval
  intro a
  by_contra hz
  exact hb (hQ.2 j i a e hz z)
 exact(MvPolynomial.mem_support_iff.mp he) (LinearMap.mem_ker.mp (hsub hP))
abbrev AxisIndex(U:Fin 2→ℕ):= ∀z:Fin 2,Fin (U z+1)
def axisExponent{U:Fin 2→ℕ}(e:AxisIndex U):Fin 2 →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm (fun z=>(e z).val)
@[simp] theorem axisExponent_apply {U:Fin 2→ℕ} (e:AxisIndex U) (z:Fin 2):
  axisExponent e z=(e z).val:=by simp[axisExponent]
def area(U:Fin 2→ℕ):=(U 0+1)*(U 1+1)
theorem axis_card(U:Fin 2→ℕ):Fintype.card (AxisIndex U)=area U:=by
 simp[AxisIndex,Fintype.card_pi,Fin.prod_univ_two,area]
theorem exists_axisIndex{U:Fin 2→ℕ}(e:Fin 2 →₀ ℕ)(he:∀z,e z≤U z):
  ∃a:AxisIndex U,axisExponent a=e:=
 ⟨fun z=>⟨e z,Nat.lt_succ_of_le (he z)⟩,by ext z;simp⟩
theorem axisExponent_injective(U:Fin 2→ℕ):Function.Injective (axisExponent (U:=U)):=by
 intro a b h
 funext z
 apply Fin.ext
 simpa using congrArg (fun e:Fin 2 →₀ ℕ=>e z) h
open K1_14_1_5 (trueWidth lt_trueWidth_iff trueWidth_eq_add seedWeight_eq Exponents monomialAt coeffAt_monomialAt)
private abbrev RectIndex(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ):=
 Σ q:Fin (s.B+1),Σ j:Fin (min q.val s.J+1),
  Fin (trueWidth h s W q.val j.val)×AxisIndex U
private def rectExponents{h:ℕ}{s:Shape}{W:ℕ}{U:Fin 2→ℕ}
  (k:RectIndex h s W U):Exponents:=
 (k.2.1.val,k.1.val-k.2.1.val,k.2.2.1.val,axisExponent k.2.2.2)
private theorem rectExponents_injective(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ):
  Function.Injective (rectExponents (h:=h) (s:=s) (W:=W) (U:=U)):=by
 rintro ⟨q,j,a,b⟩ ⟨q',j',a',b'⟩ he
 obtain⟨hj,hi,ha,hb⟩:j.val=j'.val∧q.val-j.val=q'.val-j'.val ∧
   a.val=a'.val∧axisExponent b=axisExponent b':=by simpa[rectExponents] using he
 have hqj:=(Nat.le_of_lt_succ j.isLt).trans (min_le_left _ _)
 have hq'j':=(Nat.le_of_lt_succ j'.isLt).trans (min_le_left _ _)
 have hq:q=q':=Fin.ext (by omega)
 subst q'
 have hje:j=j':=Fin.ext hj
 subst j'
 have hae:a=a':=Fin.ext ha
 subst a'
 have hbe:=axisExponent_injective U hb
 subst b'
 rfl
private theorem rectExponents_exists{h:ℕ}{s:Shape}{W j i a:ℕ}
  {U:Fin 2→ℕ}{e:Fin 2 →₀ ℕ}(hE:trueEligible h s W j i a e)
  (hU:∀z,e z≤U z):∃k:RectIndex h s W U,rectExponents k=(j,i,a,e):=by
 obtain⟨hq,hj,_,ha⟩:=hE
 obtain⟨b,hb⟩:=exists_axisIndex e hU
 let q:Fin (s.B+1):=⟨i+j,by omega⟩
 let v:Fin (min q.val s.J+1):=⟨j,Nat.lt_succ_of_le (le_min (by dsimp[q];omega) hj)⟩
 let x:Fin (trueWidth h s W q.val v.val):=⟨a,(lt_trueWidth_iff h s W _ _ _).mpr ha⟩
 exact⟨⟨q,v,x,b⟩,by simp[rectExponents,q,v,x,hb]⟩
private def rectMonomial{h:ℕ}{s:Shape}{W:ℕ}{U:Fin 2→ℕ}
  (hbox:U 0+U 1≤ s.U)(k:RectIndex h s W U):rectAmbient h s W U:=by
 refine⟨monomialAt (rectExponents k), ?_, ?_⟩
 · intro j i a e he
   rw[coeffAt_monomialAt (rectExponents k) (j,i,a,e),ite_eq_right]
   intro hEq
   apply he
   change trueEligible h s W (j,i,a,e).1 (j,i,a,e).2.1 (j,i,a,e).2.2.1 (j,i,a,e).2.2.2
   rw[←hEq]
   rcases k with ⟨q,v,x,b⟩
   have hq:=q.isLt
   have hv:=v.isLt
   have hvq:=min_le_left q.val s.J
   have hvJ:=min_le_right q.val s.J
   have hvq':q.val-v.val+v.val=q.val:=by omega
   have hboxv:=Nat.add_le_add (Nat.le_of_lt_succ (b 0).isLt) (Nat.le_of_lt_succ (b 1).isLt)
   simp only[rectExponents,trueEligible,hvq',seedWeight_eq,axisExponent_apply]
   exact⟨by omega,by omega,hboxv.trans hbox,(lt_trueWidth_iff h s W _ _ _).mp x.isLt⟩
 · intro j i a e hz z
   change coeffAt _ j i a e≠0 at hz
   rw[coeffAt_monomialAt (rectExponents k) (j,i,a,e)] at hz
   split_ifs at hz with he
   · change (j,i,a,e).2.2.2 z≤U z
     rw[←he]
     exact Nat.le_of_lt_succ (k.2.2.2 z).isLt
   · exact(hz rfl).elim
private def rectCoordinates(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ):
  rectAmbient h s W U →ₗ[L] (RectIndex h s W U→ L) where
 toFun P k:=coeffAt P (rectExponents k).1 (rectExponents k).2.1
  (rectExponents k).2.2.1 (rectExponents k).2.2.2
 map_add' P Q:=by funext k;simp[coeffAt]
 map_smul' c P:=by funext k;simp[coeffAt,Polynomial.coeff_smul]
private def rectCoordinateEquiv(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ)
  (hbox:U 0+U 1≤ s.U):rectAmbient h s W U ≃ₗ[L] (RectIndex h s W U→ L):=by
 classical
 refine LinearEquiv.ofBijective (rectCoordinates h s W U) ⟨?_, ?_⟩
 · intro P Q hPQ
   apply Subtype.ext
   apply Polynomial.ext
   intro j
   apply Polynomial.ext
   intro i
   apply Polynomial.ext
   intro a
   apply MvPolynomial.ext
   intro e
   change coeffAt P j i a e=coeffAt Q j i a e
   by_cases he:trueEligible h s W j i a e
   · by_cases hb:∀z,e z≤U z
     · obtain⟨k,hk⟩:=rectExponents_exists he hb
       have hval:=congrFun hPQ k
       change coeffAt P (rectExponents k).1 (rectExponents k).2.1 (rectExponents k).2.2.1
        (rectExponents k).2.2.2=coeffAt Q (rectExponents k).1 (rectExponents k).2.1
         (rectExponents k).2.2.1 (rectExponents k).2.2.2 at hval
       simpa only[hk] using hval
     · have hzero (R:rectAmbient h s W U):coeffAt R j i a e=0:=by
        by_contra hne
        exact hb (R.property.2 j i a e hne)
       rw[hzero P,hzero Q]
   · exact(P.property.1 j i a e he).trans (Q.property.1 j i a e he).symm
 · intro f
   refine⟨∑k,f k•rectMonomial hbox k, ?_⟩
   funext d
   have hmono (k:RectIndex h s W U):rectCoordinates h s W U (rectMonomial hbox k) d =
     if k=d then 1 else 0:=by
    change coeffAt (monomialAt (rectExponents k)) (rectExponents d).1 (rectExponents d).2.1
     (rectExponents d).2.2.1 (rectExponents d).2.2.2=_
    simp only[coeffAt_monomialAt,(rectExponents_injective h s W U).eq_iff]
   rw[map_sum]
   simp[Finset.sum_apply,hmono,mul_ite]
theorem rectAmbient_finrank(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ)
  (hbox:U 0+U 1≤ s.U):
  Module.finrank L (rectAmbient h s W U)=area U*shapeSum s (trueWidth h s W):=by
 rw[(rectCoordinateEquiv h s W U hbox).finrank_eq,Module.finrank_pi]
 unfold RectIndex shapeSum
 simp only[Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,axis_card,Finset.mul_sum]
 rw[←Fin.sum_univ_eq_sum_range]
 apply Finset.sum_congr rfl
 intro q _
 rw[←Fin.sum_univ_eq_sum_range]
 apply Finset.sum_congr rfl
 intro j _
 exact Nat.mul_comm _ _
end
end KoalaRect
end Merged_KoalaRectSource
section Merged_KoalaRectCharge
namespace KoalaRect
open K1_14 (Shape shapeSum)
def rectSlots(U d:Fin 2→ℕ)(r:ℕ):ℕ:=
 (U 0+1-r*d 0)*(U 1+1-r*d 1)
def rectGain(A h:ℕ)(s:Shape)(E:ℕ)(U d:Fin 2→ℕ):ℕ:=
 shapeSum s fun q j=>
  let g:=(q-j)/E
  let x:=s.m*A+j-q*(131071-h)
  let c:=rectSlots U d
  (∑a∈Finset.range g,(c a-c (a+1))*(x-2*h*(j+a))) +
   c g*(x-2*h*(j+g))
def rectDebit(h nodes moment:ℕ)(U:Fin 2→ℕ):ℕ:=
 area U*nodes+h*(U 0+U 1+2)*moment
theorem rectSlots_zero(U d:Fin 2→ℕ):rectSlots U d 0=area U:=by
 simp[rectSlots,area]
theorem rectSlots_antitone(U d:Fin 2→ℕ):Antitone (rectSlots U d):=
 fun _ _ h=>Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _)
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h) _)
end KoalaRect
end Merged_KoalaRectCharge
section Merged_KoalaRectPosition
namespace KoalaRect
open Finset
open K1_14 (Shape shapeSum)
open K1_14_4 (gradeWidth)
open scoped BigOperators
open K1_14_4 (sum_slot_drops sum_interval power_threshold shapeSum_swap)
def rectPower(A h:ℕ)(s:Shape)(W:ℕ):ℕ:=1+(s.m*A-1-W)/(2*h)
def rectKept(U d:Fin 2→ℕ)(g r:ℕ):ℕ:=if r≤g then rectSlots U d r else 0
def rectCapacity(A h:ℕ)(s:Shape)(E:ℕ)(U d:Fin 2→ℕ)(W:ℕ):ℕ:=
 shapeSum s fun q j=>
  if q*(131071-h)≤W+j then rectKept U d ((q-j)/E) (rectPower A h s W-j) else 0
def rectGrade(A h:ℕ)(s:Shape)(E:ℕ)(U d:Fin 2→ℕ)(W j:ℕ):ℕ:=
 let r:=rectPower A h s W-j
 (gradeWidth (131071-h) s.B W j-r*E)*rectSlots U d r
private theorem rectGrade_sum(k B W j r E:ℕ)(U d:Fin 2→ℕ)(hk:0<k)(he:0<E):
  (gradeWidth k B W j-r*E)*rectSlots U d r =
   ∑q∈Ico j (B+1),if q*k≤W+j then rectKept U d ((q-j)/E) r else 0:=by
 have hq (q:ℕ):q*k≤W+j↔q<(W+j)/k+1:=by
  rw[Nat.lt_succ_iff,Nat.le_div_iff_mul_le hk]
 have hr (q:ℕ):r≤(q-j)/E↔r*E≤q-j:=Nat.le_div_iff_mul_le he
 have hI:(Ico j (B+1)).filter (fun q=>q*k≤W+j∧r≤(q-j)/E) =
   Ico (j+r*E) (min (B+1) ((W+j)/k+1)):=by
  ext q
  simp only[mem_filter,mem_Ico,hq,hr,lt_min_iff]
  omega
 simp_rw [rectKept, ←ite_and]
 rw[←sum_filter,hI,sum_const,Nat.nsmul_eq_mul,Nat.card_Ico,gradeWidth,Nat.sub_sub]
theorem rectCapacity_eq(A h:ℕ)(s:Shape)(E:ℕ)(U d:Fin 2→ℕ)(W:ℕ)
  (hk:0<131071-h)(he:0<E):
  (∑j∈range (s.J+1),rectGrade A h s E U d W j)=rectCapacity A h s E U d W:=by
 rw[rectCapacity, ←shapeSum_swap]
 exact sum_congr rfl fun j _=>rectGrade_sum _ _ _ _ _ _ _ _ hk he
private theorem rectPosition_sum(top step t j g:ℕ)(U d:Fin 2→ℕ)
  (hj:j≤t)(hs:0<step):
  (∑W∈range top,if t≤W+j then rectKept U d g (1+(top-1-W)/step-j) else 0) +
  ((∑a∈range g,(rectSlots U d a-rectSlots U d (a+1))*(top+j-t-step*(j+a))) +
   rectSlots U d g*(top+j-t-step*(j+g))) =
  area U*(top+j-t):=by
 let C:=rectKept U d g
 let L W:=1+(top-1-W)/step-j
 have hmono:Antitone C:=by
  intro a b hab
  by_cases hb:b≤g
  · simpa only[C,rectKept,ite_eq_left hb,ite_eq_left (hab.trans hb)] using
     rectSlots_antitone U d hab
  · simp[C,rectKept,hb]
 have hmin (l:ℕ):C (min (g+1) l)=C l:=by
  by_cases hl:l≤g+1
  · rw[min_eq_right hl]
  · rw[min_eq_left (by omega)]
    simp[C,rectKept,show ¬ g+1≤g by omega,show ¬ l≤g by omega]
 have hsplit:
   (∑a∈range (g+1),(C a-C (a+1))*(top+j-t-step*(j+a))) =
    (∑a∈range g,(rectSlots U d a-rectSlots U d (a+1))*(top+j-t-step*(j+a))) +
    rectSlots U d g*(top+j-t-step*(j+g)):=by
  rw[sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro a ha
    simp[C,rectKept,(mem_range.mp ha).le,Nat.succ_le_of_lt (mem_range.mp ha)]
  · simp[C,rectKept,show ¬ g+1≤g by omega]
 rw[←hsplit]
 change (∑W∈range top,if t≤W+j then C (L W) else 0)+_=_
 have hzero:C 0=area U:=by simp[C,rectKept,rectSlots_zero]
 rw[←hzero]
 simp_rw [←sum_interval top j t _ _ hj]
 rw[sum_comm (s:=range (g+1)), ←sum_add_distrib]
 have hbase:=sum_interval top j t 0 (C 0) hj
 rw[Nat.sub_zero] at hbase
 rw[←hbase]
 apply sum_congr rfl
 intro W hW
 have hWt:=mem_range.mp hW
 by_cases h:t≤W+j
 · simp only[h,true_and,Nat.add_zero,hWt,ite_true]
   have hsum:=sum_slot_drops C hmono (g+1) (L W)
   rw[hmin,add_comm] at hsum
   rw[←hsum]
   congr 1
   apply sum_congr rfl
   intro a _
   simp only[show a<L W↔W+step*(j+a)<top from power_threshold _ _ _ _ _ hWt hs]
 · simp[h]
theorem rectCapacity_total(A h:ℕ)(s:Shape)(E:ℕ)(U d:Fin 2→ℕ)
  (hh:0<2*h)(hk:1≤131071-h):
  (∑W∈range (s.m*A),rectCapacity A h s E U d W)+rectGain A h s E U d =
   area U*shapeSum s (fun q j=>s.m*A+j-q*(131071-h)):=by
 have hswap (F:ℕ→ℕ→ℕ→ℕ):
   (∑W∈range (s.m*A),shapeSum s (F W)) =
    shapeSum s (fun q j=> ∑W∈range (s.m*A),F W q j):=by
  unfold shapeSum
  rw[sum_comm]
  apply sum_congr rfl
  intro q _
  rw[sum_comm]
 simp only[rectCapacity,rectGain]
 rw[hswap]
 simp only[shapeSum, ←sum_add_distrib,mul_sum]
 apply sum_congr rfl
 intro q _
 apply sum_congr rfl
 intro j hj
 have hjq:j≤q:=(Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_left _ _)
 have hq:q≤q*(131071-h):=by simpa using Nat.mul_le_mul_left q hk
 exact rectPosition_sum (s.m*A) (2*h) (q*(131071-h)) j ((q-j)/E) U d (hjq.trans hq) hh
end KoalaRect
end Merged_KoalaRectPosition
end Merged_KoalaRectPosition
section Merged_KoalaRectCutoff
section Merged_KoalaRectQuotient
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KoalaRect
noncomputable section
open Polynomial MvPolynomial
open K1_14 (FX Equation)
open Cardinal
open K1_14_4 (seedView seedView_coeff flatten)
def axisDegree(f:Equation)(z:Fin 2):ℕ:=(seedView f).degreeOf z
theorem axisDegree_le_iff(f:Equation)(z:Fin 2)(u:ℕ):
  axisDegree f z≤u↔ ∀i:ℕ,(f.coeff i).degreeOf z≤u:=by
 unfold axisDegree
 constructor
 · intro h i
   apply MvPolynomial.degreeOf_le_iff.mpr
   intro d hd
   have hs:d∈(seedView f).support:=by
    rw[MvPolynomial.mem_support_iff] at hd ⊢
    intro hz
    apply hd
    rw[←seedView_coeff,hz,Polynomial.coeff_zero]
   exact(MvPolynomial.degreeOf_le_iff.mp h) d hs
 · intro h
   apply MvPolynomial.degreeOf_le_iff.mpr
   intro d hd
   obtain⟨i,hi⟩:=Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hd)
   apply(MvPolynomial.degreeOf_le_iff.mp (h i)) d
   rwa[MvPolynomial.mem_support_iff, ←seedView_coeff, ←Polynomial.mem_support_iff]
theorem axisDegree_mul{f g:Equation}(hf:f≠0)(hg:g≠0)(z:Fin 2):
  axisDegree (f*g) z=axisDegree f z+axisDegree g z:=by
 unfold axisDegree
 rw[map_mul,MvPolynomial.degreeOf_mul_eq (by simpa using hf) (by simpa using hg)]
theorem axisDegree_pow{f:Equation}(hf:f≠0)(n:ℕ)(z:Fin 2):
  axisDegree (f^n) z=n*axisDegree f z:=by
 induction n with
 | zero=>simp[axisDegree]
 | succ n ih=>rw[pow_succ,axisDegree_mul (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]
private abbrev QuotientSlots(a:ℕ)(u:Fin 2→ℕ):=Fin a×(∀z:Fin 2,Fin (u z))
private def quotientExponent{a:ℕ}{u:Fin 2→ℕ}(k:QuotientSlots a u):
  Option (Fin 2) →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm (fun z=>z.elim k.1.val (fun i=>(k.2 i).val))
private def quotientSupport(a:ℕ)(u:Fin 2→ℕ):Finset (Option (Fin 2) →₀ ℕ):=
 Finset.univ.image (quotientExponent (a:=a) (u:=u))
private theorem flatten_mem_quotientSupport{q:Equation}{a:ℕ}{u:Fin 2→ℕ}
  (hy:q.natDegree<a)(hu:∀z,axisDegree q z<u z):
  flatten q∈restrictSupport FX (↑(quotientSupport a u):Set (Option (Fin 2) →₀ ℕ)):=by
 apply(MvPolynomial.mem_restrictSupport_iff FX).mpr
 intro m hm
 have hc:((seedView q).coeff m.some).coeff (m none)≠0:=by
  change ((optionEquivRight FX (Fin 2) (flatten q)).coeff m.some).coeff (m none)≠0
  rw[optionEquivRight_coeff_coeff,Finsupp.optionElim_some]
  exact MvPolynomial.mem_support_iff.mp hm
 have hs:m.some∈(seedView q).support:=
  MvPolynomial.mem_support_iff.mpr (fun hz=>hc (by rw[hz,Polynomial.coeff_zero]))
 have hq:(q.coeff (m none)).coeff m.some≠0:=by rwa[←seedView_coeff]
 have hmY:m none<a:=(Polynomial.le_natDegree_of_ne_zero (fun hz=>hq (by simp[hz]))).trans_lt hy
 have hmU (z:Fin 2):m (some z)<u z:=
  (MvPolynomial.le_degreeOf_of_mem_support z hs).trans_lt (hu z)
 let k:QuotientSlots a u:=⟨⟨m none,hmY⟩,fun z=>⟨m (some z),hmU z⟩⟩
 change m∈quotientSupport a u
 refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _, ?_⟩
 ext z
 cases z<;>simp[quotientExponent,k]
theorem rank_rect_multiples_le(C:Submodule FX Equation){g:Equation}(hg:g≠0)
  {a yspent:ℕ}{U spent:Fin 2→ℕ}(hyspent:yspent≤g.natDegree)
  (hspent:∀z,spent z≤axisDegree g z)
  (hC:∀c∈C,c≠0→c.natDegree<a ∧
   (∀i z,(c.coeff i).degreeOf z≤U z)∧g∣c):
  Module.rank FX C≤(↑((a-yspent)*(U 0+1-spent 0)*(U 1+1-spent 1)):Cardinal):=by
 classical
 let u (z:Fin 2):=U z+1-spent z
 let S:=quotientSupport (a-yspent) u
 let B:=restrictSupport FX (↑S:Set (Option (Fin 2) →₀ ℕ))
 let _:Module.Finite FX B:=restrictSupport_finite S.finite_toSet
 let m:B →ₗ[FX] Equation:=
  (LinearMap.mulLeft FX g).comp (flatten.symm.toLinearMap.comp B.subtype)
 have hm:C≤LinearMap.range m:=by
  intro c hc
  by_cases hn:c=0
  · rw[hn]
    exact(LinearMap.range m).zero_mem
  · obtain⟨hY,hU,q,rfl⟩:=hC c hc hn
    have hq:q≠0:=right_ne_zero_of_mul hn
    have hqY:q.natDegree<a-yspent:=by
     rw[Polynomial.natDegree_mul hg hq] at hY
     omega
    have hqU (z:Fin 2):axisDegree q z<u z:=by
     have hu:=(axisDegree_le_iff (g*q) z (U z)).mpr (fun i=>hU i z)
     rw[axisDegree_mul hg hq] at hu
     have hs:=hspent z
     dsimp[u]
     omega
    refine⟨⟨flatten q,flatten_mem_quotientSupport hqY hqU⟩, ?_⟩
    change g*flatten.symm (flatten q)=g*q
    rw[AlgEquiv.symm_apply_apply]
 have hB:Module.finrank FX B≤(a-yspent)*(U 0+1-spent 0)*(U 1+1-spent 1):=by
  rw[MvPolynomial.finrank_restrictSupport_finset]
  calc
   S.card≤Fintype.card (QuotientSlots (a-yspent) u):=by
    simpa only[S,quotientSupport,Finset.card_univ] using
     (Finset.card_image_le (s:=(Finset.univ:Finset (QuotientSlots (a-yspent) u)))
      (f:=quotientExponent))
   _=_:=by
    simp only[QuotientSlots,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,Fin.prod_univ_two,u]
    rw[Nat.mul_assoc]
 calc
  _≤Module.rank FX (LinearMap.range m):=Submodule.rank_mono hm
  _≤Module.rank FX B:=rank_range_le m
  _≤_:=by rw[←Module.finrank_eq_rank];exact_mod_cast hB
end
end KoalaRect
end Merged_KoalaRectQuotient
section Merged_KoalaRectCutoff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KoalaRect
noncomputable section
open Finset Polynomial
open K1_14 (FX Jet Equation Shape)
open K1_14_3 (RowCaps)
open K1_14_4 (gradeWidth)
open K1_14_4 (gradeMap mem_filtered finrank_le_grades)
open scoped BigOperators
theorem rectContact_finrank_le(step B J k E W:ℕ)(U d:Fin 2→ℕ)
  (V:Submodule FX Jet){f:Equation}(hf:f≠0)(hE:E≤f.natDegree)
  (hk:0<step)
  (hrow:∀{P:Jet},P∈V→ P≠0 →
   P.leadingCoeff.natDegree+P.natDegree≤B∧P.natDegree≤J)
  (haxis:∀P∈V, ∀j i z,((P.coeff j).coeff i).degreeOf z≤U z)
  (hlead:∀P∈V,P≠0 →
   (P.leadingCoeff.natDegree+P.natDegree)*step≤W+P.natDegree)
  (hdvd:∀P∈V,P≠0→f^(k-P.natDegree)∣P.leadingCoeff)
  (hslots:∀r,rectSlots U (axisDegree f) r≤rectSlots U d r):
  Module.finrank FX V≤ ∑j∈range (J+1),
   (gradeWidth step B W j-(k-j)*E)*rectSlots U d (k-j):=by
 refine finrank_le_grades (F:=FX) (A:=Equation) V (fun j=>(gradeWidth step B W j-(k-j)*E)*rectSlots U d (k-j))
  (J+1) ?_ ?_
 · intro j
   let r:=k-j
   have hmul:=rank_rect_multiples_le (gradeMap (F:=FX) (A:=Equation) V j).range
    (g:=f^r) (pow_ne_zero r hf)
    (a:=gradeWidth step B W j) (yspent:=r*E)
    (U:=U) (spent:=fun z=>r*axisDegree f z)
    (by rw[Polynomial.natDegree_pow];exact Nat.mul_le_mul_left _ hE)
    (fun z=>by rw[axisDegree_pow hf]) ?_
   · apply hmul.trans
     rw[Nat.mul_assoc]
     change (↑((gradeWidth step B W j-r*E)*rectSlots U (axisDegree f) r):Cardinal) ≤
      ↑((gradeWidth step B W j-r*E)*rectSlots U d r)
     exact_mod_cast Nat.mul_le_mul_left (gradeWidth step B W j-r*E) (hslots r)
   · rintro c ⟨⟨P,hP⟩,rfl⟩ hc
     change P.coeff j≠0 at hc
     obtain⟨hpV,hd⟩:=mem_filtered.mp hP
     have hn:P≠0:=by
      intro hz
      exact hc (by simp[hz])
     have hj:P.natDegree=j:=
      le_antisymm (Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hn).2 hd))
       (le_natDegree_of_ne_zero hc)
     obtain⟨hB,_⟩:=hrow hpV hn
     have hwidth:=hlead P hpV hn
     have hdiv:=hdvd P hpV hn
     rw[hj] at hB hwidth hdiv
     change (P.coeff j).natDegree<_∧(∀i z,((P.coeff j).coeff i).degreeOf z≤U z) ∧
      f^r∣P.coeff j
     refine⟨?_,haxis P hpV j, ?_⟩
     · rw[←hj,coeff_natDegree,hj]
       have hle:=(Nat.le_div_iff_mul_le hk).2 hwidth
       unfold gradeWidth
       omega
     · rwa[←hj,coeff_natDegree]
 · intro P hp
   by_cases hn:P=0
   · simp[hn]
   · exact(natDegree_lt_iff_degree_lt hn).1 (Nat.lt_succ_of_le (hrow hp hn).2)
theorem rectCutoff_finrank_le(A h:ℕ)(s:Shape)(E W:ℕ)(U d:Fin 2→ℕ)
  (V:Submodule FX Jet){f:Equation}(hf:f≠0)(hE:E≤f.natDegree)
  (hk:0<131071-h)(he:0<E)
  (hsupport:∀P∈V,RowCaps P s)
  (haxis:∀P∈V, ∀j i z,((P.coeff j).coeff i).degreeOf z≤U z)
  (hlead:∀P∈V,P≠0 →
   (P.leadingCoeff.natDegree+P.natDegree)*(131071-h)≤W+P.natDegree)
  (hdvd:∀P∈V,P≠0→f^(rectPower A h s W-P.natDegree)∣P.leadingCoeff)
  (hslots:∀r,rectSlots U (axisDegree f) r≤rectSlots U d r):
  Module.finrank FX V≤rectCapacity A h s E U d W:=by
 have hrow {P:Jet} (hP:P∈V) (hn:P≠0):
   P.leadingCoeff.natDegree+P.natDegree≤ s.B∧P.natDegree≤ s.J:=by
  have hn':(P.coeff P.natDegree).coeff P.leadingCoeff.natDegree≠0:=by
   rw[coeff_natDegree,coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
  exact⟨(hsupport P hP _ _ hn').1,(hsupport P hP _ _ hn').2.1⟩
 rw[←rectCapacity_eq _ _ _ _ _ _ _ hk he]
 exact rectContact_finrank_le _ _ _ _ _ _ U d V hf hE hk hrow haxis hlead hdvd hslots
end
end KoalaRect
end Merged_KoalaRectCutoff
end Merged_KoalaRectCutoff
end Merged_KoalaRectCutoff
section Merged_KoalaRectRank
section Merged_KoalaRectPhysical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option autoImplicit false
namespace KoalaRect
noncomputable section
open Polynomial K1_14 K1_14_1 K1_14_1_6
open K1 (I)
open scoped BigOperators
open K1_14_1_6 (Low cut localGen high_gen mul_add_pow_mem mul_shift_pow_mem collect_adapted move_v shiftedY mem_of_monomials product_eq_monomial seed_scalar seedC sx sy sv physical_x physical_y physical_v physical_seed)
private abbrev RectGen(s:Shape)(U:Fin 2→ℕ):=
 (Σ q:Fin (s.B+1),Σ k:Fin (min q.val s.J+1),
  Fin (s.m+min q.val s.J-(q.val+2*k.val)))×AxisIndex U
private theorem rectGen_card(s:Shape)(U:Fin 2→ℕ):
  Fintype.card (RectGen s U)=shapeSum s (fun q k=>s.m+min q s.J-(q+2*k))*area U:=by
 unfold RectGen
 rw[Fintype.card_prod,axis_card,shapeSum]
 congr 1
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range
  (fun q:ℕ=> ∑k:Fin (min q s.J+1),(s.m+min q s.J-(q+2*k.val)))]
 refine Finset.sum_congr rfl (fun q _=> ?_)
 exact Fin.sum_univ_eq_sum_range (fun k=>s.m+min q s.J-(q+2*k)) (min q s.J+1)
private def rectGenerators(s:Shape)(U:Fin 2→ℕ)(i:RectGen s U):Low s.m→ L:=
 cut s (localGen i.1.1.val (min i.1.1.val s.J) i.1.2.1.val i.1.2.2.val (axisExponent i.2))
private def rectSpan(s:Shape)(U:Fin 2→ℕ):Submodule L (Low s.m→ L):=
 Submodule.span L (Set.range (rectGenerators s U))
private abbrev rectPreimage(s:Shape)(U:Fin 2→ℕ):Submodule L Source:=
 (rectSpan s U).comap (cut s)
private theorem rect_gen_mem(s:Shape)(U:Fin 2→ℕ)(q k a:ℕ)(e:Fin 2 →₀ ℕ)
  (hq:q≤ s.B)(hk:k≤ min q s.J)(he:∀z,e z≤U z):
  localGen q (min q s.J) k a e∈rectPreimage s U:=by
 change cut s _∈rectSpan s U
 have hd:min q s.J≤q:=min_le_left _ _
 by_cases ha:a<s.m+min q s.J-(q+2*k)
 · obtain⟨i,rfl⟩:=exists_axisIndex e he
   exact Submodule.subset_span
    ⟨(⟨⟨q,Nat.lt_succ_of_le hq⟩,⟨⟨k,Nat.lt_succ_of_le hk⟩,⟨a,ha⟩⟩⟩,i),rfl⟩
 · rw[LinearMap.mem_ker.mp (high_gen s q (min q s.J) k a e (by omega))]
   exact(rectSpan s U).zero_mem
private theorem shifted_rect_mem(s:Shape)(U:Fin 2→ℕ)(a b j:ℕ)(e:Fin 2 →₀ ℕ)
  (hq:b+j≤ s.B)(hj:j≤ s.J)(he:∀z,e z≤U z):
  K1_14_1_6.seedC (MvPolynomial.monomial e 1)*K1_14_1_6.sx^a*shiftedY^b*K1_14_1_6.sv^j∈rectPreimage s U:=by
 let q:=b+j
 let d:=min q s.J
 have hd:d≤q:=min_le_left _ _
 have hjd:j≤d:=le_min (Nat.le_add_left _ _) hj
 let p:=K1_14_1_6.seedC (MvPolynomial.monomial e 1)*K1_14_1_6.sx^a*K1_14_1_6.sv^j*shiftedY^(q-d)
 have hpow:shiftedY^b=shiftedY^(q-d)*shiftedY^(d-j):=by
  rw[←pow_add,show q-d+(d-j)=b by dsimp only[q] at *;omega]
 have hexpand:p*(K1_14_1_6.sy+K1_14_1_6.sx*K1_14_1_6.sv)^(d-j)∈rectPreimage s U:=by
  apply mul_add_pow_mem
  intro k hk
  have hV:d-k=j+(d-j-k):=by omega
  have hgen:=rect_gen_mem s U q k (a+(d-j-k)) e hq (by omega) he
  change localGen q d k (a+(d-j-k)) e∈_ at hgen
  rw[localGen,hV] at hgen
  dsimp only[p]
  rw[collect_adapted]
  exact hgen
 dsimp only[p] at hexpand
 change (K1_14_1_6.seedC (MvPolynomial.monomial e 1)*K1_14_1_6.sx^a*K1_14_1_6.sv^j*shiftedY^(q-d)) *
  shiftedY^(d-j)∈rectPreimage s U at hexpand
 rw[move_v (K1_14_1_6.seedC (MvPolynomial.monomial e 1)*K1_14_1_6.sx^a),mul_assoc
  (K1_14_1_6.seedC (MvPolynomial.monomial e 1)*K1_14_1_6.sx^a), ←hpow] at hexpand
 exact hexpand
private theorem translated_rect_mem(s:Shape)(U:Fin 2→ℕ)(x r:L)(a b j:ℕ)
  (e:Fin 2 →₀ ℕ)(hq:b+j≤ s.B)(hj:j≤ s.J)(he:∀z,e z≤U z):
  K1_14_1_6.seedC (MvPolynomial.monomial e 1)*(K1_14_1_6.sx+algebraMap L Source x)^a *
   (shiftedY+algebraMap L Source r)^b*K1_14_1_6.sv^j∈rectPreimage s U:=by
 let p:=K1_14_1_6.seedC (MvPolynomial.monomial e 1)*K1_14_1_6.sv^j
 have h:(p*(shiftedY+algebraMap L Source r)^b) *
   (K1_14_1_6.sx+algebraMap L Source x)^a∈rectPreimage s U:=by
  apply mul_shift_pow_mem
  intro t _
  have h':(p*K1_14_1_6.sx^t)*(shiftedY+algebraMap L Source r)^b∈rectPreimage s U:=by
   apply mul_shift_pow_mem
   intro k hk
   dsimp only[p]
   rw[move_v]
   exact shifted_rect_mem s U t k j e (by omega) hj he
  rw[mul_right_comm]
  exact h'
 rw[mul_right_comm p] at h
 dsimp only[p] at h
 rw[move_v] at h
 exact h
private theorem atPhysical_rect(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ)(x r:L)
  (P:rectAmbient h s W U):cut s (atPhysical x r P.val)∈rectSpan s U:=by
 change P.val∈(rectPreimage s U).comap (atPhysical x r).toLinearMap
 apply mem_of_monomials
 intro j b a e hne
 have hel:trueEligible h s W j b a e:=by
  by_contra hn
  exact hne (P.property.1 j b a e hn)
 obtain⟨hq,hj,_,_⟩:=hel
 have he:=P.property.2 j b a e hne
 change atPhysical x r _∈rectPreimage s U
 rw[←product_eq_monomial,seed_scalar,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,map_smul]
 apply(rectPreimage s U).smul_mem
 simp only[map_mul,map_pow,K1_14_1_6.physical_x,K1_14_1_6.physical_y,K1_14_1_6.physical_v,K1_14_1_6.physical_seed]
 exact translated_rect_mem s U x r a b j e hq hj he
theorem rectPhysical_bound(h:ℕ)(word:I→ L)(s:Shape)(W:ℕ)(U:Fin 2→ℕ):
  Module.finrank L (rectAmbient h s W U) ≤
   area U*P1_7_1.nodeRows s+Module.finrank L (rectContacted h word s W U):=by
 classical
 by_cases hzero:Module.finrank L (rectAmbient h s W U)=0
 · simp[hzero]
 let _:Module.Finite L (rectAmbient h s W U):=
  Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hzero)
 let _:Module.Finite L (rectSpan s U):=Module.Finite.span_of_finite L (Set.finite_range _)
 let f:rectAmbient h s W U →ₗ[L] (I→ rectSpan s U):=
  LinearMap.pi fun i=>LinearMap.codRestrict (rectSpan s U)
   (((cut s).comp (atPhysical (nodeL i) (word i)).toLinearMap).domRestrict (rectAmbient h s W U))
   (atPhysical_rect h s W U (nodeL i) (word i))
 let g:LinearMap.ker f →ₗ[L] rectContacted h word s W U:=
  LinearMap.codRestrict _ ((rectAmbient h s W U).subtype.comp (LinearMap.ker f).subtype) (by
   intro P
   refine⟨⟨P.val.property.1, ?_⟩,P.val.property.2⟩
   intro i a b j e hab
   have hz:=LinearMap.mem_ker.mp P.property
   exact congrArg (fun t:I→ rectSpan s U=>(t i).val (Low.mk j b a e hab)) hz)
 have hg:Function.Injective g:=by
  intro P Q hPQ
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun R:rectContacted h word s W U=>R.val) hPQ
 have hle:rectContacted h word s W U≤rectAmbient h s W U:=
  fun _ hP=>⟨hP.1.1,hP.2⟩
 let _:Module.Finite L (rectContacted h word s W U):=
  Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
 have hk:=LinearMap.finrank_le_finrank_of_injective hg
 have hn:=f.finrank_range_add_finrank_ker
 have hspan:Module.finrank L (rectSpan s U)≤Fintype.card (RectGen s U):=
  finrank_range_le_card (R:=L) (rectGenerators s U)
 have htarget:Module.finrank L (I→ rectSpan s U)≤area U*P1_7_1.nodeRows s:=by
  rw[Module.finrank_pi_fintype]
  apply(Finset.sum_le_sum (fun (_:I) _=>hspan)).trans_eq
  rw[rectGen_card,Finset.sum_const,Finset.card_univ,ProximityPrize.Benchmark.IRSProfile.card_index,
   smul_eq_mul,P1_7_1.nodeRows]
  ac_rfl
 have hr:=(LinearMap.range f).finrank_le.trans htarget
 omega
end
end KoalaRect
end Merged_KoalaRectPhysical
section Merged_KoalaRectRank
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace KoalaRect
noncomputable section
open K1_14 K1_14_1 K1_14_1_8
open K1 (I)
open scoped BigOperators Polynomial
open K1_14_1_8 (Position boundaryMap sourceCoord boundaryDegree sourceCoord_degree jetCoords coords_center independent_at_fraction strict_of_ker completeFinite)
open K1_14_1_5 (trueWidth trueWidth_eq_add)
open P1_7_1 (zero_of_strict_cutoff)
private def rectInclusion{h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):rectComplete Crt word s W U →ₗ[L] complete Crt word s W:=
 Submodule.inclusion inf_le_left
private instance rectCompleteFinite {h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):Module.Finite L (rectComplete Crt word s W U):=by
 let _:Module.Finite L (complete Crt word s W):=completeFinite Crt word s W
 exact Module.Finite.of_injective (rectInclusion Crt word s W U)
  (Submodule.inclusion_injective inf_le_left)
private def rectBoundary{h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):rectComplete Crt word s W U →ₗ[L] (Position→ L):=
 (boundaryMap Crt word s W).comp (rectInclusion Crt word s W U)
private theorem rectBoundary_rank{h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:I→ L)
  (s:Shape)(W:ℕ)(U:Fin 2→ℕ):
  Module.finrank L (rectBoundary Crt word s W U).range ≤
   Module.finrank FX (rectEvaluated Crt word s W U):=by
 classical
 let R:=rectEvaluated Crt word s W U
 have:Module.Finite FX R:=by
  change Module.Finite FX (Submodule.span FX ((rectComplete Crt word s W U).map centerEval.toLinearMap:Set Jet))
  exact Module.Finite.of_fg ((Module.Finite.iff_fg.mp inferInstance).span (A:=FX))
 let F:=rectBoundary Crt word s W U
 let b:=Module.finBasis L F.range
 have hex (k:Fin (Module.finrank L F.range)):
   ∃P:rectComplete Crt word s W U,F P=(b k:Position→ L):=(b k).property
 choose P hP using hex
 have hli:LinearIndependent L (fun k t=>
   (sourceCoord (P k:Source) t).coeff (boundaryDegree h s W t)):=by
  change LinearIndependent L (F ∘ P)
  have heq:F ∘ P=fun k=>((b k:F.range):Position→ L):=funext hP
  rw[heq]
  exact b.linearIndependent.map' F.range.subtype F.range.ker_subtype
 have heval:LinearIndependent FX (fun k=>centerEval (P k:Source)):=by
  apply LinearIndependent.of_comp jetCoords
  have hf:jetCoords ∘ (fun k=>centerEval (P k:Source)) =
    fun k t=>algebraMap (Polynomial L) FX (sourceCoord (P k:Source) t):=
   funext fun k=>funext fun t=>coords_center (P k:Source) t
  rw[hf]
  exact independent_at_fraction (fun k=>sourceCoord (P k:Source))
   (boundaryDegree h s W) (fun k=>sourceCoord_degree (rectInclusion Crt word s W U (P k))) hli
 let u (k:Fin (Module.finrank L F.range)):R:=
  ⟨centerEval (P k:Source),Submodule.subset_span ⟨_,(P k).property,rfl⟩⟩
 have hu:LinearIndependent FX u:=LinearIndependent.of_comp R.subtype heval
 simpa[F,R] using hu.fintype_card_le_finrank
private theorem rectStrict{h:ℕ}{D:PoleData h}{Crt:CRTLift D}{word:I→ L}
  {s:Shape}{W:ℕ}{U:Fin 2→ℕ}(P:(rectBoundary Crt word s W U).ker)
  {j i a:ℕ}{e:Fin 2 →₀ ℕ}(hn:coeffAt (P.1:Source) j i a e≠0):
  a+(i+j)*(131071+h)<W+(s.B+s.J)*(2*h)+j:=by
 let q:(boundaryMap Crt word s W).ker:=
  ⟨rectInclusion Crt word s W U P.1,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp P.property)⟩
 exact strict_of_ker q hn
theorem rectTelescope{h:ℕ}(hraw:h≤131070){D:PoleData h}
  (Crt:CRTLift D)(word:I→ L)(s:Shape)(W:ℕ)(U:Fin 2→ℕ):
  Module.finrank L (rectComplete Crt word s W U) ≤
   ∑t∈Finset.range (W+1),Module.finrank FX (rectEvaluated Crt word s t U):=by
 induction W with
 | zero=>
  let F:=rectBoundary Crt word s 0 U
  have hker:F.ker= ⊥ := by
   apply bot_unique
   intro P hP
   rw[Submodule.mem_bot]
   apply Subtype.ext
   apply zero_of_strict_cutoff hraw Crt s (P:Source) P.property.1.2
   intro j i a e hn
   simpa only[zero_add] using rectStrict (⟨P,hP⟩:F.ker) hn
  have hr:=F.finrank_range_add_finrank_ker
  rw[hker,finrank_bot,add_zero] at hr
  simpa[←hr,F] using rectBoundary_rank Crt word s 0 U
 | succ W ih=>
  rw[Finset.sum_range_succ]
  let F:=rectBoundary Crt word s (W+1) U
  have hmem (P:F.ker):(P.1:Source)∈rectComplete Crt word s W U:=by
   refine⟨⟨⟨?_,P.1.property.1.1.2⟩,P.1.property.1.2⟩,P.1.property.2⟩
   intro j i a e hb
   by_contra hn
   have he:trueEligible h s (W+1) j i a e:=by
    by_contra hh
    exact hn (P.1.property.1.1.1 j i a e hh)
   have hl:=rectStrict P hn
   exact hb ⟨he.1,he.2.1,he.2.2.1,by omega⟩
  let f:=((rectComplete Crt word s (W+1) U).subtype.comp F.ker.subtype).codRestrict _ hmem
  have hfound:Function.Injective f:=by
   intro P Q he
   apply Subtype.ext
   apply Subtype.ext
   exact congrArg (fun x:rectComplete Crt word s W U=>(x:Source)) he
  have hker:=LinearMap.finrank_le_finrank_of_injective hfound
  have hr:=F.finrank_range_add_finrank_ker
  have ha:=rectBoundary_rank Crt word s (W+1) U
  change Module.finrank L F.range≤_ at ha
  omega
theorem rectAmbient_volume(h:ℕ)(s:Shape)(W:ℕ)(U:Fin 2→ℕ)
  (hraw:h≤131071)(hbox:U 0+U 1≤ s.U)(hw:rawWidthCond h s W):
  Module.finrank L (rectAmbient h s W U) =
   area U*shapeSum s (fun q j=>W+1+j-q*(131071-h)) +
    2*h*area U*P1_7_1.poleRows s:=by
 rw[rectAmbient_finrank _ _ _ _ hbox]
 have hsum:shapeSum s (trueWidth h s W) =
   shapeSum s (fun q j=>W+1+j-q*(131071-h))+2*h*P1_7_1.poleRows s:=by
  unfold P1_7_1.poleRows shapeSum
  simp only[Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro j hj
  exact trueWidth_eq_add hraw hw (by simpa using hq) (by simpa using hj)
 rw[hsum]
 ring
end
end KoalaRect
end Merged_KoalaRectRank
end Merged_KoalaRectRank
section Merged_FrontCore82258Model
section Merged_HighCore82258Data
set_option autoImplicit true
set_option maxRecDepth 18000
namespace HighCore82258
abbrev Bank:=P1_7.Bank
abbrev Stage:=P1_7.Stage
open K1_14 (Shape shapeSum triangle slots)
end HighCore82258
end Merged_HighCore82258Data
end Merged_FrontCore82258Model
section Merged_HighCore82258Source
section Merged_GoldBranch7N1
set_option autoImplicit true
section
namespace P3_7_1
open P1_7 (Bank)
open P1_7_1 (nodeRows groupedPoleMoment)
open P1_7_1_2 (six_nodeRows sixPerNode)
open P1_7_1_3 (momentEstimate grouped_bound)
structure BankOK(t:Bank):Prop where
 nodes:nodeRows t.shape=t.nodeRows
 moment:groupedPoleMoment t.shape.B t.shape.J≤t.poleMoment∧t.shape.B<K1.p
theorem checked(t:Bank){m B J N M:ℕ}
  (hm:t.shape.m=m)(hB:t.shape.B=B)(hJ:t.shape.J=J)
  (hN:t.nodeRows=N)(hM:t.poleMoment=M)
  (hmJ:2*J≤ m)(hJB:m+J≤B+1)
  (hnode:262144*sixPerNode (m-2*J) J=6*N)
  (hchar:B<K1.p)(hbound:momentEstimate B J=M):BankOK t:=by
 have h:=six_nodeRows t.shape (by rw[hm,hJ];exact hmJ) (by rw[hm,hJ,hB];exact hJB)
 rw[hm,hJ,hnode, ←hN] at h
 refine⟨by omega, ?_⟩
 rw[hB,hJ,hM]
 exact⟨(grouped_bound _ _).trans hbound.le,hchar⟩
end P3_7_1
end
end Merged_GoldBranch7N1
end Merged_HighCore82258Source
end

section
section Merged_KoalaRectAxes
namespace KoalaRectAxes
open KoalaRect (area rectDebit rectGain rectSlots)
open K1_14 (Shape)
def swap(u:Fin 2→ℕ):Fin 2→ℕ:= ![u 1,u 0]
@[simp] theorem swap_zero (u:Fin 2→ℕ):swap u 0=u 1:=rfl
@[simp] theorem swap_one (u:Fin 2→ℕ):swap u 1=u 0:=rfl
theorem slots_swap(u d:Fin 2→ℕ)(r:ℕ):
  rectSlots (swap u) (swap d) r=rectSlots u d r:=by
 simp only[rectSlots,swap_zero,swap_one]
 exact Nat.mul_comm _ _
theorem debit_swap(h nodes moment:ℕ)(u:Fin 2→ℕ):
  rectDebit h nodes moment (swap u)=rectDebit h nodes moment u:=by
 simp only[rectDebit,area,swap_zero,swap_one]
 ring
theorem gain_swap(A h:ℕ)(s:Shape)(E:ℕ)(u d:Fin 2→ℕ):
  rectGain A h s E (swap u) (swap d)=rectGain A h s E u d:=by
 simp only[rectGain,slots_swap]
end KoalaRectAxes
end Merged_KoalaRectAxes
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
namespace P1_7_6
open Finset
section
open K1_14 (Shape triangle)
open P1_7 (Bank debit)
def linearEnd(base step bound cap:ℕ):ℕ:=
 if base<bound then
  if step=0 then cap else min cap ((bound-1-base)/step+1)
 else 0
structure Quad where
 constant:ℤ
 linear:ℤ
 square:ℤ
def Quad.eval(p:Quad)(a:ℤ):ℤ:=
 p.constant+p.linear*a+p.square*a*a
def Quad.ofLines(x y z w:ℤ):Quad:=
 ⟨x*z,x*w+y*z,y*w⟩
def prefixProduct(p q:Quad)(n:ℕ):ℤ:=
 let x:ℤ:=n
 let t:=x*(x-1)
 let u:=t*(2*x-1)
 60*x*(p.constant*q.constant) +
  30*t*(p.constant*q.linear+p.linear*q.constant) +
  10*u*(p.constant*q.square+p.linear*q.linear+p.square*q.constant) +
  15*t*t*(p.linear*q.square+p.square*q.linear) +
  2*u*(3*t-1)*(p.square*q.square)
def intervalProduct(p q:Quad)(L R:ℕ):ℤ:=
 if L<R then prefixProduct p q R-prefixProduct p q L else 0
def seedEnd(s:Shape)(v d R:ℕ):ℕ:=
 if v=0 then R else min R (s.U/v+1-d)
def yStart(E d t:ℕ):=t+E*d
end
section
open K1_14 (Shape shapeSum slots)
open P1_7 (Bank debit)
theorem rise_of_convex{f:ℕ→ℤ}{lo h:ℕ}
  (hc:∀n<h,f (n+1)+f (n+1)≤f n+f (n+2))
  (hl:lo≤h)(hf:f lo≤f (lo+1)):
  f lo≤f h∧f h≤f (h+1):=by
 induction h with
 | zero=>
  have he:lo=0:=by omega
  subst lo
  exact⟨le_rfl,hf⟩
 | succ h ih=>
  rcases Nat.lt_or_eq_of_le hl with hlt | he
  · obtain⟨hh,hs⟩:=ih (fun n hn=>hc n (by omega)) (by omega)
    have ht:=hc h (by omega)
    exact⟨hh.trans hs,by rw[show h+1+1=h+2 by omega];omega⟩
  · subst lo
    exact⟨le_rfl,hf⟩
end
section
open K1_14 (Shape shapeSum slots triangle)
theorem slots_anti(U:ℕ):Antitone (slots U):=by
 intro a b hab
 unfold slots
 split_ifs with ha hb hb
 · apply Nat.div_le_div_right
   exact Nat.mul_le_mul (by omega) (by omega)
 all_goals omega
theorem sum_range_guard{f:ℕ→ℤ}(L R:ℕ)
  (hz:∀a,R≤a→a<L→f a=0):
  ∑a∈range L,f a= ∑a∈range R,if a<L then f a else 0:=by
 have hf:(range R).filter (· < L)=range (min L R):=by
  ext a
  simp only[mem_range,mem_filter,lt_min_iff]
  tauto
 rw[←sum_filter,hf]
 symm
 apply sum_subset (range_mono (min_le_left _ _))
 intro a ha hnot
 simp only[mem_range,lt_min_iff] at ha hnot
 exact hz a (by omega) ha
theorem diagonal(J R:ℕ)(f:ℕ→ℕ→ℤ):
  (∑j∈range (J+1), ∑a∈range (R+1),f j a) =
   ∑t∈range (J+R+1), ∑a∈Ico (t-J) (min t R+1),f (t-a) a:=by
 calc
  _= ∑a∈range (R+1), ∑j∈range (J+1),f j a:=sum_comm
  _= ∑a∈range (R+1), ∑t∈Ico a (a+(J+1)),f (t-a) a:=by
   apply sum_congr rfl
   intro a _
   rw[sum_Ico_eq_sum_range]
   simp
  _= ∑a∈range (R+1), ∑t∈range (J+R+1),
    if a≤t∧t-a≤J then f (t-a) a else 0:=by
   apply sum_congr rfl
   intro a ha
   have ha':=mem_range.mp ha
   rw[←sum_filter]
   congr 1
   ext t
   simp only[mem_Ico,mem_filter,mem_range]
   omega
  _= ∑t∈range (J+R+1), ∑a∈range (R+1),
    if a≤t∧t-a≤J then f (t-a) a else 0:=sum_comm
  _=_:=by
   apply sum_congr rfl
   intro t _
   rw[←sum_filter]
   congr 1
   ext a
   simp only[mem_Ico,mem_filter,mem_range,Nat.lt_succ_iff,le_min_iff]
   omega
end
section
open K1_14 (Shape)
open K1_14_2_1 (twice_sum_linear)
theorem lt_linearEnd(base step bound cap i:ℕ):
  i<linearEnd base step bound cap↔i<cap∧base+step*i<bound:=by
 unfold linearEnd
 by_cases hb:base<bound
 · rw[ite_eq_left hb]
   by_cases hs:step=0
   · simp[hs,hb]
   · rw[ite_eq_right hs,lt_min_iff,Nat.lt_succ_iff,
      Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hs),Nat.mul_comm i step]
     omega
 · rw[ite_eq_right hb]
   omega
end
section
theorem Quad.eval_ofLines(x y z w a:ℤ):
  (Quad.ofLines x y z w).eval a=(x+y*a)*(z+w*a):=by
 unfold Quad.ofLines Quad.eval
 dsimp only
 ring
private theorem prefix_eq(p q:Quad)(n:ℕ):
  60*(∑a∈range n,p.eval a*q.eval a)=prefixProduct p q n:=by
 induction n with
 | zero=>simp[prefixProduct]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  simp only[prefixProduct,Quad.eval,Nat.cast_succ]
  ring
theorem intervalProduct_eq(p q:Quad)(L R:ℕ):
  60*(∑a∈Ico L R,p.eval a*q.eval a)=intervalProduct p q L R:=by
 unfold intervalProduct
 by_cases h:L<R
 · rw[ite_eq_left h,sum_Ico_eq_sub _ h.le,mul_sub,prefix_eq,prefix_eq]
 · rw[ite_eq_right h,Ico_eq_empty_of_le (Nat.le_of_not_gt h),sum_empty,mul_zero]
end
end P1_7_6
namespace P1_7_6_4
open Finset
section
open P1_7_6 (Quad)
structure Line where
 base:ℤ
 slope:ℤ
def Line.at(l:Line)(a:ℤ):ℤ:=l.base+l.slope*a
def Line.sub(l r:Line):Line:=⟨l.base-r.base,l.slope-r.slope⟩
def Line.addConst(l:Line)(c:ℤ):Line:=⟨l.base+c,l.slope⟩
def Line.scale(l:Line)(c:ℤ):Line:=⟨c*l.base,c*l.slope⟩
def Line.shift(l r:Line)(c:ℤ):Line:=⟨l.base+c*r.base,l.slope+c*r.slope⟩
structure Cubic where
 c0:ℤ
 c1:ℤ
 c2:ℤ
 c3:ℤ
def Cubic.at(p:Cubic)(a:ℤ):ℤ:=p.c0+p.c1*a+p.c2*a^2+p.c3*a^3
def Cubic.lines(x y z:Line):Cubic:=
 let q:=Quad.ofLines x.base x.slope y.base y.slope
 ⟨q.constant*z.base,q.constant*z.slope+q.linear*z.base,
  q.linear*z.slope+q.square*z.base,q.square*z.slope⟩
theorem Cubic.lines_at(x y z:Line)(a:ℤ):
  (Cubic.lines x y z).at a=x.at a*y.at a*z.at a:=by
 simp only[Cubic.lines,Cubic.at,Quad.ofLines,Line.at]
 ring
def windowCubic(L R xLine yLine:Line)(b d:ℤ):Cubic:=
 let n:=R.sub L
 let x:=xLine.shift L b
 let y:=yLine.shift L d
 let m:=n.addConst (-1)
 let w:=(n.scale 2).addConst (-1)
 let f:=Cubic.lines n x y
 let g:=Cubic.lines n m (x.scale d |>.shift y b)
 let k:=Cubic.lines n m w
 ⟨6*f.c0+3*g.c0+b*d*k.c0,6*f.c1+3*g.c1+b*d*k.c1,
  6*f.c2+3*g.c2+b*d*k.c2,6*f.c3+3*g.c3+b*d*k.c3⟩
private theorem windowCubic_at(L R xLine yLine:Line)(b d a:ℤ):
  (windowCubic L R xLine yLine b d).at a =
   let n:=R.at a-L.at a
   let x:=xLine.at a+b*L.at a
   let y:=yLine.at a+d*L.at a
   6*n*x*y+3*n*(n-1)*(d*x+b*y)+b*d*n*(n-1)*(2*n-1):=by
 simp only[windowCubic,Cubic.at]
 let f:=Cubic.lines (R.sub L) (xLine.shift L b) (yLine.shift L d)
 let g:=Cubic.lines (R.sub L) ((R.sub L).addConst (-1))
  (((xLine.shift L b).scale d).shift (yLine.shift L d) b)
 let k:=Cubic.lines (R.sub L) ((R.sub L).addConst (-1)) (((R.sub L).scale 2).addConst (-1))
 change (6*f.c0+3*g.c0+b*d*k.c0)+(6*f.c1+3*g.c1+b*d*k.c1)*a +
  (6*f.c2+3*g.c2+b*d*k.c2)*a^2+(6*f.c3+3*g.c3+b*d*k.c3)*a^3=_
 trans 6*f.at a+3*g.at a+b*d*k.at a
 · unfold Cubic.at
   ring
 simp only[f,g,k,Cubic.lines_at,Line.at,Line.sub,Line.shift,Line.addConst,Line.scale]
 ring
private theorem linePair_range(x y b d:ℤ)(n:ℕ):
  6*(∑t∈range n,(x+b*t)*(y+d*t)) =
   6*(n:ℤ)*x*y+3*n*(n-1)*(d*x+b*y)+b*d*n*(n-1)*(2*n-1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih,Nat.cast_succ]
  ring
theorem windowCubic_eq(L R xLine yLine:Line)(b d a:ℤ)(l r:ℕ)
  (hl:L.at a=l)(hr:R.at a=r)(hle:l≤r):
  (windowCubic L R xLine yLine b d).at a =
   6*(∑t∈Ico l r,(xLine.at a+b*t)*(yLine.at a+d*t)):=by
 rw[windowCubic_at,hl,hr,sum_Ico_eq_sum_range]
 have hs:(∑t∈range (r-l),(xLine.at a+b*(↑(l+t):ℤ))*(yLine.at a+d*(↑(l+t):ℤ))) =
   ∑t∈range (r-l),((xLine.at a+b*l)+b*t)*((yLine.at a+d*l)+d*t):=by
  apply sum_congr rfl
  intro t _
  push_cast
  ring
 rw[hs,linePair_range,Nat.cast_sub hle]
def prefixCubic(p:Quad)(q:Cubic)(n:ℕ):ℤ:=
 let x:ℤ:=n
 let t:=x*(x-1)
 let u:=t*(2*x-1)
 60*x*(p.constant*q.c0) +
  30*t*(p.constant*q.c1+p.linear*q.c0) +
  10*u*(p.constant*q.c2+p.linear*q.c1+p.square*q.c0) +
  15*t*t*(p.constant*q.c3+p.linear*q.c2+p.square*q.c1) +
  2*u*(3*t-1)*(p.linear*q.c3+p.square*q.c2) +
  5*t*t*(2*t-1)*(p.square*q.c3)
theorem prefix_eq(p:Quad)(q:Cubic)(n:ℕ):
  prefixCubic p q n=60*(∑a∈range n,p.eval a*q.at a):=by
 induction n with
 | zero=>simp[prefixCubic]
 | succ n ih=>
  rw[sum_range_succ,mul_add, ←ih]
  simp only[prefixCubic,Quad.eval,Cubic.at,Nat.cast_succ]
  ring
end
section
open K1_14 (Shape)
open P1_7_6
structure Core where
 column:ℕ
 offset:ℕ
 step:ℕ
 cap:ℕ
 seed:Quad
 countLine:Line
 widthLine:Line
 widthSlope:ℤ
def Core.term(C:Core)(a t:ℕ):ℤ:=
 (C.countLine.at a-t)*(C.widthLine.at a+C.widthSlope*t)
def Core.slice(C:Core)(x c a:ℕ):Finset ℕ:=
 Ico (a+c) (min x (C.column-(C.offset+C.step*a)))
def Core.nonemptyEnd(C:Core)(x c:ℕ):ℕ:=
 linearEnd (c+C.offset) (C.step+1) C.column (min C.cap (x-c))
def Core.switchEnd(C:Core)(x c:ℕ):ℕ:=
 linearEnd (x+C.offset) C.step (C.column+1) (C.nonemptyEnd x c)
private theorem lt_nonemptyEnd(C:Core)(x c a:ℕ):
  a<C.nonemptyEnd x c↔a<C.cap∧a+c< min x (C.column-(C.offset+C.step*a)):=by
 rw[Core.nonemptyEnd,lt_linearEnd,lt_min_iff,lt_min_iff,Nat.add_mul,Nat.one_mul]
 omega
private theorem lt_switchEnd(C:Core)(x c a:ℕ):
  a<C.switchEnd x c↔a<C.nonemptyEnd x c∧x+C.offset+C.step*a≤C.column:=by
 rw[Core.switchEnd,lt_linearEnd,Nat.lt_succ_iff]
def cubicInterval(p:Quad)(q:Cubic)(l r:ℕ):ℤ:=
 if l<r then prefixCubic p q r-if l=0 then 0 else prefixCubic p q l else 0
private theorem cubicInterval_eq(p:Quad)(q:Cubic)(l r:ℕ):
  cubicInterval p q l r=60*(∑a∈Ico l r,p.eval a*q.at a):=by
 unfold cubicInterval
 by_cases h:l<r
 · rw[ite_eq_left h,sum_Ico_eq_sub _ h.le,mul_sub, ←prefix_eq, ←prefix_eq]
   split
   · subst l
     simp[prefixCubic]
   · rfl
 · rw[ite_eq_right h,Ico_eq_empty_of_le (by omega),sum_empty,mul_zero]
def Core.window(C:Core)(x c:ℕ):ℤ:=
 let b:=C.switchEnd x c
 let n:=C.nonemptyEnd x c
 let L:Line:=⟨c,1⟩
 let fixed:Line:=⟨x,0⟩
 let falling:Line:=⟨(C.column:ℤ)-C.offset,-(C.step:ℤ)⟩
 let f:=fun R=>windowCubic L R C.countLine C.widthLine (-1) C.widthSlope
 cubicInterval C.seed (f fixed) 0 b+cubicInterval C.seed (f falling) b n
theorem Core.window_eq(C:Core)(x c:ℕ):
  C.window x c=360*(∑a∈range C.cap,C.seed.eval a * ∑t∈C.slice x c a,C.term a t):=by
 let n:=C.nonemptyEnd x c
 let b:=C.switchEnd x c
 let f:=fun a:ℕ=>C.seed.eval a * ∑t∈C.slice x c a,C.term a t
 have hb:b≤n:=Nat.le_of_not_gt fun h=>(Nat.lt_irrefl _) ((lt_switchEnd C x c n).mp h).1
 have hn:n≤C.cap:=Nat.le_of_not_gt fun h=>(Nat.lt_irrefl _) ((lt_nonemptyEnd C x c C.cap).mp h).1
 have hs:(∑a∈range n,f a)= ∑a∈range C.cap,f a:=by
  apply sum_subset (range_subset_range.mpr hn)
  intro a ha ha'
  have ha:=mem_range.mp ha
  have hz:min x (C.column-(C.offset+C.step*a))≤a+c:=by
   by_contra! h
   exact ha' (mem_range.mpr ((lt_nonemptyEnd C x c a).mpr ⟨ha,h⟩))
  simp[f,Core.slice,Ico_eq_empty_of_le hz]
 rw[←hs, ←sum_range_add_sum_Ico f hb,mul_add]
 simp only[Core.window, ←Nat.Ico_zero_eq_range b,cubicInterval_eq]
 change 60*(∑a∈Ico 0 b,_)+60*(∑a∈Ico b n,_) =
  360*(∑a∈Ico 0 b,f a)+360*(∑a∈Ico b n,f a)
 have hmul:(360:ℤ)=60*6:=rfl
 rw[hmul]
 simp only[mul_assoc,mul_sum]
 congr 1
 · apply sum_congr rfl
   intro a ha
   have hab:=(mem_Ico.mp ha).2
   obtain⟨han,hfix⟩:=(lt_switchEnd C x c a).mp hab
   have hav:=((lt_nonemptyEnd C x c a).mp han).2
   rw[show min x (C.column-(C.offset+C.step*a))=x by omega] at hav
   have hv:=windowCubic_eq ⟨(c:ℤ),1⟩ ⟨(x:ℤ),0⟩ C.countLine C.widthLine (-1)
    C.widthSlope a (a+c) x (by simp[Line.at,add_comm]) (by simp[Line.at]) hav.le
   rw[hv]
   simp only[f,Core.slice,min_eq_left (by omega:x≤C.column-(C.offset+C.step*a)),Core.term]
   simp only[neg_one_mul, ←sub_eq_add_neg]
   ring
 · apply sum_congr rfl
   intro a ha
   obtain⟨ha₁,ha₂⟩:=mem_Ico.mp ha
   have hav:=((lt_nonemptyEnd C x c a).mp ha₂).2
   have hfall:C.column-(C.offset+C.step*a)≤x:=by
    by_contra! h
    exact(not_lt_of_ge ha₁) ((lt_switchEnd C x c a).mpr ⟨ha₂,by omega⟩)
   have hle:C.offset+C.step*a≤C.column:=by omega
   rw[min_eq_right hfall] at hav
   have hv:=windowCubic_eq ⟨(c:ℤ),1⟩
    ⟨(C.column:ℤ)-C.offset,-(C.step:ℤ)⟩ C.countLine C.widthLine (-1)
    C.widthSlope a (a+c) (C.column-(C.offset+C.step*a))
    (by simp[Line.at,add_comm])
    (by simp only[Line.at,Nat.cast_sub hle,Nat.cast_add,Nat.cast_mul];ring) hav.le
   rw[hv]
   simp only[f,Core.slice,min_eq_right hfall,Core.term]
   simp only[neg_one_mul, ←sub_eq_add_neg]
   ring
theorem Core.prefix_eq(C:Core)(x J:ℕ):
  C.window x 0-C.window x (J+1) =
   360*(∑t∈range x, ∑a∈range C.cap,
    if a≤t∧t<a+(J+1)∧t+(C.offset+C.step*a)<C.column
    then C.seed.eval a*C.term a t else 0):=by
 rw[Core.window_eq,Core.window_eq, ←mul_sub,sum_comm (s:=range x), ←sum_sub_distrib]
 congr 1
 apply sum_congr rfl
 intro a _
 have hfilter (c:ℕ):
   C.slice x c a=(range x).filter
    (fun t=>a+c≤t∧t+(C.offset+C.step*a)<C.column):=by
  ext t
  simp only[Core.slice,mem_Ico,lt_min_iff,mem_filter,mem_range]
  omega
 simp_rw [hfilter,mul_sum,sum_filter, ←sum_sub_distrib]
 apply sum_congr rfl
 intro t _
 by_cases hl:a≤t<;>by_cases hu:t<a+(J+1) <;>
  by_cases hk:t+(C.offset+C.step*a)<C.column <;>
  have hu':a+(J+1)≤t↔ ¬t<a+(J+1):=by omega
 all_goals omega
end
end P1_7_6_4
section
namespace P1_7_6
open Finset
open K1_14 (Shape slots triangle)
open P1_7 (debit)
theorem lt_seedEnd(s:Shape)(v d R a:ℕ):
  a<seedEnd s v d R↔a<R∧(a+d)*v≤ s.U:=by
 unfold seedEnd
 by_cases hv:v=0
 · simp[hv]
 · rw[ite_eq_right hv,lt_min_iff, ←Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hv)]
   omega
theorem yStart_eq(E d t a:ℕ)(he:0<E)(ha:a≤t):
  t-a+E*(a+d)=yStart E d t+(E-1)*a:=by
 apply Int.ofNat_inj.mp
 simp only[yStart,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_sub he,Nat.cast_one]
 ring
theorem sum_clipped{f g:ℕ→ℤ}{L R T:ℕ}
  (hr:∀a,a<T→a<R)
  (hz:∀a∈Ico L R,T≤a→f a=0)
  (he:∀a∈Ico L T,f a=g a):
  (∑a∈Ico L R,f a)= ∑a∈Ico L T,g a:=by
 calc
  _= ∑a∈Ico L T,f a:=by
   symm
   apply sum_subset
   · intro a ha
     exact mem_Ico.mpr ⟨(mem_Ico.mp ha).1,hr a (mem_Ico.mp ha).2⟩
   · intro a ha hn
     exact hz a ha (le_of_not_gt fun h=>hn (mem_Ico.mpr ⟨(mem_Ico.mp ha).1,h⟩))
  _=_:=sum_congr rfl he
end P1_7_6
end
section
namespace P1_7_6_4
open Finset
open K1_14 (Shape)
open P1_7_6
open P1_7_6 (lt_seedEnd)
def diagonalCore(C:Core)(J t:ℕ):ℤ:=
 ∑a∈range C.cap,
  if a≤t∧t<a+(J+1)∧t+(C.offset+C.step*a)<C.column
  then C.seed.eval a*C.term a t else 0
def corePrefix(C:Core)(J x:ℕ):ℤ:=C.window x 0-C.window x (J+1)
end P1_7_6_4
end
end
