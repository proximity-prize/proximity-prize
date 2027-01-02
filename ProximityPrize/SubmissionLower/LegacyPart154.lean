-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart149
import ProximityPrize.SubmissionLower.LegacyPart150
import ProximityPrize.SubmissionLower.LegacyPart153
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_Fast072
set_option autoImplicit true
section
namespace miy
theorem proof:lY3.c2:=
 lY8.proof
end miy
end
section
namespace mdp
noncomputable section
open a6C Finset
open scoped BigOperators
theorem miU(s:Shape)(g:ℕ→ℕ→ℕ):
  (∑j∈range (s.J+1), ∑q∈Ico j (s.B+1),g q j)=lGd s g:=by
 have h (j:ℕ):(range (s.B+1)).filter (j≤ ·)=Ico j (s.B+1):=by
  ext q
  simp[and_comm]
 simp_rw [←h,sum_filter,lGd]
 rw[sum_comm]
 apply sum_congr rfl
 intro q _
 rw[←sum_filter]
 congr 1
 ext j
 simp
 omega
theorem miV(U:ℕ):Antitone (slots U):=by
 intro a b hab
 by_cases hb:b≤U
 · have ha:=hab.trans hb
   rw[slots,ite_eq_left hb,slots,ite_eq_left ha]
   unfold triangle
   have h:=Nat.sub_le_sub_left hab U
   exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
 · simp[slots,hb]
theorem miX(A:ℕ→ℕ)(hm:Antitone A)(n L:ℕ):
  (∑r∈range n,if r<L then A r-A (r+1) else 0)+A (min n L)=A 0:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ]
  by_cases h:n<L
  · rw[min_eq_left h.le] at ih
    rw[ite_eq_left h,min_eq_left (by omega:n+1≤L)]
    rw[add_assoc,Nat.sub_add_cancel (hm (show n≤n+1 by omega))]
    exact ih
  · rw[min_eq_right (by omega:L≤n)] at ih
    rwa[ite_eq_right h,add_zero,min_eq_right (by omega:L≤n+1)]
theorem aRo(top j t d c:ℕ)(hj:j≤t):
  (∑W∈range top,if t≤W+j∧W+d<top then c else 0) =
   c*(top+j-t-d):=by
 have hI:(range top).filter (fun W=>t≤W+j∧W+d<top) =
   Ico (t-j) (top-d):=by
  ext W
  simp only[mem_filter,mem_range,mem_Ico]
  omega
 rw[←sum_filter,hI]
 have amP:top-d-(t-j)=top+j-t-d:=by omega
 simp[amP,Nat.mul_comm]
theorem miN(top step W j r:ℕ)(hW:W<top)(hs:0<step):
  r<1+(top-1-W)/step-j↔W+step*(j+r)<top:=by
 have h:r<1+(top-1-W)/step-j↔j+r≤(top-1-W)/step:=by omega
 rw[h,Nat.le_div_iff_mul_le hs,Nat.mul_comm (j+r)]
 omega
end
end mdp
end
end Merged_Fast072
section Merged_Fast074
set_option autoImplicit true
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
section
set_option maxSynthPendingDepth 8
namespace lQf
noncomputable section
open K1 a6C dHs lEQ lNt Polynomial
def c1:Prop:=
 ∀(I:Ideal dJB) (hI:Active I) (f:Equation),
  dual I→Irreducible f→0<f.natDegree→f.natDegree<p →
  I.comap lUx=Ideal.span {f} →
  letI:I.IsPrime:=hI.prime
  let a:=lVb I
  Prime (a (lUx f))∧ ∃t,I.map a=Ideal.span {a (lUx f),t}
def c2:Prop:=
 ∀(I:Ideal dJB) (hI:Active I) (f:Equation),
  ¬ dual I→Irreducible f→0<f.natDegree→a8L f<p →
  I.comap lUx=Ideal.span {f} →
  letI:I.IsPrime:=hI.prime
  let a:=lVb I
  let q:=lTD I
  let f':=q (a (lUx f))
  Function.Injective (fun x:lQb I=>f'*x) ∧
   (I.map a).map q=Ideal.span {f'}
theorem dIQ(h1:c1)(h2:c2):lNt.c3:=by
 intro H P I m r hH hs hy hI hr hrm hhigh ho
 by_cases hmem:lUx H∈I
 · obtain⟨f,g,e,hfac,he,hf,hpos,hdeg,hseed,hcontract,hg⟩:=
    mgu hI hH hhigh hmem
   have hpow:lFU I (C (f^e)*P) m:=by
    have hrow:C H*P=C g*(C (f^e)*P):=by
     rw[hfac,map_mul,mul_comm (C (f^e)) (C g),mul_assoc]
    apply mhP hI.prime hg
    rwa[←hrow]
   refine aHJ (f:=f) ?_ he hrm hpow
   have:I.IsPrime:=hI.prime
   intro Q n hQ
   by_cases hd:dual I
   · obtain⟨hprime,t,ht⟩:=h1 I hI f hd hf hpos (hdeg.trans_lt hy) hcontract
     apply(mhW I hd Q n).mpr
     apply mhN hprime ht
     simpa only[map_mul,lUy] using
      (mhW I hd (C f*Q) (n+1)).mp hQ
   · obtain⟨hinj,hgen⟩:=h2 I hI f hd hf hpos (hseed.trans_lt hs) hcontract
     apply(mhX I hd Q n).mpr
     apply mhO hgen hinj
     simpa only[map_mul,lUy] using
      (mhX I hd (C f*Q) (n+1)).mp hQ
 · exact mhV (by omega) (mhP hI.prime hmem ho)
end
end lQf
end
section
namespace miv
noncomputable section
open a6C dHs lEQ lQd lQf
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev Reduction(I:Ideal dJB):=MvPolynomial (Fin 2) (lP9 I)
abbrev dHq(I:Ideal dJB):=MvPolynomial (Fin 2) (lP8 I)
def miO(I:Ideal dJB):dJB →+* Reduction I:=
 lXj (Ideal.Quotient.mk (I.comap lTs))
abbrev miA(I:Ideal dJB):Submonoid (Reduction I):=
 (lP9 I)⁰.map (MvPolynomial.C (σ:=Fin 2))
private theorem lVL:lWy.toRingHom.comp lTs=MvPolynomial.C:=by
 apply MvPolynomial.ringHom_ext
 · simp[lTs]
 · intro i
   change lWy (MvPolynomial.rename (Fin.natAdd 2) (MvPolynomial.X i))=_
   rw[MvPolynomial.rename_X]
   exact lWA i
theorem lXl{A:Type*} [CommRing A](q:Seeds →+* A)(s:Seeds):
  lXj q (lTs s)=MvPolynomial.C (q s):=by
 change MvPolynomial.map q (lWy (lTs s))=_
 rw[show lWy (lTs s)=MvPolynomial.C s from
   RingHom.congr_fun lVL s,
  MvPolynomial.map_C]
theorem miQ(I:Ideal dJB):Function.Surjective (miO I):=
 (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp lWy.surjective
theorem miP(I:Ideal dJB):RingHom.ker (miO I)=lTp I:=by
 rw[miO,lXj, ←RingHom.comap_ker,MvPolynomial.ker_map,
  ←lVL, ←Ideal.map_map,
  Ideal.comap_map_of_bijective lWy.toRingHom lWy.bijective,Ideal.mk_ker]
 exact(lSS I).symm
theorem miC(I:Ideal dJB):
  lSR I=(algebraMap (Reduction I) (dHq I)).comp (miO I):=by
 apply RingHom.ext
 intro z
 change MvPolynomial.map ((algebraMap (lP9 I) (lP8 I)).comp
  (Ideal.Quotient.mk (I.comap lTs))) (lWy z)=_
 rw[←MvPolynomial.map_map]
 rfl
theorem image_le(I:Ideal dJB):lTp I≤I:=
 Ideal.map_le_iff_le_comap.mpr le_rfl
private theorem miz(I:Ideal dJB)[I.IsPrime]:
  Disjoint (miA I:Set (Reduction I)) (I.map (miO I):Set (Reduction I)):=by
 have:(I.comap lTs).IsPrime:=Ideal.IsPrime.comap lTs
 rw[Set.disjoint_left]
 rintro _ ⟨d,hd,rfl⟩ hm
 obtain⟨s,rfl⟩:=Ideal.Quotient.mk_surjective (I:=I.comap lTs) d
 have hs:miO I (lTs s)=MvPolynomial.C (Ideal.Quotient.mk (I.comap lTs) s):=
  lXl _ s
 rw[←hs] at hm
 change lTs s∈(I.map (miO I)).comap (miO I) at hm
 rw[Ideal.comap_map_of_surjective _ (miQ I), ←RingHom.ker_eq_comap_bot,miP,
  sup_eq_left.mpr (image_le I)] at hm
 exact(nonZeroDivisors.ne_zero hd) (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
theorem miE(I:Ideal dJB)[I.IsPrime]:(I.map (lSR I)).IsPrime:=by
 have:(I.comap lTs).IsPrime:=Ideal.IsPrime.comap lTs
 have hp:(I.map (miO I)).IsPrime:=
  Ideal.map_isPrime_of_surjective (miQ I) (miP I ▸ image_le I)
 rw[miC, ←Ideal.map_map]
 exact IsLocalization.isPrime_of_isPrime_disjoint (miA I) (dHq I)
  _ hp (miz I)
theorem miB(I:Ideal dJB)[I.IsPrime]:
  (I.map (lSR I)).comap (lSR I)=I:=by
 have:(I.comap lTs).IsPrime:=Ideal.IsPrime.comap lTs
 have hp:(I.map (miO I)).IsPrime:=
  Ideal.map_isPrime_of_surjective (miQ I) (miP I ▸ image_le I)
 have hu:=IsLocalization.under_map_of_isPrime_disjoint (miA I)
  (dHq I) hp (miz I)
 rw[Ideal.under_def] at hu
 rw[miC, ←Ideal.map_map, ←Ideal.comap_comap,hu,
  Ideal.comap_map_of_surjective _ (miQ I), ←RingHom.ker_eq_comap_bot,miP,
  sup_eq_left.mpr (image_le I)]
private theorem miH(I:Ideal dJB)(hI:Active I)(hd:¬ dual I):
  lTp I≠ ⊥ := by
 have:I.IsPrime:=hI.prime
 intro hJ
 let S:=Seeds⁰.map (MvPolynomial.C (σ:=Fin 2))
 let e:=lWy.toRingHom
 have hdisj:Disjoint (S:Set (MvPolynomial (Fin 2) Seeds)) (I.map e:Set _):=by
  rw[Set.disjoint_left]
  rintro _ ⟨s,hs,rfl⟩ h
  rw[←show e (lTs s)=MvPolynomial.C s from RingHom.congr_fun lVL s] at h
  change lTs s∈(I.map e).comap e at h
  rw[Ideal.comap_map_of_bijective e lWy.bijective] at h
  have hj:lTs s∈lTp I:=by
   rw[lTp,lSS]
   exact Ideal.mem_map_of_mem lTs h
  have hz:lTs s=0:=Ideal.mem_bot.mp (hJ ▸ hj)
  have hinj:Function.Injective lTs:=MvPolynomial.rename_injective _ (Fin.natAdd_injective 2 2)
  exact nonZeroDivisors.ne_zero hs (hinj (hz.trans (map_zero lTs).symm))
 have he:lFO=(algebraMap (MvPolynomial (Fin 2) Seeds) lEH).comp e:=by
  rw[lUd]
  rfl
 have hp:(I.map e).IsPrime:=by
  exact Ideal.map_isPrime_of_surjective (f:=e) lWy.surjective (by
   rw[(RingHom.injective_iff_ker_eq_bot e).mp lWy.injective]
   exact bot_le)
 have hprime:(I.map lFO).IsPrime:=by
  rw[he, ←Ideal.map_map]
  exact IsLocalization.isPrime_of_isPrime_disjoint S lEH _ hp hdisj
 have:Nontrivial (lEY I):=Ideal.Quotient.nontrivial_iff.mpr hprime.ne_top
 have:=hI.lFE
 exact hd Module.finrank_pos
private theorem miD(I:Ideal dJB)(hI:Active I)(hd:¬ dual I):
  (I.map (lSR I)).height≤1:=by
 have:I.IsPrime:=hI.prime
 have:(I.comap lTs).IsPrime:=Ideal.IsPrime.comap lTs
 let F:=lSR I
 let J:=I.map F
 have hprime:J.IsPrime:=miE I
 let E:Ideal (dHq I) ↪o Ideal dJB:=
  (IsLocalization.orderEmbedding (miA I) (dHq I)).comp
   (Ideal.orderEmbeddingOfSurjective (miO I) (miQ I))
 have hE (P:Ideal (dHq I)):E P=P.comap F:=by
  change (P.comap (algebraMap (Reduction I) (dHq I))).comap (miO I) =
   P.comap (lSR I)
  rw[Ideal.comap_comap,miC]
 rw[show(I.map (lSR I)).height= Order.height (⟨J,hprime⟩:PrimeSpectrum _) from
  PrimeSpectrum.height_eq_orderHeight ⟨J,hprime⟩]
 by_contra! hh
 obtain⟨P,Q,hQP,hPJ⟩:=Order.one_lt_height_iff.mp hh
 have:(E Q.asIdeal).IsPrime:=(hE Q.asIdeal).symm ▸ Ideal.comap_isPrime F Q.asIdeal
 have:(E P.asIdeal).IsPrime:=(hE P.asIdeal).symm ▸ Ideal.comap_isPrime F P.asIdeal
 have hQP':E Q.asIdeal<E P.asIdeal:=E.strictMono (show Q.asIdeal<P.asIdeal from hQP)
 have hPI:E P.asIdeal<I:=by
  have h:=E.strictMono (show P.asIdeal<J from hPJ)
  rwa[hE J,miB I] at h
 have hQ:(⊥ : Ideal dJB)<E Q.asIdeal:=by
  refine(bot_lt_iff_ne_bot.mpr (miH I hI hd)).trans_le ?_
  rw[hE,show F=lSR I from rfl,miC, ←Ideal.comap_comap,
   ←miP,RingHom.ker_eq_comap_bot]
  exact Ideal.comap_mono bot_le
 have hdim:ringKrullDim dJB=4:=by simp[dJB,ringKrullDim_eq_zero_of_field]
 have hbad:(5:WithBot ℕ∞)≤4:=calc
  5=((ringKrullDim (CoordinateRing I)+1)+1)+1:=by rw[hI.dimension];decide
  _≤(ringKrullDim (dJB ⧸ E P.asIdeal)+1)+1:=
   add_le_add (add_le_add (Ideal.ringKrullDim_quotient_succ_le_of_lt hPI) le_rfl) le_rfl
  _≤ringKrullDim (dJB ⧸ E Q.asIdeal)+1:=
   add_le_add (Ideal.ringKrullDim_quotient_succ_le_of_lt hQP') le_rfl
  _≤ringKrullDim (dJB ⧸ (⊥ : Ideal dJB)):=
   Ideal.ringKrullDim_quotient_succ_le_of_lt hQ
  _=4:=(RingEquiv.quotientBot dJB).ringKrullDim.trans hdim
 exact(by decide:¬ (5:WithBot ℕ∞)≤4) hbad
theorem miF(I:Ideal dJB)(hI:Active I)(hd:¬ dual I)
  (hne:I.map (lSR I)≠ ⊥):
  ∃g:dHq I,I.map (lSR I)=Ideal.span {g}:=by
 have:I.IsPrime:=hI.prime
 have:(I.comap lTs).IsPrime:=Ideal.IsPrime.comap lTs
 have:UniqueFactorizationMonoid (lP8 I):=PrincipalIdealRing.to_uniqueFactorizationMonoid
 have:UniqueFactorizationMonoid (dHq I):=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 have:=miE I
 have hlt:(⊥ : Ideal (dHq I))<I.map (lSR I):=bot_lt_iff_ne_bot.mpr hne
 have hlo:1≤(I.map (lSR I)).height:=by
  simpa only[Ideal.height_bot,zero_add] using Ideal.height_add_one_le_of_lt_of_isPrime hlt
 exact(UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
  (le_antisymm (miD I hI hd) hlo)).principal
end
end miv
end
section
set_option maxSynthPendingDepth 8
namespace miu
noncomputable section
open a6C dHs lQf Polynomial
private def lOM(n:ℕ):
  Polynomial (MvPolynomial (Fin n) FX) ≃+* MvPolynomial (Fin (n+1)) FX:=
 (MvPolynomial.optionEquivLeft FX (Fin n)).symm.toRingEquiv.trans
  (MvPolynomial.renameEquiv FX (finSuccEquivLast (n:=n)).symm).toRingEquiv
private theorem lOO(n:ℕ):
  lOM n Polynomial.X=MvPolynomial.X (Fin.last n):=by
 change MvPolynomial.rename _ ((MvPolynomial.optionEquivLeft FX (Fin n)).symm Polynomial.X)=_
 simp
private theorem lON(n:ℕ)(x:MvPolynomial (Fin n) FX):
  lOM n (C x)=MvPolynomial.rename Fin.castSucc x:=by
 have h:(MvPolynomial.optionEquivLeft FX (Fin n)).symm (C x) =
   MvPolynomial.rename some x:=by
  change (Polynomial.aevalTower (MvPolynomial.rename some) (MvPolynomial.X none)) (C x)=_
  simp
 change MvPolynomial.rename _ ((MvPolynomial.optionEquivLeft FX (Fin n)).symm (C x))=_
 have he:(finSuccEquivLast (n:=n)).symm ∘ some=Fin.castSucc:=by
  funext i
  simp
 rw[h,MvPolynomial.rename_rename,he]
private theorem castLE_succ(n:ℕ):
  (Fin.castLE (Nat.le_succ n):Fin n→Fin (n+1))=Fin.castSucc:=by
 funext i
 apply Fin.ext
 rfl
private def lOF:Jet ≃+* dJB:=
 (Polynomial.mapEquiv (lOM 2)).trans (lOM 3)
private theorem miI:lOF.toRingHom=toJet:=by
 have hroot:(lOM 2).toRingHom=toRoot:=by
  apply Polynomial.ringHom_ext
  · intro x
    simpa[toRoot,dLl,castLE_succ] using lON 2 x
  · simpa[toRoot,Polynomial.coe_eval₂RingHom] using lOO 2
 apply Polynomial.ringHom_ext
 · intro x
   change lOM 3 ((C x).map (lOM 2).toRingHom)=toJet (C x)
   rw[Polynomial.map_C,lON,hroot]
   simp[toJet,dLk,castLE_succ]
 · change lOM 3 (Polynomial.X.map (lOM 2).toRingHom)=toJet Polynomial.X
   rw[Polynomial.map_X,lOO]
   simp[toJet]
attribute [local instance] Polynomial.algebra in
private theorem miG{R T:Type*} [CommRing R][CommRing T]
  (P:Ideal (Polynomial R))[P.IsPrime](f:R)(hf:P.comap C=Ideal.span {f})
  (b:(Polynomial R) →+* T)(hb:∀x∉P,IsUnit (b x)):
  ∃t,P.map b=Ideal.span {b (C f),t}:=by
 let q:=P.comap C
 let Rq:=Localization.AtPrime q
 let M:=q.primeCompl.map (C:R →+* (Polynomial R))
 let g:(Polynomial R) →+* (Polynomial Rq):=algebraMap (Polynomial R) (Polynomial Rq)
 have:IsLocalization M (Polynomial Rq):=Polynomial.isLocalization q.primeCompl Rq
 let J:=P.map g
 have hdisjoint:Disjoint (M:Set (Polynomial R)) (P:Set (Polynomial R)):=by
  rw[Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩
  exact hx
 let:J.IsPrime:=
  IsLocalization.isPrime_of_isPrime_disjoint M (Polynomial Rq) P inferInstance hdisjoint
 have hqspan:q.map (algebraMap R Rq)=Ideal.span {algebraMap R Rq f}:=by
  change (P.comap C).map _=_
  rw[hf,Ideal.map_span,Set.image_singleton]
 have hm:IsLocalRing.maximalIdeal Rq=Ideal.span {algebraMap R Rq f}:=
  (IsLocalization.AtPrime.map_eq_maximalIdeal q Rq).symm.trans hqspan
 have hCg:g (C f)=C (algebraMap R Rq f):=by
  change (C f).map (algebraMap R Rq)=_
  rw[Polynomial.map_C]
 have hfP:C f∈P:=by
  change f∈P.comap C
  rw[hf]
  exact Ideal.mem_span_singleton_self f
 have hcontract:J.comap C=IsLocalRing.maximalIdeal Rq:=by
  refine le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime (J.comap C)) ?_
  rw[hm,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap, ←hCg]
  exact Ideal.mem_map_of_mem g hfP
 have hbase:(J.comap C).map C=Ideal.span {g (C f)}:=by
  rw[hcontract,hm,Ideal.map_span,Set.image_singleton,hCg]
 obtain⟨v,hv⟩:∃v:(Polynomial Rq),J=Ideal.span {g (C f),v}:=by
  by_cases he:J=(J.comap C).map C
  · exact⟨0,by rw[he,hbase,Ideal.span_pair_zero]⟩
  · have hmax:(J.comap C).IsMaximal:=
     hcontract.symm ▸ IsLocalRing.maximalIdeal.isMaximal Rq
    obtain⟨v,_,hv⟩:=Polynomial.exists_monic_span_sup_map_eq Rq J hmax he
    exact⟨v,by rw[hv,hbase,Ideal.span_insert]⟩
 have hu:∀y:M,IsUnit (b y):=by
  rintro ⟨_,x,hx,rfl⟩
  exact hb _ hx
 let l:=IsLocalization.lift (S:=(Polynomial Rq)) hu
 have hl (x:(Polynomial R)):l (g x)=b x:=IsLocalization.lift_eq hu x
 have hcomp:l.comp g=b:=RingHom.ext hl
 refine⟨l v, ?_⟩
 calc
  P.map b=J.map l:=by
   change P.map b=(P.map g).map l
   rw[Ideal.map_map,hcomp]
  _=Ideal.span {b (C f),l v}:=by
   rw[hv,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,hl]
theorem proof:lQf.c1:=by
 intro I hI f _ hirr _ _ hcon
 let:I.IsPrime:=hI.prime
 let a:=lVb I
 change Prime (a (lUx f))∧ ∃t,I.map a=Ideal.span {a (lUx f),t}
 have he:lOF.toRingHom.comp (C:Equation →+* Jet)=lUx:=by
  rw[miI,lUx]
 have heval:lOF (C f)=lUx f:=RingHom.congr_fun he f
 have hfPrime:Prime f:=by
  apply(Ideal.span_singleton_prime hirr.ne_zero).mp
  rw[←hcon]
  infer_instance
 have hfAmbient:Prime (lUx f):=by
  rw[←heval]
  exact(MulEquiv.prime_iff lOF).mpr (Polynomial.prime_C_iff.mpr hfPrime)
 have hle:Ideal.span {lUx f}≤I:=by
  rw[Ideal.span_singleton_le_iff_mem]
  change f∈I.comap lUx
  rw[hcon]
  exact Ideal.mem_span_singleton_self f
 have hprime:Prime (a (lUx f)):=by
  have hne:a (lUx f)≠0:=by
   simpa only[a,map_zero] using
    (IsLocalization.injective (lQO I) I.primeCompl_le_nonZeroDivisors).ne
     hfAmbient.ne_zero
  apply(Ideal.span_singleton_prime hne).mp
  rw[←Set.image_singleton, ←Ideal.map_span]
  have:(Ideal.span {lUx f}).IsPrime:=
   (Ideal.span_singleton_prime hfAmbient.ne_zero).mpr hfAmbient
  exact Ideal.isPrime_map_of_isLocalizationAtPrime I hle
 refine⟨hprime, ?_⟩
 let P:=I.comap lOF.toRingHom
 let b:=a.comp lOF.toRingHom
 have hp:P.comap C=Ideal.span {f}:=by
  change (I.comap lOF.toRingHom).comap C=_
  rw[Ideal.comap_comap,he,hcon]
 have hb (x:Jet) (hx:x∉P):IsUnit (b x):=
  (IsLocalization.AtPrime.isUnit_to_map_iff (lQO I) I (lOF x)).mpr hx
 obtain⟨t,ht⟩:=miG P f hp b hb
 refine⟨t, ?_⟩
 have hmap:P.map b=I.map a:=by
  change P.map (a.comp lOF.toRingHom)=_
  rw[←Ideal.map_map]
  congr 1
  exact Ideal.map_comap_of_surjective lOF.toRingHom lOF.surjective I
 rw[←hmap,ht]
 change Ideal.span {a (lOF (C f)),t}=_
 rw[heval]
end
end miu
end
namespace miv
noncomputable section
section
open K1 a6C dHs lEQ lQd lQf
open MvPolynomial
open scoped Polynomial
private def mgN:Equation ≃ₐ[FX] MvPolynomial (Fin 2) (Polynomial FX):=
 (optionEquivLeft FX (Fin 2)).symm.trans (optionEquivRight FX (Fin 2))
private theorem miR(a:Seeds):mgN (Polynomial.C a)=map Polynomial.C a:=by
 have h:mgN.toRingHom.comp (Polynomial.C:Seeds →+* Equation) =
   map (Polynomial.C:FX →+* (Polynomial FX)):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[mgN,optionEquivLeft_symm_C_C]
  · intro i
    simp[mgN,optionEquivLeft_symm_C_X]
 exact RingHom.congr_fun h a
private theorem miS:mgN Polynomial.X=C (Polynomial.X:(Polynomial FX)):=by
 simp[mgN,optionEquivLeft_symm_X]
private theorem mgO(f:Equation)(j:ℕ)(d:Fin 2 →₀ ℕ):
  ((mgN f).coeff d).coeff j=(f.coeff j).coeff d:=by
 change ((optionEquivRight FX (Fin 2) ((optionEquivLeft FX (Fin 2)).symm f)).coeff d).coeff j=_
 rw[optionEquivRight_coeff_coeff, ←optionEquivLeft_coeff_coeff]
 simp
private theorem miT(f:Equation):
  (mgN f).totalDegree≤lNt.a8L f:=by
 rw[totalDegree,Finset.sup_le_iff]
 intro d hd
 obtain⟨j,hj⟩:=Polynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hd)
 rw[Polynomial.mem_support_iff,mgO, ←MvPolynomial.mem_support_iff] at hj
 have hle:=le_totalDegree hj
 exact hle.trans (Finset.le_sup (f:=fun j=>(f.coeff j).totalDegree)
  (Polynomial.mem_support_iff.mpr (fun hz=>MvPolynomial.mem_support_iff.mp hj (by simp[hz]))))
private def miL:(Polynomial FX) →+* Seeds:=
 Polynomial.eval₂RingHom C (MvPolynomial.X 0)
private theorem miM:lTs.comp miL=lFW:=by
 apply Polynomial.ringHom_ext
 · intro a
   simp[miL,lFW,lTs]
 · simp[miL,lFW,lTs]
private theorem miW{A:Type*} [CommRing A](q:Seeds →+* A)(f:Equation):
  lXj q (lUx f)=map (q.comp miL) (mgN f):=by
 have hs:(lXj q).comp (dLk.comp dLl) =
   MvPolynomial.map (q.comp MvPolynomial.C):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[dLk,dLl,lXj]
  · intro i
    simp only[RingHom.comp_apply,dLk,dLl,AlgHom.toRingHom_eq_coe,
     AlgHom.coe_toRingHom,MvPolynomial.rename_X,MvPolynomial.map_X]
    exact lXq q i
 have ho:(lXj q).comp lUx =
   (map (q.comp miL)).comp mgN.toRingHom:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,lUy,toJet,Polynomial.coe_eval₂RingHom,
     Polynomial.eval₂_C]
    change lXj q (dLk (toRoot (Polynomial.C a))) =
     map (q.comp miL) (mgN (Polynomial.C a))
    rw[miR,map_map]
    have hc:(q.comp miL).comp (Polynomial.C:FX →+* (Polynomial FX))=q.comp C:=by
     ext c
     simp[miL]
    rw[hc]
    simpa only[RingHom.comp_apply,toRoot,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C] using
     RingHom.congr_fun hs a
  · simp only[RingHom.comp_apply,lUy,toJet,Polynomial.coe_eval₂RingHom,
     Polynomial.eval₂_C]
    change lXj q (dLk (toRoot Polynomial.X)) =
     map (q.comp miL) (mgN Polynomial.X)
    rw[miS,map_C]
    simp only[toRoot,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,dLk,
     AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.rename_X,
     RingHom.comp_apply,miL]
    rw[show Fin.castLE (by decide:3≤4) (2:Fin 3)=Fin.natAdd 2 (0:Fin 2) from rfl]
    exact lXm q 0
 exact RingHom.congr_fun ho f
private theorem lUH(I:Ideal dJB)(hI:Active I):
  Function.Injective ((lTq I).comp miL):=by
 have:I.IsPrime:=hI.prime
 have:(I.comap lTs).IsPrime:=Ideal.IsPrime.comap lTs
 refine(IsFractionRing.injective (lP9 I) (lP8 I)).comp ?_
 change Function.Injective ((Ideal.Quotient.mk (I.comap lTs)).comp miL)
 rw[injective_iff_map_eq_zero]
 intro f hf
 have hm:miL f∈I.comap lTs:=Ideal.Quotient.eq_zero_iff_mem.mp hf
 change lTs (miL f)∈I at hm
 rw[←RingHom.comp_apply,miM] at hm
 exact(injective_iff_map_eq_zero _).mp hI.lFX f
  (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
theorem separant(I:Ideal dJB)(hI:Active I)(f:Equation)(hf:f≠0)
  (hdeg:lNt.a8L f<p)(hcontract:I.comap lUx=Ideal.span {f}):
  ∃i:Fin 2,pderiv i (lSR I (lUx f))∉I.map (lSR I):=by
 have:I.IsPrime:=hI.prime
 have:(I.comap lTs).IsPrime:=Ideal.IsPrime.comap lTs
 let F:=lSR I
 let P:=I.map F
 have hP:P.IsPrime:=miE I
 let v:=mgN f
 let e:=(lTq I).comp miL
 have hv:v≠0:=map_ne_zero_iff mgN mgN.injective |>.mpr hf
 have hfe (a:Equation):F (lUx a)=map e (mgN a):=
  miW (lTq I) a
 have hfI:lUx f∈I:=by
  change f∈I.comap lUx
  rw[hcontract]
  exact Ideal.mem_span_singleton_self f
 have hvars:v.vars.Nonempty:=by
  by_contra! h
  have hc:=vars_eq_empty_iff_eq_C.mp h
  have hn:v.coeff 0≠0:=fun hz=>hv (by rw[hc,hz,map_zero])
  have hu:IsUnit (F (lUx f)):=by
   rw[hfe f, ←show v=mgN f from rfl,hc,map_C]
   exact(isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e (lUH I hI)).mpr hn)).map C
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem F hfI) hu)
 obtain⟨i,hi⟩:=hvars
 have hi':0<v.degreeOf i:=Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)
 have hlt:v.degreeOf i<p:=
  ((degreeOf_le_totalDegree v i).trans (miT f)).trans_lt hdeg
 let:CharP FX p:=charP_of_injective_ringHom dLt.injective p
 let:CharP (Polynomial FX) p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=FX)) p
 have hcast:(v.degreeOf i:(Polynomial FX))≠0:=by
  intro h
  exact(not_le_of_gt hlt) (Nat.le_of_dvd hi' ((CharP.cast_eq_zero_iff _ _ _).mp h))
 have hn:=pderiv_ne_zero_of_natCast_ne_zero i v hcast
 have hb:=degreeOf_pderiv_le_sub_one i v
 let g:=mgN.symm (pderiv i v)
 have hg:mgN g=pderiv i v:=mgN.apply_symm_apply _
 refine⟨i, ?_⟩
 intro hm
 change pderiv i (F (lUx f))∈P at hm
 rw[hfe,show mgN f=v from rfl,pderiv_map, ←hg, ←hfe] at hm
 change lUx g∈P.comap F at hm
 rw[miB I] at hm
 change g∈I.comap lUx at hm
 rw[hcontract,Ideal.mem_span_singleton] at hm
 obtain⟨k,hk⟩:=hm
 have heq:pderiv i v=v*mgN k:=by simpa only[hk,map_mul] using hg.symm
 have hkn:mgN k≠0:=fun hz=>hn (by rw[heq,hz,mul_zero])
 rw[heq,degreeOf_mul_eq hv hkn] at hb
 omega
end
section
open a6C dHs lEQ lQd lQf
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem proof:lQf.c2:=by
 intro I hI f hd hf _ hdeg hcontract
 let:I.IsPrime:=hI.prime
 let:(I.comap lTs).IsPrime:=Ideal.IsPrime.comap lTs
 dsimp only
 let a:=lVb I
 letI:CommRing (lQb I):=Ideal.Quotient.commRing ((lTp I).map a)
 let q:=lTD I
 let φ:=q.comp a
 let F:=lSR I
 let P:=I.map F
 have hF:F=(algebraMap (Reduction I) (dHq I)).comp (miO I):=
  miC I
 have hfi:lUx f∈I:=by
  change f∈I.comap lUx
  rw[hcontract]
  exact Ideal.mem_span_singleton_self f
 have hfe:F (lUx f)∈P:=Ideal.mem_map_of_mem F hfi
 obtain⟨i,hi⟩:=separant I hI f hf.ne_zero hdeg hcontract
 have hnonzero:F (lUx f)≠0:=by
  intro hz
  apply hi
  rw[hz,map_zero]
  exact P.zero_mem
 have hP:P≠ ⊥ := fun he=>hnonzero (Ideal.mem_bot.mp (he ▸ hfe))
 obtain⟨g,hg⟩:=miF I hI hd hP
 change P=Ideal.span {g} at hg
 obtain⟨b,hb⟩:g∣F (lUx f):=Ideal.mem_span_singleton.mp (hg ▸ hfe)
 have hbP:b∉P:=by
  intro h
  apply hi
  change MvPolynomial.pderiv i (F (lUx f))∈P
  rw[hb,MvPolynomial.pderiv_mul]
  have hgP:g∈P:=hg.symm ▸ Ideal.mem_span_singleton_self g
  exact P.add_mem (P.mul_mem_left _ h) (P.mul_mem_right _ hgP)
 have:(lTp I).IsPrime:=by
  rw[←miP]
  exact RingHom.ker_isPrime _
 have:((lTp I).map a).IsPrime:=
  Ideal.isPrime_map_of_isLocalizationAtPrime (S:=lQO I) I (image_le I)
 have:IsDomain (lQb I):=Ideal.Quotient.isDomain _
 have hker:RingHom.ker φ=lTp I:=by
  change RingHom.ker ((Ideal.Quotient.mk ((lTp I).map a)).comp a)=_
  rw[←RingHom.comap_ker,Ideal.mk_ker]
  exact Ideal.under_map_of_isLocalizationAtPrime (S:=lQO I) I (image_le I)
 have hf':φ (lUx f)≠0:=by
  intro hzero
  have hm:=RingHom.mem_ker.mpr hzero
  rw[hker, ←miP] at hm
  exact hnonzero (by rw[hF,RingHom.comp_apply,RingHom.mem_ker.mp hm,map_zero])
 change Function.Injective (fun x:lQb I=>φ (lUx f)*x) ∧
  (I.map a).map q=Ideal.span {φ (lUx f)}
 refine⟨fun _ _ h=>mul_left_cancel₀ hf' h, ?_⟩
 have hunit (x:dJB) (hx:x∉I):IsUnit (φ x):=
  ((IsLocalization.AtPrime.isUnit_to_map_iff (lQO I) I x).mpr hx).map q
 let φ₀:Reduction I →+* lQb I:=
  (miO I).liftOfSurjective (miQ I) ⟨φ,by rw[hker,miP]⟩
 have hφ₀ (x:dJB):φ₀ (miO I x)=φ x:=
  RingHom.liftOfSurjective_comp_apply _ _ _ _
 have hu (s:miA I):IsUnit (φ₀ s):=by
  obtain⟨d,hd,hds⟩:=s.property
  obtain⟨y,rfl⟩:=Ideal.Quotient.mk_surjective (I:=I.comap lTs) d
  have hs:(s:Reduction I)=miO I (lTs y):=by
   rw[←hds,miO,lXl]
  rw[hs,hφ₀]
  exact hunit _ (fun hy=>nonZeroDivisors.ne_zero hd (Ideal.Quotient.eq_zero_iff_mem.mpr hy))
 let l:=IsLocalization.lift (S:=dHq I) (P:=lQb I) hu
 have hl (y:dJB):l (F y)=φ y:=by
  rw[hF,RingHom.comp_apply]
  exact(IsLocalization.lift_eq (S:=dHq I) (P:=lQb I) hu _).trans (hφ₀ y)
 have hbunit:IsUnit (l b):=by
  obtain⟨n,s,hs⟩:=IsLocalization.exists_mk'_eq (miA I) b
  obtain⟨x,rfl⟩:=miQ I n
  have hx:x∉I:=by
   intro h
   apply hbP
   rw[←hs,IsLocalization.mk'_mem_iff]
   have hfx:=Ideal.mem_map_of_mem F h
   change F x∈P at hfx
   rwa[hF,RingHom.comp_apply] at hfx
  have heq:l b*l (algebraMap (Reduction I) (dHq I) s)=φ x:=by
   rw[←map_mul, ←hs,IsLocalization.mk'_spec]
   exact(congrArg l (RingHom.congr_fun hF x).symm).trans (hl x)
  exact isUnit_of_mul_isUnit_left (heq.symm ▸ hunit x hx)
 have hφ:l.comp F=φ:=RingHom.ext hl
 rw[Ideal.map_map,show q.comp a=l.comp F from hφ.symm, ←Ideal.map_map]
 change P.map l=_
 rw[hg,Ideal.map_span,Set.image_singleton, ←hl,hb,map_mul,
  Ideal.span_singleton_mul_right_unit hbunit]
end
end
end miv
end
section
namespace miw
noncomputable section
open a6C dHs lEQ lNt lQg
open scoped BigOperators
private theorem miK{F:Type} [Field F]{φ:dJB →+* Plane F}
  {k:Fin 4}(aeX:lQX F φ k){J I:Ideal dJB}
  [Module.Finite F (lQR φ J)](hI:I.IsPrime)(hIJ:J≤I)
  (hsurv:I.map φ≠ ⊤):I∈J.minimalPrimes:=by
 refine⟨⟨hI,hIJ⟩, ?_⟩
 intro H hH hHI
 have hmap:H.map φ≤I.map φ:=Ideal.map_mono hHI
 have hHsurv:H.map φ≠ ⊤ := ne_top_of_le_ne_top hsurv hmap
 obtain⟨hHprime,hHcomap⟩:=aeX.lVM H hH.1 hHsurv
 have hIcomap:=(aeX.lVM I hI hsurv).2
 have hle:J.map φ≤H.map φ:=Ideal.map_mono hH.2
 let:Module.Finite F (lQR φ H):=
  Module.Finite.of_surjective (Ideal.Quotient.factorₐ F hle).toLinearMap
   (Ideal.Quotient.factor_surjective hle)
 let:(H.map φ).IsPrime:=hHprime
 let:IsArtinianRing (lQR φ H):=IsArtinianRing.of_finite F _
 have hmax:(H.map φ).IsMaximal:=
  Ideal.Quotient.maximal_of_isField _ (IsArtinianRing.isField_of_isDomain _)
 have heq:H.map φ=I.map φ:=hmax.eq_of_le hsurv hmap
 exact((hIcomap.symm.trans (congrArg (Ideal.comap φ) heq.symm)).trans hHcomap).le
theorem proof:lQg.c1:=by
 classical
 intro F _ φ k aeX P Q S d hfin hd hlocal
 let:Algebra dJB (Plane F):=φ.toAlgebra
 let:Module.Flat dJB (Plane F):=aeX.flat
 let J:=lQW P Q
 let:Module.Finite F (lQR φ J):=hfin
 let T:=S.filter fun I=>lF2 I k≠0
 have active (I:T):Active (I:Ideal dJB):=
  (hlocal I (Finset.mem_filter.mp I.property).1).choose
 let point:T ↪ PrimeSpectrum dJB:=
  ⟨fun I=>⟨I,(active I).prime⟩,fun _ _ h=>Subtype.ext (congrArg PrimeSpectrum.asIdeal h)⟩
 have rank_eq (I:T):Module.finrank F (lQR φ I)=lF2 I k:=
  (aeX.lSC I (active I)).2
 have miJ (I:T):(d:ℕ∞)≤ mhr.mhG (point I) J:=by
  exact(hlocal I (Finset.mem_filter.mp I.property).1).choose_spec
   (Finset.mem_filter.mp I.property).2
 have miY (I:T):(I:Ideal dJB).map φ≠ ⊤ := by
  intro htop
  let:Subsingleton (lQR φ I):=Ideal.Quotient.subsingleton_iff.mpr htop
  exact(Finset.mem_filter.mp I.property).2
   ((rank_eq I).symm.trans (Module.finrank_eq_zero_of_subsingleton F _))
 have minimal (I:T):(point I).asIdeal∈J.minimalPrimes:=by
  have hle:J≤(point I).asIdeal:=by
   by_contra hn
   have h:=miJ I
   rw[mhr.mhH hn] at h
   exact hd.not_ge (ENat.natCast_le_natCast.mp (show(d:ℕ∞)≤(0:ℕ) from h))
  exact miK aeX (active I).prime hle (miY I)
 let qs:=T.attach.map point
 have hmin (q:PrimeSpectrum dJB) (hq:q∈qs):q.asIdeal∈J.minimalPrimes:=by
  obtain⟨I,_,rfl⟩:=Finset.mem_map.mp hq
  exact minimal I
 have hweighted:=mhr.mhK
  (S:=Plane F) (k:=F) J qs hmin J le_rfl
 change (∑q∈qs,mhr.mhG q J *
  Module.length F (lQR φ q.asIdeal))≤Module.length F (lQR φ J)
  at hweighted
 rw[Module.length_eq_finrank F (lQR φ J),
  show qs=T.attach.map point from rfl,Finset.sum_map] at hweighted
 have hsum:(∑I∈T.attach,(d:ℕ∞)*(lF2 (I:Ideal dJB) k:ℕ∞)) ≤
   (Module.finrank F (lQR φ J):ℕ∞):=by
  refine(Finset.sum_le_sum fun I _=> ?_).trans hweighted
  change _≤ mhr.mhG (point I) J*Module.length F (lQR φ I)
  let:Module.Finite F (lQR φ I):=(aeX.lSC I (active I)).1
  rw[Module.length_eq_finrank,rank_eq I]
  exact mul_le_mul_left (miJ I) _
 rw[Finset.sum_attach T (fun I=>(d:ℕ∞)*(lF2 I k:ℕ∞)),
  ←Finset.mul_sum] at hsum
 have hmass:(∑I∈T,lF2 I k)=mass S k:=Finset.sum_filter_ne_zero _
 rw[←Nat.cast_sum,hmass, ←Nat.cast_mul] at hsum
 exact ENat.natCast_le_natCast.mp hsum
end
end miw
end
end
end Merged_Fast074
end
