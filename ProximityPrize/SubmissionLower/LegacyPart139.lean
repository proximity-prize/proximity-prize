-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart138
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
namespace lNu
noncomputable section
open K1 a6C dHs lEQ
open scoped Classical
private theorem lTN
  {B A:Type*} [CommRing B][CommRing A][Algebra B A]
  [Algebra.IsIntegral B A][FaithfulSMul B A](l:LTSeries (PrimeSpectrum B)):
  ∃L:LTSeries (PrimeSpectrum A),
   L.length=l.length∧L.last.asIdeal.under B=l.last.asIdeal:=by
 induction l using RelSeries.inductionOn' with
 | singleton q=>
  have:=q.isPrime
  have hle:(⊥ : Ideal A).under B≤q.asIdeal:=by
   change Ideal.comap (algebraMap B A) ⊥ ≤ q.asIdeal
   rw[←RingHom.ker_eq_comap_bot,
    (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective B A)]
   exact bot_le
  obtain⟨Q,_,hQ,hQq⟩:=Ideal.exists_ideal_over_prime_of_isIntegral
   q.asIdeal (⊥ : Ideal A) hle
  exact⟨RelSeries.singleton _ ⟨Q,hQ⟩,rfl,hQq⟩
 | snoc l q hq ih=>
  obtain⟨L,hlen,hlast⟩:=ih
  have:=q.isPrime
  have hlt:l.last<q:=hq
  have hle:L.last.asIdeal.under B≤q.asIdeal:=hlast.trans_le hlt.le
  obtain⟨Q,hQL,hQ,hQq⟩:=Ideal.exists_ideal_over_prime_of_isIntegral
   q.asIdeal L.last.asIdeal hle
  have hnext:L.last<(⟨Q,hQ⟩:PrimeSpectrum A):=by
   refine lt_of_le_of_ne hQL ?_
   intro heq
   have heq':=congrArg (fun x:PrimeSpectrum A=>x.asIdeal.under B) heq
   exact hlt.ne (PrimeSpectrum.ext_iff.mpr (hlast.symm.trans (heq'.trans hQq)))
  exact⟨L.snoc ⟨Q,hQ⟩ hnext,by simp[RelSeries.snoc,hlen],by simpa using hQq⟩
private theorem lSc
  {B A:Type*} [CommRing B][CommRing A][Algebra B A]
  [Algebra.IsIntegral B A][FaithfulSMul B A]
  {d:ℕ}(hdim:ringKrullDim B=(d:WithBot ℕ∞)):
  ringKrullDim A=(d:WithBot ℕ∞):=by
 apply le_antisymm
 · rw[←hdim]
   apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B A))
   intro a b hab
   exact Ideal.IsIntegral.under_lt_under (R:=B) (show a.asIdeal<b.asIdeal from hab)
 · obtain⟨l,hlen⟩:=Order.le_krullDim_iff.mp hdim.ge
   obtain⟨L,hL,_⟩:=lTN (A:=A) l
   exact Order.le_krullDim_iff.mpr ⟨L,hL.trans hlen⟩
private theorem lSd{k A:Type*} [Field k][CommRing A]
  [Algebra k A]{d:ℕ}
  (g:MvPolynomial (Fin d) k →ₐ[k] A)(hg_inj:Function.Injective g)(hg_fin:g.Finite):
  ringKrullDim A=(d:WithBot ℕ∞):=by
 let B:=MvPolynomial (Fin d) k
 let _:Algebra B A:=g.toRingHom.toAlgebra
 have:Module.Finite B A:=hg_fin
 have:Algebra.IsIntegral B A:=Algebra.IsIntegral.of_finite B A
 have:FaithfulSMul B A:=(faithfulSMul_iff_algebraMap_injective B A).mpr hg_inj
 have hdim:ringKrullDim B=(d:WithBot ℕ∞):=by
  simp[B,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
   ringKrullDim_eq_zero_of_field]
 exact lSc (A:=A) hdim
private theorem lSb{k σ:Type*} [Field k][Finite σ]
  (I:Ideal (MvPolynomial σ k))[I.IsPrime]:
  ringKrullDim (MvPolynomial σ k ⧸ I) =
   ((MvPolynomial.affineHilbertPolynomial I).natDegree:WithBot ℕ∞):=by
 obtain⟨d,g,hg_inj,hg_fin⟩:=
  exists_finite_inj_algHom_of_fg k (MvPolynomial σ k ⧸ I)
 have hdeg:=MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective
  g hg_fin hg_inj
 rw[Nat.card_fin] at hdeg
 rw[hdeg]
 exact lSd g hg_inj hg_fin
theorem lR2{I:Ideal dJB}{P:Jet}(hI:Active I)
  (hP:toJet P∉I){Q:Ideal dJB}(hQ:Q∈lNx I P):
  Q.IsPrime∧ringKrullDim (CoordinateRing Q)=1:=by
 have:=hI.prime
 have hmin:Q∈(I⊔Ideal.span {toJet P}).minimalPrimes:=
  Ideal.mem_minimalPrimesFinset.mp hQ
 have:=hmin.isPrime
 refine⟨hmin.isPrime, ?_⟩
 have hdim:=lSb I
 rw[hI.dimension] at hdim
 have hd:(MvPolynomial.affineHilbertPolynomial I).natDegree=2:=by
  exact_mod_cast hdim.symm
 have hcut:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hP hmin
 rw[hd] at hcut
 have hdegree:(MvPolynomial.affineHilbertPolynomial Q).natDegree=1:=by omega
 rw[lSb Q,hdegree,Nat.cast_one]
private def lUg{Q:Ideal dJB}{z:K}{S:Polynomial K}
  (h:lEV Q z S):CoordinateRing Q →ₐ[FX] FX:=
 Ideal.Quotient.liftₐ Q
  (MvPolynomial.aeval ![dLt z,(dLt z)^p,atX S,atX S.derivative])
  (fun _ ha=>RingHom.mem_ker.mp (h ha))
private theorem lUh{Q:Ideal dJB}{z:K}{S:Polynomial K}
  (h:lEV Q z S):
  lUg h (Ideal.Quotient.mk Q (MvPolynomial.X 0))=dLt z:=by
 change MvPolynomial.aeval
  ![dLt z,(dLt z)^p,atX S,atX S.derivative]
   (MvPolynomial.X 0)=_
 simp[MvPolynomial.aeval_X]
theorem lWI{Q:Ideal dJB} [Q.IsPrime](hQ:lNr Q)
  {z:K}{S:Polynomial K}(h:lEV Q z S):
  algebraMap FX (CoordinateRing Q) (dLt z) =
   Ideal.Quotient.mk Q (MvPolynomial.X 0):=by
 let x:=Ideal.Quotient.mk Q ((MvPolynomial.X 0):dJB)
 have hx:IsIntegral FX x:=(hQ 0).isIntegral
 apply minpoly.root hx
 have hw:=congrArg (lUg h) (minpoly.aeval FX x)
 rw[←Polynomial.aeval_algHom_apply,map_zero] at hw
 have hvalue:lUg h x=dLt z:=lUh h
 rw[hvalue] at hw
 simpa[Polynomial.IsRoot,Polynomial.aeval_def] using hw
end
end lNu
end
section
namespace lNu
noncomputable section
open K1 a6C dHs lEQ
open scoped Classical
def c1:Prop:=
 ∀(Q:Ideal dJB),Q.IsPrime→ ringKrullDim (CoordinateRing Q)=1 →
  ¬ lNr Q →
  Module.Finite SeedField (dJM Q) ∧
  0<Module.finrank SeedField (dJM Q) ∧
  Module.Finite SeedField (dJN Q)
def c2:Prop:=
 ∀(s:Shape) (I:Ideal dJB) (P:Jet),
  s.J≤ s.B→Active I→lE5 P s→toJet P∉I →
  lFg (lNB I P)≤dot (weight s 0) (lF2 I)
def c3:Prop:=
 ∀(s:Shape) (I:Ideal dJB) (P:Jet),
  s.J≤ s.B→Active I→lE5 P s→toJet P∉I →
  lFh (lNB I P)≤dot (weight s 1) (lF2 I)
def c4:Prop:=
 ∀(s:Shape) (I:Ideal dJB) (P:Jet),
  s.J≤ s.B→Active I→lE5 P s→toJet P∉I →
  (lNw I P).card≤dot (weight s 2) (lF2 I)
end
end lNu
end
section
namespace lQj
noncomputable section
open a6C dHs
open scoped RatFunc
attribute [local instance] Polynomial.algebra
abbrev lQY:=MvPolynomial (Fin 4) SeedField
def lWd:dJB →+* lQY:=
 MvPolynomial.map (algebraMap FX SeedField)
abbrev lWr(I:Ideal dJB):Ideal lQY:=
 I.map lWd⊔Ideal.span {lF8 0 1}
def lWC(I:Ideal dJB):dJB →+* dJM I:=
 (Ideal.Quotient.mk (lWr I)).comp lWd
def lWk(I:Ideal dJB)(i:Fin 4):dJM I:=
 Ideal.Quotient.mk (lWr I) (MvPolynomial.X i)
abbrev PrincipalCut{A:Type} [CommRing A] (f:A):=
 A ⧸ Ideal.span {f}
def lSL(k E:Type)[Field k][Field E][Algebra k E](f:E):ℕ:=by
 classical
 exact if Transcendental k f then
  Module.finrank (IntermediateField.adjoin k ({f}:Set E)) E
 else 0
def lRZ(k A:Type)[Field k][CommRing A][Algebra k A][IsDomain A]
  (f:A):ℕ:=
 lSL k (FractionRing A) (algebraMap A (FractionRing A) f)
def lTO(k A:Type)[Field k][CommRing A][Algebra k A][IsDomain A]
  (y v:A):ℕ:=
 lSL (RatFunc k) (RatFunc (FractionRing A))
  (RatFunc.C (algebraMap A (FractionRing A) y) +
   RatFunc.X*RatFunc.C (algebraMap A (FractionRing A) v))
structure lQS(k A:Type) [Field k] [CommRing A] [Algebra k A] where
 order:A→ℕ
 constant:∀c:k,order (algebraMap k A c)=0
 add_le:∀a b,order (a+b)≤ max (order a) (order b)
 mul_le:∀a b,order (a*b)≤order a+order b
structure lP0(k A:Type) [Field k] [CommRing A] [Algebra k A] [IsDomain A]
  (y v:A) where
 count:ℕ
 place:Fin count→lQS k A
 residueDegree:Fin count→ℕ
 degree_eq:∀f:A,lRZ k A f =
  ∑q,(place q).order f*residueDegree q
 aij:lTO k A y v =
  ∑q,max ((place q).order y) ((place q).order v)*residueDegree q
end
end lQj
end
section
set_option backward.isDefEq.respectTransparency false
namespace lQj
noncomputable section
open a6C dHs lEQ Polynomial
open scoped BigOperators
variable{k A:Type} [Field k][CommRing A][Algebra k A]
private theorem lQS.zero(d:lQS k A):d.order 0=0:=by
 simpa using d.constant (0:k)
private theorem lQS.one(d:lQS k A):d.order 1=0:=by
 simpa using d.constant (1:k)
private theorem lQS.pow_le(d:lQS k A)(a:A)(n:ℕ):
  d.order (a^n)≤n*d.order a:=by
 induction n with
 | zero=>simp[d.one]
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul]
  exact(d.mul_le _ _).trans (Nat.add_le_add_right ih _)
private theorem lQS.sum_le(d:lQS k A){ι:Type*}
  (t:Finset ι)(f:ι→ A)(N:ℕ)(h:∀i∈t,d.order (f i)≤N):
  d.order (∑i∈t,f i)≤N:=by
 classical
 induction t using Finset.induction_on with
 | empty=>simp[d.zero]
 | insert i t hi ih=>
  rw[Finset.sum_insert hi]
  exact(d.add_le _ _).trans (max_le
   (h i (Finset.mem_insert_self _ _)) (ih fun j hj=>h j (Finset.mem_insert_of_mem hj)))
private theorem lWl(I:Ideal dJB):
  lWk I 0 =
   algebraMap SeedField (dJM I) (dIt 1) -
    algebraMap SeedField (dJM I) (dIt 0)*lWk I 1:=by
 let q:=Ideal.Quotient.mk (lWr I)
 have h:q (lF8 0 1)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr
  (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
 change q (MvPolynomial.X 0+MvPolynomial.C (dIt 0)*MvPolynomial.X 1 -
  MvPolynomial.C (dIt 1))=0 at h
 rw[RingHom.map_sub,RingHom.map_add,RingHom.map_mul,sub_eq_zero] at h
 exact eq_sub_of_add_eq h
private theorem lWm(I:Ideal dJB)
  (d:lQS SeedField (dJM I)):
  d.order (lWk I 0)≤d.order (lWk I 1):=by
 have hneg:algebraMap SeedField (dJM I) (-dIt 0)*lWk I 1 =
   -(algebraMap SeedField (dJM I) (dIt 0)*lWk I 1):=by
  rw[RingHom.map_neg,neg_mul]
 rw[lWl,sub_eq_add_neg, ←hneg]
 apply(d.add_le _ _).trans
 apply max_le
 · simp[d.constant]
 · exact(d.mul_le _ _).trans_eq (by rw[d.constant,zero_add])
private def lWg(I:Ideal dJB):Seeds →+* dJM I:=
 MvPolynomial.eval₂Hom
  ((algebraMap SeedField (dJM I)).comp (algebraMap FX SeedField))
  ![lWk I 0,lWk I 1]
private theorem lWG(I:Ideal dJB)(P:Jet):
  lWC I (toJet P) =
   P.eval₂ (Polynomial.eval₂RingHom (lWg I) (lWk I 2)) (lWk I 3):=by
 have hbase:(lWC I).comp MvPolynomial.C =
   (algebraMap SeedField (dJM I)).comp (algebraMap FX SeedField):=by
  apply RingHom.ext
  intro a
  change Ideal.Quotient.mk (lWr I)
    (MvPolynomial.map (algebraMap FX SeedField) (MvPolynomial.C a:dJB)) =
   Ideal.Quotient.mk (lWr I) (MvPolynomial.C (algebraMap FX SeedField a))
  rw[MvPolynomial.map_C]
 have hx (i:Fin 4):lWC I (MvPolynomial.X i)=lWk I i:=by
  change Ideal.Quotient.mk (lWr I)
    (MvPolynomial.map (algebraMap FX SeedField) (MvPolynomial.X i:dJB)) =
   Ideal.Quotient.mk (lWr I) (MvPolynomial.X i)
  rw[MvPolynomial.map_X]
 have hseed:((lWC I).comp dLk).comp dLl=lWg I:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa[dLl,dLk,lWg] using RingHom.congr_fun hbase a
  · intro i
    fin_cases i<;>simp[dLl,dLk,lWg,hx]
 have hroot:((lWC I).comp dLk).comp toRoot =
   Polynomial.eval₂RingHom (lWg I) (lWk I 2):=by
  apply Polynomial.ringHom_ext
  · intro f
    simpa[toRoot] using RingHom.congr_fun hseed f
  · simp[toRoot,dLk,hx]
 change lWC I (P.eval₂ _ _)=_
 rw[Polynomial.hom_eval₂, ←RingHom.comp_assoc,hroot,hx]
private theorem lRK(I:Ideal dJB)
  (d:lQS SeedField (dJM I))(g:Seeds){u:ℕ}
  (hg:g.totalDegree≤u):
  d.order (lWg I g)≤u*d.order (lWk I 1):=by
 classical
 change d.order (g.eval₂ _ _)≤_
 rw[MvPolynomial.eval₂_eq']
 apply d.sum_le
 intro m hm
 rw[Fin.prod_univ_two]
 have hm':m 0+m 1≤u:=by
  have h:=(MvPolynomial.le_totalDegree hm).trans hg
  rwa[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two] at h
 apply(d.mul_le _ _).trans
 simp only[RingHom.comp_apply,d.constant,zero_add,Matrix.cons_val_zero,Matrix.cons_val_one]
 calc
  _≤d.order (lWk I 0^m 0)+d.order (lWk I 1^m 1):=d.mul_le _ _
  _≤ m 0*d.order (lWk I 0)+m 1*d.order (lWk I 1):=
   Nat.add_le_add (d.pow_le _ _) (d.pow_le _ _)
  _≤ m 0*d.order (lWk I 1)+m 1*d.order (lWk I 1):=
   Nat.add_le_add_right (Nat.mul_le_mul_left _ (lWm I d)) _
  _≤_:=by simpa only[Nat.add_mul] using Nat.mul_le_mul_right (d.order (lWk I 1)) hm'
private theorem lTK{B J i j a b:ℕ}
  (hJB:J≤B)(hij:i+j≤B)(hj:j≤J):
  i*a+j*b≤(B-J)*a+J*max a b:=by
 have hi:i≤B-j:=by omega
 have hsub:B-j=(B-J)+(J-j):=by omega
 calc
  i*a+j*b≤(B-j)*a+j*b:=
   Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _
  _=(B-J)*a+((J-j)*a+j*b):=by rw[hsub,Nat.add_mul,Nat.add_assoc]
  _≤(B-J)*a+((J-j)*max a b+j*max a b):=
   Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
    (Nat.mul_le_mul_left _ (le_max_right _ _))) _
  _=_:=by rw[←Nat.add_mul,Nat.sub_add_cancel hj]
theorem lV9(I:Ideal dJB)(d:lQS SeedField (dJM I))
  {s:Shape}{P:Jet}(hJB:s.J≤ s.B)(hcaps:lE5 P s):
  d.order (lWC I (toJet P)) ≤
   s.U*d.order (lWk I 1)+(s.B-s.J)*d.order (lWk I 2) +
    s.J*max (d.order (lWk I 2)) (d.order (lWk I 3)):=by
 let x:=d.order (lWk I 1)
 let y:=d.order (lWk I 2)
 let v:=d.order (lWk I 3)
 rw[lWG,Polynomial.eval₂_eq_sum,Polynomial.sum]
 apply d.sum_le
 intro j _
 have hsum:d.order ((P.coeff j).eval₂ (lWg I) (lWk I 2) *
   lWk I 3^j)≤ s.U*x+(s.B-s.J)*y+s.J*max y v:=by
  rw[Polynomial.eval₂_eq_sum,Polynomial.sum,Finset.sum_mul]
  apply d.sum_le
  intro i hi
  obtain⟨hij,hj,hdeg⟩:=hcaps j i (Polynomial.mem_support_iff.mp hi)
  calc
   _≤(d.order (lWg I ((P.coeff j).coeff i)) +
      d.order (lWk I 2^i))+d.order (lWk I 3^j):=
    (d.mul_le _ _).trans (Nat.add_le_add_right (d.mul_le _ _) _)
   _≤(s.U*x+i*y)+j*v:=
    Nat.add_le_add (Nat.add_le_add (lRK I d _ hdeg) (d.pow_le _ _))
     (d.pow_le _ _)
   _≤_:=by
    rw[Nat.add_assoc,Nat.add_assoc]
    exact Nat.add_le_add_left (lTK hJB hij hj) _
 exact hsum
end
end lQj
end
section
namespace lQj
noncomputable section
open K1 a6C dHs lEQ lNu
open scoped BigOperators Classical Function nonZeroDivisors
def c1:Prop:=
 ∀I:Ideal dJB,Active I →
  lWr I≠ ⊤ ∧ ringKrullDim (dJM I)=1
def c2:Prop:=
 ∀(I:Ideal dJB) [IsDomain (dJM I)],Active I →
  lRZ SeedField (dJM I) (lWk I 1)=lF2 I 0 ∧
  lRZ SeedField (dJM I) (lWk I 2)=lF2 I 1 ∧
  lTO SeedField (dJM I) (lWk I 2) (lWk I 3) =
   lF2 I 2
def c3:Prop:=
 ∀(ell:ℕ) (k A:Type) [Field k] [CharP k ell] [CommRing A] [Algebra k A] [IsDomain A]
  [Algebra.FiniteType k A],ringKrullDim A=1 →
  ∀x y v:A,0<lRZ k A x→lRZ k A x<ell →
  Nonempty (lP0 k A y v)
def c4:Prop:=
 ∀(k A:Type) [Field k] [CommRing A] [Algebra k A] [IsDomain A]
  [Algebra.FiniteType k A],ringKrullDim A=1 →
  ∀f:A,f≠0 →
  Module.finrank k (PrincipalCut f)≤lRZ k A f
def c5:Prop:=
 ∀Q:Ideal dJB,Q.IsPrime→lWr Q≠ ⊤ →
  (lWr Q).IsPrime∧(lWr Q).comap lWd=Q
private theorem lWn{I:Ideal dJB}{P:Jet}{Q:Ideal dJB}
  (hQ:Q∈lNx I P):
  lWr I⊔Ideal.span {lWd (toJet P)}≤lWr Q:=by
 have h:=(Ideal.mem_minimalPrimesFinset.mp hQ).le
 refine sup_le (sup_le_sup_right (Ideal.map_mono (le_sup_left.trans h)) _) ?_
 apply(Ideal.span_singleton_le_iff_mem _).mpr
 exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _
  (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
private theorem lRW(h5:c5)(I:Ideal dJB)(P:Jet)
  [Module.Finite SeedField (PrincipalCut (lWC I (toJet P)))]:
  lFg (lNB I P) ≤
   Module.finrank SeedField (PrincipalCut (lWC I (toJet P))):=by
 classical
 let S:=(lNB I P).filter (fun Q=>lWr Q≠ ⊤)
 let G:S→Ideal lQY:=fun Q=>lWr Q.val
 let J:Ideal lQY:=lWr I⊔Ideal.span {lWd (toJet P)}
 have he:PrincipalCut (lWC I (toJet P)) ≃ₐ[SeedField] (lQY ⧸ J):=by
  have hm:
    (Ideal.span {lWd (toJet P)}).map (Ideal.Quotient.mkₐ SeedField (lWr I)) =
     Ideal.span {lWC I (toJet P)}:=by
   rw[Ideal.map_span,Set.image_singleton]
   rfl
  let C (L:Ideal (dJM I)):=
   (dJM I ⧸ L) ≃ₐ[SeedField] (lQY ⧸ J)
  exact(congrArg C hm).mp (DoubleQuot.quotQuotEquivQuotSupₐ SeedField (lWr I)
   (Ideal.span {lWd (toJet P)}))
 have:Module.Finite SeedField (lQY ⧸ J):=
  Module.Finite.of_surjective he.toLinearEquiv.toLinearMap he.surjective
 have hcut (Q:S):Q.val∈lNx I P:=
  (Finset.mem_filter.mp (Finset.mem_filter.mp Q.property).1).1
 have hsurv (Q:S):lWr Q.val≠ ⊤ := (Finset.mem_filter.mp Q.property).2
 have hprime (Q:S):Q.val.IsPrime:=(Ideal.mem_minimalPrimesFinset.mp (hcut Q)).isPrime
 have hcomp (Q:S):J≤G Q:=lWn (hcut Q)
 let project (Q:S):=Ideal.Quotient.factorₐ SeedField (hcomp Q)
 let:∀Q:S,Module.Finite SeedField (lQY ⧸ G Q):=fun Q=>
  Module.Finite.of_surjective (project Q).toLinearMap (Ideal.Quotient.factor_surjective (hcomp Q))
 let:∀Q:S,Module.Free SeedField (lQY ⧸ G Q):=fun _=>inferInstance
 have hmax (Q:S):(G Q).IsMaximal:=by
  have:(G Q).IsPrime:=(h5 Q.val (hprime Q) (hsurv Q)).1
  have:Algebra.IsIntegral SeedField (lQY ⧸ G Q):=
   Algebra.IsIntegral.of_finite ..
  exact Ideal.Quotient.maximal_of_isField (G Q)
   (isField_of_isIntegral_of_isField' (S:=lQY ⧸ G Q) (Field.toIsField SeedField))
 have hpairs:Pairwise (IsCoprime on G):=by
  intro Q R hne
  have:=hmax Q
  have:=hmax R
  apply Ideal.isCoprime_of_isMaximal
  intro h
  apply hne
  apply Subtype.ext
  calc
   Q.val=(G Q).comap lWd:=(h5 Q.val (hprime Q) (hsurv Q)).2.symm
   _=(G R).comap lWd:=by rw[h]
   _=R.val:=(h5 R.val (hprime R) (hsurv R)).2
 let f:=LinearMap.pi fun Q:S=>(project Q).toLinearMap
 have hf:Function.Surjective f:=by
  intro a
  obtain⟨r,hr⟩:=Ideal.pi_quotient_surjective hpairs a
  refine⟨Ideal.Quotient.mk J r,funext fun Q=> ?_⟩
  exact hr Q
 have hdim:=LinearMap.finrank_le_finrank_of_surjective (f:=f) hf
 rw[Module.finrank_pi_fintype] at hdim
 rw[he.toLinearEquiv.finrank_eq]
 have hmass:lFg (lNB I P) =
   ∑Q:S,Module.finrank SeedField (lQY ⧸ G Q):=by
  calc
   _= ∑Q∈S,Module.finrank SeedField (dJM Q):=by
    unfold lFg
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro Q hQ hmissing
    have htop:lWr Q= ⊤ := by simpa[S,hQ] using hmissing
    change Module.finrank SeedField (lQY ⧸ lWr Q)=0
    rw[htop]
    have:Subsingleton (lQY ⧸ (⊤ : Ideal lQY)):=
     Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_eq_zero_of_subsingleton _ _
   _=_:=(Finset.sum_attach S
    (fun Q=>Module.finrank SeedField (dJM Q))).symm
 rw[hmass]
 exact hdim
private theorem lSA(k A:Type)[Field k][CommRing A]
  [Algebra k A][IsDomain A][Algebra.FiniteType k A]
  (hdim:ringKrullDim A=1){f:A}(hf:f≠0):
  Module.Finite k (PrincipalCut f):=by
 apply(Module.finite_iff_krullDimLE_zero k (PrincipalCut f)).mpr
 rw[Ring.krullDimLE_iff,Nat.cast_zero,
  ←ENat.WithBot.add_le_add_one_right_iff,zero_add]
 exact(ringKrullDim_quotient_succ_le_of_nonZeroDivisor
  (mem_nonZeroDivisors_iff_ne_zero.mpr hf)).trans_eq hdim
theorem dIQ(h1:c1)(h2:c2)(h3:c3)(h4:c4)(h5:c5):
  lNu.c2:=by
 classical
 intro s I P hJB hI hcaps hP
 obtain⟨hn,hdim⟩:=h1 I hI
 obtain⟨hp,hc⟩:=h5 I hI.prime hn
 have:(lWr I).IsPrime:=hp
 have:IsDomain (dJM I):=
  inferInstanceAs (IsDomain (lQY ⧸ lWr I))
 let f:=lWC I (toJet P)
 have hf:f≠0:=by
  intro h
  apply hP
  rw[←hc]
  change lWd (toJet P)∈lWr I
  exact Ideal.Quotient.eq_zero_iff_mem.mp h
 obtain⟨ha,hy,hz⟩:=h2 I hI
 have:CharP SeedField p:=charP_of_injective_ringHom
  ((algebraMap FX SeedField).comp dLt).injective p
 obtain⟨D⟩:=h3 p SeedField (dJM I) hdim
  (lWk I 1) (lWk I 2) (lWk I 3)
  (by rw[ha];exact hI.lGc.1) (by rw[ha];exact hI.lGc.2)
 have hlength:=h4 SeedField (dJM I) hdim f hf
 have:Module.Finite SeedField (PrincipalCut f):=
  lSA SeedField (dJM I) hdim hf
 have hpoles:lRZ SeedField (dJM I) f ≤
   s.U*lF2 I 0+(s.B-s.J)*lF2 I 1 +
    s.J*lF2 I 2:=by
  rw[←ha, ←hy, ←hz,D.degree_eq f,D.degree_eq (lWk I 1),
   D.degree_eq (lWk I 2),D.aij]
  simp only[Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q _
  have hrow:=Nat.mul_le_mul_right (D.residueDegree q)
   (lV9 I (D.place q) hJB hcaps)
  simpa only[Nat.add_mul,Nat.mul_assoc] using hrow
 refine(lRW h5 I P).trans (hlength.trans (hpoles.trans_eq ?_))
 simp[dot,weight,Fin.sum_univ_succ,Nat.add_assoc]
end
end lQj
end
section
namespace lQs
noncomputable section
open a6C dHs
open MvPolynomial
abbrev lP1(k:Type) [Field k]:=MvPolynomial (Option (Fin 2)) k
abbrev lQD(k:Type) [Field k]:=FractionRing (MvPolynomial (Fin 2) k)
def lTY(k:Type)[Field k](i:Fin 2):lQD k:=
 algebraMap (MvPolynomial (Fin 2) k) (lQD k) (MvPolynomial.X i)
def lTF:dJB →+* lP1 SeedField:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX SeedField))
  ![MvPolynomial.X (some 0),MvPolynomial.X (some 1),
   MvPolynomial.C (dIt 1)-MvPolynomial.C (dIt 0)*MvPolynomial.X none,
   MvPolynomial.X none]
def lTE(I:Ideal dJB):Ideal (lP1 SeedField):=I.map lTF
abbrev lQc(I:Ideal dJB):=CoordinateRing (lTE I)
def lRh(I:Ideal dJB)(i:Fin 4):CoordinateRing I:=
 Ideal.Quotient.mk I (MvPolynomial.X i)
def lWp{k:Type} [Field k](D:Ideal (lP1 k)):
  Ideal (lP1 (lQD k)):=
 D.map (MvPolynomial.map (algebraMap k (lQD k)))⊔Ideal.span
  {MvPolynomial.X (some 0)+MvPolynomial.C (lTY k 0) *
   MvPolynomial.X (some 1)-MvPolynomial.C (lTY k 1)}
abbrev lQZ{k:Type} [Field k] (D:Ideal (lP1 k)):=
 CoordinateRing (lWp D)
abbrev lQ8(k:Type) [Field k]:=FractionRing (Polynomial k)
def lXI(k:Type)[Field k]:lP1 k →+* MvPolynomial (Fin 2) (lQ8 k):=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap k (lQ8 k)))
  (fun i=>i.elim
   (MvPolynomial.C (algebraMap (Polynomial k) (lQ8 k) Polynomial.X)) MvPolynomial.X)
abbrev lQ7{k:Type} [Field k] (D:Ideal (lP1 k)):=
 CoordinateRing (D.map (lXI k))
end
end lQs
end
section
set_option backward.isDefEq.respectTransparency false
namespace lQs
noncomputable section
open a6C dHs lEQ lNu
open MvPolynomial
private def lWe:Seeds →+* lP1 SeedField:=
 (MvPolynomial.rename (Option.some:Fin 2→Option (Fin 2))).toRingHom.comp
  (MvPolynomial.map (algebraMap FX SeedField))
private abbrev lW3:lP1 SeedField:=
 MvPolynomial.C (dIt 1)-MvPolynomial.C (dIt 0)*MvPolynomial.X none
private abbrev lW2:lP1 SeedField:=MvPolynomial.X none
private theorem lW1(q:Equation):
  lTF (dLk (toRoot q))=q.eval₂ lWe lW3:=by
 have hseed:(lTF.comp dLk).comp dLl=lWe:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[lTF,dLk,dLl,lWe,RingHom.comp_apply]
  · intro i
    fin_cases i<;>simp[lTF,dLk,dLl,lWe,RingHom.comp_apply]
 change (lTF.comp dLk) (q.eval₂ dLl (MvPolynomial.X 2))=_
 rw[Polynomial.hom_eval₂,hseed]
 simp[lTF,dLk,RingHom.comp_apply]
private abbrev Bidegree(b u:ℕ):=MvPolynomial.restrictBidegree (Fin 2) SeedField b u
private theorem lPY(x:SeedField){b u:ℕ}:MvPolynomial.C x∈Bidegree b u:=by
 rw[mem_restrictBidegree_iff_weightedTotalDegree_le]
 simp
private theorem lRa(i:Option (Fin 2)):
  MvPolynomial.X i∈Bidegree (i.elim 1 fun _=>0) (i.elim 0 fun _=>1):=by
 rw[mem_restrictBidegree]
 intro m hm
 rw[support_X,Finset.mem_singleton] at hm
 subst m
 cases i<;>simp[Finsupp.some_single_none,Finsupp.some_single_some]
private theorem lW4:lW3∈Bidegree 1 0:=by
 apply(Bidegree 1 0).sub_mem (lPY _)
 exact mul_mem_restrictBidegree (lPY (b:=0) (u:=0) _) (lRa none)
private theorem lVv{f:lP1 SeedField}{b u:ℕ}
  (hf:f∈Bidegree b u)(i:ℕ):f^i∈Bidegree (i*b) (i*u):=by
 induction i with
 | zero=>simpa only[pow_zero,Nat.zero_mul, ←MvPolynomial.C_1] using
   (lPY (b:=0) (u:=0) 1)
 | succ i ih=>
  rw[pow_succ,Nat.succ_mul,Nat.succ_mul]
  exact mul_mem_restrictBidegree ih hf
private theorem lWf(a:Seeds):lWe a∈Bidegree 0 a.totalDegree:=by
 rw[mem_restrictBidegree_iff_weightedTotalDegree_le]
 unfold lWe
 rw[RingHom.comp_apply]
 let q:=MvPolynomial.map (algebraMap FX SeedField) a
 change weightedTotalDegree _ (MvPolynomial.rename Option.some q)≤0 ∧
  weightedTotalDegree _ (MvPolynomial.rename Option.some q)≤a.totalDegree
 rw[weightedTotalDegree_rename_of_injective (Option.some_injective (Fin 2)),
  weightedTotalDegree_rename_of_injective (Option.some_injective (Fin 2))]
 constructor
 · change weightedTotalDegree (0:Fin 2→ℕ) (MvPolynomial.map (algebraMap FX SeedField) a)≤0
   simp[weightedTotalDegree,Finsupp.weight_apply,Finsupp.sum]
 · change weightedTotalDegree (1:Fin 2→ℕ) (MvPolynomial.map (algebraMap FX SeedField) a)≤_
   rw[weightedTotalDegree_one]
   exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
theorem lW5{P:Jet}{s:Shape}(hcaps:lE5 P s):
  lTF (toJet P)∈MvPolynomial.restrictBidegree (Fin 2) SeedField s.B s.U:=by
 classical
 change lTF (P.eval₂ (dLk.comp toRoot) (MvPolynomial.X 3))∈_
 have hV:lTF (MvPolynomial.X 3)=lW2:=by simp[lTF]
 rw[Polynomial.hom_eval₂,hV,Polynomial.eval₂_eq_sum]
 apply(Bidegree s.B s.U).sum_mem
 intro j _
 simp only[RingHom.comp_apply,lW1,Polynomial.eval₂_eq_sum,Polynomial.sum,Finset.sum_mul]
 apply(Bidegree s.B s.U).sum_mem
 intro i hi
 let a:=(P.coeff j).coeff i
 obtain⟨hB,_,hU⟩:=hcaps j i (Polynomial.mem_support_iff.mp hi)
 have hterm:=mul_mem_restrictBidegree
  (mul_mem_restrictBidegree (lWf a) (lVv lW4 i))
  (lVv (lRa none) j)
 have hsmall:lWe a*lW3^i*lW2^j∈Bidegree (i+j) a.totalDegree:=by
  simpa using hterm
 exact mem_restrictBidegree_mono hsmall hB hU
theorem lRb{I:Ideal dJB}(hI:Active I):
  ¬ IsAlgebraic FX (lRh I 2):=by
 apply transcendental_iff_injective.mpr
 have h:(Polynomial.aeval (lRh I 2):Polynomial FX →ₐ[FX] CoordinateRing I).toRingHom =
   (Ideal.Quotient.mk I).comp lFW:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp[lFW,RingHom.comp_apply]
    exact(Ideal.Quotient.mk_algebraMap (R₁:=FX) I a).symm
  · simp[lRh,lFW,RingHom.comp_apply]
 change Function.Injective
  (Polynomial.aeval (lRh I 2):Polynomial FX →ₐ[FX] CoordinateRing I).toRingHom
 rw[h]
 exact hI.lFX
private theorem lSe{k σ:Type} [Field k]
  (Q:Ideal (MvPolynomial σ k))[Q.IsPrime]
  (halg:∀i,IsAlgebraic k (Ideal.Quotient.mk Q (MvPolynomial.X i))):
  ringKrullDim (CoordinateRing Q)=0:=by
 let x (i:σ):CoordinateRing Q:=Ideal.Quotient.mk Q (MvPolynomial.X i)
 have heq:MvPolynomial.aeval x=Ideal.Quotient.mkₐ k Q:=by
  apply MvPolynomial.algHom_ext
  intro i
  exact MvPolynomial.aeval_X x i
 have htop:Algebra.adjoin k (Set.range x)= ⊤ := by
  rw[Algebra.adjoin_range_eq_range_aeval k x,heq,AlgHom.range_eq_top]
  exact Ideal.Quotient.mk_surjective
 have hi:Algebra.IsAlgebraic k (CoordinateRing Q):=by
  apply Algebra.isAlgebraic_iff.mpr
  rw[←htop,Algebra.isAlgebraic_adjoin_iff]
  rintro _ ⟨i,rfl⟩
  exact halg i
 exact ringKrullDim_eq_zero_of_isField
  (isField_of_isIntegral_of_isField' (S:=CoordinateRing Q) (Field.toIsField k))
theorem lRX{Q:Ideal dJB} [Q.IsPrime]
  (hdim:ringKrullDim (CoordinateRing Q)=1)(hseed:lNr Q):
  ¬ IsAlgebraic FX (lRh Q 2)∨ ¬ IsAlgebraic FX (lRh Q 3):=by
 by_contra! h
 have halg (i:Fin 4):IsAlgebraic FX (lRh Q i):=by
  fin_cases i
  · exact hseed 0
  · exact hseed 1
  · exact h.1
  · exact h.2
 have hzero:ringKrullDim (CoordinateRing Q)=0:=lSe Q halg
 exact one_ne_zero (hdim.symm.trans hzero)
theorem lRv{k R ι:Type} [Field k][CommRing R][Algebra k R][Fintype ι]
  (C:Ideal R)[Module.Finite k (R ⧸ C)](M:ι→Ideal R)(hM:∀i,(M i).IsMaximal)
  (hCM:∀i,C≤M i)(hDistinct:Function.Injective M):
  Fintype.card ι≤Module.finrank k (R ⧸ C):=by
 let project:R ⧸ C →ₗ[k] ((i:ι)→R ⧸ M i):=
  LinearMap.pi fun i=>(Ideal.Quotient.factorₐ k (hCM i)).toLinearMap
 have hpair:Pairwise (fun i j=>IsCoprime (M i) (M j)):=fun i j hij=>
  Ideal.isCoprime_iff_sup_eq.mpr ((hM i).coprime_of_ne (hM j) (fun h=>hij (hDistinct h)))
 have hsurj:Function.Surjective project:=by
  intro d
  obtain⟨r,hr⟩:=Ideal.pi_quotient_surjective hpair d
  exact⟨Ideal.Quotient.mk C r,funext hr⟩
 let _:=Module.Finite.of_surjective project hsurj
 let includeScalars:(ι→k) →ₗ[k] ((i:ι)→R ⧸ M i):=
  LinearMap.pi fun i=>(Algebra.linearMap k (R ⧸ M i)).comp (LinearMap.proj i)
 have hinj:Function.Injective includeScalars:=by
  intro a b hab
  funext i
  have:Nontrivial (R ⧸ M i):=Ideal.Quotient.nontrivial_iff.mpr (hM i).ne_top
  exact(algebraMap k (R ⧸ M i)).injective (congrFun hab i)
 have hle:=(LinearMap.finrank_le_finrank_of_injective hinj).trans
  (LinearMap.finrank_le_finrank_of_surjective hsurj)
 simpa only[Module.finrank_fintype_fun_eq_card] using hle
end
end lQs
end
section
set_option autoImplicit false
section
namespace lQk
open dHs lEQ lQj
open scoped Polynomial RatFunc TensorProduct
noncomputable section
attribute [local instance] Polynomial.algebra
abbrev dHq(k A:Type) [Field k] [CommRing A] [Algebra k A] (x:A):=
 letI:Algebra (Polynomial k) A:=(Polynomial.aeval x:(Polynomial k) →ₐ[k] A).toRingHom.toAlgebra
 RatFunc k ⊗[(Polynomial k)] A
abbrev lQV(k A:Type) [Field k] [CommRing A] [Algebra k A]:=
 RatFunc k ⊗[k] A
abbrev lQ3(I:Ideal dJB):=lQV SeedField (dJM I)
def lV4(k A:Type)[Field k][CommRing A][Algebra k A](y v:A):
  lQV k A:=
 (1 ⊗ₜ[k] y)+(RatFunc.X ⊗ₜ[k] v)
abbrev lTo(I:Ideal dJB):lQ3 I:=
 lV4 SeedField (dJM I) (lWk I 2) (lWk I 3)
open Algebra.TensorProduct in
def lVY(k A E:Type)[Field k][CommRing A][Algebra k A]
  [Field E][Algebra k E][Algebra A E][IsScalarTower k A E]:
  lQV k A →ₐ[RatFunc k] RatFunc E:=
 lift (Algebra.ofId _ _) (IsScalarTower.toAlgHom k A _) fun _ _=>Commute.all _ _
theorem lV0(k A E:Type)[Field k][CommRing A][Algebra k A]
  [Field E][Algebra k E][Algebra A E][IsScalarTower k A E](r:RatFunc k)(a:A):
  lVY k A E (r ⊗ₜ[k] a) =
   algebraMap (RatFunc k) (RatFunc E) r*RatFunc.C (algebraMap A E a):=by
 simp only[lVY,Algebra.TensorProduct.lift_tmul,Algebra.ofId_apply,
  IsScalarTower.toAlgHom_apply,IsScalarTower.algebraMap_apply A E (RatFunc E),
  RatFunc.algebraMap_eq_C]
theorem lV3(k E:Type)[Field k][Field E][Algebra k E]:
  algebraMap (RatFunc k) (RatFunc E) RatFunc.X=RatFunc.X:=by
 change IsFractionRing.lift (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc E))
  (algebraMap (Polynomial k) (RatFunc k) Polynomial.X)=_
 rw[IsFractionRing.lift_algebraMap]
 change algebraMap (Polynomial E) (RatFunc E) (Polynomial.map (algebraMap k E) Polynomial.X)=_
 rw[Polynomial.map_X,RatFunc.algebraMap_X]
end
end lQk
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 8
namespace lQk
open scoped Polynomial RatFunc TensorProduct nonZeroDivisors
open IsScalarTower
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra
attribute [local instance] Algebra.TensorProduct.rightAlgebra
private abbrev lQJ(R:Type)[CommRing R]:=MvPolynomial Unit R
private local instance (priority:=high) lUu (R:Type)[CommRing R][IsDomain R]:
  Algebra (lQJ R) (RatFunc R):=
 Algebra.compHom _ (MvPolynomial.uniqueAlgEquiv R Unit).toRingEquiv.toRingHom
private local instance (priority:=high) (R:Type)[CommRing R][IsDomain R]:
  SMul (lQJ R) (RatFunc R):=(lUu R).toSMul
private theorem lUv(R:Type)[CommRing R][IsDomain R](a:R):
  algebraMap (lQJ R) (RatFunc R) (MvPolynomial.C a)=RatFunc.C a:=by
 change algebraMap (Polynomial R) (RatFunc R) (MvPolynomial.uniqueAlgEquiv R Unit (MvPolynomial.C a))=_
 simp[MvPolynomial.uniqueAlgEquiv_apply]
private theorem lUw(R:Type)[CommRing R][IsDomain R]:
  algebraMap (lQJ R) (RatFunc R) (MvPolynomial.X ())=RatFunc.X:=by
 change algebraMap (Polynomial R) (RatFunc R) (MvPolynomial.uniqueAlgEquiv R Unit (MvPolynomial.X ()))=_
 simp[MvPolynomial.uniqueAlgEquiv_apply]
private local instance (R:Type)[CommRing R][IsDomain R]:
  IsScalarTower R (lQJ R) (RatFunc R):=
 IsScalarTower.of_algebraMap_eq fun a=>(lUv R a).symm
private local instance (R:Type)[CommRing R][IsDomain R]:IsFractionRing (lQJ R) (RatFunc R):=
 IsFractionRing.of_ringEquiv_left (MvPolynomial.uniqueAlgEquiv R Unit).toRingEquiv fun _=>rfl
private theorem lSI(A E:Type)[CommRing A][IsDomain A]
  [Field E][Algebra A E][IsFractionRing A E]:
  let:Algebra (lQJ A) (RatFunc E):=Algebra.compHom _ (algebraMap (lQJ A) (lQJ E))
  IsFractionRing (lQJ A) (RatFunc E):=by
 let P:=lQJ A
 let Q:=lQJ E
 let M:Submonoid P:=(nonZeroDivisors A).map MvPolynomial.C
 let:IsLocalization M Q:=inferInstance
 let:Algebra P (RatFunc E):=Algebra.compHom _ (algebraMap P Q)
 let:=IsScalarTower.of_algebraMap_eq' (R:=P) (S:=Q) (A:=RatFunc E) rfl
 have hinj:Function.Injective (algebraMap P Q):=
  MvPolynomial.map_injective _ (IsFractionRing.injective A E)
 have hm:Q⁰.comap (algebraMap P Q)=P⁰:=by
  ext x
  simp only[Submonoid.mem_comap,mem_nonZeroDivisors_iff_ne_zero,map_ne_zero_iff _ hinj]
 change IsLocalization P⁰ (RatFunc E)
 rw[←hm]
 exact IsLocalization.localization_localization_isLocalization_of_has_all_units M Q⁰ (RatFunc E)
  (fun _ hu=>hu.mem_nonZeroDivisors)
theorem lV1(k A E:Type)[Field k][CommRing A][IsDomain A]
  [Algebra k A][Field E][Algebra A E][Algebra k E][IsScalarTower k A E][IsFractionRing A E]
  (f:lQV k A →ₐ[RatFunc k] RatFunc E)
  (hf:∀a:A,f (1 ⊗ₜ[k] a)=RatFunc.C (algebraMap A E a)):
  let:Algebra (lQV k A) (RatFunc E):=f.toRingHom.toAlgebra
  IsFractionRing (lQV k A) (RatFunc E):=by
 let S:=lQV k A
 let N:=RatFunc E
 let P:=lQJ A
 let R:=lQJ k
 let B:=RatFunc k
 let:Algebra A S:=Algebra.TensorProduct.rightAlgebra
 let:IsScalarTower k A S:=Algebra.TensorProduct.right_isScalarTower
 let toS:P →ₐ[A] S:=MvPolynomial.aeval fun _=>algebraMap B S RatFunc.X
 let:Algebra P S:=toS.toRingHom.toAlgebra
 let:IsScalarTower A P S:= .of_algebraMap_eq fun a=>(toS.commutes a).symm
 let:Algebra R S:=Algebra.compHom S (algebraMap R B)
 let:=IsScalarTower.of_algebraMap_eq' (R:=R) (S:=B) (A:=S) rfl
 let:IsScalarTower k P S:=IsScalarTower.of_algebraMap_eq fun c=>by
  rw[algebraMap_apply k A S,algebraMap_apply k A P,algebraMap_apply A P S]
 let:=IsScalarTower.of_algebraMap_eq' (R:=R) (S:=P) (A:=S) <| by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw[RingHom.comp_apply,MvPolynomial.algebraMap_def,MvPolynomial.map_C]
    change algebraMap B S (algebraMap R B (MvPolynomial.C c)) =
     toS (MvPolynomial.C (algebraMap k A c))
    rw[lUv, ←RatFunc.algebraMap_eq_C, ←algebraMap_apply k B S]
    change algebraMap k S c=toS (algebraMap A P (algebraMap k A c))
    rw[toS.commutes, ←algebraMap_apply k A S]
  · intro i
    cases i
    rw[RingHom.comp_apply,MvPolynomial.algebraMap_def,MvPolynomial.map_X]
    change algebraMap B S (algebraMap R B (MvPolynomial.X ()))=toS (MvPolynomial.X ())
    rw[lUw,show toS (MvPolynomial.X ())=_ from MvPolynomial.aeval_X _ _]
 let:Algebra.IsPushout R P B S:=
  ((Algebra.IsPushout.comp_iff (T:=B) k R A P).mp inferInstance).symm
 let M:=Algebra.algebraMapSubmonoid P (nonZeroDivisors R)
 let:IsLocalization M S:=
  (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) B).mpr inferInstance
 let:Algebra S N:=f.toRingHom.toAlgebra
 let:Algebra P N:=Algebra.compHom N (algebraMap P (lQJ E))
 let:IsFractionRing P N:=lSI A E
 let:=IsScalarTower.of_algebraMap_eq' (R:=P) (S:=S) (A:=N) <| by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply]
    change algebraMap (lQJ E) N (MvPolynomial.map (algebraMap A E) (MvPolynomial.C a)) =
     f (toS (MvPolynomial.C a))
    rw[MvPolynomial.map_C]
    change algebraMap (lQJ E) N (MvPolynomial.C (algebraMap A E a))=f (toS (MvPolynomial.C a))
    rw[lUv,show toS (MvPolynomial.C a)=1 ⊗ₜ[k] a from toS.commutes a,hf]
  · intro i
    cases i
    simp only[RingHom.comp_apply]
    change algebraMap (lQJ E) N (MvPolynomial.map (algebraMap A E) (MvPolynomial.X ())) =
     f (toS (MvPolynomial.X ()))
    rw[MvPolynomial.map_X]
    change algebraMap (lQJ E) N (MvPolynomial.X ())=f (toS (MvPolynomial.X ()))
    rw[lUw,show toS (MvPolynomial.X ())=_ from MvPolynomial.aeval_X _ _,f.commutes,
     lV3]
 exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M S N
end
end lQk
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace lQs
noncomputable section
open K1 a6C dHs lEQ lNu
def c1:Prop:=
 ∀(I:Ideal dJB) (d:ℕ),I.IsPrime →
  ringKrullDim (CoordinateRing I)=((d+1:ℕ):WithBot ℕ∞) →
  (¬ IsAlgebraic FX (lRh I 2)∨ ¬ IsAlgebraic FX (lRh I 3)) →
  (lTE I).IsPrime ∧
  ringKrullDim (lQc I)=(d:WithBot ℕ∞) ∧
  (lTE I).comap lTF=I
def c2:Prop:=
 ∀(I:Ideal dJB),Module.Finite lE7 (lEZ I) →
  Module.Finite (lQD SeedField) (lQZ (lTE I)) ∧
  Module.finrank (lQD SeedField) (lQZ (lTE I))≤lF2 I 2
def c3:Prop:=
 ∀(I:Ideal dJB),Module.Finite SeedField (lEY I) →
  Module.Finite (lQ8 SeedField) (lQ7 (lTE I)) ∧
  Module.finrank (lQ8 SeedField) (lQ7 (lTE I))≤lF2 I 3
def c4:Prop:=
 ∀(k:Type) [Field k] (q:ℕ) [CharP k q] (D:Ideal (lP1 k)) (f:lP1 k) (u b:ℕ),
  D.IsPrime→ ringKrullDim (CoordinateRing D)=1→f∉D →
  f∈MvPolynomial.restrictBidegree (Fin 2) k b u →
  Module.Finite (lQD k) (lQZ D)→Module.Finite (lQ8 k) (lQ7 D) →
  Module.finrank (lQD k) (lQZ D)<q →
  Module.finrank (lQ8 k) (lQ7 D)<q →
  Module.Finite k (CoordinateRing (D⊔Ideal.span {f})) ∧
  Module.finrank k (CoordinateRing (D⊔Ideal.span {f})) ≤
   u*Module.finrank (lQD k) (lQZ D) +
   b*Module.finrank (lQ8 k) (lQ7 D)
theorem dIQ(h1:c1)(h2:c2)(h3:c3)(h4:c4):lNu.c4:=by
 classical
 intro s I P _ hI hcaps hP
 obtain⟨hprime,hdim,hcomap⟩:=h1 I 1 hI.prime hI.dimension (Or.inl (lRb hI))
 let f:=lTF (toJet P)
 let C:=lTE I⊔Ideal.span {f}
 have hf:f∉lTE I:=by
  intro h
  apply hP
  rw[←hcomap]
  exact h
 obtain⟨hseedFinite,hseed⟩:=h2 I hI.lFR
 obtain⟨hvFinite,hv⟩:=h3 I hI.lFE
 have:CharP SeedField p:=charP_of_injective_ringHom
  ((algebraMap FX SeedField).comp dLt).injective p
 obtain⟨hfinite,hlength⟩:=h4 SeedField p (lTE I) f s.U s.B hprime hdim hf
  (lW5 hcaps) hseedFinite hvFinite
  (hseed.trans_lt hI.lFS) (hv.trans_lt hI.lFF)
 have:Module.Finite SeedField (CoordinateRing C):=hfinite
 let S:=lNw I P
 let M (Q:S):=lTE Q.val
 have hmem (Q:S):Q.val∈lNx I P∧lNr Q.val:=
  Finset.mem_filter.mp Q.property
 have hgeom (Q:S):(M Q).IsPrime ∧
   ringKrullDim (CoordinateRing (M Q))=0∧(M Q).comap lTF=Q.val:=by
  obtain⟨hp,hd⟩:=lR2 hI hP (hmem Q).1
  have:Q.val.IsPrime:=hp
  exact h1 Q.val 0 hp hd (lRX hd (hmem Q).2)
 have hmax (Q:S):(M Q).IsMaximal:=by
  obtain⟨hp,hd,_⟩:=hgeom Q
  have:(M Q).IsPrime:=hp
  have:Ring.KrullDimLE 0 (CoordinateRing (M Q)):=
   Ring.krullDimLE_iff.mpr (by rw[hd,Nat.cast_zero])
  exact Ideal.Quotient.maximal_of_isField _ Ring.KrullDimLE.isField_of_isDomain
 have hle (Q:S):C≤M Q:=by
  have hmin:(I⊔Ideal.span {toJet P}).IsMinimalPrime Q.val:=
   Ideal.mem_minimalPrimesFinset.mp (hmem Q).1
  apply sup_le
  · exact Ideal.map_mono (le_sup_left.trans hmin.le)
  · have hPQ:toJet P∈Q.val:=hmin.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    exact(Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem lTF hPQ)
 have hinj:Function.Injective M:=by
  intro Q R h
  apply Subtype.ext
  exact(hgeom Q).2.2.symm.trans
   ((congrArg (Ideal.comap lTF) h).trans (hgeom R).2.2)
 calc
  S.card=Fintype.card S:=(Fintype.card_coe S).symm
  _≤Module.finrank SeedField (CoordinateRing C):=lRv C M hmax hle hinj
  _≤ s.U*Module.finrank (lQD SeedField) (lQZ (lTE I)) +
    s.B*Module.finrank (lQ8 SeedField) (lQ7 (lTE I)):=hlength
  _≤ s.U*lF2 I 2+s.B*lF2 I 3:=
   Nat.add_le_add (Nat.mul_le_mul_left _ hseed) (Nat.mul_le_mul_left _ hv)
  _=dot (weight s 2) (lF2 I):=by
   simp[dot,weight,Fin.sum_univ_four]
end
end lQs
end
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
section
namespace lQk
open lQj Polynomial
open scoped Polynomial TensorProduct nonZeroDivisors
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section
private theorem lSM
  (k E:Type)[Field k][Field E][Algebra k E](x:E):
  let:Algebra (Polynomial k) E:=(aeval x:(Polynomial k) →ₐ[k] E).toRingHom.toAlgebra
  lSL k E x=Module.finrank (Polynomial k) E:=by
 classical
 let:Algebra (Polynomial k) E:=(aeval x:(Polynomial k) →ₐ[k] E).toRingHom.toAlgebra
 by_cases hx:Transcendental k x
 · rw[lSL,ite_eq_left hx]
   let B:=Algebra.adjoin k ({x}:Set E)
   let F:=IntermediateField.adjoin k ({x}:Set E)
   calc
    Module.finrank F E=Module.finrank B E:=IsFractionRing.finrank_right_eq B F E
    _=Module.finrank (Polynomial k) E:=by
     symm
     refine Algebra.finrank_eq_of_equiv_equiv
      (Polynomial.algEquivOfTranscendental k x hx).toRingEquiv (RingEquiv.refl E) ?_
     apply RingHom.ext
     intro p
     change ((Polynomial.algEquivOfTranscendental k x hx) p:E)=aeval x p
     simp
 · rw[lSL,ite_eq_right hx]
   obtain⟨p,hp,hpx⟩:=not_not.mp hx
   have hz:Module.rank (Polynomial k) E=0:=rank_eq_zero_iff.mpr fun z=>
    ⟨p,hp,by change aeval x p*z=0;rw[hpx,zero_mul]⟩
   simp[Module.finrank,hz]
theorem lSO
  (k A E:Type)[Field k][CommRing A][Algebra k A][Field E]
  [Algebra A E][Algebra k E][IsScalarTower k A E][IsFractionRing A E](x:A):
  lSL k E (algebraMap A E x)=Module.finrank (RatFunc k) (dHq k A x):=by
 let:Algebra (Polynomial k) A:=(aeval x:(Polynomial k) →ₐ[k] A).toRingHom.toAlgebra
 let:Algebra (Polynomial k) E:=(aeval (algebraMap A E x):(Polynomial k) →ₐ[k] E).toRingHom.toAlgebra
 let:IsScalarTower (Polynomial k) A E:=IsScalarTower.of_algebraMap_eq fun p=>
  aeval_algebraMap_apply E x p
 let G:=dHq k A x
 let:Algebra A G:=Algebra.TensorProduct.rightAlgebra
 calc
  lSL k E (algebraMap A E x)=Module.finrank (Polynomial k) E:=
   lSM k E _
  _=Module.finrank (Polynomial k) A:=(IsFractionRing.finrank_left_eq (Polynomial k) A E).symm
  _=Module.finrank (Polynomial k) G:=
   (IsLocalizedModule.finrank_eq (Polynomial k)⁰ (IsScalarTower.toAlgHom (Polynomial k) A G).toLinearMap le_rfl).symm
  _=Module.finrank (RatFunc k) G:=(IsFractionRing.finrank_right_eq (Polynomial k) (RatFunc k) G).symm
end
end lQk
end
section
set_option maxHeartbeats 1200000
namespace lQk
open dHs lEQ lQj
open scoped Polynomial RatFunc TensorProduct
noncomputable section
attribute [local instance] Polynomial.algebra
def c1:Prop:=
 ∀I:Ideal dJB,
  Module.finrank (RatFunc SeedField) (dHq SeedField (dJM I) (lWk I 1)) =
   Module.finrank SeedField (lE1 I)
def c2:Prop:=
 ∀I:Ideal dJB,
  Module.finrank (RatFunc (RatFunc SeedField))
   (lQV (RatFunc SeedField)
    (dHq SeedField (dJM I) (lWk I 2))) =
   Module.finrank lE7 (lE0 I)
def c3:Prop:=
 ∀I:Ideal dJB,
  Module.finrank (RatFunc (RatFunc SeedField))
   (dHq (RatFunc SeedField) (lQ3 I) (lTo I)) =
   Module.finrank lE7 (lEZ I)
private theorem lVZ(k A E:Type)[Field k][CommRing A][Algebra k A]
  [Field E][Algebra k E][Algebra A E][IsScalarTower k A E](y v:A):
  lVY k A E (lV4 k A y v) =
   RatFunc.C (algebraMap A E y)+RatFunc.X*RatFunc.C (algebraMap A E v):=by
 simp only[lV4,map_add,lV0,lV3,
  map_one,one_mul]
private theorem lSP(k A E:Type)[Field k][CommRing A][IsDomain A]
  [Algebra k A][Field E][Algebra k E][Algebra A E][IsScalarTower k A E]
  [IsFractionRing A E](y v:A):
  lSL (RatFunc k) (RatFunc E)
   (RatFunc.C (algebraMap A E y)+RatFunc.X*RatFunc.C (algebraMap A E v)) =
  Module.finrank (RatFunc (RatFunc k))
   (dHq (RatFunc k) (lQV k A) (lV4 k A y v)):=by
 let:Algebra (lQV k A) (RatFunc E):=
  (lVY k A E).toRingHom.toAlgebra
 let:=IsScalarTower.of_algHom (lVY k A E)
 let:IsFractionRing (lQV k A) (RatFunc E):=
  lV1 k A E (lVY k A E) (fun a=>by
   simp only[lV0,map_one,one_mul])
 have h:=lSO (RatFunc k) (lQV k A) (RatFunc E) (lV4 k A y v)
 change lSL (RatFunc k) (RatFunc E)
  (lVY k A E (lV4 k A y v))=_ at h
 rwa[lVZ] at h
private theorem lV2(k A:Type)[Field k][CommRing A][Algebra k A]:
  Module.finrank (RatFunc k) (lQV k A)=Module.finrank k A:=
 Module.finrank_baseChange
theorem dIQ(h1:c1)(h2:c2)(h3:c3):
  lQj.c2:=by
 intro I _ _
 let A:=dJM I
 let E:=FractionRing A
 refine⟨?_, ?_, ?_⟩
 · exact(lSO SeedField A E (lWk I 1)).trans (h1 I)
 · exact(lSO SeedField A E (lWk I 2)).trans
    ((lV2 (RatFunc SeedField)
     (dHq SeedField A (lWk I 2))).symm.trans (h2 I))
 · exact(lSP SeedField A E (lWk I 2) (lWk I 3)).trans (h3 I)
end
end lQk
end
section
namespace lQv
noncomputable section
open dHs lQs
open scoped TensorProduct WithZero
abbrev dJ1(k:Type) [Field k]:=FractionRing (Polynomial k)
def lXb(k:Type)[Field k]:lP1 k →+* lP1 (dJ1 k):=
 MvPolynomial.map (algebraMap k (dJ1 k))
def lXa{k:Type} [Field k](D:Ideal (lP1 k)):
  Ideal (lP1 (dJ1 k)):=
 D.map (lXb k)
abbrev lQ4{k:Type} [Field k] (D:Ideal (lP1 k)):=
 CoordinateRing (lXa D)
abbrev lPZ{k:Type} [Field k] (D:Ideal (lP1 k)):=
 FractionRing (lQ4 D)
def lSi{k:Type} [Field k](D:Ideal (lP1 k))(f:lP1 k):
  lQ4 D:=
 Ideal.Quotient.mk (lXa D) (lXb k f)
def lSw{k:Type} [Field k](D:Ideal (lP1 k)):
  lP1 k →+* lPZ D:=
 (algebraMap (lQ4 D) (lPZ D)).comp
  ((Ideal.Quotient.mk (lXa D)).comp (lXb k))
def lSv{k:Type} [Field k](D:Ideal (lP1 k))(i:Option (Fin 2)):
  lPZ D:=
 lSw D (MvPolynomial.X i)
def lSQ(k:Type)[Field k]:dJ1 k:=
 algebraMap (Polynomial k) (dJ1 k) Polynomial.X
def lWu{k:Type} [Field k](D:Ideal (lP1 k)):lPZ D:=
 let line:lP1 (dJ1 k):=
  MvPolynomial.X (some 0)+MvPolynomial.C (lSQ k)*MvPolynomial.X (some 1)
 algebraMap (lQ4 D) (lPZ D) (Ideal.Quotient.mk (lXa D) line)
def lQ2(F K:Type)[Field F][Field K][Algebra F K](x:K):Prop:=
 Transcendental F x ∧
  Module.Finite (IntermediateField.adjoin F {x}) K ∧
  Algebra.IsSeparable (IntermediateField.adjoin F {x}) K
def lQU(F K:Type)[Field F][Field K][Algebra F K](x:K)(n:ℕ):Prop:=
 IsAlgebraic F x∨(Transcendental F x∧Module.Finite (IntermediateField.adjoin F {x}) K ∧
  Module.finrank (IntermediateField.adjoin F {x}) K≤n)
structure Place(F K:Type) [Field F] [Field K] [Algebra F K] where
 val:Valuation K ℤᵐ⁰
 surj:Function.Surjective val
 trivial:∀c:F,c≠0→val (algebraMap F K c)=1
variable{F K:Type} [Field F][Field K][Algebra F K]
instance (w:Place F K):Algebra F w.val.valuationSubring:=
 ((algebraMap F K).codRestrict w.val.valuationSubring.toSubring fun c=>by
  change (algebraMap F K) c∈w.val.valuationSubring
  rw[Valuation.mem_valuationSubring_iff]
  by_cases hc:c=0
  · simp[hc]
  · rw[w.trivial c hc]).toAlgebra
def residueDegree(w:Place F K):ℕ:=
 Module.finrank F (IsLocalRing.ResidueField w.val.valuationSubring)
def lVn(w:Place F K)(x:K):ℕ:=(WithZero.log (w.val x)).toNat
def boN(w:Place F K)(x:K):ℕ:=(-WithZero.log (w.val x)).toNat
def lVk(S:Finset (Place F K))(x:K):ℕ:=
 ∑w∈S,residueDegree w*lVn w x
def lXM(S:Finset (Place F K))(x:K):ℕ:=
 ∑w∈S,residueDegree w*boN w x
end
end lQv
end
section
namespace lQm
open a6C dHs lEQ MvPolynomial
open scoped nonZeroDivisors
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev One(A:Type)[CommRing A]:=MvPolynomial Unit A
private local instance lWQ (A:Type)[CommRing A][IsDomain A]:
  Algebra (One A) (RatFunc A):=
 Algebra.compHom _ (uniqueAlgEquiv A Unit).toRingEquiv.toRingHom
private local instance lWR (A:Type)[CommRing A][IsDomain A]:
  IsFractionRing (One A) (RatFunc A):=
 IsFractionRing.of_ringEquiv_left (uniqueAlgEquiv A Unit).toRingEquiv fun _=>rfl
private theorem lWS(A:Type)[CommRing A][IsDomain A](a:A):
  algebraMap (One A) (RatFunc A) (C a)=RatFunc.C a:=by
 change algebraMap (Polynomial A) (RatFunc A) (uniqueAlgEquiv A Unit (C a))=_
 simp[uniqueAlgEquiv_apply]
private theorem lWT(A:Type)[CommRing A][IsDomain A]:
  algebraMap (One A) (RatFunc A) (MvPolynomial.X ())=RatFunc.X:=by
 change algebraMap (Polynomial A) (RatFunc A) (uniqueAlgEquiv A Unit (MvPolynomial.X ()))=_
 simp[uniqueAlgEquiv_apply]
private abbrev lSg(A E:Type)[CommRing A][Field E][Algebra A E]:
  Algebra (One A) (RatFunc E):=
 Algebra.compHom _ (algebraMap (One A) (One E))
private theorem lSj(A E:Type)[CommRing A][IsDomain A]
  [Field E][Algebra A E][IsFractionRing A E]:
  letI:=lSg A E
  IsFractionRing (One A) (RatFunc E):=by
 let P:=One A
 let Q:=One E
 let M:Submonoid P:=A⁰.map MvPolynomial.C
 let:IsLocalization M Q:=inferInstance
 let:Algebra P (RatFunc E):=lSg A E
 let:=IsScalarTower.of_algebraMap_eq' (R:=P) (S:=Q) (A:=RatFunc E) rfl
 have hinj:Function.Injective (algebraMap P Q):=
  MvPolynomial.map_injective _ (IsFractionRing.injective A E)
 have hm:Q⁰.comap (algebraMap P Q)=P⁰:=by
  ext x
  simp only[Submonoid.mem_comap,mem_nonZeroDivisors_iff_ne_zero,map_ne_zero_iff _ hinj]
 change IsLocalization P⁰ (RatFunc E)
 rw[←hm]
 exact IsLocalization.localization_localization_isLocalization_of_has_all_units M Q⁰ (RatFunc E)
  (fun _ hu=>hu.mem_nonZeroDivisors)
private theorem lSl(A E:Type)[CommRing A][Field E][Algebra A E](a:A):
  letI:=lSg A E
  algebraMap (One A) (RatFunc E) (C a)=RatFunc.C (algebraMap A E a):=by
 change algebraMap (One E) (RatFunc E) (MvPolynomial.map (algebraMap A E) (C a))=_
 rw[map_C,lWS]
private theorem lSm(A E:Type)[CommRing A][Field E][Algebra A E]:
  letI:=lSg A E
  algebraMap (One A) (RatFunc E) (MvPolynomial.X ())=RatFunc.X:=by
 change algebraMap (One E) (RatFunc E) (MvPolynomial.map (algebraMap A E) (MvPolynomial.X ()))=_
 rw[map_X,lWT]
private abbrev Parameters:=MvPolynomial (Fin 4) FX
private abbrev lQH:=One (One Seeds)
private abbrev dJ1:=RatFunc SeedField
private abbrev lP5:=RatFunc dJ1
private local instance lSY:Algebra (One Seeds) dJ1:=lSg Seeds SeedField
private local instance lSZ:IsFractionRing (One Seeds) dJ1:=
 lSj Seeds SeedField
private local instance lUM:Algebra lQH lP5:=
 lSg (One Seeds) dJ1
private local instance lUN:IsFractionRing lQH lP5:=
 lSj (One Seeds) dJ1
private def positions:Fin 4 ≃ Unit ⊕ (Unit ⊕ Fin 2):=
 Equiv.ofBijective
  ![Sum.inr (Sum.inr 0),Sum.inr (Sum.inl ()),Sum.inr (Sum.inr 1),Sum.inl ()]
  (by decide)
private def nest:Parameters ≃+* lQH:=
 (renameEquiv FX positions).toRingEquiv.trans
  ((sumRingEquiv FX Unit (Unit ⊕ Fin 2)).trans
   (MvPolynomial.mapEquiv Unit (sumRingEquiv FX Unit (Fin 2))))
def coefficients:lP5 ≃+* lE7:=
 IsFractionRing.ringEquivOfRingEquiv nest.symm
private theorem lRS(p:Parameters):
  coefficients (algebraMap lQH lP5 (nest p)) =
   algebraMap Parameters lE7 p:=by
 rw[coefficients,IsFractionRing.ringEquivOfRingEquiv_algebraMap,RingEquiv.symm_apply_apply]
theorem lRT(i:Fin 2):
  coefficients (RatFunc.C (RatFunc.C (dIt i))) =
   lGe (![0,2] i):=by
 have h (j:Fin 2):positions (![0,2] j)=Sum.inr (Sum.inr j):=by
  fin_cases j<;>rfl
 have hn:nest (MvPolynomial.X (![0,2] i))=C (C (MvPolynomial.X i)):=by
  simp[nest,renameEquiv_apply,h,mapEquiv_apply]
 have hp:=lRS (MvPolynomial.X (![0,2] i))
 rwa[hn,lSl,lSl] at hp
theorem lRU:
  coefficients (RatFunc.C RatFunc.X)=lGe 1:=by
 have hn:nest (MvPolynomial.X 1)=C (MvPolynomial.X ()):=by
  simp[nest,renameEquiv_apply,show positions 1=Sum.inr (Sum.inl ()) from rfl,mapEquiv_apply]
 have hp:=lRS (MvPolynomial.X 1)
 rwa[hn,lSl,lSm] at hp
theorem lRO:
  coefficients RatFunc.X=lGe 3:=by
 have hn:nest (MvPolynomial.X 3)=MvPolynomial.X ():=by
  simp[nest,renameEquiv_apply,show positions 3=Sum.inl () from rfl,mapEquiv_apply]
 have hp:=lRS (MvPolynomial.X 3)
 rwa[hn,lSm] at hp
theorem lRM(x:FX):
  coefficients (RatFunc.C (RatFunc.C (algebraMap FX SeedField x))) =
   algebraMap FX lE7 x:=by
 have hn:nest (C x)=C (C (C x)):=by
  simp[nest,renameEquiv_apply,mapEquiv_apply]
 have hp:=lRS (C x)
 rwa[hn,lSl,lSl] at hp
end
end lQm
end
namespace lQv
noncomputable section
open dHs lQs
section
open scoped TensorProduct WithZero
variable{k:Type} [Field k]
variable{D:Ideal (lP1 k)}
def lW7(D:Ideal (lP1 k)):
  (dJ1 k ⊗[k] CoordinateRing D) ≃ₐ[dJ1 k] lQ4 D:=by
 let B:=dJ1 k
 let e:B ⊗[k] lP1 k ≃ₐ[B] lP1 B:=MvPolynomial.algebraTensorAlgEquiv k B
 let i:lP1 k →+* B ⊗[k] lP1 k:=
  (Algebra.TensorProduct.includeRight (A:=B) (R:=k)).toRingHom
 have he:e.toAlgHom.toRingHom.comp i=lXb k:=by
  apply RingHom.ext
  intro p
  change e (1 ⊗ₜ[k] p)=MvPolynomial.map (algebraMap k B) p
  simpa only[e,one_smul] using MvPolynomial.algebraTensorAlgEquiv_tmul k B 1 p
 refine(Algebra.TensorProduct.tensorQuotientEquiv (R:=k) B (lP1 k) B D).trans
  (Ideal.quotientEquivAlg (D.map i) _ e ?_)
 change lXa D=(D.map i).map e.toAlgHom.toRingHom
 rw[Ideal.map_map i e.toAlgHom.toRingHom,he]
 rfl
@[simp] theorem lW8 (D:Ideal (lP1 k)) (f:lP1 k):
  lW7 D (1 ⊗ₜ[k] Ideal.Quotient.mk D f)=lSi D f:=by
 unfold lW7
 rw[AlgEquiv.trans_apply,Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
 change Ideal.Quotient.mk (lXa D) (MvPolynomial.algebraTensorAlgEquiv k
  (dJ1 k) (1 ⊗ₜ[k] f))=_
 rw[MvPolynomial.algebraTensorAlgEquiv_tmul,one_smul]
 rfl
theorem lSx[IsDomain (lQ4 D)]{f:lP1 k}
  (hf:f∉D):lSw D f≠0:=by
 have hinj:Function.Injective (Algebra.TensorProduct.includeRight (R:=k)
   (A:=dJ1 k) (B:=CoordinateRing D)):=
  Algebra.TensorProduct.includeRight_injective (algebraMap k (dJ1 k)).injective
 intro hz
 have hx:lSi D f=0:=by
  apply IsFractionRing.injective (lQ4 D) (lPZ D)
  rw[map_zero]
  exact hz
 have hy:(1 ⊗ₜ[k] Ideal.Quotient.mk D f:dJ1 k ⊗[k] CoordinateRing D)=0:=
  (lW7 D).injective ((lW8 D f).trans (hx.trans (map_zero _).symm))
 exact hf (Ideal.Quotient.eq_zero_iff_mem.mp (hinj (by
  simpa only[Algebra.TensorProduct.includeRight_apply,TensorProduct.tmul_zero] using hy)))
private theorem fieldEval_eq_eval₂(f:lP1 k):
  lSw D f =
   f.eval₂ ((algebraMap (dJ1 k) (lPZ D)).comp (algebraMap k (dJ1 k)))
    (lSv D):=by
 change lSw D f=MvPolynomial.eval₂Hom _ (lSv D) f
 congr 1
 apply MvPolynomial.ringHom_ext
 · intro c
   simp only[lSw,RingHom.comp_apply,MvPolynomial.eval₂Hom_C,lXb,
    MvPolynomial.map_C]
   change algebraMap (lQ4 D) (lPZ D)
    (algebraMap (dJ1 k) (lQ4 D) (algebraMap k (dJ1 k) c))=_
   exact(IsScalarTower.algebraMap_apply (dJ1 k) (lQ4 D) (lPZ D) _).symm
 · intro i
   simp only[lSv,MvPolynomial.eval₂Hom_X']
private theorem lVp{F K:Type} [Field F][Field K][Algebra F K]
  (w:Place F K)(x:K)(n:ℕ):
  lVn w x≤n↔w.val x≤WithZero.exp (n:ℤ):=by
 by_cases h:w.val x=0
 · simp[lVn,h]
 · rw[←WithZero.log_le_iff_le_exp h]
   unfold lVn
   omega
theorem lVl{F K:Type} [Field F][Field K][Algebra F K]
  {x:K}(hx:IsAlgebraic F x)(S:Finset (Place F K)):
  lVk S x=0:=by
 have h (w:Place F K):lVn w x=0:=by
  let O:=w.val.valuationSubring
  let _:IsScalarTower F O K:=IsScalarTower.of_algebraMap_eq' rfl
  have hi:IsIntegral O x:=hx.isIntegral.tower_top
  exact Nat.eq_zero_of_le_zero <| (lVp w x 0).mpr (by
   simpa using ((Valuation.valuationSubring.integers w.val).isIntegral_iff_v_le_one.mp hi))
 simp[lVk,h]
theorem lWJ{F K:Type} [Field F][Field K][Algebra F K]
  {q:ℕ} [CharP F q]{x:K}(hx:Transcendental F x)
  [Module.Finite (IntermediateField.adjoin F {x}) K]
  (hsize:Module.finrank (IntermediateField.adjoin F {x}) K<q):
  lQ2 F K x:=by
 let E:=IntermediateField.adjoin F {x}
 let _:CharP E q:=charP_of_injective_ringHom (algebraMap F E).injective q
 refine⟨hx,inferInstance,⟨fun a=> ?_⟩⟩
 have ha:IsIntegral E a:=Algebra.IsIntegral.isIntegral a
 let p:=minpoly E a
 have hpos:0<p.natDegree:=minpoly.natDegree_pos ha
 have hlt:p.natDegree<q:=(minpoly.natDegree_le a).trans_lt hsize
 have hcast:(p.natDegree:E)≠0:=by
  intro hz
  exact(not_le_of_gt hlt) (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff E q _).mp hz))
 change p.Separable
 apply(Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible ha)).2
 intro hzero
 obtain⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero hpos.ne'
 have hcoeff:=congrArg (fun r:Polynomial E=>r.coeff n) hzero
 change p.derivative.coeff n=(0:Polynomial E).coeff n at hcoeff
 have hmonic:p.coeff p.natDegree=1:=(minpoly.monic ha).leadingCoeff
 rw[hn] at hmonic
 rw[Polynomial.coeff_derivative,Polynomial.coeff_zero, ←Nat.cast_succ,
  ←hn,hmonic,one_mul] at hcoeff
 exact hcast hcoeff
theorem lVT{F K:Type} [Field F][Field K][Algebra F K]
  {q:ℕ} [CharP F q]{x:K}{n:ℕ}(h:lQU F K x n)(hn:n<q):
  IsAlgebraic F x ∨
   (lQ2 F K x∧Module.finrank (IntermediateField.adjoin F {x}) K≤n):=by
 rcases h with halg | ⟨ht,hfinite,hrank⟩
 · exact Or.inl halg
 · let _:=hfinite
   exact Or.inr ⟨lWJ ht (hrank.trans_lt hn),hrank⟩
theorem lVS{F K:Type} [Field F][Field K][Algebra F K]
  {x:K}{n:ℕ}(S:Finset (Place F K))
  (h:IsAlgebraic F x ∨
   (lQ2 F K x∧Module.finrank (IntermediateField.adjoin F {x}) K≤n))
  (hsep:lQ2 F K x→lVk S x≤Module.finrank (IntermediateField.adjoin F {x}) K):
  lVk S x≤n:=by
 rcases h with halg | ⟨hx,hrank⟩
 · rw[lVl halg]
   exact Nat.zero_le _
 · exact(hsep hx).trans hrank
private theorem lVo(D:Ideal (lP1 k))[IsDomain (lQ4 D)]
  {f:lP1 k}{u b:ℕ}(hf:f∈MvPolynomial.restrictBidegree (Fin 2) k b u)
  (w:Place (dJ1 k) (lPZ D))
  (hw:max (lVn w (lSv D (some 0))) (lVn w (lSv D (some 1))) ≤
   lVn w (lWu D)):
  lVn w (lSw D f) ≤
   u*lVn w (lWu D)+b*lVn w (lSv D none):=by
 classical
 let U:=lVn w (lWu D)
 let B:=lVn w (lSv D none)
 have hnone:=(lVp w (lSv D none) B).mp le_rfl
 have hzero:=(lVp w (lSv D (some 0)) U).mp ((max_le_iff.mp hw).1)
 have hone:=(lVp w (lSv D (some 1)) U).mp ((max_le_iff.mp hw).2)
 apply(lVp w _ _).mpr
 rw[fieldEval_eq_eval₂,MvPolynomial.eval₂_eq']
 apply w.val.map_sum_le
 intro m hm
 obtain⟨hb,hu⟩:=MvPolynomial.mem_restrictBidegree.mp hf m hm
 rw[Finsupp.degree_eq_sum,Fin.sum_univ_two,Finsupp.some_apply,Finsupp.some_apply] at hu
 have hc (c:dJ1 k):w.val (algebraMap (dJ1 k) (lPZ D) c)≤1:=by
  by_cases h:c=0
  · simp[h]
  · rw[w.trivial c h]
 simp only[RingHom.comp_apply,Fintype.prod_option,Fin.prod_univ_two,map_mul,map_pow]
 calc
  _≤1*(WithZero.exp (B:ℤ)^m none *
    (WithZero.exp (U:ℤ)^m (some 0)*WithZero.exp (U:ℤ)^m (some 1))):=by
   gcongr<;>first | exact hc _ | exact zero_le
  _=WithZero.exp (((m (some 0)+m (some 1))*U+m none*B:ℕ):ℤ):=by
   simp only[one_mul, ←WithZero.exp_nsmul, ←WithZero.exp_add,WithZero.exp_inj,
    Int.natCast_add,Int.natCast_mul,nsmul_eq_mul]
   ring
  _≤_:=by
   rw[WithZero.exp_le_exp]
   exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_right U hu) (Nat.mul_le_mul_right B hb)
theorem lVm(D:Ideal (lP1 k))[IsDomain (lQ4 D)]
  {f:lP1 k}{u b:ℕ}(hf:f∈MvPolynomial.restrictBidegree (Fin 2) k b u)
  (S:Finset (Place (dJ1 k) (lPZ D)))
  (hw:∀w:Place (dJ1 k) (lPZ D),
   max (lVn w (lSv D (some 0))) (lVn w (lSv D (some 1))) ≤
    lVn w (lWu D)):
  lVk S (lSw D f) ≤
   u*lVk S (lWu D)+b*lVk S (lSv D none):=by
 unfold lVk
 rw[Finset.mul_sum,Finset.mul_sum, ←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro w _
 calc
  _≤residueDegree w *
    (u*lVn w (lWu D)+b*lVn w (lSv D none)):=
   Nat.mul_le_mul_left _ (lVo D hf w (hw w))
  _=_:=by ring
theorem lR4(D:Ideal (lP1 k))(f:lP1 k){n:ℕ}
  (hfinite:Module.Finite (dJ1 k) (lQ4 D ⧸ Ideal.span {lSi D f}))
  (hbound:Module.finrank (dJ1 k) (lQ4 D ⧸ Ideal.span {lSi D f})≤n):
  Module.Finite k (CoordinateRing (D⊔Ideal.span {f})) ∧
   Module.finrank k (CoordinateRing (D⊔Ideal.span {f}))≤n:=by
 let F:=dJ1 k
 let J:Ideal (lP1 k):=D⊔Ideal.span {f}
 let L:Ideal (lP1 F):=Ideal.span {lXb k f}
 have hJ:lXa J=lXa D⊔L:=by
  simp[lXa,J,L,Ideal.map_sup,Ideal.map_span]
  rfl
 have hL:L.map (Ideal.Quotient.mkₐ F (lXa D))=Ideal.span {lSi D f}:=by
  rw[Ideal.map_span,Set.image_singleton]
  rfl
 let E:(F ⊗[k] CoordinateRing J) ≃ₐ[F] (lQ4 D ⧸ Ideal.span {lSi D f}):=
  (lW7 J).trans ((Ideal.quotientEquivAlgOfEq F hJ).trans
   ((DoubleQuot.quotQuotEquivQuotSupₐ F (lXa D) L).symm.trans
    (Ideal.quotientEquivAlgOfEq F hL)))
 let _:=hfinite
 let _:=Module.Finite.of_surjective E.symm.toLinearEquiv.toLinearMap E.symm.surjective
 have hfin:Module.Finite k (CoordinateRing J):=by
  apply Module.rank_lt_aleph0_iff.mp
  have hr:Module.rank F (F ⊗[k] CoordinateRing J)=Module.rank k (CoordinateRing J):=by
   simpa only[Cardinal.lift_id] using
    (Module.rank_baseChange (R:=F) (S:=k) (M':=CoordinateRing J))
  rw[←hr]
  exact Module.rank_lt_aleph0 F (F ⊗[k] CoordinateRing J)
 exact⟨hfin,(Module.finrank_baseChange (R:=F)).symm.trans_le
  (E.toLinearEquiv.finrank_eq.trans_le hbound)⟩
end
section
def c1:Prop:=
 ∀(k:Type) [Field k] (D:Ideal (lP1 k)),
  D.IsPrime→ ringKrullDim (CoordinateRing D)=1 →
   ∃h:IsDomain (lQ4 D),letI:=h
    Transcendental (dJ1 k) (lWu D) ∨
     Transcendental (dJ1 k) (lSv D none)
def c2:Prop:=
 ∀(k:Type) [Field k] (D:Ideal (lP1 k)) [IsDomain (lQ4 D)],
  Module.Finite (lQD k) (lQZ D) →
  lQU (dJ1 k) (lPZ D) (lWu D)
   (Module.finrank (lQD k) (lQZ D))
def c3:Prop:=
 ∀(k:Type) [Field k] (D:Ideal (lP1 k)) [IsDomain (lQ4 D)],
  Module.Finite (lQ8 k) (lQ7 D) →
  lQU (dJ1 k) (lPZ D) (lSv D none)
   (Module.finrank (lQ8 k) (lQ7 D))
def c4:Prop:=
 ∀(k:Type) [Field k] (D:Ideal (lP1 k)) [IsDomain (lQ4 D)],
  D.IsPrime→ ringKrullDim (CoordinateRing D)=1 →
  ∀w:Place (dJ1 k) (lPZ D),
   max (lVn w (lSv D (some 0))) (lVn w (lSv D (some 1))) ≤
    lVn w (lWu D)
def c5:Prop:=
 ∀(F A:Type) [Field F] [CommRing A] [IsDomain A] [Algebra F A] [Algebra.FiniteType F A],
  (∃t:FractionRing A,lQ2 F (FractionRing A) t) →
  Module.Finite A (integralClosure A (FractionRing A)) ∧
   IsDedekindDomain (integralClosure A (FractionRing A))
def c6:Prop:=
 ∀(F A:Type) [Field F] [CommRing A] [IsDomain A] [Algebra F A] [Algebra.FiniteType F A],
  Module.Finite A (integralClosure A (FractionRing A)) →
  IsDedekindDomain (integralClosure A (FractionRing A)) →
  ∀f:A,f≠0 →
   Module.Finite F (A ⧸ Ideal.span {f}) ∧
   ∃S:Finset (Place F (FractionRing A)),
    Module.finrank F (A ⧸ Ideal.span {f})≤lXM S (algebraMap A (FractionRing A) f)
def c7:Prop:=
 ∀(F K:Type) [Field F] [Field K] [Algebra F K],
  (∃t:K,lQ2 F K t) →
  ∀(g:K),g≠0→ ∀S:Finset (Place F K),
   ∃T:Finset (Place F K),lXM S g≤lVk T g
def c8:Prop:=
 ∀(F K:Type) [Field F] [Field K] [Algebra F K]
  (x:K)(S:Finset (Place F K)),
  lQ2 F K x→lVk S x≤Module.finrank (IntermediateField.adjoin F {x}) K
set_option maxHeartbeats 1000000 in
theorem dIQ(h1:c1)(h2:c2)(h3:c3)(h4:c4)
  (h5:c5)(h6:c6)(h7:c7)(h8:c8):lQs.c4:=by
 classical
 intro k _ q _ D f u b hprime hdim hf hdeg hsFinite hvFinite hsSize hvSize
 obtain⟨hDomain,hVary⟩:=h1 k D hprime hdim
 let _:=hDomain
 let F:=dJ1 k
 let K:=lPZ D
 let A:=lQ4 D
 let x:=lWu D
 let v:=lSv D none
 let g:=lSw D f
 let s:=Module.finrank (lQD k) (lQZ D)
 let e:=Module.finrank (lQ8 k) (lQ7 D)
 let _:CharP F q:=charP_of_injective_ringHom (algebraMap k F).injective q
 have hx:lQU F K x s:=h2 k D hsFinite
 have hv:lQU F K v e:=h3 k D hvFinite
 have hs:=lVT (F:=F) (K:=K) hx hsSize
 have he:=lVT (F:=F) (K:=K) hv hvSize
 have hsep:∃t:K,lQ2 F K t:=by
  rcases hVary with ht | ht
  · exact⟨x,(hs.resolve_left ht).1⟩
  · exact⟨v,(he.resolve_left ht).1⟩
 have hg:g≠0:=lSx hf
 have hf':lSi D f≠0:=fun h=>hg (by
  change algebraMap A K (lSi D f)=0
  rw[h,map_zero])
 obtain⟨hnorm,hDedekind⟩:=h5 F A hsep
 obtain⟨hfinite,S,hzeros⟩:=h6 F A hnorm hDedekind (lSi D f) hf'
 obtain⟨T,hpoles⟩:=h7 F K hsep g hg S
 have hsBudget:=lVS (F:=F) (K:=K) T hs (h8 F K x T)
 have heBudget:=lVS (F:=F) (K:=K) T he (h8 F K v T)
 refine lR4 D f hfinite ?_
 calc
  Module.finrank F (A ⧸ Ideal.span {lSi D f})≤lXM S g:=hzeros
  _≤lVk T g:=hpoles
  _≤u*lVk T x+b*lVk T v:=
   lVm D hdeg T (h4 k D hprime hdim)
  _≤u*s+b*e:=
   Nat.add_le_add (Nat.mul_le_mul_left _ hsBudget)
    (Nat.mul_le_mul_left _ heBudget)
end
end
end lQv
end
section
set_option maxHeartbeats 800000
namespace lQz
noncomputable section
open Polynomial KaehlerDifferential
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin
private theorem lRk{F K:Type} [Field F][Field K][Algebra F K]
  {t:K}(ht:lQv.lQ2 F K t):
  IsTranscendenceBasis F (fun _:Fin 1=>t):=by
 let B:=Algebra.adjoin F {t}
 let E:=IntermediateField.adjoin F {t}
 have:Module.Finite E K:=ht.2.1
 have:Algebra.IsAlgebraic B E:=inferInstance
 have:Algebra.IsAlgebraic B K:=Algebra.IsAlgebraic.trans B E K
 apply(algebraicIndependent_unique_type_iff.mpr ht.1).isTranscendenceBasis_iff_isAlgebraic.mpr
 rw[Set.range_const]
 exact ‹Algebra.IsAlgebraic B K›
private theorem lUn(F A:Type)[Field F][CommRing A][IsDomain A]
  [Algebra F A][Algebra.FiniteType F A]{t:FractionRing A}
  (ht:lQv.lQ2 F (FractionRing A) t):
  ∃r:A,Algebra.IsIntegral (Algebra.adjoin F {r}) A:=by
 obtain⟨n,g,hg,hInt⟩:=exists_integral_inj_algHom_of_fg F A
 let P:=MvPolynomial (Fin n) F
 let:Algebra P A:=g.toRingHom.toAlgebra
 let:IsScalarTower F P A:=IsScalarTower.of_algebraMap_eq fun c=>(g.commutes c).symm
 let:FaithfulSMul P A:=(faithfulSMul_iff_algebraMap_injective P A).mpr hg
 have:Algebra.IsIntegral P A:=⟨hInt⟩
 have:Algebra.IsAlgebraic A (FractionRing A):=
  IsLocalization.isAlgebraic _ (nonZeroDivisors A)
 have h:=((IsTranscendenceBasis.mvPolynomial (Fin n) F).algebraMap_comp
  (S:=P) (A:=A)).algebraMap_comp (A:=FractionRing A)
 have hc:=h.cardinalMk_eq (lRk ht)
 have hn:n=1:=by simpa using hc
 subst n
 let e:(Polynomial F) ≃ₐ[F] MvPolynomial (Fin 1) F:=(MvPolynomial.uniqueAlgEquiv F (Fin 1)).symm
 let r:=g (e Polynomial.X)
 refine⟨r, ?_⟩
 let B:=Algebra.adjoin F {r}
 let rB:B:=⟨r,Algebra.self_mem_adjoin_singleton F r⟩
 have hEq:(aeval (R:=F) r)=g.comp e.toAlgHom:=by
  ext
  simp[r]
 have hEq':((algebraMap B A).comp (aeval (R:=F) rB).toRingHom) =
   (aeval (R:=F) r).toRingHom:=by
  change (((Algebra.ofId B A).restrictScalars F).comp (aeval (R:=F) rB)).toRingHom=_
  congr 1
  ext
  simp[rB]
 constructor
 apply RingHom.IsIntegral.tower_top (aeval (R:=F) rB).toRingHom (algebraMap B A)
 rw[hEq',hEq]
 exact(RingHom.isIntegral_of_surjective e.toRingEquiv.toRingHom e.surjective).trans
  _ _ hInt
private theorem lXf{F K:Type} [Field F][Field K][Algebra F K]
  (t:K)[Algebra.IsSeparable (IntermediateField.adjoin F {t}) K]:
  Submodule.span K {D F K t}= ⊤ := by
 let E:=IntermediateField.adjoin F {t}
 let S:=Submodule.span K {D F K t}
 have hElt (x:K) (hx:x∈E):D F K x∈S:=by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx=>
   obtain rfl:=Set.mem_singleton_iff.mp hx
   exact Submodule.subset_span (Set.mem_singleton _)
  | algebraMap c=>rw[Derivation.map_algebraMap];exact S.zero_mem
  | add x y _ _ hx hy=>rw[map_add];exact S.add_mem hx hy
  | inv x _ hx=>rw[Derivation.leibniz_inv];exact S.smul_mem _ hx
  | mul x y _ _ hx hy=>
   rw[Derivation.leibniz]
   exact S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hx)
 let f:=KaehlerDifferential.map F F E K
 have hm (y:KaehlerDifferential F E):f y∈S:=by
  change y∈(S.restrictScalars E).comap f
  have hle:Submodule.span E (Set.range (D F E))≤(S.restrictScalars E).comap f:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨z,rfl⟩
   change f (D F E z)∈S
   rw[show f (D F E z)=D F K (z:K) from map_D F F E K z]
   exact hElt z z.property
  exact hle (by rw[span_range_derivation];trivial)
 have:=Algebra.FormallyUnramified.of_isSeparable E K
 have hsurj:Function.Surjective (mapBaseChange F E K):=by
  rw[←LinearMap.range_eq_top,range_mapBaseChange,LinearMap.ker_eq_top]
  ext x
  exact Subsingleton.elim _ _
 apply top_unique
 intro y hy
 clear hy
 obtain⟨z,rfl⟩:=hsurj y
 induction z with
 | tmul c v=>rw[mapBaseChange_tmul];exact S.smul_mem c (hm v)
 | add z w hz hw=>rw[map_add];exact S.add_mem hz hw
private theorem lWL{F K:Type} [Field F][Field K][Algebra F K]
  [Algebra.EssFiniteType F K]{t s:K}(hspan:Submodule.span K {D F K t}= ⊤)
  (hs:D F K s≠0):Algebra.IsSeparable (IntermediateField.adjoin F {s}) K:=by
 let E:=IntermediateField.adjoin F {s}
 let f:=KaehlerDifferential.map F E K K
 have hsMem:D F K s∈Submodule.span K {D F K t}:=by rw[hspan];trivial
 obtain⟨c,hc⟩:=Submodule.mem_span_singleton.mp hsMem
 have hc0:c≠0:=fun h=>hs (by simpa[h] using hc.symm)
 have hfs:f (D F K s)=0:=by
  change KaehlerDifferential.map F E K K (D F K (algebraMap E K
   (IntermediateField.AdjoinSimple.gen F s)))=0
  rw[map_D,Algebra.algebraMap_self_apply,Derivation.map_algebraMap]
 have hft:f (D F K t)=0:=by
  have he:=congrArg f hc
  rw[map_smul,hfs,smul_eq_zero] at he
  exact he.resolve_left hc0
 have:Subsingleton (KaehlerDifferential E K):=by
  apply subsingleton_iff_forall_eq 0 |>.mpr
  intro y
  obtain⟨x,rfl⟩:=map_surjective F E K y
  have hx:x∈Submodule.span K {D F K t}:=by rw[hspan];trivial
  obtain⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hx
  change f (a•D F K t)=0
  rw[map_smul,hft,smul_zero]
 have:Algebra.EssFiniteType E K:=Algebra.EssFiniteType.of_comp F E K
 have:Algebra.FormallyUnramified E K:=⟨inferInstance⟩
 exact Algebra.FormallyUnramified.isSeparable E K
private theorem lVh{F A:Type} [Field F][CommRing A][IsDomain A]
  [Algebra F A](r a:A)[Algebra.IsIntegral (Algebra.adjoin F {r}) A]:
  ∃m:ℕ,Algebra.IsIntegral (Algebra.adjoin F {r^m-a}) A:=by
 classical
 let R:=Algebra.adjoin F {r}
 obtain⟨p,hp,hroot⟩:=Algebra.IsIntegral.isIntegral (R:=R) a
 change aeval (R:=R) a p=0 at hroot
 let n:=p.natDegree
 have hn:0<n:=by
  by_contra! h
  have hn0:p.natDegree=0:=Nat.eq_zero_of_le_zero h
  have hp1:p=1:=by
   rw[eq_C_of_natDegree_eq_zero hn0, ←hn0,hp.coeff_natDegree,C_1]
  rw[hp1,map_one] at hroot
  exact one_ne_zero hroot
 choose q hq using fun i:ℕ=>Algebra.adjoin_eq_exists_aeval F r (p.coeff i)
 let m:=(Finset.range n).sup (fun i=>(q i).natDegree)+1
 let s:=r^m-a
 let B:=Algebra.adjoin F {s}
 let sB:B:=⟨s,Algebra.self_mem_adjoin_singleton F s⟩
 let v:(Polynomial B):=Polynomial.X^m-C sB
 let term (i:ℕ):(Polynomial B):=(q i).map (algebraMap F B)*v^i
 have hm:m≠0:=Nat.succ_ne_zero _
 have hv:v.Monic:=monic_X_pow_sub_C _ hm
 have hdeg:natDegree v=m:=natDegree_X_pow_sub_C _
 have hlt (i:ℕ) (hi:i∈Finset.range n):(term i).natDegree< m*n:=by
  have hqi:(q i).natDegree< m:=Nat.lt_succ_of_le (Finset.le_sup (f:=fun i=>(q i).natDegree) hi)
  calc
   _≤(q i).natDegree+m*i:=by
    apply(natDegree_mul_le).trans
    rw[natDegree_map,natDegree_pow v,hdeg,Nat.mul_comm i m]
   _< m*(i+1):=by rw[Nat.mul_succ];omega
   _≤ m*n:=Nat.mul_le_mul_left _ (Finset.mem_range.mp hi)
 have hsum:(∑i∈Finset.range n,term i).degree<(v^n).degree:=by
  have hmn:0< m*n:=Nat.mul_pos (Nat.pos_of_ne_zero hm) hn
  have hd:=natDegree_sum_le_of_forall_le (Finset.range n) term
   (n:=m*n-1) (fun i hi=>by have:=hlt i hi;omega)
  apply lt_of_le_of_lt degree_le_natDegree
  rw[degree_eq_natDegree (hv.pow n).ne_zero,natDegree_pow v,hdeg,Nat.mul_comm n m]
  exact_mod_cast (show(∑i∈Finset.range n,term i).natDegree< m*n by omega)
 have hInt:IsIntegral B r:=by
  refine⟨v^n + ∑i∈Finset.range n,term i,(hv.pow n).add_of_left hsum, ?_⟩
  have hvr:aeval (R:=B) r v=a:=by simp[v,sB,s]
  have heval (i:ℕ):aeval (R:=B) r (term i)=algebraMap R A (p.coeff i)*a^i:=by
   simp only[term,map_mul,map_pow,hvr,aeval_map_algebraMap]
   rw[hq]
   rfl
  change aeval (R:=B) r _=0
  rw[map_add,map_pow,hvr,map_sum]
  simp_rw [heval]
  rw[p.as_sum_range_C_mul_X_pow,Finset.sum_range_succ] at hroot
  simpa[n,hp.coeff_natDegree,add_comm] using hroot
 let S:=Algebra.adjoin B {r}
 have hle:R≤S.restrictScalars F:=Algebra.adjoin_le fun x hx=>
  Algebra.subset_adjoin hx
 let:Algebra R S:=(Subalgebra.inclusion hle).toAlgebra
 have:IsScalarTower R S A:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:Algebra.IsIntegral B S:=Algebra.IsIntegral.adjoin
  (fun x hx=>Set.mem_singleton_iff.mp hx ▸ hInt)
 have:Algebra.IsIntegral S A:=Algebra.IsIntegral.tower_top R
 exact⟨m,Algebra.IsIntegral.trans S⟩
private theorem lUo(F A:Type)[Field F][CommRing A][IsDomain A]
  [Algebra F A][Algebra.FiniteType F A](s:A)(hs:Transcendental F s)
  [Algebra.IsIntegral (Algebra.adjoin F {s}) A]
  [Algebra.IsSeparable (IntermediateField.adjoin F {algebraMap A (FractionRing A) s})
   (FractionRing A)]:
  Module.Finite A (integralClosure A (FractionRing A)) ∧
   IsDedekindDomain (integralClosure A (FractionRing A)):=by
 let K:=FractionRing A
 let B:=Algebra.adjoin F {s}
 let B':=Algebra.adjoin F {algebraMap A K s}
 let E:=IntermediateField.adjoin F {algebraMap A K s}
 let C:=integralClosure A K
 have:IsPrincipalIdealRing B:=
  IsPrincipalIdealRing.of_surjective (algEquivOfTranscendental F s hs).toRingEquiv
   (algEquivOfTranscendental F s hs).surjective
 have hFrac:IsFractionRing B' E:=by
  have:FaithfulSMul B' E:=(faithfulSMul_iff_algebraMap_injective B' E).mpr
   (fun x y h=>Subtype.ext (congrArg (fun z:E=>(z:K)) h))
  apply IsFractionRing.of_field B' E
  intro z
  obtain⟨x,hx,y,hy,heq⟩:=IntermediateField.mem_adjoin_iff_div.mp z.property
  exact⟨⟨x,hx⟩,⟨y,hy⟩,Subtype.ext heq⟩
 let e:B' ≃+* B:=(Algebra.RingHom.adjoinAlgebraMapEquiv (A:=F) (C:=K) s).symm
 let:Algebra B E:=((algebraMap B' E).comp e.symm.toRingHom).toAlgebra
 let:IsFractionRing B E:=
  (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S:=E) e).mp hFrac
 have:IsScalarTower B E K:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 have:Algebra.EssFiniteType A K:=Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A)
 have:Algebra.EssFiniteType F K:=Algebra.EssFiniteType.comp F A K
 have:Algebra.EssFiniteType E K:=Algebra.EssFiniteType.of_comp F E K
 have:Algebra.IsAlgebraic E K:=inferInstance
 have:Module.Finite E K:=Algebra.finite_of_essFiniteType_of_isAlgebraic
 have:IsIntegralClosure C B K:=by
  refine⟨Subtype.val_injective, ?_⟩
  intro x
  rw[←IsIntegralClosure.isIntegral_iff (A:=C) (R:=A) (B:=K)]
  exact⟨IsIntegral.tower_top (R:=B),isIntegral_trans (R:=B) x⟩
 have:Module.Finite B C:=IsIntegralClosure.finite B E K C
 exact⟨Module.Finite.of_restrictScalars_finite B A C,IsIntegralClosure.isDedekindDomain B E K C⟩
theorem proof:lQv.c5:=by
 intro F A _ _ _ _ _ h
 let K:=FractionRing A
 obtain⟨t,ht,hfin,hsep⟩:=h
 let:Algebra.IsSeparable (IntermediateField.adjoin F {t}) K:=hsep
 have:Algebra.EssFiniteType A K:=Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A)
 have:Algebra.EssFiniteType F K:=Algebra.EssFiniteType.comp F A K
 have hspan:=lXf (F:=F) t
 have hDt:D F K t≠0:=by
  intro hz
  have:Subsingleton (KaehlerDifferential F K):=by
   apply subsingleton_iff_forall_eq 0 |>.mpr
   intro x
   have hx:x∈Submodule.span K {D F K t}:=by rw[hspan];trivial
   simpa[hz] using hx
  have:Algebra.FormallyUnramified F K:=⟨inferInstance⟩
  have:Algebra.IsSeparable F K:=Algebra.FormallyUnramified.isSeparable F K
  exact ht (Algebra.IsAlgebraic.isAlgebraic t)
 obtain⟨r,hr⟩:=lUn F A (t:=t) ⟨ht,hfin,hsep⟩
 have hparam (s:A) (hInt:Algebra.IsIntegral (Algebra.adjoin F {s}) A)
   (hds:D F K (algebraMap A K s)≠0):
   Module.Finite A (integralClosure A K)∧IsDedekindDomain (integralClosure A K):=by
  have:=hInt
  have:=lWL hspan hds
  have hs:Transcendental F s:=by
   intro hs
   let B:=Algebra.adjoin F {s}
   have:Algebra.IsIntegral F B:=Algebra.IsIntegral.adjoin
    (fun x hx=>Set.mem_singleton_iff.mp hx ▸ hs.isIntegral)
   have:Algebra.IsIntegral F A:=Algebra.IsIntegral.trans B
   have:Algebra.IsAlgebraic A K:=IsLocalization.isAlgebraic _ (nonZeroDivisors A)
   have:Algebra.IsAlgebraic F K:=Algebra.IsAlgebraic.trans F A K
   exact ht (Algebra.IsAlgebraic.isAlgebraic t)
  exact lUo F A s hs
 by_cases hdr:D F K (algebraMap A K r)=0
 · have ha:∃a:A,D F K (algebraMap A K a)≠0:=by
    by_contra! hz
    obtain⟨x,y,_,heq⟩:=IsFractionRing.div_surjective A t
    apply hDt
    rw[←heq,Derivation.leibniz_div,hz,hz]
    simp
   obtain⟨a,ha⟩:=ha
   have:=hr
   obtain⟨m,hm⟩:=lVh (F:=F) r a
   apply hparam _ hm
   rwa[map_sub,map_pow,map_sub,Derivation.leibniz_pow,hdr,smul_zero,smul_zero,
    zero_sub,neg_ne_zero]
 · exact hparam r hr hdr
end
end lQz
end
end
section
namespace lQp
noncomputable section
open a6C dHs
abbrev lQP(k:Type) [Field k]:=FractionRing (MvPolynomial (Fin 2) k)
def lVj(k:Type)[Field k](i:Fin 2):lQP k:=
 algebraMap (MvPolynomial (Fin 2) k) (lQP k) (MvPolynomial.X i)
def lSN(k:Type)[Field k]:
  MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 4) (lQP k):=
 MvPolynomial.map (algebraMap k (lQP k))
abbrev lQZ{k:Type} [Field k] (H:Ideal (MvPolynomial (Fin 4) k)):=
 CoordinateRing (H.map (lSN k)⊔Ideal.span
  {MvPolynomial.X 0+MvPolynomial.C (lVj k 0)*MvPolynomial.X 1 -
   MvPolynomial.C (lVj k 1)})
abbrev lQ7{k:Type} [Field k] (H:Ideal (MvPolynomial (Fin 4) k)):=
 CoordinateRing (H.map (lSN k)⊔Ideal.span
  {MvPolynomial.X 3-MvPolynomial.C (lVj k 1)})
abbrev lQK:=MvPolynomial (Fin 4) SeedField
def lUE(I:Ideal dJB):Ideal lQK:=
 I.map (lSN FX)⊔Ideal.span {dJA 2}
def lRs{k:Type} [Field k]:
  Polynomial (MvPolynomial (Fin 2) k) →+* MvPolynomial (Fin 4) k:=
 Polynomial.eval₂RingHom
  (MvPolynomial.rename (Fin.castLE (by decide:2≤4))).toRingHom (MvPolynomial.X 3)
def lXg(P:Jet):Polynomial (MvPolynomial (Fin 2) SeedField):=
 P.map (Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap FX SeedField))
  (MvPolynomial.C (dIt 1)))
end
end lQp
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
namespace lQx
noncomputable section
open dHs lQs lQv
private abbrev lQE(k:Type)[Field k]:=MvPolynomial (Fin 2) k
variable{k:Type} [Field k]
private def lS4(k:Type)[Field k]:
  lQE k ≃ₐ[k] Polynomial (MvPolynomial (Fin 1) k):=
 (MvPolynomial.renameEquiv k (Equiv.swap (0:Fin 2) 1)).trans (MvPolynomial.finSuccEquiv k 1)
private def lW9(k:Type)[Field k]:MvPolynomial (Fin 1) k →+* dJ1 k:=
 (algebraMap (Polynomial k) (dJ1 k)).comp (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingHom
private def linePolynomial(k:Type)[Field k]:lQE k →+* Polynomial (dJ1 k):=
 (Polynomial.mapRingHom (lW9 k)).comp (lS4 k).toRingHom
private theorem lT0(k:Type)[Field k]:
  Function.Injective (linePolynomial k):=by
 have hs:Function.Injective (lW9 k):=by
  intro p q heq
  apply(MvPolynomial.uniqueAlgEquiv k (Fin 1)).injective
  exact IsFractionRing.injective (Polynomial k) (dJ1 k) heq
 intro p q heq
 apply(lS4 k).injective
 exact Polynomial.map_injective _ hs heq
private theorem lT2:
  linePolynomial k (MvPolynomial.X 0)=Polynomial.C (lSQ k):=by
 change Polynomial.map (lW9 k)
  (MvPolynomial.finSuccEquiv k 1
   (MvPolynomial.renameEquiv k (Equiv.swap (0:Fin 2) 1) (MvPolynomial.X 0)))=_
 rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,Equiv.swap_apply_left]
 rw[show(1:Fin 2)=(0:Fin 1).succ from rfl,MvPolynomial.finSuccEquiv_X_succ]
 simp[lW9,lSQ]
private theorem lT1:
  linePolynomial k (MvPolynomial.X 1)=Polynomial.X:=by
 change Polynomial.map (lW9 k)
  (MvPolynomial.finSuccEquiv k 1
   (MvPolynomial.renameEquiv k (Equiv.swap (0:Fin 2) 1) (MvPolynomial.X 1)))=_
 rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,Equiv.swap_apply_right,
  MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_X]
private theorem lTZ(a:k):
  linePolynomial k (MvPolynomial.C a)=Polynomial.C (algebraMap k (dJ1 k) a):=by
 change Polynomial.map (lW9 k) (lS4 k (algebraMap k (lQE k) a))=_
 rw[AlgEquiv.commutes,IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 1) k)
  (Polynomial (MvPolynomial (Fin 1) k)),Polynomial.algebraMap_eq,Polynomial.map_C]
 change Polynomial.C (algebraMap (Polynomial k) (dJ1 k)
  ((MvPolynomial.uniqueAlgEquiv k (Fin 1)) (algebraMap k (MvPolynomial (Fin 1) k) a)))=_
 rw[AlgEquiv.commutes]
 exact congrArg Polynomial.C (IsScalarTower.algebraMap_apply k (Polynomial k) (dJ1 k) a).symm
private def lXc(k:Type)[Field k]:Polynomial k →+* lQE k:=
 Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
private theorem lT3(p:Polynomial k):
  linePolynomial k (lXc k p) =
   Polynomial.C (algebraMap (Polynomial k) (dJ1 k) p):=by
 suffices h:(linePolynomial k).comp (lXc k) =
   Polynomial.C.comp (algebraMap (Polynomial k) (dJ1 k)) by
  exact DFunLike.congr_fun h p
 apply Polynomial.ringHom_ext
 · intro a
   change linePolynomial k (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) (Polynomial.C a)) =
    Polynomial.C (algebraMap (Polynomial k) (dJ1 k) (Polynomial.C a))
   rw[Polynomial.eval₂_C,lTZ]
   exact congrArg Polynomial.C (IsScalarTower.algebraMap_apply k (Polynomial k) (dJ1 k) a)
 · change linePolynomial k (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) Polynomial.X)=_
   rw[Polynomial.eval₂_X]
   exact lT2
section Curve
variable(D:Ideal (lP1 k))[IsDomain (lQ4 D)]
private abbrev lQM:=
 IntermediateField.adjoin (dJ1 k) {lWu D}
private def parameter:lQM D:=
 ⟨lWu D,IntermediateField.mem_adjoin_simple_self _ _⟩
private def lTQ:lQE k →+* lQM D:=
 (Polynomial.aeval (parameter D)).toRingHom.comp (linePolynomial k)
private theorem lTR(ht:Transcendental (dJ1 k) (lWu D)):
  Function.Injective (lTQ D):=by
 have h:Transcendental (dJ1 k) (parameter D):=by
  intro ha
  exact ht (ha.algHom (lQM D).val)
 exact(transcendental_iff_injective.mp h).comp (lT0 k)
private def lTS(ht:Transcendental (dJ1 k) (lWu D)):
  lQD k →+* lQM D:=
 IsFractionRing.lift (lTR D ht)
private theorem lTT(ht:Transcendental (dJ1 k) (lWu D))(a:k):
  lTS D ht (algebraMap k (lQD k) a) =
   algebraMap (dJ1 k) (lQM D) (algebraMap k (dJ1 k) a):=by
 rw[IsScalarTower.algebraMap_apply k (lQE k) (lQD k),MvPolynomial.algebraMap_eq]
 simp[lTS,lTQ,lTZ]
private theorem lTW(ht:Transcendental (dJ1 k) (lWu D))
  (p:Polynomial k):
  lTS D ht (algebraMap (lQE k) (lQD k) (lXc k p)) =
   algebraMap (dJ1 k) (lQM D) (algebraMap (Polynomial k) (dJ1 k) p):=by
 simp[lTS,lTQ,lT3]
private theorem lTV(ht:Transcendental (dJ1 k) (lWu D)):
  lTS D ht (lTY k 0) =
   algebraMap (dJ1 k) (lQM D) (lSQ k):=by
 simp[lTS,lTY,lTQ,lT2]
private theorem lTU(ht:Transcendental (dJ1 k) (lWu D)):
  lTS D ht (lTY k 1)=parameter D:=by
 simp[lTS,lTY,lTQ,lT1]
private theorem lTX(ht:Transcendental (dJ1 k) (lWu D)):
  Function.Surjective (lTS D ht):=by
 let f:lQD k →+* lPZ D:=(lQM D).val.toRingHom.comp (lTS D ht)
 have hbase:Set.range (algebraMap (dJ1 k) (lPZ D))⊆f.fieldRange:=by
  rintro _ ⟨s,rfl⟩
  obtain⟨p,q,_,rfl⟩:=IsFractionRing.div_surjective (Polynomial k) s
  rw[map_div₀]
  apply div_mem
  · exact⟨_,congrArg (lQM D).val (lTW D ht p)⟩
  · exact⟨_,congrArg (lQM D).val (lTW D ht q)⟩
 have hparameter:{lWu D}⊆(f.fieldRange:Set (lPZ D)):=by
  intro x hx
  rw[Set.mem_singleton_iff.mp hx]
  exact⟨_,congrArg (lQM D).val (lTU D ht)⟩
 have h:=IntermediateField.adjoin_le_subfield (dJ1 k) {lWu D} hbase hparameter
 intro x
 obtain⟨y,hy⟩:=RingHom.mem_fieldRange.mp (h x.property)
 exact⟨y,(lQM D).val.injective hy⟩
private def lTP(ht:Transcendental (dJ1 k) (lWu D)):
  lQD k ≃+* lQM D:=
 RingEquiv.ofBijective (lTS D ht) ⟨(lTS D ht).injective,lTX D ht⟩
private def lR0:lP1 (dJ1 k) →ₐ[dJ1 k] lPZ D:=
 (IsScalarTower.toAlgHom (dJ1 k) (lQ4 D) (lPZ D)).comp
  (Ideal.Quotient.mkₐ (dJ1 k) (lXa D))
omit [IsDomain (lQ4 D)] in
private theorem lR1:
  lR0 D (MvPolynomial.X (some 0) +
   MvPolynomial.C (lSQ k)*MvPolynomial.X (some 1))=lWu D:=rfl
private theorem lSD{F G M N:Type} [Field F][Field G]
  [AddCommGroup M][AddCommGroup N][Module F M][Module G N][Module.Finite F M]
  {σ:F →+* G}(f:M →ₛₗ[σ] N)(hf:Function.Surjective f):
  Module.Finite G N∧Module.finrank G N≤Module.finrank F M:=by
 refine⟨Module.Finite.of_surjective f hf, ?_⟩
 let b:=Module.finBasis F M
 have hspan:Submodule.span G (Set.range (f ∘ b))= ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  obtain⟨x,rfl⟩:=hf y
  rw[Set.range_comp]
  exact Submodule.image_span_subset_span f _ ⟨x,by rw[b.span_eq];trivial,rfl⟩
 simpa using finrank_le_of_span_eq_top hspan
private theorem lSy{L E A R K:Type}
  [Field L][Field E][CommRing A][Algebra L A][Module.Finite L A]
  [CommRing R][IsDomain R][Field K][Algebra R K][IsFractionRing R K][Algebra E K]
  (e:L ≃+* E)(q:A →+* K)
  (hq:∀a,q (algebraMap L A a)=algebraMap E K (e a))
  (hR:Set.range (algebraMap R K)⊆q.range):
  Module.Finite E K∧Module.finrank E K≤Module.finrank L A:=by
 have hsmul (a:L) (x:A):q (a•x)=e a•q x:=by
  rw[Algebra.smul_def,Algebra.smul_def,map_mul,hq]
 let B:Subalgebra E K:=
  { toSubsemiring:=q.range.toSubsemiring
    algebraMap_mem':=fun a=>by
     obtain⟨b,rfl⟩:=e.surjective a
     exact⟨_,hq b⟩ }
 let fB:A →ₛₗ[e.toRingHom] B:=
  { toFun:=fun x=>⟨q x,q.mem_range_self x⟩
    map_add':=fun x y=>Subtype.ext (map_add q x y)
    map_smul':=fun a x=>Subtype.ext (hsmul a x) }
 have hfB:Function.Surjective fB:=by
  rintro ⟨y,hy⟩
  obtain⟨x,hx⟩:=RingHom.mem_range.mp (show y∈q.range from hy)
  exact⟨x,Subtype.ext hx⟩
 let _:=Module.Finite.of_surjective fB hfB
 let H:=Algebra.IsAlgebraic.toIntermediateField B
 have hsurj:Function.Surjective q:=by
  intro y
  obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective R y
  have ha:algebraMap R K a∈H:=hR ⟨a,rfl⟩
  have hb:algebraMap R K b∈H:=hR ⟨b,rfl⟩
  have hd:algebraMap R K a/algebraMap R K b∈H:=div_mem ha hb
  exact RingHom.mem_range.mp hd
 let f:A →ₛₗ[e.toRingHom] K:={ q.toAddMonoidHom with map_smul':=hsmul }
 exact lSD f hsurj
private theorem lWq{K:Type} [Field K][Algebra (dJ1 k) K]
  (D:Ideal (lP1 k))(g:lP1 (dJ1 k) →ₐ[dJ1 k] K)
  (coeff:lQD k →+* K)(slopeToLine:dJ1 k →+* lQD k)
  (hcoeff:coeff.comp slopeToLine=algebraMap (dJ1 k) K)
  (hbase:coeff.comp (algebraMap k (lQD k)) =
   (algebraMap (dJ1 k) K).comp (algebraMap k (dJ1 k)))
  (hs:coeff (lTY k 0)=algebraMap (dJ1 k) K (lSQ k))
  (hi:coeff (lTY k 1)=g (MvPolynomial.X (some 0) +
   MvPolynomial.C (lSQ k)*MvPolynomial.X (some 1)))
  (hD:∀p∈D,g (lXb k p)=0):
  ∃q:lQZ D →+* K,
   (∀a,q (algebraMap (lQD k) (lQZ D) a)=coeff a) ∧
    Set.range g⊆q.range:=by
 let φ:lP1 (lQD k) →+* K:=
  MvPolynomial.eval₂Hom coeff (fun i=>g (MvPolynomial.X i))
 have hφ (p:lP1 (dJ1 k)):
   φ (MvPolynomial.map slopeToLine p)=g p:=by
  change MvPolynomial.eval₂Hom coeff _ (MvPolynomial.map slopeToLine p)=_
  rw[MvPolynomial.eval₂Hom_map_hom,hcoeff]
  exact DFunLike.congr_fun (by
   apply MvPolynomial.ringHom_ext
   · intro a
     rw[MvPolynomial.eval₂Hom_C, ←MvPolynomial.algebraMap_eq]
     exact(g.commutes a).symm
   · intro i
     rw[MvPolynomial.eval₂Hom_X']
     rfl) p
 have hsource:φ.comp (MvPolynomial.map (algebraMap k (lQD k))) =
   g.toRingHom.comp (lXb k):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,lXb,MvPolynomial.map_C]
    change MvPolynomial.eval₂Hom coeff _ (MvPolynomial.C (algebraMap k (lQD k) a))=_
    rw[MvPolynomial.eval₂Hom_C, ←RingHom.comp_apply,hbase]
    symm
    exact g.commutes _
  · intro i
    simp[φ,lXb]
 have hφX (i:Option (Fin 2)):
   φ (MvPolynomial.X i)=g (MvPolynomial.X i):=
  MvPolynomial.eval₂Hom_X' coeff _ i
 have hφC (a:lQD k):φ (MvPolynomial.C a)=coeff a:=
  MvPolynomial.eval₂Hom_C coeff _ a
 have hline:φ (MvPolynomial.X (some 0)+MvPolynomial.C (lTY k 0) *
   MvPolynomial.X (some 1)-MvPolynomial.C (lTY k 1))=0:=by
  rw[map_sub φ,map_add φ,map_mul φ,hφX,hφX,hφC,hφC]
  rw[hs,hi,sub_eq_zero]
  have hc:g (MvPolynomial.C (lSQ k)) =
    algebraMap (dJ1 k) K (lSQ k):=g.commutes _
  rw[map_add g,map_mul g,hc]
 have hkill:lWp D≤RingHom.ker φ:=by
  apply sup_le
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change φ (MvPolynomial.map (algebraMap k (lQD k)) p)=0
    rw[←RingHom.comp_apply,hsource,RingHom.comp_apply]
    exact hD p hp
  · apply Ideal.span_le.mpr
    intro p hp
    rw[Set.mem_singleton_iff.mp hp]
    exact hline
 let q:lQZ D →+* K:=Ideal.Quotient.lift (lWp D) φ
  (fun p hp=>hkill hp)
 refine⟨q, ?_, ?_⟩
 · intro a
   change Ideal.Quotient.lift (lWp D) φ (fun p hp=>hkill hp)
    (Ideal.Quotient.mk (lWp D) (MvPolynomial.C a))=coeff a
   rw[Ideal.Quotient.lift_mk,hφC]
 · rintro _ ⟨p,rfl⟩
   refine⟨Ideal.Quotient.mk _ (MvPolynomial.map slopeToLine p), ?_⟩
   change Ideal.Quotient.lift (lWp D) φ (fun p hp=>hkill hp)
    (Ideal.Quotient.mk _ (MvPolynomial.map slopeToLine p))=_
   rw[Ideal.Quotient.lift_mk,hφ]
set_option maxHeartbeats 1100000 in
private theorem lSB(ht:Transcendental (dJ1 k) (lWu D))
  [Module.Finite (lQD k) (lQZ D)]:
  lQU (dJ1 k) (lPZ D) (lWu D)
   (Module.finrank (lQD k) (lQZ D)):=by
 refine Or.inr ⟨ht, ?_⟩
 let E:=lQM D
 let e:lQD k ≃+* E:=lTP D ht
 let coeff:lQD k →+* E:=e.toRingHom
 let slopeToLine:dJ1 k →+* lQD k:=
  e.symm.toRingHom.comp (algebraMap (dJ1 k) E)
 have hcoeff:coeff.comp slopeToLine=algebraMap (dJ1 k) E:=by
  apply RingHom.ext
  intro a
  exact e.apply_symm_apply _
 let coeffK:lQD k →+* lPZ D:=E.val.toRingHom.comp coeff
 have hcoeffK:coeffK.comp slopeToLine=algebraMap (dJ1 k) (lPZ D):=by
  change (E.val.toRingHom.comp coeff).comp slopeToLine=_
  rw[RingHom.comp_assoc,hcoeff]
  apply RingHom.ext
  intro a
  exact E.val.commutes a
 have hbase:coeffK.comp (algebraMap k (lQD k)) =
   (algebraMap (dJ1 k) (lPZ D)).comp (algebraMap k (dJ1 k)):=by
  apply RingHom.ext
  intro a
  change E.val (lTS D ht (algebraMap k (lQD k) a))=_
  rw[lTT,E.val.commutes]
  rfl
 have hs:coeffK (lTY k 0)=algebraMap (dJ1 k) (lPZ D) (lSQ k):=by
  change E.val (lTS D ht (lTY k 0))=_
  rw[lTV,E.val.commutes]
 have hi:coeffK (lTY k 1)=lWu D:=by
  change E.val (lTS D ht (lTY k 1))=_
  rw[lTU]
  rfl
 have hD (p:lP1 k) (hp:p∈D):lR0 D (lXb k p)=0:=by
  have hp':lXb k p∈lXa D:=Ideal.mem_map_of_mem _ hp
  change algebraMap (lQ4 D) (lPZ D)
   (Ideal.Quotient.mk (lXa D) (lXb k p))=0
  rw[Ideal.Quotient.eq_zero_iff_mem.mpr hp']
  exact map_zero (algebraMap (lQ4 D) (lPZ D))
 obtain⟨q,hq,hqR⟩:=lWq D (lR0 D) coeffK slopeToLine
  hcoeffK hbase hs (hi.trans (lR1 D).symm) hD
 refine lSy (R:=lQ4 D) e q hq ?_
 rintro _ ⟨a,rfl⟩
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective a
 exact hqR ⟨p,rfl⟩
theorem proof:lQv.c2:=by
 classical
 intro k _ D _ hfinite
 by_cases h:IsAlgebraic (dJ1 k) (lWu D)
 · exact Or.inl h
 · let _:=hfinite
   exact lSB D h
end Curve
end
end lQx
end
section
set_option maxSynthPendingDepth 8
namespace lQp
noncomputable section
open a6C dHs lEQ MvPolynomial
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev lPX:=MvPolynomial (Fin 4) Seeds
private def lRl:dJB →+* lPX:=
 MvPolynomial.map MvPolynomial.C
private def lUC:lPX:=
 MvPolynomial.X 2-MvPolynomial.C (MvPolynomial.X 1)
private def lRp(Q:Ideal dJB):Ideal lPX:=
 Q.map lRl⊔Ideal.span {lUC}
private abbrev lR8:Submonoid lPX:=
 Seeds⁰.map (MvPolynomial.C (σ:=Fin 4))
private def dK3(Q:Ideal dJB):Seeds →+* Polynomial (CoordinateRing Q):=
 (Polynomial.mapRingHom ((Ideal.Quotient.mk Q).comp lFW)).comp
  ((Polynomial.mapRingHom (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom).comp
   (MvPolynomial.finSuccEquiv FX 1).toRingHom)
private theorem lUR(Q:Ideal dJB):
  Function.Injective (dK3 Q)↔
   Function.Injective ((Ideal.Quotient.mk Q).comp lFW):=by
 let e:=MvPolynomial.uniqueAlgEquiv FX (Fin 1)
 let t:=MvPolynomial.finSuccEquiv FX 1
 let f:=(Ideal.Quotient.mk Q).comp lFW
 change Function.Injective
  (Polynomial.map f ∘ (Polynomial.map e.toRingHom ∘ t))↔Function.Injective f
 rw[←Polynomial.map_injective_iff]
 exact⟨fun h=>h.of_comp_right ((Polynomial.map_surjective _ e.surjective).comp t.surjective),
  fun h=>h.comp ((Polynomial.map_injective _ e.injective).comp t.injective)⟩
private theorem lUO(Q:Ideal dJB)(a:FX):
  dK3 Q (MvPolynomial.C a) =
   Polynomial.C (Ideal.Quotient.mk Q (MvPolynomial.C a)):=by
 simp[dK3,MvPolynomial.finSuccEquiv_apply,MvPolynomial.uniqueAlgEquiv,
  lFW]
private theorem lUP(Q:Ideal dJB):
  dK3 Q (MvPolynomial.X 0)=Polynomial.X:=by
 simp[dK3,MvPolynomial.finSuccEquiv_X_zero]
private theorem lUQ(Q:Ideal dJB):
  dK3 Q (MvPolynomial.X 1) =
   Polynomial.C (Ideal.Quotient.mk Q (MvPolynomial.X 2)):=by
 let e:=MvPolynomial.uniqueAlgEquiv FX (Fin 1)
 let f:=(Ideal.Quotient.mk Q).comp lFW
 change Polynomial.map f (Polynomial.map e.toRingHom
  ((MvPolynomial.finSuccEquiv FX 1) (MvPolynomial.X ((0:Fin 1).succ))))=_
 rw[MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C,Polynomial.map_C]
 have he:e (MvPolynomial.X 0)=Polynomial.X:=by
  change MvPolynomial.eval₂ Polynomial.C (fun _:Fin 1=>Polynomial.X) (MvPolynomial.X 0)=_
  rw[MvPolynomial.eval₂_X]
 change Polynomial.C (f (e (MvPolynomial.X 0)))=_
 rw[he]
 simp[f,lFW]
private def lRm(Q:Ideal dJB):lPX →+* Polynomial (CoordinateRing Q):=
 MvPolynomial.eval₂Hom (S₁:=Polynomial (CoordinateRing Q)) (dK3 Q)
  fun i=>Polynomial.C (Ideal.Quotient.mk Q (MvPolynomial.X i))
private theorem lRn(Q:Ideal dJB):
  (lRm Q).comp lRl=Polynomial.C.comp (Ideal.Quotient.mk Q):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp only[RingHom.comp_apply,lRm,lRl,MvPolynomial.map_C,
    MvPolynomial.eval₂Hom_C,lUO]
 · intro i
   simp[lRm,lRl]
private theorem lRq(Q:Ideal dJB):
  lRp Q=RingHom.ker (lRm Q):=by
 let D:=lRp Q
 let q:=Ideal.Quotient.mk (R:=lPX) D
 have hD:D≤RingHom.ker (lRm Q):=by
  apply sup_le
  · rw[Ideal.map_le_iff_le_comap]
    intro a ha
    change lRm Q (lRl a)=0
    have he:=RingHom.congr_fun (lRn Q) a
    rw[RingHom.comp_apply,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr ha,
     map_zero] at he
    exact he
  · apply(Ideal.span_singleton_le_iff_mem _).mpr
    apply RingHom.mem_ker.mpr
    simp[lUC,lRm,lUQ]
 let u:CoordinateRing Q →+* lPX ⧸ D:=
  Ideal.Quotient.lift Q (q.comp lRl)
   (fun a ha=>Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_left (Ideal.mem_map_of_mem lRl ha)))
 let v:Polynomial (CoordinateRing Q) →+* lPX ⧸ D:=
  Polynomial.eval₂RingHom u (q (MvPolynomial.C (MvPolynomial.X 0)))
 have hrel:q (MvPolynomial.X 2)=q (MvPolynomial.C (MvPolynomial.X 1)):=by
  apply sub_eq_zero.mp
  rw[←map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
   (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
 have he:v.comp (lRm Q)=q:=by
  apply MvPolynomial.ringHom_ext
  · have hC:(v.comp (lRm Q)).comp MvPolynomial.C=q.comp MvPolynomial.C:=by
     apply MvPolynomial.ringHom_ext
     · intro a
       simp only[RingHom.comp_apply,lRm,MvPolynomial.eval₂Hom_C,lUO,
        v,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,u,Ideal.Quotient.lift_mk,lRl,
        MvPolynomial.map_C]
     · intro i
       simp only[RingHom.comp_apply,lRm,MvPolynomial.eval₂Hom_C]
       fin_cases i
       · change v (dK3 Q (MvPolynomial.X 0))=q (MvPolynomial.C (MvPolynomial.X 0))
         simp[lUP,v]
       · change v (dK3 Q (MvPolynomial.X 1))=q (MvPolynomial.C (MvPolynomial.X 1))
         simp only[lUQ,v,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,u,
          Ideal.Quotient.lift_mk,RingHom.comp_apply,lRl,MvPolynomial.map_X]
         exact hrel
    exact RingHom.congr_fun hC
  · intro i
    simp only[RingHom.comp_apply,lRm,MvPolynomial.eval₂Hom_X',v,
     Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,u,Ideal.Quotient.lift_mk,
     lRl,MvPolynomial.map_X]
 refine le_antisymm hD fun a ha=>Ideal.Quotient.eq_zero_iff_mem.mp ?_
 have hv:=RingHom.congr_fun he a
 rw[RingHom.comp_apply,RingHom.mem_ker.mp ha,map_zero] at hv
 exact hv.symm
private theorem lUa:
  (algebraMap lPX lQK).comp lRl=lSN FX:=by
 change (MvPolynomial.map (algebraMap Seeds SeedField)).comp lRl=lSN FX
 apply MvPolynomial.ringHom_ext
 · intro a
   simp only[RingHom.comp_apply,lRl,lSN,MvPolynomial.map_C]
   rfl
 · intro i
   simp only[RingHom.comp_apply,lRl,lSN,MvPolynomial.map_X]
private theorem lUb(Q:Ideal dJB):
  (lRp Q).map (algebraMap lPX lQK)=lUE Q:=by
 rw[lRp,Ideal.map_sup,Ideal.map_map,lUa,
  Ideal.map_span,Set.image_singleton]
 change Q.map (lSN FX) ⊔
  Ideal.span {MvPolynomial.map (algebraMap Seeds SeedField) lUC} =
   Q.map (lSN FX)⊔Ideal.span {dJA 2}
 simp only[lUC,map_sub,MvPolynomial.map_X,MvPolynomial.map_C,dJA,dIt]
theorem lUI(Q:Ideal dJB)(hp:Q.IsPrime):
  (Function.Injective ((Ideal.Quotient.mk Q).comp lFW) →
   (lUE Q).IsPrime∧(lUE Q).comap (lSN FX)=Q) ∧
  (¬ Function.Injective ((Ideal.Quotient.mk Q).comp lFW) →
   lUE Q= ⊤):=by
 let:=hp
 have hprime:(lRp Q).IsPrime:=by
  rw[lRq]
  exact RingHom.ker_isPrime _
 constructor
 · intro hdom
   have hdisj:Disjoint (lR8:Set lPX) (lRp Q:Set lPX):=by
    apply Set.disjoint_left.mpr
    rintro a ⟨b,hb,rfl⟩ hmem
    change MvPolynomial.C b∈lRp Q at hmem
    rw[lRq,RingHom.mem_ker] at hmem
    have hz:dK3 Q b=dK3 Q 0:=by
     simpa[lRm] using hmem
    exact(mem_nonZeroDivisors_iff_ne_zero.mp hb)
     ((lUR Q).2 hdom hz)
   have hcontract:=IsLocalization.under_map_of_isPrime_disjoint lR8
    lQK hprime hdisj
   rw[lUb] at hcontract
   refine⟨lUb Q ▸ IsLocalization.isPrime_of_isPrime_disjoint lR8
    lQK _ hprime hdisj, ?_⟩
   rw[←lUa, ←Ideal.comap_comap]
   change ((lUE Q).under lPX).comap lRl=Q
   rw[hcontract,lRq]
   ext a
   change lRm Q (lRl a)=0↔a∈Q
   rw[←RingHom.comp_apply,lRn,RingHom.comp_apply,
    Polynomial.C_eq_zero,Ideal.Quotient.eq_zero_iff_mem]
 · intro hdom
   have hn:¬ Function.Injective (dK3 Q):=
    fun h=>hdom ((lUR Q).1 h)
   obtain⟨a,b,he,hab⟩:=Function.not_injective_iff.mp hn
   have hne:a-b∈Seeds⁰:=mem_nonZeroDivisors_iff_ne_zero.mpr (sub_ne_zero.mpr hab)
   let d:lR8:=⟨MvPolynomial.C (a-b),⟨a-b,hne,rfl⟩⟩
   have hd:(d:lPX)∈lRp Q:=by
    rw[lRq,RingHom.mem_ker]
    simp[d,lRm,he]
   have hmem:=Ideal.mem_map_of_mem (algebraMap lPX lQK) hd
   rw[lUb] at hmem
   exact(lUE Q).eq_top_of_isUnit_mem hmem (IsLocalization.map_units lQK d)
end
end lQp
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace lQp
noncomputable section
open a6C dHs lEQ lNu Polynomial
open scoped Classical
private theorem lXA{k l:Type} [Field k][Field l]
  (f:k →+* l)(g:MvPolynomial (Fin 2) k):
  (MvPolynomial.map f g).totalDegree≤g.totalDegree:=by
 unfold MvPolynomial.totalDegree
 exact Finset.sup_mono (MvPolynomial.support_map_subset f g)
theorem lXh{P:Jet}{s:Shape}(h:lE5 P s):
  (lXg P).natDegree≤ s.J ∧
   ∀j,((lXg P).coeff j).totalDegree≤ s.U:=by
 constructor
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro j hj
   have hzero:P.coeff j=0:=by
    apply Polynomial.ext
    intro i
    simp only[coeff_zero]
    by_contra hn
    exact(Nat.not_le_of_gt hj) (h j i hn).2.1
   simp[lXg,coeff_map,hzero]
 · intro j
   rw[lXg,coeff_map]
   change ((P.coeff j).eval₂ (MvPolynomial.map (algebraMap FX SeedField))
    (MvPolynomial.C (dIt 1))).totalDegree≤ s.U
   rw[eval₂_eq_sum,sum_def]
   apply MvPolynomial.totalDegree_finsetSum_le
   intro i hi
   rw[←map_pow]
   refine(MvPolynomial.totalDegree_mul _ _).trans ?_
   rw[MvPolynomial.totalDegree_C,add_zero]
   exact(lXA _ _).trans (h j i (mem_support_iff.mp hi)).2.2
theorem lXi(I:Ideal dJB)(P:Jet):
  Ideal.Quotient.mk (lUE I) (lRs (lXg P)) =
   Ideal.Quotient.mk (lUE I) (lSN FX (toJet P)):=by
 let q:=Ideal.Quotient.mk (lUE I)
 let f:=(q.comp (lSN FX)).comp dLk
 let g:=q.comp (MvPolynomial.rename (Fin.castLE (by decide:2≤4))).toRingHom
 have hy:f (MvPolynomial.X 2)=g (MvPolynomial.C (dIt 1)):=by
  change q (lSN FX
   ((MvPolynomial.rename (Fin.castLE (by decide:3≤4))) (MvPolynomial.X 2))) =
   q ((MvPolynomial.rename (Fin.castLE (by decide:2≤4)))
    (MvPolynomial.C (dIt 1)))
  simp only[MvPolynomial.rename_X,MvPolynomial.rename_C,lSN,MvPolynomial.map_X]
  change q (MvPolynomial.X 2)=q (MvPolynomial.C (dIt 1))
  have hmem:dJA (2:Fin 4)∈lUE I:=
   Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  have hz:=Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hz':q (MvPolynomial.X 2-MvPolynomial.C (dIt 1))=0:=hz
  exact sub_eq_zero.mp (by simpa only[RingHom.map_sub] using hz')
 have hseeds:g.comp (MvPolynomial.map (algebraMap FX SeedField))=f.comp dLl:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,g,f,dLl,dLk,lSN,
     AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.rename_C,MvPolynomial.map_C]
  · intro i
    simp only[RingHom.comp_apply,g,f,dLl,dLk,lSN,
     AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.rename_X,MvPolynomial.map_X]
    congr 2
 have hinner:g.comp (Polynomial.eval₂RingHom
   (MvPolynomial.map (algebraMap FX SeedField)) (MvPolynomial.C (dIt 1))) =
   f.comp toRoot:=by
  apply RingHom.ext
  intro A
  change g (A.eval₂ (MvPolynomial.map (algebraMap FX SeedField)) (MvPolynomial.C (dIt 1))) =
   f (A.eval₂ dLl (MvPolynomial.X 2))
  rw[Polynomial.hom_eval₂,Polynomial.hom_eval₂,hseeds,hy]
 change q ((lXg P).eval₂
   (MvPolynomial.rename (Fin.castLE (by decide:2≤4))).toRingHom (MvPolynomial.X 3)) =
  (q.comp (lSN FX)) (P.eval₂ (dLk.comp toRoot) (MvPolynomial.X 3))
 rw[Polynomial.hom_eval₂,Polynomial.hom_eval₂,lXg,Polynomial.eval₂_map]
 have houter:(q.comp (lSN FX)).comp (dLk.comp toRoot)=f.comp toRoot:=rfl
 rw[houter, ←hinner]
 simp only[g,RingHom.comp_apply,lSN,MvPolynomial.map_X]
private theorem lXw{k R ι:Type} [Field k][CommRing R]
  [Algebra k R][Fintype ι](D:Ideal R)(J:ι→Ideal R)
  [Module.Finite k (R ⧸ D)](hle:∀i,D≤J i)
  (hpair:Pairwise fun i j=>IsCoprime (J i) (J j)):
  (∑i,Module.finrank k (R ⧸ J i))≤Module.finrank k (R ⧸ D):=by
 let f (i:ι):=Ideal.Quotient.factorₐ k (hle i)
 let(i:ι):Module.Finite k (R ⧸ J i):=
  Module.Finite.of_surjective (f i).toLinearMap (Ideal.Quotient.factor_surjective (hle i))
 let F:=AlgHom.pi f
 have hF:Function.Surjective F:=by
  intro y
  obtain⟨x,hx⟩:=Ideal.quotientInfToPiQuotient_surj hpair y
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact⟨Ideal.Quotient.mk D p,funext fun i=>congrFun hx i⟩
 rw[←Module.finrank_pi_fintype]
 exact LinearMap.finrank_le_finrank_of_surjective (f:=F.toLinearMap) hF
theorem lRW{I:Ideal dJB}{P:Jet}
  (D:Ideal lQK)
  (hfinite:Module.Finite SeedField (lQK ⧸ D))
  (hcontains:∀Q∈lNB I P,D≤lUE Q)
  (hloc:∀Q:Ideal dJB,Q.IsPrime →
   lUE Q= ⊤ ∨
    ((lUE Q).IsPrime∧(lUE Q).comap (lSN FX)=Q)):
  lFh (lNB I P)≤Module.finrank SeedField (lQK ⧸ D):=by
 classical
 let S:=lNB I P
 let J (i:S):=lUE i.val
 have hle (i:S):D≤J i:=hcontains i.val i.property
 let:=hfinite
 have hq (i:S):
   J i= ⊤ ∨ ((J i).IsMaximal∧(J i).comap (lSN FX)=i.val):=by
  have hp:=(Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp i.property).1).isPrime
  rcases hloc i.val hp with htop | ⟨hprime,hcomap⟩
  · exact Or.inl htop
  · let:(J i).IsPrime:=hprime
    let:Module.Finite SeedField (lQK ⧸ J i):=
     Module.Finite.of_surjective (Ideal.Quotient.factorₐ SeedField (hle i)).toLinearMap
      (Ideal.Quotient.factor_surjective (hle i))
    exact Or.inr ⟨Ideal.Quotient.maximal_of_isField (J i)
     (IsField.of_isDomain_of_finite SeedField (lQK ⧸ J i)),hcomap⟩
 have hpair:Pairwise fun i j:S=>IsCoprime (J i) (J j):=by
  intro i j hij
  rcases hq i with htop | ⟨hmaxi,hci⟩
  · simp[Ideal.isCoprime_iff_sup_eq,htop]
  rcases hq j with htop | ⟨hmaxj,hcj⟩
  · simp[Ideal.isCoprime_iff_sup_eq,htop]
  let:=hmaxi
  let:=hmaxj
  apply Ideal.isCoprime_of_isMaximal
  intro heq
  apply hij
  apply Subtype.ext
  rw[←hci, ←hcj,heq]
 have h:=lXw (k:=SeedField) D J hle hpair
 rw[lFh, ←Finset.sum_attach]
 exact h
theorem lR5{I Q:Ideal dJB}{P:Jet}
  (hQ:Q∈lNx I P):
  lUE I⊔Ideal.span {lRs (lXg P)}≤lUE Q:=by
 have hmin:=Ideal.mem_minimalPrimesFinset.mp hQ
 have hle:I⊔Ideal.span {toJet P}≤Q:=hmin.le
 refine sup_le (sup_le_sup (Ideal.map_mono (le_sup_left.trans hle)) le_rfl) ?_
 apply(Ideal.span_singleton_le_iff_mem _).mpr
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 rw[lXi]
 apply Ideal.Quotient.eq_zero_iff_mem.mpr
 exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hle
  (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))))
end
end lQp
end
section
namespace lQp
noncomputable section
open a6C dHs lEQ lNu
def c1:Prop:=
 ∀(I:Ideal dJB),I.IsPrime→ ringKrullDim (CoordinateRing I)=2 →
  Function.Injective ((Ideal.Quotient.mk I).comp lFW) →
  ringKrullDim (dJN I)=1
def c2:Prop:=
 ∀(I:Ideal dJB),
  Module.Finite lE7 (lE0 I) →
  Module.Finite SeedField (lEY I) →
  Module.Finite (lQP SeedField) (lQZ (lUE I)) ∧
  Module.Finite (lQP SeedField) (lQ7 (lUE I)) ∧
  Module.finrank (lQP SeedField) (lQZ (lUE I)) =
   Module.finrank lE7 (lE0 I) ∧
  Module.finrank (lQP SeedField) (lQ7 (lUE I)) =
   Module.finrank SeedField (lEY I)
def c3:Prop:=
 ∀(k:Type) [Field k] (H:Ideal (MvPolynomial (Fin 4) k)) (U J:ℕ)
  (G:Polynomial (MvPolynomial (Fin 2) k)),
  H.IsPrime→ ringKrullDim (CoordinateRing H)=1 →
  Module.Finite (lQP k) (lQZ H) →
  Module.Finite (lQP k) (lQ7 H) →
  G.natDegree≤J→(∀j,(G.coeff j).totalDegree≤U)→lRs G∉H →
  Module.Finite k (CoordinateRing (H⊔Ideal.span {lRs G})) ∧
  Module.finrank k (CoordinateRing (H⊔Ideal.span {lRs G})) ≤
   U*Module.finrank (lQP k) (lQZ H) +
   J*Module.finrank (lQP k) (lQ7 H)
theorem dIQ(h1:c1)(h2:c2)(h3:c3):
  lNu.c3:=by
 classical
 intro s I P _ hI hcaps hP
 obtain⟨hprime,hcomap⟩:=(lUI I hI.prime).1 hI.lFX
 have hdim:=h1 I hI.prime hI.dimension hI.lFX
 obtain⟨hseed,hv,hseedrank,hvrank⟩:=h2 I hI.lFY hI.lFE
 obtain⟨hdeg,hcoeff⟩:=lXh hcaps
 have hproper:lRs (lXg P)∉lUE I:=by
  intro h
  have hz:=Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw[lXi] at hz
  have hmem:toJet P∈(lUE I).comap (lSN FX):=
   show lSN FX (toJet P)∈lUE I from Ideal.Quotient.eq_zero_iff_mem.mp hz
  exact hP (hcomap ▸ hmem)
 obtain⟨hfinite,hlength⟩:=
  h3 SeedField (lUE I) s.U s.J (lXg P) hprime hdim
   hseed hv hdeg hcoeff hproper
 have hmass:=lRW (I:=I) (P:=P) _ hfinite
  (fun _ hQ=>lR5 (Finset.mem_filter.mp hQ).1)
  (fun Q hp=>by
   by_cases hdom:Function.Injective ((Ideal.Quotient.mk Q).comp lFW)
   · exact Or.inr ((lUI Q hp).1 hdom)
   · exact Or.inl ((lUI Q hp).2 hdom))
 apply hmass.trans
 simpa[hseedrank,hvrank,dot,weight,lF2,Fin.sum_univ_four] using hlength
end
end lQp
end
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace lQi
noncomputable section
open a6C dHs lNu Polynomial
open scoped Polynomial
private theorem lXD{A:Type} [CommRing A][IsDomain A][Algebra FX A]
  [Algebra.FiniteType FX A](hdim:ringKrullDim A=1):
  Algebra.trdeg FX A≤1:=by
 obtain⟨d,f,hf,hfint⟩:=exists_finite_inj_algHom_of_fg FX A
 let B:=MvPolynomial (Fin d) FX
 let:Algebra B A:=f.toRingHom.toAlgebra
 let:IsScalarTower FX B A:=IsScalarTower.of_algHom f
 let:Module.Finite B A:=hfint
 let:Algebra.IsIntegral B A:=Algebra.IsIntegral.of_finite B A
 let:FaithfulSMul B A:=(faithfulSMul_iff_algebraMap_injective B A).mpr hf
 have hdB:ringKrullDim B=(d:WithBot ℕ∞):=by
  simp[B,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
   ringKrullDim_eq_zero_of_field]
 obtain⟨l,hlen⟩:=Order.le_krullDim_iff.mp hdB.ge
 have:=l.head.isPrime
 have hle:(⊥ : Ideal A).under B≤l.head.asIdeal:=by
  change Ideal.comap (algebraMap B A) ⊥ ≤ l.head.asIdeal
  rw[←RingHom.ker_eq_comap_bot,
   (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective B A)]
  exact bot_le
 obtain⟨P,_,hP,hPhead⟩:=Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
  (⊥ : Ideal A) hle
 let:P.IsPrime:=hP
 let:P.LiesOver l.head.asIdeal:=⟨hPhead.symm⟩
 obtain⟨L,hL,_,_⟩:=Ideal.exists_ltSeries_of_hasGoingUp l P
 have hle:(d:WithBot ℕ∞)≤ringKrullDim A:=
  Order.le_krullDim_iff.mpr ⟨L,hL.trans hlen⟩
 rw[hdim] at hle
 have hd:d≤1:=by exact_mod_cast hle
 have ht:=trdeg_add_eq FX B (A:=A)
 rw[trdeg_eq_zero (R:=B) (A:=A),add_zero] at ht
 rw[←ht]
 change Algebra.trdeg FX (MvPolynomial (Fin d) FX)≤1
 rw[MvPolynomial.trdeg_of_isDomain]
 simpa using (Nat.cast_le.mpr hd:(d:Cardinal.{0})≤(1:ℕ))
private def parameters{A:Type} [CommRing A][Algebra FX A](a b:A):
  Seeds →ₐ[FX] (Polynomial A):=
 ⟨MvPolynomial.eval₂Hom (C.comp (algebraMap FX A)) ![Polynomial.X,C a+Polynomial.X*C b],
  fun c=>by
   change MvPolynomial.eval₂Hom (C.comp (algebraMap FX A)) _ (MvPolynomial.C c) =
    C (algebraMap FX A c)
   rw[MvPolynomial.eval₂Hom_C,RingHom.comp_apply]⟩
@[simp] private theorem lU5 {A:Type} [CommRing A] [Algebra FX A]
  (a b:A)(c:FX):parameters a b (MvPolynomial.C c)=C (algebraMap FX A c):=
 (parameters a b).commutes c
@[simp] private theorem lU7 {A:Type} [CommRing A] [Algebra FX A]
  (a b:A):parameters a b (MvPolynomial.X 0)=Polynomial.X:=by
 simp[parameters]
@[simp] private theorem lU6 {A:Type} [CommRing A] [Algebra FX A]
  (a b:A):parameters a b (MvPolynomial.X 1)=C a+Polynomial.X*C b:=by
 simp[parameters]
private theorem lSU{A:Type} [CommRing A][Algebra FX A]{a b:A}
  (hm:¬ (IsAlgebraic FX a∧IsAlgebraic FX b)):
  Set.Infinite {c:FX | Transcendental FX (a+algebraMap FX A c*b)}:=by
 classical
 let:Infinite FX:=Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) FX)
 let z (c:FX):=a+algebraMap FX A c*b
 change Set.Infinite {c:FX | ¬ IsAlgebraic FX (z c)}
 by_cases h:∃c,IsAlgebraic FX (z c)
 · obtain⟨c,hc⟩:=h
   apply(Set.finite_singleton c).infinite_compl.mono
   intro d hd hda
   have hdc:d-c≠0:=sub_ne_zero.mpr (by simpa using hd)
   have he:z d-z c=algebraMap FX A (d-c)*b:=by
    dsimp[z]
    rw[map_sub]
    ring
   have hmul:IsAlgebraic FX (algebraMap FX A (d-c)*b):=he ▸ hda.sub hc
   have hb:IsAlgebraic FX b:=by
    have hh:=(isAlgebraic_algebraMap (A:=A) (d-c)⁻¹).mul hmul
    rwa[←mul_assoc, ←map_mul,inv_mul_cancel₀ hdc,map_one,one_mul] at hh
   have ha:IsAlgebraic FX a:=by
    have hh:=hc.sub ((isAlgebraic_algebraMap (A:=A) c).mul hb)
    simpa[z] using hh
   exact hm ⟨ha,hb⟩
 · apply Set.infinite_univ.mono
   intro c _ hc
   exact h ⟨c,hc⟩
private theorem lVa {A : Type} [CommRing A] [Algebra FX A] {a b : A}
    (hm : ¬ (IsAlgebraic FX a ∧ IsAlgebraic FX b)) :
    Function.Injective (parameters a b) := by
  classical
  apply (injective_iff_map_eq_zero (parameters a b)).mpr
  intro p hp
  let e := MvPolynomial.finSuccEquiv FX 1
  let S := MvPolynomial (Fin 1) FX
  let z (c : FX) := a + algebraMap FX A c * b
  have hinf := (lSU hm).image
    (MvPolynomial.C_injective (σ := Fin 1) (R := FX)).injOn
  have hz : e p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hinf.mono
    rintro _ ⟨c, hc, rfl⟩
    change Polynomial.eval (MvPolynomial.C c) (e p) = Polynomial.eval (MvPolynomial.C c) 0
    rw [Polynomial.eval_zero]
    let m : S →+* A := MvPolynomial.eval₂Hom (algebraMap FX A) (fun _ => z c)
    have hm_eq : m = (Polynomial.aeval (z c)).toRingHom.comp
        (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [m, MvPolynomial.uniqueAlgEquiv_apply, RingHom.comp_apply]
      · intro k
        simp [m, MvPolynomial.uniqueAlgEquiv_apply, RingHom.comp_apply]
    have hminj : Function.Injective m := by
      rw [hm_eq]
      exact (transcendental_iff_injective.mp hc).comp
        (MvPolynomial.uniqueAlgEquiv FX (Fin 1)).injective
    have hcomp : (Polynomial.evalRingHom (algebraMap FX A c)).comp (parameters a b).toRingHom =
        m.comp ((Polynomial.evalRingHom (MvPolynomial.C c)).comp e.toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change Polynomial.eval (algebraMap FX A c) (parameters a b (MvPolynomial.C r)) =
          m (Polynomial.eval (MvPolynomial.C c) (e (MvPolynomial.C r)))
        simp only [lU5, e, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
          RingHom.comp_apply, Polynomial.eval_C]
        have hr : Polynomial.eval (MvPolynomial.C c : S) (C (MvPolynomial.C r)) =
          MvPolynomial.C r := by apply Polynomial.eval_C
        exact (MvPolynomial.eval₂Hom_C (algebraMap FX A) (fun _ : Fin 1 => z c) r).symm.trans
          (congrArg m hr.symm)
      · intro k
        change Polynomial.eval (algebraMap FX A c) (parameters a b (MvPolynomial.X k)) =
          m (Polynomial.eval (MvPolynomial.C c) (e (MvPolynomial.X k)))
        have hk : k = 0 ∨ k = 1 := by fin_cases k <;> decide
        rcases hk with rfl | rfl
        · rw [lU7, Polynomial.eval_X,
            show e (MvPolynomial.X 0) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero,
            Polynomial.eval_X]
          exact (MvPolynomial.eval₂Hom_C _ _ _).symm
        · rw [lU6, show e (MvPolynomial.X 1) = C (MvPolynomial.X 0) from
            MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
          have hx : Polynomial.eval (MvPolynomial.C c : S) (C (MvPolynomial.X (0 : Fin 1))) =
            MvPolynomial.X (0 : Fin 1) := by apply Polynomial.eval_C
          calc
            _ = m (MvPolynomial.X (0 : Fin 1)) :=
              (MvPolynomial.eval₂Hom_X' (algebraMap FX A) (fun _ : Fin 1 => z c) _).symm
            _ = _ := congrArg m hx.symm
    apply (injective_iff_map_eq_zero m).mp hminj
    have h := RingHom.congr_fun hcomp p
    change Polynomial.eval (algebraMap FX A c) (parameters a b p) =
      m (Polynomial.eval (MvPolynomial.C c) (e p)) at h
    exact h.symm.trans (by rw [hp, Polynomial.eval_zero])
  exact e.injective (hz.trans (map_zero e).symm)
private theorem lU8{A:Type} [CommRing A][IsDomain A][Algebra FX A]
  [Algebra.FiniteType FX A](hdim:ringKrullDim A=1)(a b:A):
  letI:Algebra Seeds (Polynomial A):=(parameters a b).toRingHom.toAlgebra
  Algebra.IsAlgebraic Seeds (Polynomial A):=by
 let f:=parameters a b
 let:Algebra Seeds (Polynomial A):=f.toRingHom.toAlgebra
 change Algebra.IsAlgebraic Seeds (Polynomial A)
 by_cases hf:Function.Injective f
 · let:FaithfulSMul Seeds (Polynomial A):=(faithfulSMul_iff_algebraMap_injective Seeds (Polynomial A)).mpr hf
   let:IsScalarTower FX Seeds (Polynomial A):=IsScalarTower.of_algHom f
   have ht:=trdeg_add_eq FX Seeds (A:=(Polynomial A))
   have hA:=trdeg_add_eq FX A (A:=(Polynomial A))
   have he:Algebra.trdeg FX Seeds=2:=by
    simp[MvPolynomial.trdeg_of_isDomain]
   rw[he] at ht
   rw[Polynomial.trdeg_of_isDomain] at hA
   have hsmall:Algebra.trdeg FX (Polynomial A)≤2:=by
    rw[←hA]
    calc
     _≤(1:Cardinal.{0})+1:=add_le_add (lXD hdim) le_rfl
     _=2:=one_add_one_eq_two
   have hfin:(2:Cardinal.{0})+Algebra.trdeg Seeds (Polynomial A)≤2:=
    ht.le.trans hsmall
   rw[←trdeg_eq_zero_iff]
   by_contra h
   have hpos:(1:Cardinal)≤Algebra.trdeg Seeds (Polynomial A):=Cardinal.one_le_iff_ne_zero.mpr h
   have hbad:(2:Cardinal.{0})+1≤2:=(add_le_add le_rfl hpos).trans hfin
   have hn:(3:ℕ)≤2:=by exact_mod_cast hbad
   omega
 · exact Algebra.isAlgebraic_of_not_injective hf
private abbrev Over:=MvPolynomial (Fin 4) SeedField
private abbrev extend:dJB →+* Over:=MvPolynomial.map (algebraMap FX SeedField)
private abbrev dLq(Q:Ideal dJB)(u v:dJB):Ideal Over:=
 Q.map extend⊔Ideal.span {extend u+MvPolynomial.C (dIt 0)*extend v-MvPolynomial.C (dIt 1)}
private abbrev Fibre(Q:Ideal dJB)(u v:dJB):=Over ⧸ dLq Q u v
private def lSJ(Q:Ideal dJB)(u v:dJB):CoordinateRing Q →+* Fibre Q u v:=
 Ideal.quotientMap (dLq Q u v) extend (Ideal.map_le_iff_le_comap.mp le_sup_left)
private def lSK(Q:Ideal dJB)(u v:dJB):
  (Polynomial (CoordinateRing Q)) →+* Fibre Q u v:=
 Polynomial.eval₂RingHom (lSJ Q u v) (algebraMap SeedField (Fibre Q u v) (dIt 0))
private theorem lWc(Q:Ideal dJB)(u v:dJB):
  lSJ Q u v (Ideal.Quotient.mk Q u) +
   algebraMap SeedField (Fibre Q u v) (dIt 0)*lSJ Q u v (Ideal.Quotient.mk Q v) =
    algebraMap SeedField (Fibre Q u v) (dIt 1):=by
 apply sub_eq_zero.mp
 have h:Ideal.Quotient.mk (dLq Q u v)
   (extend u+MvPolynomial.C (dIt 0)*extend v-MvPolynomial.C (dIt 1))=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr
   ((show Ideal.span {_}≤dLq Q u v from le_sup_right)
    (Ideal.mem_span_singleton_self _))
 simpa only[RingHom.map_sub,RingHom.map_add,RingHom.map_mul, ←MvPolynomial.algebraMap_eq,
  Ideal.Quotient.mk_algebraMap,lSJ,Ideal.quotientMap_mk] using h
private theorem lU9(Q:Ideal dJB)(u v:dJB):
  (lSK Q u v).comp
   (parameters (Ideal.Quotient.mk Q u) (Ideal.Quotient.mk Q v)).toRingHom =
   (algebraMap SeedField (Fibre Q u v)).comp (algebraMap Seeds SeedField):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[lSK,lSJ,RingHom.comp_apply,MvPolynomial.algebraMap_eq]
   rfl
 · intro i
   fin_cases i
   · simp[lSK,RingHom.comp_apply,dIt]
   · change lSK Q u v
       (parameters (Ideal.Quotient.mk Q u) (Ideal.Quotient.mk Q v) (MvPolynomial.X 1)) =
      algebraMap SeedField (Fibre Q u v) (dIt 1)
     simp only[lU6,RingHom.map_add,RingHom.map_mul,lSK,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X,Polynomial.eval₂_C]
     exact lWc Q u v
private theorem lSt(Q:Ideal dJB)[Q.IsPrime](u v:dJB)
  (hdim:ringKrullDim (CoordinateRing Q)=1):
  Module.Finite SeedField (Fibre Q u v):=by
 let f:=parameters (Ideal.Quotient.mk Q u) (Ideal.Quotient.mk Q v)
 let:Algebra Seeds (Polynomial (CoordinateRing Q)):=f.toRingHom.toAlgebra
 have hAlg:Algebra.IsAlgebraic Seeds (Polynomial (CoordinateRing Q)):=
  lU8 (A:=CoordinateRing Q) hdim (Ideal.Quotient.mk Q u)
   (Ideal.Quotient.mk Q v)
 let J:=dLq Q u v
 let q:=Ideal.Quotient.mk J
 have hgen (i:Fin 4):IsIntegral SeedField (q (MvPolynomial.X i)):=by
  let x:=C (Ideal.Quotient.mk Q (MvPolynomial.X i))
  obtain⟨p,hp,hz⟩:=hAlg.isAlgebraic x
  refine IsAlgebraic.isIntegral
   ⟨p.map (algebraMap Seeds SeedField),
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective Seeds SeedField)).mpr hp, ?_⟩
  have h:=congrArg (lSK Q u v) hz
  have hx:lSK Q u v x=q (MvPolynomial.X i):=by
   change lSK Q u v x=Ideal.Quotient.mk (dLq Q u v) (MvPolynomial.X i)
   simp only[x,lSK,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,lSJ,
    Ideal.quotientMap_mk,MvPolynomial.map_X]
  have hcomm:=lU9 Q u v
  change (lSK Q u v).comp (algebraMap Seeds (Polynomial (CoordinateRing Q)))=_ at hcomm
  rwa[map_zero,Polynomial.aeval_def,Polynomial.hom_eval₂,hcomm,hx,
   ←Polynomial.eval₂_map, ←Polynomial.aeval_def] at h
 refine(Algebra.finite_iff_isIntegral_and_finiteType (R:=SeedField)
  (A:=Fibre Q u v)).mpr ⟨⟨?_⟩,inferInstance⟩
 intro r
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective (I:=J) r
 change IsIntegral SeedField (q p)
 induction p using MvPolynomial.induction_on with
 | C c=>
  simpa only[q, ←MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap] using
   (isIntegral_algebraMap (A:=Fibre Q u v) (x:=c))
 | add p p' hp hp'=>
  rw[RingHom.map_add]
  exact IsIntegral.add (R:=SeedField) (A:=Fibre Q u v) hp hp'
 | mul_X p i hp=>
  rw[map_mul]
  exact IsIntegral.mul (R:=SeedField) (A:=Fibre Q u v) hp (hgen i)
private theorem lSu(Q:Ideal dJB)[Q.IsPrime](u v:dJB)
  (hinj:Function.Injective (parameters (Ideal.Quotient.mk Q u) (Ideal.Quotient.mk Q v))):
  Nontrivial (Fibre Q u v):=by
 let A:=CoordinateRing Q
 let:CommRing A:=Ideal.Quotient.commRing Q
 let:IsDomain A:=Ideal.Quotient.isDomain Q
 let F:=FractionRing (Polynomial A)
 let m:(Polynomial A) →+* F:=algebraMap _ _
 let f:=parameters (Ideal.Quotient.mk Q u) (Ideal.Quotient.mk Q v)
 let g:SeedField →+* F:=IsFractionRing.lift (g:=m.comp f.toRingHom)
  ((IsFractionRing.injective (Polynomial A) F).comp hinj)
 have hg (d:Seeds):g (algebraMap Seeds SeedField d)=m (f d):=
  IsFractionRing.lift_algebraMap _ d
 let e:Over →+* F:=
  MvPolynomial.eval₂Hom g (fun i=>m (C (Ideal.Quotient.mk Q (MvPolynomial.X i))))
 have he:e.comp extend=(m.comp C).comp (Ideal.Quotient.mk Q):=by
  apply MvPolynomial.ringHom_ext
  · intro d
    have hd:algebraMap FX SeedField d=algebraMap Seeds SeedField (MvPolynomial.C d):=rfl
    simp only[e,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval₂Hom_C,hd,hg]
    exact congrArg m (f.commutes d)
  · intro i
    simp only[e,RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']
    rfl
 have hker:dLq Q u v≤RingHom.ker e:=by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro r hr
    change (e.comp extend) r=0
    rw[he]
    change m (C (Ideal.Quotient.mk Q r))=0
    rw[Ideal.Quotient.eq_zero_iff_mem.mpr hr,map_zero,map_zero]
  · intro r hr
    obtain rfl:=Set.mem_singleton_iff.mp hr
    apply RingHom.mem_ker.mpr
    have hu:=RingHom.congr_fun he u
    have hv:=RingHom.congr_fun he v
    change e (extend u)=m (C (Ideal.Quotient.mk Q u)) at hu
    change e (extend v)=m (C (Ideal.Quotient.mk Q v)) at hv
    have hC (i:Fin 2):e (MvPolynomial.C (dIt i))=m (f (MvPolynomial.X i)):=
     (MvPolynomial.eval₂Hom_C g _ _).trans (hg _)
    rw[RingHom.map_sub,RingHom.map_add,RingHom.map_mul,hu,hv,hC 0,hC 1]
    change m (C (Ideal.Quotient.mk Q u))+m (f (MvPolynomial.X 0)) *
     m (C (Ideal.Quotient.mk Q v))-m (f (MvPolynomial.X 1))=0
    simp only[f,lU7,lU6,RingHom.map_add,RingHom.map_mul]
    exact sub_self _
 let φ:Fibre Q u v →+* F:=Ideal.Quotient.lift _ e hker
 exact nontrivial_of_ne (1:Fibre Q u v) 0 (fun h=>one_ne_zero (by
  simpa only[map_one,map_zero] using congrArg φ h))
theorem proof:lNu.c1:=by
 intro Q hQ hdim hMove
 let:Q.IsPrime:=hQ
 have hm:¬ (IsAlgebraic FX (Ideal.Quotient.mk Q (MvPolynomial.X 0)) ∧
   IsAlgebraic FX (Ideal.Quotient.mk Q (MvPolynomial.X 1))):=by
  intro h
  apply hMove
  intro i
  fin_cases i
  · exact h.1
  · exact h.2
 let u:dJB:=MvPolynomial.X 0
 let v:dJB:=MvPolynomial.X 1
 have hseed:dLq Q u v=Q.map extend⊔Ideal.span {lF8 0 1}:=by
  simp[dLq,u,v,lF8]
 have hy:dLq Q (MvPolynomial.X 2) 0=Q.map extend⊔Ideal.span {dJA 2}:=by
  simp[dLq,dJA]
 have hSeed:Module.Finite SeedField (dJM Q):=by
  change Module.Finite SeedField (Over ⧸ (Q.map extend⊔Ideal.span {lF8 0 1}))
  rw[←hseed]
  exact lSt Q u v hdim
 let:Module.Finite SeedField (dJM Q):=hSeed
 let:Nontrivial (dJM Q):=by
  change Nontrivial (Over ⧸ (Q.map extend⊔Ideal.span {lF8 0 1}))
  rw[←hseed]
  exact lSu Q u v (lVa hm)
 refine⟨hSeed,Module.finrank_pos, ?_⟩
 change Module.Finite SeedField (Over ⧸ (Q.map extend⊔Ideal.span {dJA 2}))
 rw[←hy]
 exact lSt Q (MvPolynomial.X 2) 0 hdim
end
end lQi
end
section
namespace lQA
noncomputable section
open lQv
open IsDedekindDomain
variable{F K:Type} [Field F][Field K][Algebra F K]
def abZ(B:Type)[CommRing B][Algebra B K](w:Place F K):Prop:=
 ∀b:B,w.val (algebraMap B K b)≤1
def lRw{B:Type} [CommRing B][IsDedekindDomain B]
  [Algebra F B][Algebra B K][IsScalarTower F B K][IsFractionRing B K]
  (p:HeightOneSpectrum B):Place F K where
 val:=p.valuation K
 surj:=p.valuation_surjective K
 trivial c hc:=by
  rw[IsScalarTower.algebraMap_apply F B K,p.valuation_eq_one_iff_notMem]
  exact fun hm=>p.isPrime.ne_top
   (Ideal.eq_top_of_isUnit_mem _ hm ((isUnit_iff_ne_zero.mpr hc).map (algebraMap F B)))
abbrev lP4(F:Type) [Field F]:=
 (@RatFunc.inftyValuation F _ (Classical.decEq _)).valuationSubring
instance lSV (F:Type) [Field F]:Algebra F (lP4 F):=
 ((algebraMap F (RatFunc F)).codRestrict (lP4 F).toSubring fun c=>by
  classical
  change RatFunc.inftyValuation F (algebraMap F (RatFunc F) c)≤1
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw[RatFunc.algebraMap_eq_C,RatFunc.inftyValuation.C F hc]).toAlgebra
instance lSW (F:Type) [Field F]:IsScalarTower F (lP4 F) (RatFunc F):=
 IsScalarTower.of_algebraMap_eq' rfl
end
end lQA
end
section
set_option backward.isDefEq.respectTransparency false
section
namespace lQy
noncomputable section
open dHs lQs lQv
open scoped TensorProduct
private theorem lR7{E F K B:Type}
  [Field E][Field F][Field K][CommRing B][Algebra E B][Algebra F K]
  [Module.Finite E B](embed:E →+* F)(f:B →+* K)
  (hcomm:∀a,f (algebraMap E B a)=algebraMap F K (embed a))
  (hgen:∀S:IntermediateField F K,(∀b,f b∈S)→ ∀x:K,x∈S):
  Module.Finite F K∧Module.finrank F K≤Module.finrank E B:=by
 let:Algebra E F:=embed.toAlgebra
 let:Algebra E K:=((algebraMap F K).comp embed).toAlgebra
 let:IsScalarTower E F K:=IsScalarTower.of_algebraMap_eq (fun _=>rfl)
 let fAlg:B →ₐ[E] K:={ f with commutes':=hcomm }
 let q:F ⊗[E] B →ₐ[F] K:=AlgHom.liftEquiv E F B K fAlg
 let:Module.Finite F q.range:=
  Module.Finite.of_surjective q.rangeRestrict.toLinearMap q.rangeRestrict_surjective
 let S:IntermediateField F K:=q.range.toIntermediateField fun x hx=>
  q.range.inv_mem_of_algebraic
   (Subalgebra.isAlgebraic_iff_isAlgebraic_val.mp (IsAlgebraic.of_finite F (⟨x,hx⟩:q.range)))
 have hmem (b:B):f b∈S:=by
  change f b∈q.range
  exact q.mem_range.mpr ⟨1 ⊗ₜ[E] b,by simp[q,fAlg]⟩
 have hq:Function.Surjective q:=fun x=>q.mem_range.mp (hgen S hmem x)
 refine⟨Module.Finite.of_surjective q.toLinearMap hq, ?_⟩
 calc
  Module.finrank F K≤Module.finrank F (F ⊗[E] B):=
   LinearMap.finrank_le_finrank_of_surjective hq
  _=Module.finrank E B:=Module.finrank_baseChange
variable{k:Type} [Field k](D:Ideal (lP1 k))[IsDomain (lQ4 D)]
private abbrev lQM:=
 IntermediateField.adjoin (dJ1 k) ({lSv D none}:Set (lPZ D))
set_option maxHeartbeats 600000 in
private theorem lRg(S:IntermediateField (lQM D) (lPZ D))
  (hcoord:∀i,lSv D i∈S)(x:lPZ D):x∈S:=by
 let g:lP1 (dJ1 k) →+* lPZ D:=
  (algebraMap (lQ4 D) (lPZ D)).comp (Ideal.Quotient.mk (lXa D))
 have hX (i:Option (Fin 2)):g (MvPolynomial.X i)=lSv D i:=by
  simp[g,lSv,lSw,lXb]
 have hC (a:dJ1 k):g (MvPolynomial.C a)∈S:=by
  change algebraMap (lQ4 D) (lPZ D) (algebraMap (dJ1 k) (lQ4 D) a)∈S
  rw[←IsScalarTower.algebraMap_apply (dJ1 k) (lQ4 D) (lPZ D)]
  have hm:=S.algebraMap_mem (algebraMap (dJ1 k) (lQM D) a)
  exact((lQM D).val.commutes a) ▸ hm
 have hpoly (p:lP1 (dJ1 k)):g p∈S:=by
  induction p using MvPolynomial.induction_on with
  | C a=>exact hC a
  | add p q hp hq=>
   rw[g.map_add p q]
   exact S.add_mem hp hq
  | mul_X p i hp=>
   rw[g.map_mul p (MvPolynomial.X i),hX i]
   exact S.mul_mem hp (hcoord i)
 have ha (a:lQ4 D):algebraMap (lQ4 D) (lPZ D) a∈S:=by
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective (I:=lXa D) a
  exact hpoly p
 obtain⟨a,b,_,rfl⟩:=IsFractionRing.div_surjective (lQ4 D) x
 exact S.div_mem (ha a) (ha b)
set_option maxHeartbeats 600000 in
theorem proof:lQv.c3:=by
 intro k _ D _ hfinite
 let:=hfinite
 by_cases hv:IsAlgebraic (dJ1 k) (lSv D none)
 · exact Or.inl hv
 refine Or.inr ⟨hv, ?_⟩
 let F:=dJ1 k
 let K:=lPZ D
 let L:=lQM D
 let v:L:=⟨lSv D none,IntermediateField.subset_adjoin F _ (Set.mem_singleton _)⟩
 let pEval:Polynomial k →+* L:=
  Polynomial.eval₂RingHom ((algebraMap F L).comp (algebraMap k F)) v
 have hbase:(algebraMap L K).comp (algebraMap F L)=algebraMap F K:=
  RingHom.ext (lQM D).val.commutes
 have hp (p:Polynomial k):
   algebraMap L K (pEval p) =
    Polynomial.aeval (lSv D none) (Polynomial.map (algebraMap k F) p):=by
  change algebraMap L K (p.eval₂ ((algebraMap F L).comp (algebraMap k F)) v)=_
  rw[Polynomial.hom_eval₂,Polynomial.aeval_def,Polynomial.eval₂_map]
  rw[←RingHom.comp_assoc,hbase]
  rfl
 have hpInj:Function.Injective pEval:=by
  intro p q h
  apply Polynomial.map_injective (algebraMap k F) (algebraMap k F).injective
  exact(transcendental_iff_injective.mp hv)
   ((hp p).symm.trans ((congrArg (algebraMap L K) h).trans (hp q)))
 let embed:lQ8 k →+* L:=IsFractionRing.lift hpInj
 let ev:MvPolynomial (Fin 2) (lQ8 k) →+* K:=
  MvPolynomial.eval₂Hom ((algebraMap L K).comp embed) (fun i=>lSv D (some i))
 have hev:ev.comp (lXI k)=lSw D:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change ev (lXI k (MvPolynomial.C a)) =
     algebraMap (lQ4 D) K (Ideal.Quotient.mk (lXa D)
      (MvPolynomial.map (algebraMap k F) (MvPolynomial.C a)))
    rw[MvPolynomial.map_C]
    rw[show lXI k (MvPolynomial.C a)=MvPolynomial.C (algebraMap k (lQ8 k) a) from
     MvPolynomial.eval₂Hom_C _ _ _]
    rw[show ev (MvPolynomial.C (algebraMap k (lQ8 k) a)) =
     algebraMap L K (embed (algebraMap k (lQ8 k) a)) from MvPolynomial.eval₂Hom_C _ _ _]
    change algebraMap L K (embed (algebraMap k (lQ8 k) a)) =
     algebraMap (lQ4 D) K (algebraMap F (lQ4 D) (algebraMap k F a))
    have heval:embed (algebraMap k (lQ8 k) a)=pEval (Polynomial.C a):=by
     rw[IsScalarTower.algebraMap_apply k (Polynomial k) (lQ8 k) a]
     exact IsFractionRing.lift_algebraMap hpInj _
    rw[heval,hp,Polynomial.map_C,Polynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply F (lQ4 D) K (algebraMap k F a)
  · intro i
    change ev (lXI k (MvPolynomial.X i))=lSv D i
    rw[show lXI k (MvPolynomial.X i)=i.elim
     (MvPolynomial.C (algebraMap (Polynomial k) (lQ8 k) Polynomial.X)) MvPolynomial.X from
      MvPolynomial.eval₂Hom_X' _ _ i]
    cases i with
    | none=>
     change ev (MvPolynomial.C (algebraMap (Polynomial k) (lQ8 k) Polynomial.X)) =
      lSv D none
     simp only[ev,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,embed,
      IsFractionRing.lift_algebraMap,hp,Polynomial.map_X,Polynomial.aeval_X]
    | some i=>exact MvPolynomial.eval₂Hom_X' _ _ i
 let J:=D.map (lXI k)
 let f:lQ7 D →+* K:=Ideal.Quotient.lift J ev (by
  have hkill:J≤RingHom.ker ev:=by
   rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,hev]
   intro p hp
   change algebraMap (lQ4 D) K (Ideal.Quotient.mk (lXa D) (lXb k p))=0
   have hz:Ideal.Quotient.mk (lXa D) (lXb k p)=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (lXb k) hp)
   rw[hz,map_zero]
  exact fun p hp=>hkill hp)
 have hfC (a:lQ8 k):f (algebraMap (lQ8 k) (lQ7 D) a)=algebraMap L K (embed a):=by
  change ev (MvPolynomial.C a)=_
  exact MvPolynomial.eval₂Hom_C _ _ _
 refine lR7 embed f hfC fun S hS=>lRg D S ?_
 intro i
 cases i with
 | none=>exact S.algebraMap_mem v
 | some i=>
  have h:=hS (Ideal.Quotient.mk J (MvPolynomial.X i))
  change ev (MvPolynomial.X i)∈S at h
  simpa only[ev,MvPolynomial.eval₂Hom_X'] using h
end
end lQy
end
namespace lQA
noncomputable section
open lQv
open IsDedekindDomain
section
open scoped WithZero nonZeroDivisors
private theorem lXx{K:Type} [Field K]{v w:Valuation K ℤᵐ⁰}
  (h:v.IsEquiv w)(hv:Function.Surjective v)(hw:Function.Surjective w):v=w:=by
 obtain⟨x,hx⟩:=hv (WithZero.exp 1)
 have vxPow (n:ℤ):v (x^n)=WithZero.exp n:=by
  rw[map_zpow₀,hx, ←WithZero.exp_zsmul,zsmul_eq_mul,mul_one,Int.cast_id]
 have hxPos:1<w x:=by
  have hpos:v 1<v x:=by simp[hx]
  simpa only[map_one] using h.lt_iff_lt.mp hpos
 have hlogPos:0<WithZero.log (w x):=
  (WithZero.lt_log_iff_exp_lt ((zero_lt_one.trans hxPos).ne')).mpr (by simpa using hxPos)
 obtain⟨b,hb⟩:=hw (WithZero.exp 1)
 have hb':v b≠0:=h.eq_zero.ne.mpr (by simp[hb])
 have hbPow:v (x^WithZero.log (v b))=v b:=by
  rw[vxPow,WithZero.exp_log hb']
 have hmul:WithZero.log (v b)*WithZero.log (w x)=1:=by
  have heq:=congrArg WithZero.log (h.eq_iff.mp hbPow)
  simpa only[map_zpow₀,WithZero.log_zpow,zsmul_eq_mul,Int.cast_id,id_eq,hb,WithZero.log_exp] using heq
 have hlog:WithZero.log (w x)=1:=by
  have hi:IsUnit (WithZero.log (w x)):=IsUnit.of_mul_eq_one _ (by simpa[mul_comm] using hmul)
  rcases Int.isUnit_iff.mp hi with he | he<;>omega
 have hwx:w x=WithZero.exp 1:=by
  rw[←hlog,WithZero.exp_log ((zero_lt_one.trans hxPos).ne')]
 apply Valuation.ext
 intro a
 by_cases ha:a=0
 · simp[ha]
 have hxa:v (x^WithZero.log (v a))=v a:=by
  rw[vxPow,WithZero.exp_log ((map_ne_zero v).mpr ha)]
 have hwa:=h.eq_iff.mp hxa
 rw[map_zpow₀,hwx, ←WithZero.exp_zsmul,zsmul_eq_mul,mul_one,
  Int.cast_id,WithZero.exp_log ((map_ne_zero v).mpr ha)] at hwa
 exact hwa
private theorem lVi{F K:Type} [Field F][Field K][Algebra F K]
  {w w':Place F K}(h:w.val=w'.val):w=w':=by
 cases w
 cases w'
 cases h
 rfl
theorem lRx(F B K:Type)[Field F][CommRing B][IsDedekindDomain B]
  [Field K][Algebra F B][Algebra F K][Algebra B K][IsScalarTower F B K][IsFractionRing B K]:
  Function.Injective (lRw (F:=F) (K:=K):HeightOneSpectrum B→ Place F K) ∧
   ∀w:Place F K,abZ B w→ ∃p:HeightOneSpectrum B,lRw p=w:=by
 refine⟨fun _ _ h=>HeightOneSpectrum.valuation_injective K (congrArg Place.val h), ?_⟩
 intro w hw
 let O:=w.val.valuationSubring
 let f:B →+* O:=(algebraMap B K).codRestrict O.toSubring fun b=>
  (Valuation.mem_valuationSubring_iff _ _).mpr (hw b)
 let P:=(IsLocalRing.maximalIdeal O).comap f
 have hP (b:B):b∈P↔w.val (algebraMap B K b)<1:=
  Valuation.mem_maximalIdeal_iff K w.val (a:=f b)
 have hP0:P≠ ⊥ := by
  intro hp
  have hval (b:B) (hb:b≠0):w.val (algebraMap B K b)=1:=by
   refine le_antisymm (hw b) (le_of_not_gt fun hlt=>hb ?_)
   have hmem:=(hP b).mpr hlt
   simpa only[hp,Ideal.mem_bot] using hmem
  obtain⟨x,hx⟩:=w.surj (WithZero.exp (-1))
  obtain⟨n,d,hd,he⟩:=IsFractionRing.div_surjective B x
  have hn:n≠0:=by
   intro hz
   rw[hz,map_zero,zero_div] at he
   rw[←he,map_zero] at hx
   exact WithZero.exp_ne_zero hx.symm
  rw[←he,map_div₀,hval n hn,hval d (mem_nonZeroDivisors_iff_ne_zero.mp hd)] at hx
  simpa using hx.symm
 let p:HeightOneSpectrum B:=
  ⟨P,Ideal.IsPrime.comap f (K:=IsLocalRing.maximalIdeal O),hP0⟩
 have hle:(p.valuation K).valuationSubring≤O:=by
  intro x hx
  obtain⟨n,d,hnd⟩:=p.exists_primeCompl_mul_eq_of_integer x
   ((Valuation.mem_valuationSubring_iff _ _).mp hx)
  have hd1:w.val (algebraMap B K d)=1:=
   le_antisymm (hw d) (le_of_not_gt fun hlt=>d.2 ((hP d).mpr hlt))
  have he:=congrArg w.val hnd
  simp only[map_mul,hd1,mul_one] at he
  apply(Valuation.mem_valuationSubring_iff w.val x).mpr
  rw[he]
  exact hw n
 have htop:O≠ ⊤ := by
  intro h
  apply((Valuation.valuationSubring_eq_top_iff w.val).mp h)
  obtain⟨x,hx⟩:=w.surj (WithZero.exp 1)
  exact⟨x,by simp[hx],by simp[hx]⟩
 have heq:(p.valuation K).valuationSubring= O:=by
  rw[←p.valuationSubringAtPrime_eq_valuationSubring]
  exact ValuationSubring.eq_of_le_of_ne_top _ (by
   rwa[p.valuationSubringAtPrime_eq_valuationSubring]) htop
 have hequiv:(p.valuation K).IsEquiv w.val:=(Valuation.isEquiv_iff_valuationSubring ..).mpr heq
 exact⟨p,lVi (lXx hequiv (p.valuation_surjective K) w.surj)⟩
end
section
open scoped Polynomial RatFunc WithZero nonZeroDivisors
def c1:Prop:=
 ∀(F B K:Type) [Field F] [CommRing B] [IsDedekindDomain B] [Field K]
  [Algebra F B][Algebra F K][Algebra B K][IsScalarTower F B K][IsFractionRing B K]
  (a:B),a≠0→Module.Finite F (B ⧸ Ideal.span {a}) →
  ∃U:Finset (HeightOneSpectrum B),
   (∀p:HeightOneSpectrum B,p∈U↔a∈p.asIdeal) ∧
   Module.finrank F (B ⧸ Ideal.span {a}) =
    ∑p∈U,residueDegree (lRw p:Place F K) *
     boN (lRw p:Place F K) (algebraMap B K a)
def c2:Prop:=
 ∀(F:Type) [Field F] (a:lP4 F),a≠0 →
  Module.Finite F (lP4 F ⧸ Ideal.span {a}) ∧
   (Module.finrank F (lP4 F ⧸ Ideal.span {a}):ℤ) =
    -(algebraMap (lP4 F) (RatFunc F) a).intDegree
private theorem degree_one{R:Type} [CommRing R][IsDomain R](d:R→ℤ)
  (hd:∀x y:R,x≠0→y≠0→d (x*y)=d x+d y):d 1=0:=by
 have h:=hd 1 1 one_ne_zero one_ne_zero
 rw[one_mul] at h
 omega
private theorem degree_prod{R ι:Type} [CommRing R][IsDomain R](d:R→ℤ)
  (hd:∀x y:R,x≠0→y≠0→d (x*y)=d x+d y)
  (s:Finset ι)(f:ι→R)(hf:∀i∈s,f i≠0):
  d (∏i∈s,f i)= ∑i∈s,d (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[degree_one d hd]
 | insert i s hi ih=>
  have hs:∀j∈s,f j≠0:=fun j hj=>hf j (Finset.mem_insert_of_mem hj)
  rw[Finset.prod_insert hi,Finset.sum_insert hi,
   hd _ _ (hf i (Finset.mem_insert_self i s)) (Finset.prod_ne_zero_iff.mpr hs),ih hs]
private theorem lVX{F R B:Type} [Field F]
  [CommRing R][IsDomain R][IsPrincipalIdealRing R][Algebra F R]
  [CommRing B][IsDomain B][Algebra R B][Algebra F B][IsScalarTower F R B]
  [Module.Free R B][Module.Finite R B](d:R→ℤ)
  (hd:∀x y:R,x≠0→y≠0→d (x*y)=d x+d y)
  (hbase:∀a:R,a≠0→Module.Finite F (R ⧸ Ideal.span {a}) ∧
   (Module.finrank F (R ⧸ Ideal.span {a}):ℤ)=d a)
  (a:B)(ha:a≠0):
  Module.Finite F (B ⧸ Ideal.span {a}) ∧
   (Module.finrank F (B ⧸ Ideal.span {a}):ℤ)=d (Algebra.norm R a):=by
 classical
 let b:=Module.Free.chooseBasis R B
 let I:Ideal B:=Ideal.span {a}
 have hI:I≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr ha
 let s:=I.smithCoeffs b hI
 have hs (i:Module.Free.ChooseBasisIndex R B):s i≠0:=I.smithCoeffs_ne_zero b hI i
 let(i:Module.Free.ChooseBasisIndex R B):Module.Finite F (R ⧸ Ideal.span {s i}):=
  (hbase _ (hs i)).1
 have hfin:Module.Finite F (B ⧸ I):=
  Module.Finite.equiv ((I.quotientEquivPiSpan b hI).restrictScalars F).symm
 refine⟨hfin, ?_⟩
 have hsum:Module.finrank F (B ⧸ I)= ∑i,Module.finrank F (R ⧸ Ideal.span {s i}):=
  Ideal.finrank_quotient_eq_sum F b (hI:=hI)
 rw[hsum,Nat.cast_sum]
 simp_rw [(hbase _ (hs _)).2]
 rw[←degree_prod d hd Finset.univ s (fun i _=>hs i)]
 obtain⟨u,hu⟩:=associated_norm_prod_smith b ha
 have hu0:(u:R)≠0:=Units.ne_zero u
 have huTop:Ideal.span ({(u:R)}:Set R)= ⊤ := Ideal.span_singleton_eq_top.mpr u.isUnit
 have huRank:Module.finrank F (R ⧸ Ideal.span ({(u:R)}:Set R))=0:=by
  rw[huTop]
  exact Module.finrank_zero_of_subsingleton
 have huDeg:d (u:R)=0:=by simpa[huRank] using (hbase (u:R) hu0).2.symm
 rw[←hu,hd _ _ (Algebra.norm_ne_zero_iff.mpr ha) hu0,huDeg,add_zero]
section Chart
variable{F K:Type} [Field F][Field K][Algebra F K]
private def lWO(w:Place F K)(g:K):ℤ:=
 (residueDegree w:ℤ)*WithZero.log (w.val g)
private theorem lWP(w:Place F K){x y:K}(hx:x≠0)(hy:y≠0):
  lWO w (x/y)=lWO w x-lWO w y:=by
 simp only[lWO,map_div₀,WithZero.log_div ((map_ne_zero w.val).mpr hx)
  ((map_ne_zero w.val).mpr hy),mul_sub]
private theorem lR6(U:Finset (Place F K))(g:K):
  ∑w∈U,lWO w g=(lVk U g:ℤ)-(lXM U g:ℤ):=by
 simp only[lVk,lXM,Nat.cast_sum, ←Finset.sum_sub_distrib,
  Nat.cast_mul,lWO, ←mul_sub]
 refine Finset.sum_congr rfl fun w _=>congrArg ((residueDegree w:ℤ) * ·) ?_
 unfold lVn boN
 omega
private theorem lS1(h1:c1){B:Type} [CommRing B]
  [IsDedekindDomain B][Algebra F B][Algebra B K][IsScalarTower F B K][IsFractionRing B K]
  (a:B)(ha:a≠0)(hfin:Module.Finite F (B ⧸ Ideal.span {a})):
  ∃U:Finset (Place F K),
   (∀w∈U,abZ B w) ∧
   (∀w,abZ B w→w.val (algebraMap B K a)≠1→w∈U) ∧
   (∑w∈U,lWO w (algebraMap B K a)) =
    -(Module.finrank F (B ⧸ Ideal.span {a}):ℤ):=by
 obtain⟨I,hI,hsum⟩:=h1 F B K a ha hfin
 let e:HeightOneSpectrum B ↪ Place F K:=⟨lRw,(lRx F B K).1⟩
 refine⟨I.map e, ?_, ?_, ?_⟩
 · intro w hw
   obtain⟨p,_,rfl⟩:=Finset.mem_map.mp hw
   intro b
   exact p.valuation_le_one (K:=K) b
 · intro w hw hne
   obtain⟨p,rfl⟩:=(lRx F B K).2 w hw
   refine Finset.mem_map.mpr ⟨p,(hI p).mpr ?_,rfl⟩
   by_contra hn
   exact hne ((p.valuation_eq_one_iff_notMem (K:=K)).mpr hn)
 · have hpole:lVk (I.map e) (algebraMap B K a)=0:=by
    refine Finset.sum_eq_zero fun w hw=> ?_
    obtain⟨p,_,rfl⟩:=Finset.mem_map.mp hw
    have hle:=p.valuation_le_one (K:=K) a
    have hne:=(map_ne_zero (p.valuation K)).mpr
     ((map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr ha)
    have hle':WithZero.log (p.valuation K (algebraMap B K a))≤0:=
     (WithZero.log_le_iff_le_exp hne).mpr (by simpa using hle)
    have hn:lVn (e p) (algebraMap B K a)=0:=Int.toNat_of_nonpos hle'
    simp[hn]
   rw[lR6,hpole,Nat.cast_zero,zero_sub]
   congr 1
   unfold lXM
   rw[Finset.sum_map]
   exact_mod_cast hsum.symm
private theorem lS0{R:Type} [CommRing R][Algebra R K]
  (w:Place F K):
  abZ (integralClosure R K) w↔ ∀r:R,w.val (algebraMap R K r)≤1:=by
 constructor
 · intro h r
   simpa only[←IsScalarTower.algebraMap_apply R (integralClosure R K) K] using
    h (algebraMap R (integralClosure R K) r)
 · intro h a
   let O:=w.val.valuationSubring
   let:Algebra R O:=((algebraMap R K).codRestrict O.toSubring fun r=>by
    exact(Valuation.mem_valuationSubring_iff _ _).mpr (h r)).toAlgebra
   let:IsScalarTower R O K:=IsScalarTower.of_algebraMap_eq' rfl
   exact(Valuation.valuationSubring.integers w.val).isIntegral_iff_v_le_one.mp
    ((a.2:IsIntegral R (a:K)).tower_top (A:=O))
private theorem lRy(h1:c1){R L:Type}
  [CommRing R][IsDomain R][IsPrincipalIdealRing R][Algebra F R]
  [Field L][Algebra R L][IsFractionRing R L][Algebra L K][Algebra R K]
  [IsScalarTower R L K][IsScalarTower F R K][Module.Finite L K][Algebra.IsSeparable L K]
  (d:L→ℤ)(hd:∀x y:L,x≠0→y≠0→d (x*y)=d x+d y)
  (hbase:∀a:R,a≠0→Module.Finite F (R ⧸ Ideal.span {a}) ∧
   (Module.finrank F (R ⧸ Ideal.span {a}):ℤ)=d (algebraMap R L a))
  (g:K)(hg:g≠0):
  ∃U:Finset (Place F K),
   (∀w∈U, ∀r:R,w.val (algebraMap R K r)≤1) ∧
   (∀w,(∀r:R,w.val (algebraMap R K r)≤1)→w.val g≠1→w∈U) ∧
   (∑w∈U,lWO w g)= -d (Algebra.norm L g):=by
 classical
 let B:=integralClosure R K
 let:Algebra F B:=((algebraMap R B).comp (algebraMap F R)).toAlgebra
 let:IsScalarTower F R B:=IsScalarTower.of_algebraMap_eq' rfl
 let:IsScalarTower F B K:=IsScalarTower.of_algebraMap_eq fun x=>by
  change algebraMap F K x=algebraMap B K (algebraMap R B (algebraMap F R x))
  rw[←IsScalarTower.algebraMap_apply, ←IsScalarTower.algebraMap_apply]
 let:IsDedekindDomain B:=IsIntegralClosure.isDedekindDomain R L K B
 let:Module.Finite R B:=IsIntegralClosure.finite R L K B
 let:Module.IsTorsionFree R K:= .trans_faithfulSMul R L K
 let:Module.Free R B:=IsIntegralClosure.module_free R L K B
 let:IsFractionRing B K:=IsIntegralClosure.isFractionRing_of_finite_extension R L K B
 let:IsLocalization (Algebra.algebraMapSubmonoid B R⁰) K:=
  IsIntegralClosure.isLocalization R L K B
 have hArg {a:B} (ha:a≠0):
   ∃U:Finset (Place F K),(∀w∈U,abZ B w) ∧
    (∀w,abZ B w→w.val (algebraMap B K a)≠1→w∈U) ∧
    (∑w∈U,lWO w (algebraMap B K a)) =
     -d (Algebra.norm L (algebraMap B K a)):=by
  have⟨hf,hn⟩:=lVX (fun r:R=>d (algebraMap R L r))
   (fun x y hx hy=>by
    rw[map_mul]
    exact hd _ _ ((map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hx)
     ((map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hy)) hbase a ha
  obtain⟨U,hU,hsupport,hweight⟩:=lS1 (F:=F) (K:=K) h1 a ha hf
  exact⟨U,hU,hsupport,by
   rw[hweight,hn,Algebra.norm_localization R R⁰ (Rₘ:=L) (Sₘ:=K)]⟩
 obtain⟨a,b,hb,hab⟩:=IsFractionRing.div_surjective B g
 have ha:a≠0:=by
  intro hz
  apply hg
  rw[←hab,hz,map_zero,zero_div]
 have hb':b≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hb
 obtain⟨U,hU,hsU,hwU⟩:=hArg ha
 obtain⟨V,hV,hsV,hwV⟩:=hArg hb'
 have lUj (w:Place F K) (hw:w∈U ∪ V):abZ B w:=
  (Finset.mem_union.mp hw).elim (hU w) (hV w)
 have hx:algebraMap B K a≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr ha
 have hy:algebraMap B K b≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
 refine⟨U ∪ V,fun w hw=>(lS0 w).mp (lUj w hw), ?_, ?_⟩
 · intro w hw hne
   have hw':abZ B w:=(lS0 w).mpr hw
   by_contra hout
   rw[←hab,map_div₀,
    not_not.mp (mt (hsU w hw') (fun h=>hout (Finset.mem_union_left _ h))),
    not_not.mp (mt (hsV w hw') (fun h=>hout (Finset.mem_union_right _ h))),div_one] at hne
   exact hne rfl
 · have enlarge {W:Finset (Place F K)} (hW:W⊆U ∪ V) (z:K)
     (hs:∀w,abZ B w→w.val z≠1→w∈W):
     (∑w∈W,lWO w z)= ∑w∈U ∪ V,lWO w z:=
    Finset.sum_subset hW fun w hw hn=>by
     have hval:w.val z=1:=not_not.mp (mt (hs w (lUj w hw)) hn)
     simp[lWO,hval]
   have hdDiv (x y:L) (hx':x≠0) (hy':y≠0):d (x/y)=d x-d y:=by
    have h:=hd (x/y) y (div_ne_zero hx' hy') hy'
    rw[div_mul_cancel₀ _ hy'] at h
    omega
   have hnorm:Algebra.norm L (algebraMap B K a/algebraMap B K b) =
     Algebra.norm L (algebraMap B K a)/Algebra.norm L (algebraMap B K b):=by
    simp only[div_eq_mul_inv,map_mul,Algebra.norm_inv]
   rw[←hab,hnorm,hdDiv _ _ (Algebra.norm_ne_zero_iff.mpr hx)
    (Algebra.norm_ne_zero_iff.mpr hy)]
   simp_rw [lWP _ hx hy,Finset.sum_sub_distrib]
   rw[←enlarge Finset.subset_union_left _ hsU, ←enlarge Finset.subset_union_right _ hsV,
    hwU,hwV]
   omega
end Chart
private theorem lVu{F:Type} [Field F](a:(Polynomial F))(ha:a≠0):
  Module.Finite F ((Polynomial F) ⧸ Ideal.span {a}) ∧
  (Module.finrank F ((Polynomial F) ⧸ Ideal.span {a}):ℤ)=(algebraMap (Polynomial F) (RatFunc F) a).intDegree:=by
 exact⟨(AdjoinRoot.powerBasis ha).finite,by
  rw[RatFunc.intDegree_polynomial]
  exact_mod_cast (AdjoinRoot.powerBasis ha).finrank⟩
theorem lSX(F:Type)[Field F]:IsDiscreteValuationRing (lP4 F):=by
 classical
 let:IsCyclic (ℤᵐ⁰)ˣ:=
  isCyclic_of_surjective WithZero.unitsWithZeroEquiv.symm
   WithZero.unitsWithZeroEquiv.symm.surjective
 change IsDiscreteValuationRing (RatFunc.inftyValuation F).valuationSubring
 infer_instance
section RationalLine
variable{F K:Type} [Field F][Field K][Algebra F K]
local notation "Lrat" => RatFunc F
local notation "Aline" => Polynomial F
local notation "Oinf" => lP4 F
set_option maxHeartbeats 1500000 in
private theorem lV5(h1:c1)(h2:c2)
  [Algebra Lrat K][IsScalarTower F Lrat K][Module.Finite Lrat K][Algebra.IsSeparable Lrat K]
  (g:K)(hg:g≠0)(S:Finset (Place F K)):
  ∃T:Finset (Place F K),lXM S g≤lVk T g:=by
 classical
 let dHO:Algebra Oinf Lrat:=inferInstance
 let:Algebra Oinf Lrat:=dHO
 let:SMul Oinf Lrat:=dHO.toSMul
 let:IsScalarTower F Oinf Lrat:=lSW F
 let:IsDiscreteValuationRing Oinf:=lSX F
 let:Algebra Aline K:=((algebraMap Lrat K).comp (algebraMap Aline Lrat)).toAlgebra
 let:IsScalarTower Aline Lrat K:=IsScalarTower.of_algebraMap_eq' rfl
 let:IsScalarTower F Aline K:=IsScalarTower.of_algebraMap_eq fun x=>by
  change algebraMap F K x=algebraMap Lrat K (algebraMap Aline Lrat (algebraMap F Aline x))
  rw[←IsScalarTower.algebraMap_apply F Aline Lrat, ←IsScalarTower.algebraMap_apply F Lrat K]
 let:Algebra Oinf K:=((algebraMap Lrat K).comp (algebraMap Oinf Lrat)).toAlgebra
 let:IsScalarTower Oinf Lrat K:=IsScalarTower.of_algebraMap_eq' (R:=Oinf) (S:=Lrat) (A:=K) rfl
 let:IsScalarTower F Oinf K:=IsScalarTower.of_algebraMap_eq fun x=>by
  change algebraMap F K x=algebraMap Lrat K (algebraMap Oinf Lrat (algebraMap F Oinf x))
  rw[←IsScalarTower.algebraMap_apply F Oinf Lrat, ←IsScalarTower.algebraMap_apply F Lrat K]
 obtain⟨U,hU,hsU,hwU⟩:=
  lRy h1 (R:=Aline) (L:=Lrat) RatFunc.intDegree
   (fun _ _ hx hy=>RatFunc.intDegree_mul hx hy) lVu g hg
 obtain⟨V,hV,hsV,hwV⟩:=
  lRy h1 (R:=Oinf) (L:=Lrat) (fun x=> -x.intDegree)
   (fun _ _ hx hy=>by rw[RatFunc.intDegree_mul hx hy,neg_add]) (h2 F) g hg
 let restrict (w:Place F K):Valuation Lrat ℤᵐ⁰:=w.val.comap (algebraMap Lrat K)
 let(w:Place F K):(restrict w).IsTrivialOn F:=⟨fun c hc=>by
  change w.val (algebraMap Lrat K (algebraMap F Lrat c))=1
  rw[←IsScalarTower.algebraMap_apply F Lrat K]
  exact w.trivial c hc⟩
 have hnontrivial (w:Place F K):(restrict w).IsNontrivial:=by
  by_contra h
  let:w.val.IsTrivialOn Lrat:=⟨fun a ha=>by
   change restrict w a=1
   by_contra hv
   exact h ⟨a,(map_ne_zero (restrict w)).mpr ha,hv⟩⟩
  obtain⟨b,hb⟩:=w.surj (WithZero.exp 1)
  have hb0:b≠0:=by
   intro h0
   rw[h0,map_zero] at hb
   exact WithZero.exp_ne_zero hb.symm
  have hb1:w.val b≠1:=by
   rw[hb, ←WithZero.exp_zero,ne_eq,WithZero.exp_inj]
   decide
  exact(w.val.transcendental_of_ne_one Lrat b hb0 hb1)
   (Algebra.IsAlgebraic.isAlgebraic b)
 have hdisj:Disjoint U V:=by
  refine Finset.disjoint_left.mpr fun w hu hv=> ?_
  have hleO:(RatFunc.inftyValuation F).valuationSubring≤(restrict w).valuationSubring:=by
   intro a ha
   exact(Valuation.mem_valuationSubring_iff (restrict w) a).mpr (hV w hv ⟨a,ha⟩)
  have hEq:=ValuationSubring.eq_of_le_of_ne_top _ hleO
   (fun h=>((Valuation.valuationSubring_eq_top_iff (restrict w)).mp h) (hnontrivial w))
  have hle:=hU w hu Polynomial.X
  change restrict w (RatFunc.X:Lrat)≤1 at hle
  have hm:RatFunc.X∈(restrict w).valuationSubring:=
   (Valuation.mem_valuationSubring_iff _ _).mpr hle
  rw[←hEq] at hm
  have hh:=(Valuation.mem_valuationSubring_iff _ _).mp hm
  rw[RatFunc.inftyValuation.X, ←WithZero.exp_zero,WithZero.exp_le_exp] at hh
  omega
 have hcover (w:Place F K) (hw:w.val g≠1):w∈U ∪ V:=by
  rcases le_or_gt (restrict w RatFunc.X) 1 with hle | hlt
  · refine Finset.mem_union_left _ (hsU w ?_ hw)
    intro a
    exact Polynomial.valuation_le_one_of_valuation_X_le_one F hle a
  · refine Finset.mem_union_right _ (hsV w ?_ hw)
    intro a
    have h:=RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X hlt
    exact h.le_one_iff_le_one.mpr a.2
 have hsum:(∑w∈U ∪ V,lWO w g)=0:=by
  rw[Finset.sum_union hdisj,hwU,hwV]
  omega
 rw[lR6] at hsum
 have hpart:lXM S g≤lXM (U ∪ V) g:=by
  unfold lXM
  calc
   _= ∑w∈S ∩ (U ∪ V),residueDegree w*boN w g:=by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro w hw hn
    have hval:w.val g=1:=by
     by_contra hv
     exact hn (Finset.mem_inter.mpr ⟨hw,hcover w hv⟩)
    simp[boN,hval]
   _≤_:=Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _=>Nat.zero_le _)
 exact⟨U ∪ V,hpart.trans (by omega)⟩
end RationalLine
theorem dIQ(h1:c1)(h2:c2):lQv.c7:=by
 intro F K _ _ _ hsep g hg S
 obtain⟨t,ht,htFin,htSep⟩:=hsep
 let E:=IntermediateField.adjoin F {t}
 let L:=RatFunc F
 let e:L ≃ₐ[F] E:=RatFunc.algEquivOfTranscendental t ht
 let f:L →ₐ[F] K:=E.val.comp e.toAlgHom
 let:Algebra L K:=f.toRingHom.toAlgebra
 let:IsScalarTower F L K:=IsScalarTower.of_algHom f
 have hmaps:(algebraMap L K).comp e.symm.toRingHom=(RingEquiv.refl K).toRingHom.comp
   (algebraMap E K):=by
  ext x
  change (e (e.symm x):K)=(x:K)
  rw[e.apply_symm_apply]
 let:Module.Finite E K:=htFin
 let:Algebra.IsSeparable E K:=htSep
 let:Module.Finite L K:=Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) hmaps
 let:Algebra.IsSeparable L K:=
  Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl K) hmaps
 exact lV5 h1 h2 g hg S
end
end
end lQA
section
set_option maxHeartbeats 1000000
namespace kW8
noncomputable section
open a6C dHs lQs
open scoped Polynomial
private abbrev lQ9(I:Ideal dJB):=(Polynomial (CoordinateRing I))
local instance (I:Ideal dJB):CommRing (lQ9 I):=
 @AddMonoidAlgebra.commRing (CoordinateRing I) ℕ (Ideal.Quotient.commRing I) _
private def lUU(I:Ideal dJB):Seeds →+* lQ9 I:=
 MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap FX (CoordinateRing I)))
  ![Polynomial.X,Polynomial.C (lRh I 2) +
   Polynomial.X*Polynomial.C (lRh I 3)]
private theorem lU4(I:Ideal dJB):
  lUU I (MvPolynomial.X 0)=Polynomial.X:=
 MvPolynomial.eval₂Hom_X' _ _ _
private theorem lU3(I:Ideal dJB):
  lUU I (MvPolynomial.X 1)=Polynomial.C (lRh I 2) +
   Polynomial.X*Polynomial.C (lRh I 3):=
 MvPolynomial.eval₂Hom_X' _ _ _
private theorem lU2(I:Ideal dJB)
  (hvar:¬ IsAlgebraic FX (lRh I 2)∨ ¬ IsAlgebraic FX (lRh I 3)):
  Function.Injective (lUU I):=by
 let:Infinite FX:=Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) FX)
 exact kXQ (k:=FX) (A:=CoordinateRing I)
  (lRh I 2) (lRh I 3) hvar
private def toSlice(I:Ideal dJB):CoordinateRing I →+* lQc I:=
 Ideal.quotientMap (lTE I) lTF (Ideal.le_comap_map)
private def dLC(I:Ideal dJB):lQ9 I →+* lQc I:=
 Polynomial.eval₂RingHom (toSlice I) (algebraMap SeedField (lQc I) (dIt 0))
private theorem lWU(I:Ideal dJB):
  toSlice I (lRh I 2)+algebraMap SeedField (lQc I) (dIt 0) *
   toSlice I (lRh I 3)=algebraMap SeedField (lQc I) (dIt 1):=by
 let m:=Ideal.Quotient.mk (lTE I)
 change m (lTF (MvPolynomial.X 2))+m (MvPolynomial.C (dIt 0)) *
  m (lTF (MvPolynomial.X 3))=m (MvPolynomial.C (dIt 1))
 rw[←RingHom.map_mul, ←RingHom.map_add]
 congr 1
 simp[lTF]
private theorem lU0(I:Ideal dJB):
  (dLC I).comp (lUU I) =
   (algebraMap SeedField (lQc I)).comp (algebraMap Seeds SeedField):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[lUU,dLC,RingHom.comp_apply,toSlice,lTF]
   rfl
 · intro k
   fin_cases k
   · change dLC I (lUU I (MvPolynomial.X 0)) =
      algebraMap SeedField (lQc I) (dIt 0)
     rw[lU4,dLC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
   · change dLC I (lUU I (MvPolynomial.X 1)) =
      algebraMap SeedField (lQc I) (dIt 1)
     rw[lU3]
     simp only[RingHom.map_add,RingHom.map_mul,dLC,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C,Polynomial.eval₂_X]
     exact lWU I
private abbrev dJ1(I:Ideal dJB):=FractionRing (lQ9 I)
private def lRI(I:Ideal dJB)[I.IsPrime]
  (hinj:Function.Injective (lUU I)):SeedField →+* dJ1 I:=
 IsFractionRing.lift (K:=SeedField)
  (g:=(algebraMap (lQ9 I) (dJ1 I)).comp (lUU I))
  ((IsFractionRing.injective (lQ9 I) (dJ1 I)).comp hinj)
private theorem lRJ(I:Ideal dJB)[I.IsPrime]
  (hinj:Function.Injective (lUU I))(r:Seeds):
  lRI I hinj (algebraMap Seeds SeedField r) =
   algebraMap (lQ9 I) (dJ1 I) (lUU I r):=
 IsFractionRing.lift_algebraMap _ r
private def lV7(i:Option (Fin 2)):Fin 4:=
 i.elim 3 (Fin.castAdd 2)
private def lVq(I:Ideal dJB)[I.IsPrime](hinj:Function.Injective (lUU I)):
  lP1 SeedField →+* dJ1 I:=
 MvPolynomial.eval₂Hom (lRI I hinj) (fun i=>
  algebraMap (lQ9 I) (dJ1 I) (Polynomial.C (lRh I (lV7 i))))
private theorem lUf{A B:Type} [CommRing A][CommRing B]
  (f:A →+* B)(y v t:A):f (y+t*v)-f t*f v=f y:=by
 rw[←f.map_mul, ←f.map_sub,add_sub_cancel_right]
private theorem lUL(I:Ideal dJB)[I.IsPrime]
  (hinj:Function.Injective (lUU I)):
  (lVq I hinj).comp lTF =
   ((algebraMap (lQ9 I) (dJ1 I)).comp Polynomial.C).comp (Ideal.Quotient.mk I):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp only[RingHom.comp_apply,lTF,lVq,MvPolynomial.eval₂Hom_C]
   change lRI I hinj (algebraMap Seeds SeedField (MvPolynomial.C a))=_
   rw[←MvPolynomial.algebraMap_eq FX (Fin 4),Ideal.Quotient.mk_algebraMap]
   simpa only[lUU,MvPolynomial.eval₂Hom_C,RingHom.comp_apply] using
    lRJ I hinj (MvPolynomial.C a)
 · intro i
   let f:=lVq I hinj
   let m:=algebraMap (lQ9 I) (dJ1 I)
   have hX (j:Option (Fin 2)):
     f (MvPolynomial.X j)=m (Polynomial.C (lRh I (lV7 j))):=
    MvPolynomial.eval₂Hom_X' _ _ _
   have hC (j:Fin 2):f (MvPolynomial.C (dIt j))=m (lUU I (MvPolynomial.X j)):=
    (MvPolynomial.eval₂Hom_C _ _ _).trans (lRJ I hinj _)
   change f (lTF (MvPolynomial.X i))=m (Polynomial.C (lRh I i))
   rw[lTF,MvPolynomial.eval₂Hom_X']
   fin_cases i
   · exact hX (some 0)
   · exact hX (some 1)
   · change f (MvPolynomial.C (dIt 1) -
       MvPolynomial.C (dIt 0)*MvPolynomial.X none)=_
     rw[f.map_sub,f.map_mul,hC 0,hC 1,hX none,lU4,lU3]
     exact lUf (A:=lQ9 I) (B:=dJ1 I) m
      (Polynomial.C (lRh I 2)) (Polynomial.C (lRh I 3)) Polynomial.X
   · exact hX none
private def lWW(I:Ideal dJB)[I.IsPrime](hinj:Function.Injective (lUU I)):
  lQc I →+* dJ1 I:=
 Ideal.Quotient.lift (lTE I) (lVq I hinj) <| by
  change I.map lTF≤RingHom.ker (lVq I hinj)
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change ((lVq I hinj).comp lTF) a=0
  rw[lUL]
  simp[Ideal.Quotient.eq_zero_iff_mem.mpr ha]
private theorem lWX(I:Ideal dJB)[I.IsPrime]
  (hinj:Function.Injective (lUU I)):
  (lWW I hinj).comp (dLC I)=algebraMap (lQ9 I) (dJ1 I):=by
 apply Polynomial.ringHom_ext
 · intro a
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
   simpa[lWW,dLC,toSlice,RingHom.comp_apply] using
    RingHom.congr_fun (lUL I hinj) a
 · simp only[RingHom.comp_apply,dLC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
   change lWW I hinj (Ideal.Quotient.mk (lTE I)
     (MvPolynomial.C (dIt 0)))=_
   rw[lWW,Ideal.Quotient.lift_mk,lVq,MvPolynomial.eval₂Hom_C,dIt,
    lRJ,lU4]
private theorem lXe(I:Ideal dJB)[I.IsPrime]
  (hinj:Function.Injective (lUU I)):Function.Injective (dLC I):=by
 have hf:Function.Injective ((lWW I hinj).comp (dLC I)):=by
  rw[lWX]
  exact IsFractionRing.injective _ _
 exact Function.Injective.of_comp hf
private theorem lRA(I:Ideal dJB)(x:lQc I):
  ∃(q:lQ9 I) (r:Seeds),r≠0 ∧
   x*algebraMap SeedField (lQc I) (algebraMap Seeds SeedField r)=dLC I q:=by
 let:Algebra (MvPolynomial (Option (Fin 2)) Seeds) (lP1 SeedField):=
  MvPolynomial.algebraMvPolynomial
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨⟨g,m⟩,hgm⟩:=IsLocalization.surj
  (M:=(nonZeroDivisors Seeds).map (MvPolynomial.C (σ:=Option (Fin 2)))) f
 obtain⟨r,hr,hrm⟩:=m.property
 let lift:MvPolynomial (Option (Fin 2)) Seeds →+* lQ9 I:=MvPolynomial.eval₂Hom (lUU I)
  (fun i=>Polynomial.C (lRh I (lV7 i)))
 have hcomp:(dLC I).comp lift=(Ideal.Quotient.mk (lTE I)).comp
   (MvPolynomial.map (algebraMap Seeds SeedField)):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,lift,MvPolynomial.eval₂Hom_C,MvPolynomial.map_C]
    rw[←MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap]
    exact RingHom.congr_fun (lU0 I) a
  · intro i
    cases i with
    | none=>simp[lift,dLC,toSlice,lRh,lTF,RingHom.comp_apply,lV7]
    | some i=>
     fin_cases i <;>
      simp[lift,dLC,toSlice,lRh,lTF,RingHom.comp_apply,lV7]
 refine⟨lift g,r,mem_nonZeroDivisors_iff_ne_zero.mp hr, ?_⟩
 have hgm':f*MvPolynomial.C (algebraMap Seeds SeedField r) =
   MvPolynomial.map (algebraMap Seeds SeedField) g:=by
  simpa only[MvPolynomial.algebraMap_def, ←hrm,MvPolynomial.map_C] using hgm
 calc
  _=Ideal.Quotient.mk (lTE I) (f*MvPolynomial.C (algebraMap Seeds SeedField r)):=
   (map_mul _ _ _).symm
  _=_:=(congrArg (Ideal.Quotient.mk (lTE I)) hgm').trans
   (RingHom.congr_fun hcomp g).symm
private theorem lWY(I:Ideal dJB)[I.IsPrime]
  (hinj:Function.Injective (lUU I)):(lTE I).comap lTF=I:=by
 refine le_antisymm ?_ Ideal.le_comap_map
 intro a ha
 have hz:toSlice I (Ideal.Quotient.mk I a)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr ha
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 apply Polynomial.C_injective
 apply lXe I hinj
 simpa only[dLC,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,map_zero] using hz
private theorem lW0(I:Ideal dJB)[I.IsPrime]
  (hinj:Function.Injective (lUU I)):
  let:Algebra (lQ9 I) (lQc I):=(dLC I).toAlgebra
  IsLocalization ((nonZeroDivisors Seeds).map (lUU I)) (lQc I):=by
 let:Algebra (lQ9 I) (lQc I):=(dLC I).toAlgebra
 refine⟨⟨?_, ?_, ?_⟩⟩
 · rintro ⟨_,r,hr,rfl⟩
   change IsUnit ((dLC I).comp (lUU I) r)
   rw[lU0]
   apply IsUnit.map (algebraMap SeedField (lQc I))
   apply isUnit_iff_ne_zero.mpr
   simpa only[map_zero] using
    (IsFractionRing.injective Seeds SeedField).ne (mem_nonZeroDivisors_iff_ne_zero.mp hr)
 · intro x
   obtain⟨q,r,hr,hx⟩:=lRA I x
   refine⟨⟨q,⟨lUU I r,⟨r,mem_nonZeroDivisors_iff_ne_zero.mpr hr,rfl⟩⟩⟩, ?_⟩
   change x*((dLC I).comp (lUU I)) r=dLC I q
   rwa[lU0]
 · intro x y h
   exact⟨1,by rw[lXe I hinj h]⟩
private def lW6(I:Ideal dJB):lQ9 I →ₐ[FX] lQc I:=
 ⟨dLC I,fun a=>by
  change dLC I (Polynomial.C (algebraMap FX (CoordinateRing I) a))=_
  have h:=RingHom.congr_fun (lU0 I) (MvPolynomial.C a)
  simp only[RingHom.comp_apply,lUU,MvPolynomial.eval₂Hom_C] at h
  exact h⟩
private theorem lWZ(I:Ideal dJB)[I.IsPrime][IsDomain (lQc I)]
  (d:ℕ)(hdim:ringKrullDim (CoordinateRing I)=((d+1:ℕ):WithBot ℕ∞))
  (hinj:Function.Injective (lUU I)):
  ringKrullDim (lQc I)=(d:WithBot ℕ∞):=by
 let:Algebra (lQ9 I) (lQc I):=(dLC I).toAlgebra
 have:=lW0 I hinj
 have hAlg:Algebra.IsAlgebraic (lQ9 I) (lQc I):=
  IsLocalization.isAlgebraic _ ((nonZeroDivisors Seeds).map (lUU I))
 exact kXd (k:=FX) (E:=SeedField) (A:=CoordinateRing I)
  (B:=lQc I) (lW6 I) (lXe I hinj) hAlg (kXP FX) d hdim
theorem proof:lQs.c1:=by
 intro I d hprime hdim hvar
 let:I.IsPrime:=hprime
 have hinj:=lU2 I hvar
 let:Algebra (lQ9 I) (lQc I):=(dLC I).toAlgebra
 have:=lW0 I hinj
 have hM:(nonZeroDivisors Seeds).map (lUU I)≤nonZeroDivisors (lQ9 I):=by
  rintro _ ⟨r,hr,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
   (fun h=>(mem_nonZeroDivisors_iff_ne_zero.mp hr) (hinj (h.trans (map_zero _).symm)))
 have:IsDomain (lQc I):=IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
 exact⟨(Ideal.Quotient.isDomain_iff_prime _).mp inferInstance,
  lWZ I d hdim hinj,lWY I hinj⟩
end
end kW8
end
end
section
set_option maxHeartbeats 800000
namespace lQt
noncomputable section
open a6C dHs lEQ lQs MvPolynomial
open scoped nonZeroDivisors
private abbrev lP3(k:Type)[Field k]:=MvPolynomial (Fin 4) k
private abbrev lQa(k:Type)[Field k]:=MvPolynomial (Fin 2) k
private abbrev lQI(k:Type)[Field k]:=MvPolynomial (Fin 2) (lQa k)
private abbrev lQ0(k:Type)[Field k]:=MvPolynomial (Fin 2) (lQD k)
attribute [local instance] MvPolynomial.algebraMvPolynomial
local instance lS8 (k:Type) [Field k]:
  IsFractionRing (lQI k) (lQD (lQD k)):=by
 let M:Submonoid (lQI k):=(nonZeroDivisors (lQa k)).map C
 have:IsLocalization M (lQ0 k):=
  MvPolynomial.isLocalization (nonZeroDivisors (lQa k)) (lQD k)
 have hcomap:(nonZeroDivisors (lQ0 k)).comap
   (algebraMap (lQI k) (lQ0 k))=nonZeroDivisors (lQI k):=by
  have hinj:Function.Injective (algebraMap (lQI k) (lQ0 k)):=
   MvPolynomial.map_injective _ (IsFractionRing.injective (lQa k) (lQD k))
  ext z
  simp only[Submonoid.mem_comap,mem_nonZeroDivisors_iff_ne_zero,map_ne_zero_iff _ hinj]
 change IsLocalization (nonZeroDivisors (lQI k)) (lQD (lQD k))
 rw[←hcomap]
 exact IsLocalization.localization_localization_isLocalization_of_has_all_units M
  (nonZeroDivisors (lQ0 k)) (lQD (lQD k)) (fun _ hu=>hu.mem_nonZeroDivisors)
private def lUS:Fin 4 ≃ Fin 2 ⊕ Fin 2 where
 toFun:= ![Sum.inl 0,Sum.inr 0,Sum.inl 1,Sum.inr 1]
 invFun:=Sum.elim ![0,2] ![1,3]
 left_inv:=by
  intro i
  fin_cases i<;>rfl
 right_inv:=by
  rintro (i | i)<;>fin_cases i<;>rfl
private def polynomialEquiv(k:Type)[Field k]:lP3 k ≃+* lQI k:=
 ((renameEquiv k lUS).trans (sumAlgEquiv k (Fin 2) (Fin 2))).toRingEquiv
private def lS6(k:Type)[Field k]:
  FractionRing (lP3 k) ≃+* lQD (lQD k):=
 IsFractionRing.ringEquivOfRingEquiv (polynomialEquiv k)
private theorem lS7(k:Type)[Field k](x:lP3 k):
  lS6 k (algebraMap (lP3 k) (FractionRing (lP3 k)) x) =
   algebraMap (lQ0 k) (lQD (lQD k))
    (algebraMap (lQI k) (lQ0 k) (polynomialEquiv k x)):=by
 rw[←IsScalarTower.algebraMap_apply]
 exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (polynomialEquiv k) x
private abbrev lP6:=lQD SeedField
private abbrev lRE:=lS6 FX
private theorem lRF(a:FX):
  lRE (algebraMap FX lE7 a) =
   algebraMap SeedField lP6 (algebraMap FX SeedField a):=by
 change lRE (algebraMap (lP3 FX) lE7 (C a))=_
 rw[lS7]
 change algebraMap (lQ0 FX) lP6
  (algebraMap (lQI FX) (lQ0 FX) (sumAlgEquiv FX _ _ (rename lUS (C a))))=_
 rw[rename_C,sumAlgEquiv_C_inl,MvPolynomial.algebraMap_def,map_C]
 rfl
private theorem lRH(i:Fin 2):
  lRE (lGe (![0,2] i))=lTY SeedField i:=by
 have hi:lUS (![0,2] i)=Sum.inl i:=by fin_cases i<;>rfl
 unfold lGe lTY
 rw[lS7]
 change algebraMap (lQ0 FX) lP6 (algebraMap (lQI FX) (lQ0 FX)
  (sumAlgEquiv FX _ _ (rename lUS (MvPolynomial.X (![0,2] i)))))=_
 rw[rename_X,hi,sumAlgEquiv_X_inl,MvPolynomial.algebraMap_def,map_X]
private theorem lRG(i:Fin 2):
  lRE (lGe (![1,3] i)) =
   algebraMap SeedField lP6 (dIt i):=by
 have hi:lUS (![1,3] i)=Sum.inr i:=by fin_cases i<;>rfl
 unfold lGe dIt
 rw[lS7]
 change algebraMap (lQ0 FX) lP6 (algebraMap (lQI FX) (lQ0 FX)
  (sumAlgEquiv FX _ _ (rename lUS (MvPolynomial.X (![1,3] i)))))=_
 rw[rename_X,hi,sumAlgEquiv_X_inr,MvPolynomial.algebraMap_def,map_C]
 rfl
private def lSh:lP1 SeedField →+* lP1 lP6:=
 MvPolynomial.map (algebraMap SeedField lP6)
private def lXs:lE6 →+* lP1 lP6:=
 eval₂Hom (C.comp lRE.toRingHom)
  ![MvPolynomial.X (some 0),MvPolynomial.X (some 1),
   C (lRE (lGe 3))-C (lRE (lGe 1))*MvPolynomial.X none,
   MvPolynomial.X none]
private theorem lXv:Function.Surjective lXs:=by
 let includeFree:lP1 lP6 →+* lE6:=
  eval₂Hom (C.comp lRE.symm.toRingHom)
   (fun i=>i.elim (MvPolynomial.X 3) (fun j=>MvPolynomial.X (![0,1] j)))
 have h:lXs.comp includeFree=RingHom.id _:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[includeFree,lXs]
  · rintro (_ | i)
    · simp[includeFree,lXs]
    · fin_cases i<;>simp[includeFree,lXs]
 intro p
 exact⟨includeFree p,DFunLike.congr_fun h p⟩
private theorem lXt:
  lXs.comp lF1=lSh.comp lTF:=by
 have h1:=lRG 0
 have h3:=lRG 1
 change lRE (lGe 1)=_ at h1
 change lRE (lGe 3)=_ at h3
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[lXs,lF1,lSh,lTF,lRF]
 · intro i
   fin_cases i<;>simp[lXs,lF1,lSh,lTF,h1,h3]
private theorem lXu(I:Ideal dJB):
  (I.map lF1⊔Ideal.span {lF4,lF3}).map lXs =
   lWp (lTE I):=by
 have h0:=lRH 0
 have h2:=lRH 1
 change lRE (lGe 0)=_ at h0
 change lRE (lGe 2)=_ at h2
 have hseed:lXs lF4 =
   MvPolynomial.X (some 0)+C (lTY SeedField 0)*MvPolynomial.X (some 1)-C (lTY SeedField 1):=by
  simp[lF4,lXs,h0,h2]
 have hjet:lXs lF3=0:=by
  simp[lF3,lXs]
 simp[lWp,lTE, ←show lSh =
  MvPolynomial.map (algebraMap SeedField lP6) from rfl,
  Ideal.span_insert,Ideal.map_sup,Ideal.map_span,Set.image_singleton,
  Ideal.map_map,lXt,hseed,hjet]
private theorem lSE{F G M N:Type} [Field F][Field G]
  [AddCommGroup M][AddCommGroup N][Module F M][Module G N][Module.Finite F M]
  {σ:F →+* G}(l:M →ₛₗ[σ] N)(hl:Function.Surjective l):
  Module.Finite G N∧Module.finrank G N≤Module.finrank F M:=by
 refine⟨Module.Finite.of_surjective l hl, ?_⟩
 let b:=Module.finBasis F M
 have hspan:Submodule.span G (Set.range (l ∘ b))= ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  obtain⟨x,rfl⟩:=hl y
  rw[Set.range_comp]
  exact Submodule.image_span_subset_span l _ ⟨x,by rw[b.span_eq];trivial,rfl⟩
 simpa using finrank_le_of_span_eq_top hspan
theorem proof:lQs.c2:=by
 intro I hfinite
 let _:=hfinite
 let J:=I.map lF1⊔Ideal.span {lF4,lF3}
 let J':=lWp (lTE I)
 have h:J≤J'.comap lXs:=
  Ideal.map_le_iff_le_comap.mp (lXu I).le
 let q:lEZ I →+* lQZ (lTE I):=Ideal.quotientMap J' lXs h
 let l:lEZ I →ₛₗ[lRE.toRingHom] lQZ (lTE I):=
  { q.toAddMonoidHom with
    map_smul':=by
     intro a x
     change q (a•x)=lRE a•q x
     rw[Algebra.smul_def a x,Algebra.smul_def (lRE a) (q x),map_mul]
     congr 1
     change Ideal.quotientMap J' lXs h (Ideal.Quotient.mk J (C a)) =
      Ideal.Quotient.mk J' (C (lRE a))
     rw[Ideal.quotientMap_mk]
     simp[lXs] }
 have hl:Function.Surjective l:=Ideal.quotientMap_surjective (H:=h) lXv
 exact lSE l hl
end
end lQt
end
section
namespace lQw
noncomputable section
open dHs lQs lQv
open Polynomial
open scoped TensorProduct nonZeroDivisors
variable{k A:Type} [Field k][CommRing A][Algebra k A]
abbrev lVt(A:Type) [CommRing A]:(Polynomial A) →+* FractionRing ((Polynomial A)):=
 algebraMap _ _
private theorem lXy[IsDomain A]:
  ∃g:(A ⊗[k] dJ1 k) →+* FractionRing ((Polynomial A)),
   Function.Injective g ∧
   (∀a:A,g (a ⊗ₜ[k] 1)=lVt A (C a)) ∧
   (∀p:(Polynomial k),g (1 ⊗ₜ[k] algebraMap (Polynomial k) (dJ1 k) p) =
    lVt A (p.map (algebraMap k A))):=by
 let P:=(Polynomial k)
 let M:=nonZeroDivisors P
 let R:=A ⊗[k] P
 let ι:P →ₐ[k] R:=Algebra.TensorProduct.includeRight
 let S:=Localization (M.map ι)
 let e:(Polynomial A) ≃ₐ[A] R:=polyEquivTensor' k A
 let E:=IsLocalization.tensorProductEquivOfMapIncludeRight k A M (dJ1 k) S
 let j:=(lVt A).comp e.symm.toRingHom
 have hj:Function.Injective j:=(IsFractionRing.injective _ _).comp e.symm.injective
 have he (a:A) (p:P):j (a ⊗ₜ[k] p) =
   lVt A (C a*p.map (algebraMap k A)):=by
  change lVt A ((polyEquivTensor k A).symm (a ⊗ₜ[k] p))=_
  rw[polyEquivTensor_symm_apply_tmul_eq_smul,Algebra.smul_def]
  rfl
 have hu:∀p:M.map ι,IsUnit (j p):=by
  rintro ⟨_,p,hp,rfl⟩
  change IsUnit (j (1 ⊗ₜ[k] p))
  rw[he,map_one,one_mul]
  apply isUnit_iff_ne_zero.mpr
  exact(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
   ((Polynomial.map_ne_zero_iff (algebraMap k A).injective).mpr (nonZeroDivisors.ne_zero hp))
 let g:S →+* FractionRing ((Polynomial A)):=IsLocalization.lift hu
 have hg (r:R):g (algebraMap R S r)=j r:=IsLocalization.lift_eq _ _
 have hg_inj:Function.Injective g:=
  (IsLocalization.lift_injective_iff (S:=S) (hg:=hu)).mpr
   (fun x y=>⟨fun h=>by rw[←hg, ←hg];exact congrArg g h,
    fun h=>congrArg (algebraMap R S) (hj h)⟩)
 refine⟨g.comp E.toRingHom,hg_inj.comp E.injective, ?_, ?_⟩
 · intro a
   change g (E (a ⊗ₜ[k] (1:dJ1 k)))=_
   rw[←map_one (algebraMap P (dJ1 k)),
    IsLocalization.tensorProductEquivOfMapIncludeRight_tmul,hg,he,
    Polynomial.map_one,mul_one]
 · intro p
   change g (E ((1:A) ⊗ₜ[k] algebraMap P (dJ1 k) p))=_
   rw[IsLocalization.tensorProductEquivOfMapIncludeRight_tmul,hg,he,map_one,one_mul]
theorem lXd(D:Ideal (lP1 k))[D.IsPrime]:
  let A:=CoordinateRing D
  let L:=FractionRing ((Polynomial A))
  ∃g:lQ4 D →+* L,
   Function.Injective g ∧
   (∀f:lP1 k,g (lSi D f) =
    lVt A (C (Ideal.Quotient.mk D f))) ∧
   (∀p:(Polynomial k),g (algebraMap (dJ1 k) (lQ4 D)
     (algebraMap (Polynomial k) (dJ1 k) p)) =
    lVt A (p.map (algebraMap k A))):=by
 dsimp only
 let A:=CoordinateRing D
 let e:(A ⊗[k] dJ1 k) ≃+* lQ4 D:=
  (Algebra.TensorProduct.comm k A (dJ1 k)).toRingEquiv.trans
   (lW7 D).toRingEquiv
 obtain⟨g,hg,ha,hp⟩:=lXy (k:=k) (A:=A)
 refine⟨g.comp e.symm.toRingHom, ?_, ?_, ?_⟩
 · change Function.Injective (fun x=>g (e.symm x))
   exact hg.comp e.symm.injective
 · intro f
   have he:e (Ideal.Quotient.mk D f ⊗ₜ[k] (1:dJ1 k))=lSi D f:=by
    change lW7 D (Algebra.TensorProduct.comm k A (dJ1 k)
     (Ideal.Quotient.mk D f ⊗ₜ[k] (1:dJ1 k)))=_
    rw[Algebra.TensorProduct.comm_tmul]
    exact lW8 D f
   rw[←he]
   change g (e.symm (e _))=_
   rw[RingEquiv.symm_apply_apply]
   exact ha _
 · intro p
   have he:e (1 ⊗ₜ[k] algebraMap (Polynomial k) (dJ1 k) p) =
    algebraMap (dJ1 k) (lQ4 D) (algebraMap (Polynomial k) (dJ1 k) p):=by
    change lW7 D (Algebra.TensorProduct.comm k A (dJ1 k)
     (1 ⊗ₜ[k] algebraMap (Polynomial k) (dJ1 k) p))=_
    rw[Algebra.TensorProduct.comm_tmul]
    exact(lW7 D).commutes _
   rw[←he]
   change g (e.symm (e _))=_
   rw[RingEquiv.symm_apply_apply]
   exact hp _
end
end lQw
end
section
set_option backward.isDefEq.respectTransparency false
namespace lQu
noncomputable section
open a6C dHs lEQ lQs MvPolynomial
open scoped TensorProduct
private abbrev Parameters(k:Type)[Field k]:=MvPolynomial (Fin 2) k
private abbrev lQM(k:Type)[Field k]:=FractionRing (Parameters k)
private def lTy(k:Type)[Field k]:Parameters k →+* Polynomial (Parameters k):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
  ![Polynomial.C (MvPolynomial.X 1)-Polynomial.C (MvPolynomial.X 0)*Polynomial.X,
   Polynomial.X]
private theorem lTB(k:Type)[Field k]:
  Function.Injective (lTy k):=by
 let s:Parameters k →+* Parameters k:=MvPolynomial.eval₂Hom MvPolynomial.C ![0,MvPolynomial.X 0]
 let r:Polynomial (Parameters k) →+* Parameters k:=Polynomial.eval₂RingHom s (MvPolynomial.X 1)
 have hr:r.comp (lTy k)=RingHom.id _:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[r,s,lTy,RingHom.comp_apply]
  · intro i
    fin_cases i<;>simp[r,s,lTy]
 exact Function.LeftInverse.injective (g:=r) (fun p=>RingHom.congr_fun hr p)
private def lTz(k:Type)[Field k]:
  Parameters k →+* lQ8 (lQM k):=
 (algebraMap (Polynomial (lQM k)) (lQ8 (lQM k))).comp
  ((Polynomial.mapRingHom (algebraMap (Parameters k) (lQM k))).comp (lTy k))
private theorem lTA(k:Type)[Field k]:
  Function.Injective (lTz k):=by
 change Function.Injective
  (algebraMap (Polynomial (lQM k)) (lQ8 (lQM k)) ∘
   Polynomial.map (algebraMap (Parameters k) (lQM k)) ∘ lTy k)
 exact(IsFractionRing.injective _ _).comp
  ((Polynomial.map_injective _ (IsFractionRing.injective _ _)).comp (lTB k))
private def lTa(k:Type)[Field k]:
  lQM k →+* lQ8 (lQM k):=
 IsFractionRing.lift (lTA k)
private theorem lTc(k:Type)[Field k](q:Parameters k):
  lTa k (algebraMap (Parameters k) (lQM k) q) =
   lTz k q:=
 IsFractionRing.lift_algebraMap _ q
private theorem lTd(k:Type)[Field k](a:k):
  lTa k (algebraMap k (lQM k) a) =
   algebraMap (lQM k) (lQ8 (lQM k)) (algebraMap k (lQM k) a):=by
 change lTa k (algebraMap (Parameters k) (lQM k) (MvPolynomial.C a))=_
 rw[lTc]
 simp only[lTz,RingHom.comp_apply,lTy,MvPolynomial.eval₂Hom_C,
  Polynomial.coe_mapRingHom,Polynomial.map_C]
 exact(IsScalarTower.algebraMap_apply (lQM k) (Polynomial (lQM k))
  (lQ8 (lQM k)) (algebraMap k (lQM k) a)).symm
private theorem lRD(k:Type)[Field k](a:lQM k):
  algebraMap (Polynomial (lQM k)) (lQ8 (lQM k)) (Polynomial.C a) =
   algebraMap (lQM k) (lQ8 (lQM k)) a:=
 (IsScalarTower.algebraMap_apply (lQM k) (Polynomial (lQM k))
  (lQ8 (lQM k)) a).symm
private theorem lTC(k:Type)[Field k]:
  lTy k (MvPolynomial.X 0) =
   Polynomial.C (MvPolynomial.X 1)-Polynomial.C (MvPolynomial.X 0)*Polynomial.X:=by
 simp[lTy]
private theorem lTf(k:Type)[Field k]:
  lTa k (algebraMap (Parameters k) (lQM k) (MvPolynomial.X 1)) =
   algebraMap (Polynomial (lQM k)) (lQ8 (lQM k)) Polynomial.X:=by
 rw[lTc]
 simp[lTz,lTy]
private theorem lUe{R S F A:Type} [CommRing R][CommRing S][CommRing F][CommRing A]
  (m:R →+* S)(j:Polynomial S →+* F)(i:S →+* F)(c:F →+* A)
  (hi:∀x,j (Polynomial.C x)=i x)(t b:R):
  c (i (m b))-c (i (m t))*c (j Polynomial.X) =
   c (j (Polynomial.map m (Polynomial.C b-Polynomial.C t*Polynomial.X))):=by
 simp only[Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
  map_sub,map_mul,hi]
private theorem lWV:
  (lXI SeedField).comp lTF =
   (MvPolynomial.map (lTa FX)).comp lFO:=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[RingHom.comp_apply,lXI,lTF,lFO,lTd]
 · intro i
   fin_cases i <;>
    simp[RingHom.comp_apply,lXI,lTF,lFO,dIt,lTf]
   simp only[lTc,lTz,RingHom.comp_apply,
    Polynomial.coe_mapRingHom,lTC]
   exact lUe (algebraMap Seeds SeedField)
    (algebraMap (Polynomial SeedField) (lQ8 SeedField))
    (algebraMap SeedField (lQ8 SeedField)) MvPolynomial.C (lRD FX)
    (MvPolynomial.X 0) (MvPolynomial.X 1)
private theorem fDX(I:Ideal dJB):
  (lTE I).map (lXI SeedField) =
   (I.map lFO).map (MvPolynomial.map (lTa FX)):=by
 rw[lTE,Ideal.map_map,Ideal.map_map,lWV]
private def lSk{k E σ:Type} [Field k][Field E][Algebra k E]
  (J:Ideal (MvPolynomial σ k)):
  E ⊗[k] CoordinateRing J ≃ₐ[E]
   CoordinateRing (J.map (MvPolynomial.map (algebraMap k E))):=by
 let e:E ⊗[k] MvPolynomial σ k ≃ₐ[E] MvPolynomial σ E:=
  MvPolynomial.algebraTensorAlgEquiv k E
 have he:(e:E ⊗[k] MvPolynomial σ k →+* MvPolynomial σ E).comp
   (Algebra.TensorProduct.includeRight (R:=k) (A:=E) (B:=MvPolynomial σ k):
    MvPolynomial σ k →+* E ⊗[k] MvPolynomial σ k) =
   MvPolynomial.map (algebraMap k E):=by
  apply RingHom.ext
  intro p
  change e (1 ⊗ₜ[k] p)=_
  simp[e]
 refine(Algebra.TensorProduct.tensorQuotientEquiv (R:=k) E (MvPolynomial σ k) E J).trans
  (Ideal.quotientEquivAlg _ _ e ?_)
 rw[←he, ←Ideal.map_map]
 rfl
private theorem lSo{k E σ:Type} [Field k][Field E][Algebra k E]
  (J:Ideal (MvPolynomial σ k))[Module.Finite k (CoordinateRing J)]:
  Module.Finite E (CoordinateRing (J.map (MvPolynomial.map (algebraMap k E)))) ∧
  Module.finrank E (CoordinateRing (J.map (MvPolynomial.map (algebraMap k E)))) =
   Module.finrank k (CoordinateRing J):=by
 let e:=(lSk (E:=E) J).toLinearEquiv
 exact⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
  e.finrank_eq.symm.trans Module.finrank_baseChange⟩
theorem proof:lQs.c3:=by
 intro I hI
 let:Algebra SeedField (lQ8 SeedField):=(lTa FX).toAlgebra
 obtain⟨hfinite,hrank⟩:=lSo (E:=lQ8 SeedField) (I.map lFO)
 change Module.Finite (lQ8 SeedField) (CoordinateRing ((lTE I).map (lXI SeedField))) ∧
  Module.finrank (lQ8 SeedField) (CoordinateRing ((lTE I).map (lXI SeedField))) ≤
   Module.finrank SeedField (lEY I)
 rw[fDX]
 exact⟨hfinite,hrank.le⟩
end
end lQu
end
section
set_option maxHeartbeats 500000
namespace lQr
noncomputable section
open a6C dHs lEQ lQp MvPolynomial
open scoped nonZeroDivisors TensorProduct
attribute [local instance] MvPolynomial.algebraMvPolynomial
private abbrev lQ6:=lQP SeedField
private abbrev lQ5:=MvPolynomial (Fin 4) lQ6
private abbrev dJX:=MvPolynomial (Fin 4) FX
private abbrev lQH:=MvPolynomial (Fin 2) Seeds
private abbrev lQF:=MvPolynomial (Fin 2) SeedField
private def indices:Fin 4 ≃ Fin 2 ⊕ Fin 2:=
 (Equiv.swap 1 2).trans (finSumFinEquiv (m:=2) (n:=2)).symm
private def nest(k:Type)[Field k]:
  MvPolynomial (Fin 4) k ≃+* MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k):=
 ((renameEquiv k indices).trans (sumAlgEquiv k (Fin 2) (Fin 2))).toRingEquiv
private theorem lRL(k:Type)[Field k]:
  ∃e:RingEquiv (FractionRing (MvPolynomial (Fin 4) k)) (lQP (lQP k)),
   ∀p:MvPolynomial (Fin 4) k,
    e (algebraMap (MvPolynomial (Fin 4) k) (FractionRing (MvPolynomial (Fin 4) k)) p) =
     algebraMap (MvPolynomial (Fin 2) (lQP k)) (lQP (lQP k))
      (algebraMap (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) k))
       (MvPolynomial (Fin 2) (lQP k)) (nest k p)):=by
 let P:=MvPolynomial (Fin 2) k
 let H:=FractionRing P
 let B:=MvPolynomial (Fin 4) k
 let N:=MvPolynomial (Fin 2) P
 let S:=MvPolynomial (Fin 2) H
 let F:=FractionRing B
 let T:=FractionRing S
 let D:Submonoid N:=P⁰.map MvPolynomial.C
 have:IsLocalization D S:=MvPolynomial.isLocalization P⁰ H
 have hinj:Function.Injective (algebraMap N S):=
  MvPolynomial.map_injective _ (IsFractionRing.injective P H)
 have hcomap:S⁰.comap (algebraMap N S)=N⁰:=by
  ext x
  simp only[Submonoid.mem_comap,mem_nonZeroDivisors_iff_ne_zero,map_ne_zero_iff _ hinj]
 have:IsFractionRing N T:=by
  change IsLocalization N⁰ T
  rw[←hcomap]
  exact IsLocalization.localization_localization_isLocalization_of_has_all_units D
   S⁰ T (fun _ hu=>hu.mem_nonZeroDivisors)
 let s:B ≃+* N:=nest k
 let e:F ≃+* T:=IsFractionRing.ringEquivOfRingEquiv s
 refine⟨e,fun p=> ?_⟩
 change e (algebraMap B F p)=algebraMap S T (algebraMap N S (s p))
 rw[←IsScalarTower.algebraMap_apply N S T]
 exact IsFractionRing.ringEquivOfRingEquiv_algebraMap s p
private def coefficients:RingEquiv lE7 lQ6:=
 (lRL FX).choose
private theorem lRQ(p:dJX):
  coefficients (algebraMap dJX lE7 p) =
   algebraMap lQF lQ6 (algebraMap lQH lQF (nest FX p)):=
 (lRL FX).choose_spec p
private theorem lRP(x:FX):
  coefficients (algebraMap FX lE7 x) =
   algebraMap SeedField lQ6 (algebraMap FX SeedField x):=by
 change coefficients (algebraMap dJX lE7 (C x))=_
 rw[lRQ]
 change algebraMap lQF lQ6
  (algebraMap lQH lQF (sumAlgEquiv _ _ _ (renameEquiv FX indices (C x))))=_
 rw[renameEquiv_apply,rename_C,sumAlgEquiv_C_inl,MvPolynomial.algebraMap_def,map_C]
 rfl
private theorem lRR{i:Fin 4}{j:Fin 2}(h:indices i=Sum.inl j):
  coefficients (lGe i)=lVj SeedField j:=by
 rw[lGe,lRQ]
 change algebraMap lQF lQ6
  (algebraMap lQH lQF (sumAlgEquiv _ _ _ (renameEquiv FX indices (MvPolynomial.X i))))=_
 rw[renameEquiv_apply,rename_X,h,sumAlgEquiv_X_inl,
  MvPolynomial.algebraMap_def,map_X]
 rfl
private theorem lRN{i:Fin 4}{j:Fin 2}(h:indices i=Sum.inr j):
  coefficients (lGe i)=algebraMap SeedField lQ6 (dIt j):=by
 rw[lGe,lRQ]
 change algebraMap lQF lQ6
  (algebraMap lQH lQF (sumAlgEquiv _ _ _ (renameEquiv FX indices (MvPolynomial.X i))))=_
 rw[renameEquiv_apply,rename_X,h,sumAlgEquiv_X_inr,
  MvPolynomial.algebraMap_def,map_C]
 rfl
private def lRi:lE6 ≃+* lQ5:=
 MvPolynomial.mapEquiv (Fin 4) coefficients
private theorem lRj:
  lRi.toRingHom.comp lF1=(lSN SeedField).comp (lSN FX):=by
 apply MvPolynomial.ringHom_ext
 · intro x
   simp only[RingHom.comp_apply,lF1,lSN,map_C]
   change lRi (C (algebraMap FX lE7 x)) =
    C (algebraMap SeedField lQ6 (algebraMap FX SeedField x))
   rw[lRi,mapEquiv_apply,map_C]
   exact congrArg C (lRP x)
 · intro i
   simp[lRi,lF1,lSN]
private theorem lUD:
  lRi (MvPolynomial.X 2-C (lGe 3))=lSN SeedField (dJA 2):=by
 have hy:=lRN (i:=3) (j:=1) rfl
 simp[lRi,mapEquiv_apply,lSN,dJA,hy]
private theorem lWo:
  lRi lF4 =
   MvPolynomial.X 0+C (lVj SeedField 0)*MvPolynomial.X 1-C (lVj SeedField 1):=by
 have hs:=lRR (i:=0) (j:=0) rfl
 have ht:=lRR (i:=2) (j:=1) rfl
 simp[lRi,mapEquiv_apply,lF4,hs,ht]
private theorem lR9:
  lRi (MvPolynomial.X 3-C (lGe 2))=MvPolynomial.X 3-C (lVj SeedField 1):=by
 have hv:=lRR (i:=2) (j:=1) rfl
 simp[lRi,mapEquiv_apply,hv]
private def lSF(I:Ideal dJB)(cut:lE6):Ideal lE6:=
 I.map lF1⊔Ideal.span {cut,MvPolynomial.X 2-C (lGe 3)}
private theorem lSG(I:Ideal dJB)(cut:lE6):
  (lSF I cut).map lRi.toRingHom =
   (lUE I).map (lSN SeedField)⊔Ideal.span {lRi cut}:=by
 simp only[lSF,lUE,Ideal.span_insert,Ideal.map_sup,Ideal.map_span,
  Set.image_singleton,Ideal.map_map,lRj]
 rw[show lRi.toRingHom (MvPolynomial.X 2-C (lGe 3)) =
  lSN SeedField (dJA 2) from lUD]
 let J:=I.map ((lSN SeedField).comp (lSN FX))
 let A:=Ideal.span {lRi cut}
 let B:=Ideal.span {lSN SeedField (dJA 2)}
 change J⊔(A⊔B)=(J⊔B)⊔A
 rw[sup_assoc,sup_comm B A]
private theorem transport{J:Ideal lE6}{J':Ideal lQ5}
  (hJ:J'=J.map lRi.toRingHom)
  (hfinite:Module.Finite lE7 (CoordinateRing J)):
  Module.Finite lQ6 (CoordinateRing J') ∧
   Module.finrank lQ6 (CoordinateRing J') =
    Module.finrank lE7 (CoordinateRing J):=by
 let e:=Ideal.quotientEquiv J J' lRi hJ
 have hcomm:
   (algebraMap lQ6 (CoordinateRing J')).comp coefficients.toRingHom =
    e.toRingHom.comp (algebraMap lE7 (CoordinateRing J)):=by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.mk J' (C (coefficients x)) =
   Ideal.Quotient.mk J' (lRi (C x))
  rw[lRi,mapEquiv_apply,map_C]
  rfl
 let f:CoordinateRing J →ₛₗ[coefficients.toRingHom] CoordinateRing J':=
  { toFun:=e
    map_add':=e.map_add
    map_smul':=fun c x=>by
     have hc:=RingHom.congr_fun hcomm c
     simp only[RingHom.comp_apply] at hc
     calc
      e (c•x)=e (algebraMap lE7 (CoordinateRing J) c*x):=
       congrArg e (Algebra.smul_def c x)
      _=e (algebraMap lE7 (CoordinateRing J) c)*e x:=e.map_mul _ _
      _=algebraMap lQ6 (CoordinateRing J') (coefficients.toRingHom c)*e x:=
       congrArg (fun y=>y*e x) hc.symm
      _=coefficients.toRingHom c•e x:=(Algebra.smul_def _ _).symm }
 let _:=hfinite
 exact⟨Module.Finite.of_surjective f e.surjective,
  (Algebra.finrank_eq_of_equiv_equiv coefficients e hcomm).symm⟩
private theorem lWH(I:Ideal dJB)
  (hfinite:Module.Finite lE7 (lE0 I)):
  Module.Finite lQ6 (lQZ (lUE I)) ∧
   Module.finrank lQ6 (lQZ (lUE I)) =
    Module.finrank lE7 (lE0 I):=by
 apply transport (J:=lSF I lF4) _ hfinite
 rw[lSG,lWo]
private def lTt:Fin 2→Fin 4:=
 Equiv.swap 2 3 ∘ Fin.natAdd 2
private def lTa:SeedField →+* lE7:=
 IsFractionRing.map (K:=SeedField) (L:=lE7)
  (j:=(rename (R:=FX) lTt).toRingHom)
  (rename_injective _ ((Equiv.swap 2 3).injective.comp (Fin.natAdd_injective 2 2)))
private theorem lTb(i:Fin 2):
  lTa (dIt i)=lGe (lTt i):=by
 unfold lTa dIt lGe IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp
private theorem lTe(x:FX):
  lTa (algebraMap FX SeedField x)=algebraMap FX lE7 x:=by
 change lTa (algebraMap Seeds SeedField (C x)) =
  algebraMap dJX lE7 (C x)
 unfold lTa IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp
private def lTk:lE6 →ₐ[lE7] MvPolynomial (Fin 2) lE7:=
 aeval ![MvPolynomial.X 0,MvPolynomial.X 1,C (lGe 3),C (lGe 2)]
private def lWs:MvPolynomial (Fin 2) lE7 →ₐ[lE7] lE6:=
 rename (Fin.castAdd 2)
private theorem lTn:Function.Surjective lTk:=by
 have he:lTk.comp lWs=AlgHom.id _ _:=by
  apply algHom_ext
  intro i
  fin_cases i<;>simp[lTk,lWs]
 intro p
 exact⟨lWs p,DFunLike.congr_fun he p⟩
private def lTj:lE6:=MvPolynomial.X 3-C (lGe 2)
private theorem lTm:
  RingHom.ker lTk.toRingHom=Ideal.span {lTj,MvPolynomial.X 2-C (lGe 3)}:=by
 let J:Ideal lE6:=Ideal.span {lTj,MvPolynomial.X 2-C (lGe 3)}
 let q:=Ideal.Quotient.mkₐ lE7 J
 have hy:q (MvPolynomial.X 2)=q (C (lGe 3)):=by
  apply sub_eq_zero.mp
  rw[←map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
 have hv:q (MvPolynomial.X 3)=q (C (lGe 2)):=by
  apply sub_eq_zero.mp
  rw[←map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp[lTj]))
 have he:(q.comp lWs).comp lTk=q:=by
  apply algHom_ext
  intro i
  fin_cases i<;>simp[lTk,lWs,algHom_C,hy,hv]
 apply le_antisymm
 · intro p hp
   apply Ideal.Quotient.eq_zero_iff_mem.mp
   change q p=0
   rw[←DFunLike.congr_fun he p]
   change q (lWs (lTk p))=0
   rw[show lTk p=0 from hp,map_zero,map_zero]
 · apply Ideal.span_le.mpr
   intro p hp
   change p∈({lTj,MvPolynomial.X 2-C (lGe 3)}:Set lE6) at hp
   simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at hp
   rcases hp with rfl | rfl<;>simp[RingHom.mem_ker,lTj,lTk,algebraMap_eq]
private theorem lTl:
  lTk.toRingHom.comp lF1=(MvPolynomial.map lTa).comp lFO:=by
 apply MvPolynomial.ringHom_ext
 · intro x
   simp[lTk,lF1,lFO,algebraMap_eq,lTe]
 · intro i
   have h₀:lTt 0=3:=rfl
   have h₁:lTt 1=2:=rfl
   fin_cases i<;>simp[lTk,lF1,lFO,lTb,h₀,h₁]
section BaseChange
variable{k L σ:Type*} [Field k][Field L][Algebra k L]
private def lSn(I:Ideal (MvPolynomial σ k)):
  L ⊗[k] (MvPolynomial σ k ⧸ I) ≃ₐ[L]
   MvPolynomial σ L ⧸ I.map (MvPolynomial.map (algebraMap k L)):=by
 let e:=MvPolynomial.algebraTensorAlgEquiv (σ:=σ) k L
 refine(Algebra.TensorProduct.tensorQuotientEquiv L (MvPolynomial σ k) L I).trans
  (Ideal.quotientEquivAlg _ _ e ?_)
 change I.map (MvPolynomial.map (algebraMap k L)) =
  (I.map (Algebra.TensorProduct.includeRight (A:=L)).toRingHom).map
   e.toRingEquiv.toRingHom
 rw[Ideal.map_map]
 congr 1
 apply RingHom.ext
 intro p
 change MvPolynomial.map (algebraMap k L) p=e (1 ⊗ₜ[k] p)
 simp[e]
end BaseChange
private theorem lSH(I:Ideal dJB)
  (hfinite:Module.Finite SeedField (lEY I)):
  Module.Finite lE7 (CoordinateRing (lSF I lTj)) ∧
   Module.finrank lE7 (CoordinateRing (lSF I lTj)) =
    Module.finrank SeedField (lEY I):=by
 let:Algebra SeedField lE7:=lTa.toAlgebra
 let J:Ideal (MvPolynomial (Fin 2) lE7):=
  (I.map lFO).map (MvPolynomial.map lTa)
 let f:=(Ideal.Quotient.mkₐ lE7 J).comp lTk
 have hmap:(I.map lF1).map lTk.toRingHom=J:=by
  dsimp only[J]
  rw[Ideal.map_map,Ideal.map_map,lTl]
 have hker:RingHom.ker f.toRingHom=lSF I lTj:=by
  change Ideal.comap lTk.toRingHom (RingHom.ker (Ideal.Quotient.mk J))=_
  have hsurj:Function.Surjective lTk.toRingHom:=lTn
  rw[Ideal.mk_ker, ←hmap,Ideal.comap_map_of_surjective _ hsurj,
   ←RingHom.ker_eq_comap_bot,lTm]
  rfl
 let e:CoordinateRing (lSF I lTj) ≃ₐ[lE7] CoordinateRing J:=
  (Ideal.quotientEquivAlgOfEq lE7 hker.symm).trans
   (Ideal.quotientKerAlgEquivOfSurjective (f:=f)
    (Ideal.Quotient.mk_surjective.comp lTn))
 let t:lE7 ⊗[SeedField] lEY I ≃ₐ[lE7] CoordinateRing J:=
  lSn (I.map lFO)
 let u:=(t.trans e.symm).toLinearEquiv
 let _:=hfinite
 refine⟨Module.Finite.of_surjective u.toLinearMap u.surjective, ?_⟩
 rw[←u.finrank_eq,Module.finrank_baseChange]
private theorem lSa(I:Ideal dJB)
  (hfinite:Module.Finite SeedField (lEY I)):
  Module.Finite lQ6 (lQ7 (lUE I)) ∧
   Module.finrank lQ6 (lQ7 (lUE I)) =
    Module.finrank SeedField (lEY I):=by
 obtain⟨hf,hr⟩:=lSH I hfinite
 have hm:(lUE I).map (lSN SeedField) ⊔
   Ideal.span {MvPolynomial.X 3-C (lVj SeedField 1)} =
   (lSF I lTj).map lRi.toRingHom:=by
  rw[lSG,lTj,lR9]
 obtain⟨h,r⟩:=transport hm hf
 exact⟨h,r.trans hr⟩
theorem proof:lQp.c2:=by
 intro I ho hj
 obtain⟨hs,rs⟩:=lWH I ho
 obtain⟨hv,rv⟩:=lSa I hj
 exact⟨hs,hv,rs,rv⟩
end
end lQr
end
section
set_option backward.isDefEq.respectTransparency false
section
namespace kW9
noncomputable section
open lQv IsDedekindDomain IsLocalRing WithZero
open UniqueFactorizationMonoid
open scoped Classical WithZero
variable{F B K:Type} [Field F][CommRing B][IsDedekindDomain B][Field K]
 [Algebra F B][Algebra F K][Algebra B K][IsScalarTower F B K][IsFractionRing B K]
private def lRc(p:HeightOneSpectrum B):Place F K:=
 ⟨p.valuation K,p.valuation_surjective K,(Valuation.IsTrivialOn.of_le_one
  (p.valuation K) fun c=>by
   rw[IsScalarTower.algebraMap_apply F B K]
   exact p.valuation_le_one (algebraMap F B c)).eq_one⟩
private theorem lRd:Function.Injective (lRc (F:=F) (K:=K) (B:=B)):=
 fun _ _ h=>HeightOneSpectrum.valuation_injective K (congrArg Place.val h)
private theorem lRe(p:HeightOneSpectrum B){b:B}(hb:b≠0):
  boN (lRc (F:=F) (K:=K) p) (algebraMap B K b) =
   multiplicity p.asIdeal (Ideal.span {b}):=by
 change (-log (p.valuation K (algebraMap B K b))).toNat=_
 simp only[p.valuation_of_algebraMap,p.intValuation_eq_exp_neg_multiplicity hb,
  log_exp,neg_neg,Int.toNat_natCast]
private theorem lVO[Algebra.FiniteType F B](p:HeightOneSpectrum B)(n:ℕ):
  Module.finrank F (B ⧸ p.asIdeal^n) =
   n*residueDegree (lRc (F:=F) (K:=K) p):=by
 let w:=lRc (F:=F) (K:=K) p
 let V:=w.val.valuationSubring
 let:Algebra B V:=((algebraMap B K).codRestrict V.toSubring
  (p.valuation_le_one (K:=K))).toAlgebra
 let:IsScalarTower F B V:=IsScalarTower.of_algebraMap_eq fun c=>by
  apply Subtype.ext
  exact IsScalarTower.algebraMap_apply F B K c
 let e:p.valuationSubringAtPrime K ≃ₐ[B] V:=
  { RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
     (p.valuationSubringAtPrime_eq_valuationSubring (K:=K))) with
    commutes':=fun _=>Subtype.ext rfl }
 let:IsLocalization p.asIdeal.primeCompl V:=
  IsLocalization.isLocalization_of_algEquiv p.asIdeal.primeCompl e
 let:IsDiscreteValuationRing V:=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B p.ne_bot V
 let:p.asIdeal.IsMaximal:=p.isMaximal
 let q (j:ℕ):=(IsLocalization.AtPrime.equivQuotMaximalIdealPow p.asIdeal V j).restrictScalars F
 let qres:(B ⧸ p.asIdeal) ≃ₐ[F] ResidueField V:=
  (Ideal.quotientEquivAlgOfEq F (pow_one p.asIdeal).symm).trans
   ((q 1).trans (Ideal.quotientEquivAlgOfEq F (pow_one (maximalIdeal V))))
 let:Module.Finite F (B ⧸ p.asIdeal):=finite_quotient p.asIdeal p.ne_bot
 let:Module.Finite F (ResidueField V):=Module.Finite.equiv qres.toLinearEquiv
 let:Module.Finite F (B ⧸ p.asIdeal^n):=finite_quotient _ (pow_ne_zero _ p.ne_bot)
 let:Module.Finite F (V ⧸ maximalIdeal V^n):=Module.Finite.equiv (q n).toLinearEquiv
 have hres:Module.length (ResidueField F) (ResidueField V) =
   Module.finrank F (ResidueField V):=by
  rw[←Module.length_eq_of_surjective (R:=ResidueField F)
   (residue_surjective (R:=F)),Module.length_eq_finrank]
 have hlen:=IsLocalRing.length_restrictScalars F V (V ⧸ maximalIdeal V^n)
 rw[Module.length_eq_finrank,IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,hres] at hlen
 change Module.finrank F (B ⧸ p.asIdeal^n)=n*Module.finrank F (ResidueField V)
 rw[(q n).toLinearEquiv.finrank_eq]
 exact_mod_cast hlen
private abbrev lP2(I:Ideal B):=(factors I).toFinset
private def lSp{I:Ideal B}(p:lP2 I):HeightOneSpectrum B:=
 HeightOneSpectrum.ofPrime (prime_of_factor p.val (Multiset.mem_toFinset.mp p.property))
theorem lUp[Algebra.FiniteType F B](b:B)(hb:b≠0):
  ∃S:Finset (Place F K),
   Module.finrank F (B ⧸ Ideal.span {b})=lXM S (algebraMap B K b):=by
 let I:=Ideal.span {b}
 have hI:I≠ ⊥ := by simpa only[I,ne_eq,Ideal.span_singleton_eq_bot] using hb
 let n (p:lP2 I):=(factors I).count p.val
 let e:=IsDedekindDomain.quotientEquivPiFactors hI
 let eF:(B ⧸ I) ≃ₐ[F] ∀p:lP2 I,B ⧸ p.val^n p:=
  { e with
    commutes':=fun c=>by
     funext p
     change e (Ideal.Quotient.mk _ (algebraMap F B c)) p =
      Ideal.Quotient.mk _ (algebraMap F B c)
     rw[IsDedekindDomain.quotientEquivPiFactors_mk] }
 let w:lP2 I ↪ Place F K:=
  ⟨fun p=>lRc (lSp p),fun _ _ h=>
   Subtype.ext (congrArg HeightOneSpectrum.asIdeal (lRd h))⟩
 refine⟨Finset.univ.map w, ?_⟩
 have(p:lP2 I):Module.Finite F (B ⧸ p.val^n p):=
  finite_quotient _ (pow_ne_zero _ (lSp p).ne_bot)
 rw[eF.toLinearEquiv.finrank_eq,Module.finrank_pi_fintype,lXM,Finset.sum_map]
 apply Finset.sum_congr rfl
 intro p _
 have hn:boN (w p) (algebraMap B K b)=n p:=by
  rw[show w p=lRc (lSp p) from rfl,lRe _ hb]
  change multiplicity (lSp p).asIdeal I=(factors I).count (lSp p).asIdeal
  rw[factors_eq_normalizedFactors,HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hI]
 rw[hn,mul_comm]
 exact lVO (F:=F) (K:=K) (lSp p) (n p)
end
end kW9
end
section
set_option maxSynthPendingDepth 8
namespace lQq
noncomputable section
open a6C dHs lEQ lQp
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
private theorem lTM
  {R S:Type} [CommRing R][CommRing S][Algebra R S]
  [Algebra.IsIntegral R S][FaithfulSMul R S](l:LTSeries (PrimeSpectrum R)):
  ∃L:LTSeries (PrimeSpectrum S),
   L.length=l.length∧L.last.asIdeal.under R=l.last.asIdeal:=by
 induction l using RelSeries.inductionOn' with
 | singleton p=>
  have:=p.isPrime
  have hle:(⊥ : Ideal S).under R≤p.asIdeal:=by
   change Ideal.comap (algebraMap R S) ⊥ ≤ p.asIdeal
   rw[←RingHom.ker_eq_comap_bot,
    (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R S)]
   exact bot_le
  obtain⟨P,_,hP,hPp⟩:=Ideal.exists_ideal_over_prime_of_isIntegral
   p.asIdeal (⊥ : Ideal S) hle
  exact⟨RelSeries.singleton _ ⟨P,hP⟩,rfl,hPp⟩
 | snoc l p hp ih=>
  obtain⟨L,hlen,hlast⟩:=ih
  have:=p.isPrime
  have hlt:l.last<p:=hp
  obtain⟨P,hLP,hP,hPp⟩:=Ideal.exists_ideal_over_prime_of_isIntegral
   p.asIdeal L.last.asIdeal (hlast.trans_le hlt.le)
  have hnext:L.last<(⟨P,hP⟩:PrimeSpectrum S):=by
   refine lt_of_le_of_ne hLP fun heq=>hlt.ne (PrimeSpectrum.ext_iff.mpr ?_)
   exact hlast.symm.trans ((congrArg (fun x:PrimeSpectrum S=>x.asIdeal.under R) heq).trans hPp)
  exact⟨L.snoc ⟨P,hP⟩ hnext,by simp[RelSeries.snoc,hlen],by simpa using hPp⟩
private theorem kXc(k A:Type)[Field k][CommRing A][IsDomain A]
  [Algebra k A][Algebra.FiniteType k A]:
  ∃d:ℕ,ringKrullDim A=(d:WithBot ℕ∞)∧Algebra.trdeg k A=(d:Cardinal):=by
 obtain⟨d,g,hginj,hgfin⟩:=exists_finite_inj_algHom_of_fg k A
 let R:=MvPolynomial (Fin d) k
 let:Algebra R A:=g.toRingHom.toAlgebra
 let:Module.Finite R A:=hgfin
 let:Algebra.IsIntegral R A:=Algebra.IsIntegral.of_finite R A
 let:FaithfulSMul R A:=(faithfulSMul_iff_algebraMap_injective R A).mpr hginj
 let:IsScalarTower k R A:=IsScalarTower.of_algebraMap_eq fun a=>(g.commutes a).symm
 have hdim:ringKrullDim R=(d:WithBot ℕ∞):=by
  simp[R,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
 refine⟨d, ?_, ?_⟩
 · rw[←hdim]
   apply le_antisymm
   · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
     intro a b hab
     exact Ideal.IsIntegral.under_lt_under (R:=R) (show a.asIdeal<b.asIdeal from hab)
   · rw[hdim]
     obtain⟨l,hlen⟩:=Order.le_krullDim_iff.mp hdim.ge
     obtain⟨L,hL,_⟩:=lTM (S:=A) l
     exact Order.le_krullDim_iff.mpr ⟨L,hL.trans hlen⟩
 · let:Algebra.IsAlgebraic R A:=Algebra.IsAlgebraic.of_finite R A
   simpa[R,trdeg_eq_zero (R:=R) (A:=A),Cardinal.mk_fin] using
    (trdeg_add_eq (A:=A) k R).symm
private abbrev lPX:=MvPolynomial (Fin 4) Seeds
private abbrev lR8:Submonoid lPX:=
 Seeds⁰.map (MvPolynomial.C (σ:=Fin 4))
private def lRl:dJB →+* lPX:=
 MvPolynomial.map MvPolynomial.C
private def lRr:lPX:=
 MvPolynomial.X 2-MvPolynomial.C (MvPolynomial.X 1)
private def dK3(I:Ideal dJB):Seeds →+* Polynomial (CoordinateRing I):=
 MvPolynomial.eval₂Hom (Polynomial.C.comp ((Ideal.Quotient.mk I).comp MvPolynomial.C))
  ![Polynomial.X,Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X 2))]
private def lRm(I:Ideal dJB):lPX →+* Polynomial (CoordinateRing I):=
 MvPolynomial.eval₂Hom (dK3 I)
  (fun i=>Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i)))
private theorem lRn(I:Ideal dJB):
  (lRm I).comp lRl=Polynomial.C.comp (Ideal.Quotient.mk I):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp[lRm,lRl,dK3]
 · intro i
   simp[lRm,lRl]
private theorem lRo(I:Ideal dJB):Function.Surjective (lRm I):=by
 let u:=Polynomial.eval₂RingHom lRl
  (MvPolynomial.C (MvPolynomial.X 0):lPX)
 have he:(lRm I).comp u=Polynomial.mapRingHom (Ideal.Quotient.mk I):=by
  apply Polynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,u,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
     Polynomial.coe_mapRingHom,Polynomial.map_C]
    exact RingHom.congr_fun (lRn I) a
  · simp[u,lRm,dK3]
 have hs:Function.Surjective ((lRm I).comp u):=by
  rw[he]
  exact Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
 exact Function.Surjective.of_comp (f:=lRm I) (g:=u) hs
private theorem lUa:
  (algebraMap lPX lQK).comp lRl=lSN FX:=by
 change (MvPolynomial.map (algebraMap Seeds SeedField)).comp lRl=lSN FX
 apply MvPolynomial.ringHom_ext
 · intro a
   simp only[RingHom.comp_apply,lRl,lSN,MvPolynomial.map_C]
   rfl
 · intro i
   simp only[RingHom.comp_apply,lRl,lSN,MvPolynomial.map_X]
private theorem lUc:
  algebraMap lPX lQK lRr=dJA 2:=by
 change MvPolynomial.map (algebraMap Seeds SeedField) lRr=dJA 2
 simp only[lRr,map_sub,MvPolynomial.map_X,MvPolynomial.map_C,dJA,dIt]
private abbrev dHK(I:Ideal dJB):=CoordinateRing (lUE I)
private def lVU(I:Ideal dJB):CoordinateRing I →+* dHK I:=
 Ideal.Quotient.lift I ((Ideal.Quotient.mk (lUE I)).comp (lSN FX))
  (fun _ ha=>Ideal.Quotient.eq_zero_iff_mem.mpr
   (Ideal.mem_sup_left (Ideal.mem_map_of_mem (lSN FX) ha)))
private def lVr(I:Ideal dJB):Polynomial (CoordinateRing I) →+* dHK I:=
 Polynomial.eval₂RingHom (lVU I)
  (Ideal.Quotient.mk (lUE I) (MvPolynomial.C (dIt 0)))
private theorem lVs(I:Ideal dJB)(a:dJB):
  lVr I (Polynomial.C (Ideal.Quotient.mk I a)) =
   Ideal.Quotient.mk (lUE I) (lSN FX a):=by
 simp only[lVr,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,lVU,
  Ideal.Quotient.lift_mk]
 rfl
private theorem lUJ(I:Ideal dJB):
  Ideal.Quotient.mk (lUE I) (MvPolynomial.X 2) =
   Ideal.Quotient.mk (lUE I) (MvPolynomial.C (dIt 1)):=by
 apply sub_eq_zero.mp
 rw[←RingHom.map_sub,Ideal.Quotient.eq_zero_iff_mem]
 exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton (dJA 2)))
private theorem lSf(I:Ideal dJB):
  (Ideal.Quotient.mk (lUE I)).comp (algebraMap lPX lQK) =
   (lVr I).comp (lRm I):=by
 let q:=Ideal.Quotient.mk (lUE I)
 let f:lPX →+* lQK:=MvPolynomial.map (algebraMap Seeds SeedField)
 change q.comp f=(lVr I).comp (lRm I)
 apply MvPolynomial.ringHom_ext
 · have hc:(q.comp f).comp MvPolynomial.C =
     ((lVr I).comp (lRm I)).comp MvPolynomial.C:=by
    apply MvPolynomial.ringHom_ext
    · intro a
      change q (f (MvPolynomial.C (MvPolynomial.C a))) =
       lVr I (lRm I (MvPolynomial.C (MvPolynomial.C a)))
      simp only[f,MvPolynomial.map_C,lRm,dK3,MvPolynomial.eval₂Hom_C,
       RingHom.comp_apply,lVs,lSN]
      rfl
    · intro i
      change q (f (MvPolynomial.C (MvPolynomial.X i))) =
       lVr I (lRm I (MvPolynomial.C (MvPolynomial.X i)))
      simp only[f,MvPolynomial.map_C,lRm,MvPolynomial.eval₂Hom_C,dK3,
       MvPolynomial.eval₂Hom_X']
      fin_cases i
      · change q (MvPolynomial.C (dIt 0))=lVr I Polynomial.X
        simp only[lVr,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,q]
      · change q (MvPolynomial.C (dIt 1)) =
         lVr I (Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X 2)))
        rw[lVs,lSN,MvPolynomial.map_X]
        exact(lUJ I).symm
   exact RingHom.congr_fun hc
 · intro i
   change q (f (MvPolynomial.X i))=lVr I (lRm I (MvPolynomial.X i))
   simp only[f,MvPolynomial.map_X,lRm,MvPolynomial.eval₂Hom_X',lVs,
    lSN,q]
private abbrev lWa(I:Ideal dJB):
  Algebra (Polynomial (CoordinateRing I)) (dHK I):=
 (lVr I).toAlgebra
private theorem lT5(I:Ideal dJB):
  letI:Algebra (Polynomial (CoordinateRing I)) (dHK I):=lWa I
  IsLocalization (lR8.map (lRm I)) (dHK I):=by
 let:Algebra (Polynomial (CoordinateRing I)) (dHK I):=lWa I
 apply IsLocalization.of_surjective (S':=dHK I) lR8 lQK (lRm I)
  (lRo I) (Ideal.Quotient.mk (lUE I)) Ideal.Quotient.mk_surjective
  (lSf I)
 rw[Ideal.mk_ker,lUE]
 apply sup_le
 · rw[←lUa, ←Ideal.map_map]
   apply Ideal.map_mono
   rw[Ideal.map_le_iff_le_comap]
   intro a ha
   change lRm I (lRl a)=0
   rw[show lRm I (lRl a)=Polynomial.C (Ideal.Quotient.mk I a)
     from RingHom.congr_fun (lRn I) a,
    Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
 · rw[←lUc,Ideal.span_singleton_le_iff_mem]
   apply Ideal.mem_map_of_mem
   change lRm I lRr=0
   simp[lRm,lRr,dK3]
private theorem lWb(I:Ideal dJB)(a:FX):
  algebraMap FX (dHK I) a =
   lVr I (algebraMap FX (Polynomial (CoordinateRing I)) a):=by
 change Ideal.Quotient.mk (lUE I) (MvPolynomial.C (algebraMap FX SeedField a)) =
  lVr I (Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.C a)))
 rw[lVs,lSN,MvPolynomial.map_C]
private theorem lXE(k R S:Type)[Field k][CommRing R][CommRing S]
  [IsDomain R][IsDomain S][Algebra k R][Algebra k S] [hAlg:Algebra R S]
  [FaithfulSMul k R](M:Submonoid R) [hLoc:IsLocalization M S]
  (hcomp:∀x:k,algebraMap k S x=algebraMap R S (algebraMap k R x)):
  Algebra.trdeg k S=Algebra.trdeg k R:=by
 let:IsScalarTower k R S:=IsScalarTower.of_algebraMap_eq hcomp
 have hM:M≤R⁰:=by
  intro a ha
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro h
  have hunit:=IsLocalization.map_units S (⟨a,ha⟩:M)
  change IsUnit (algebraMap R S a) at hunit
  rw[h,map_zero] at hunit
  exact not_isUnit_zero hunit
 let:FaithfulSMul R S:=(faithfulSMul_iff_algebraMap_injective R S).mpr
  (IsLocalization.injective S hM)
 let:Algebra.IsAlgebraic R S:=IsLocalization.isAlgebraic S M
 simpa only[trdeg_eq_zero (R:=R) (A:=S),add_zero] using
  (trdeg_add_eq (A:=S) k R).symm
private theorem lXF(k R:Type)[Field k][CommRing R][IsDomain R]
  [Algebra k R][FaithfulSMul k R]:
  Algebra.trdeg k (Polynomial R)=Algebra.trdeg k R+1:=by
 let:FaithfulSMul R (Polynomial R):=(faithfulSMul_iff_algebraMap_injective R (Polynomial R)).mpr
  Polynomial.C_injective
 simpa only[Polynomial.trdeg_of_isDomain] using (trdeg_add_eq (A:=Polynomial R) k R).symm
private theorem lXG(I:Ideal dJB)(hp:I.IsPrime)
  (hdom:Function.Injective ((Ideal.Quotient.mk I).comp lFW)):
  Algebra.trdeg FX (dHK I)=Algebra.trdeg FX (CoordinateRing I)+1:=by
 let:=hp
 let:(lUE I).IsPrime:=((lUI I hp).1 hdom).1
 let:FaithfulSMul FX (Polynomial (CoordinateRing I)):=
  (faithfulSMul_iff_algebraMap_injective FX (Polynomial (CoordinateRing I))).mpr
   (algebraMap FX (Polynomial (CoordinateRing I))).injective
 let:FaithfulSMul FX (CoordinateRing I):=
  (faithfulSMul_iff_algebraMap_injective FX (CoordinateRing I)).mpr
   (algebraMap FX (CoordinateRing I)).injective
 have hloc:=lXE FX (Polynomial (CoordinateRing I)) (dHK I)
  (hAlg:=lWa I) (lR8.map (lRm I))
  (hLoc:=lT5 I) (lWb I)
 exact hloc.trans (lXF FX (CoordinateRing I))
private theorem lXH:Algebra.trdeg FX SeedField=2:=by
 let:Algebra.IsAlgebraic Seeds SeedField:=IsLocalization.isAlgebraic SeedField Seeds⁰
 simpa[Seeds,trdeg_eq_zero (R:=Seeds) (A:=SeedField),Cardinal.mk_fin] using
  (trdeg_add_eq (A:=SeedField) FX Seeds).symm
theorem proof:lQp.c1:=by
 intro I hp hdim hdom
 change ringKrullDim (dHK I)=1
 let:=hp
 let:(lUE I).IsPrime:=((lUI I hp).1 hdom).1
 obtain⟨d,hd,ht⟩:=kXc FX (CoordinateRing I)
 have hd':d=2:=by
  rw[hdim] at hd
  exact_mod_cast hd.symm
 have htotal:Algebra.trdeg FX (dHK I)=3:=by
  rw[lXG I hp hdom,ht,hd']
  norm_num
 let:FaithfulSMul SeedField (dHK I):=
  (faithfulSMul_iff_algebraMap_injective SeedField (dHK I)).mpr
   (algebraMap SeedField (dHK I)).injective
 have htower:=trdeg_add_eq (A:=dHK I) FX SeedField
 rw[lXH,htotal] at htower
 have hrel:Algebra.trdeg SeedField (dHK I)=1:=by
  apply Cardinal.eq_of_add_eq_add_left (a:=2)
  · exact htower.trans (by norm_num)
  · simp
 obtain⟨e,he,hte⟩:=kXc SeedField (dHK I)
 have he':e=1:=by
  rw[hrel] at hte
  exact_mod_cast hte.symm
 simpa[he'] using he
end
end lQq
end
end
section
namespace lQw
noncomputable section
open dHs lQs lQv Polynomial
open scoped nonZeroDivisors
attribute [local instance] Polynomial.algebra
variable{k A:Type} [Field k][CommRing A][Algebra k A]
private theorem lRf{S:Type} [CommRing S][Algebra (dJ1 k) S]
  (f:S →+* FractionRing ((Polynomial A)))
  (hf:∀p:(Polynomial k),f (algebraMap (dJ1 k) S (algebraMap (Polynomial k) (dJ1 k) p)) =
   algebraMap (Polynomial A) (FractionRing ((Polynomial A))) (algebraMap (Polynomial k) (Polynomial A) p))
  {z:S}{p:(Polynomial A)}(hp:f z=algebraMap (Polynomial A) (FractionRing ((Polynomial A))) p)
  (hz:IsAlgebraic (dJ1 k) z):IsAlgebraic (Polynomial k) p:=by
 obtain⟨q,hq,hz⟩:=hz
 let j:=algebraMap (Polynomial A) (FractionRing ((Polynomial A)))
 let g:=f.comp (algebraMap (dJ1 k) S)
 have he:eval₂ g (f z) q=0:=by
  rw[←Polynomial.hom_eval₂, ←aeval_def,hz,map_zero]
 have hcomp:g.comp (algebraMap (Polynomial k) (dJ1 k))=j.comp (algebraMap (Polynomial k) (Polynomial A)):=
  RingHom.ext hf
 refine⟨IsLocalization.integerNormalization ((Polynomial k)⁰) q,
  mt IsFractionRing.integerNormalization_eq_zero_iff.mp hq, ?_⟩
 have hh:=IsLocalization.integerNormalization_eval₂_eq_zero ((Polynomial k)⁰) g q he
 rw[hcomp,hp, ←Polynomial.hom_eval₂, ←aeval_def] at hh
 exact(IsFractionRing.injective (Polynomial A) (FractionRing ((Polynomial A)))) (hh.trans (map_zero j).symm)
variable[IsDomain A]
private theorem lS2{p:(Polynomial A)}(hp:IsAlgebraic (Polynomial k) p):
  IsIntegral k p.leadingCoeff:=by
 obtain⟨r,hr,hi⟩:=hp.exists_integral_multiple
 have hlead:=hi.coeff (r•p:(Polynomial A)).natDegree
 change IsIntegral k (r•p:(Polynomial A)).leadingCoeff at hlead
 rw[Algebra.smul_def,leadingCoeff_mul,Polynomial.algebraMap_def,coe_mapRingHom,
  leadingCoeff_map_of_injective (algebraMap k A).injective] at hlead
 have hinv:=(isIntegral_algebraMap (R:=k) (A:=A) (x:=r.leadingCoeff⁻¹)).mul hlead
 rw[←mul_assoc, ←map_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hr),map_one,
  one_mul] at hinv
 exact hinv
private theorem lS3{x y:A}
  (h:IsAlgebraic (Polynomial k) (C x+(Polynomial.X:(Polynomial A))*C y)):IsIntegral k x∧IsIntegral k y:=by
 have hy:IsIntegral k y:=by
  by_cases hy:y=0
  · simp[hy,isIntegral_zero]
  · have hl:=lS2 h
    rwa[add_comm,mul_comm (Polynomial.X:(Polynomial A)),leadingCoeff_linear hy] at hl
 have hterm:IsIntegral (Polynomial k) ((Polynomial.X:(Polynomial A))*C y):=by
  apply Polynomial.isIntegral_iff_isIntegral_coeff.mpr
  intro n
  rw[mul_comm,C_mul_X_eq_monomial,coeff_monomial,Finsupp.single_apply]
  split_ifs
  · exact hy
  · exact isIntegral_zero
 have hx:IsAlgebraic (Polynomial k) (C x:(Polynomial A)):=by
  simpa only[add_sub_cancel_right] using h.sub hterm.isAlgebraic
 exact⟨by simpa only[leadingCoeff_C] using lS2 hx,hy⟩
private abbrev coord(D:Ideal (lP1 k))(i:Option (Fin 2)):CoordinateRing D:=
 Ideal.Quotient.mk D (MvPolynomial.X i)
private theorem lUq(D:Ideal (lP1 k))[D.IsPrime]
  (hdim:ringKrullDim (CoordinateRing D)=1):
  ¬ ∀i,IsIntegral k (coord D i):=by
 intro h
 let:Algebra.IsIntegral k (CoordinateRing D):=by
  constructor
  intro a
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C c=>exact isIntegral_algebraMap (x:=c)
  | add p q hp hq=>simpa only[map_add] using hp.add hq
  | mul_X p i hp=>simpa only[map_mul] using hp.mul (h i)
 have hfield:IsField (CoordinateRing D):=isField_of_isIntegral_of_isField' (Field.toIsField k)
 exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hfield).symm.trans hdim)
private theorem lWv(D:Ideal (lP1 k))[IsDomain (lQ4 D)]:
  lWu D =
   lSv D (some 0)+algebraMap (dJ1 k) (lPZ D) (lSQ k) *
    lSv D (some 1):=by
 simp only[lWu,lSv,lSw,lXb,RingHom.comp_apply,
  MvPolynomial.map_X,RingHom.map_add,RingHom.map_mul]
 rw[IsScalarTower.algebraMap_apply (dJ1 k) (lQ4 D) (lPZ D)]
 rfl
set_option maxHeartbeats 800000 in
theorem proof:lQv.c1:=by
 classical
 intro k _ D hD hdim
 let:D.IsPrime:=hD
 let A:=CoordinateRing D
 let L:=FractionRing ((Polynomial A))
 obtain⟨g,hg,hcoords,hscalar⟩:=lXd D
 let h:IsDomain (lQ4 D):=Function.Injective.isDomain g hg
 refine⟨h, ?_⟩
 by_cases hs:IsAlgebraic (dJ1 k) (lWu D)
 · right
   intro hv
   let f:lPZ D →+* L:=IsFractionRing.lift hg
   have hmap (a:lQ4 D):f (algebraMap (lQ4 D) (lPZ D) a)=g a:=
    IsFractionRing.lift_algebraMap hg a
   have hscalar' (p:(Polynomial k)):f (algebraMap (dJ1 k) (lPZ D)
      (algebraMap (Polynomial k) (dJ1 k) p)) =
     lVt A (p.map (algebraMap k A)):=by
    rw[IsScalarTower.algebraMap_apply (dJ1 k) (lQ4 D) (lPZ D),hmap]
    exact hscalar p
   have hcoord (i:Option (Fin 2)):
     f (lSv D i)=lVt A (C (coord D i)):=by
    change f (algebraMap (lQ4 D) (lPZ D)
     (lSi D (MvPolynomial.X i)))=_
    rw[hmap,hcoords]
   have hp:f (lWu D) =
     lVt A (C (coord D (some 0)) +
      (Polynomial.X:(Polynomial A))*C (coord D (some 1))):=by
    rw[lWv D,f.map_add,f.map_mul,hcoord,hcoord,lSQ,hscalar']
    simp only[Polynomial.map_X,RingHom.map_add,RingHom.map_mul]
   have hxy:=lS3 (lRf (k:=k) (A:=A) f hscalar' hp hs)
   have hV:=lS2 (lRf (k:=k) (A:=A) f hscalar' (hcoord none) hv)
   simp only[leadingCoeff_C] at hV
   apply lUq D hdim
   intro i
   rcases i with _ | i
   · exact hV
   · fin_cases i
     · exact hxy.1
     · exact hxy.2
 · exact Or.inl hs
end
end lQw
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace lQo
noncomputable section
open a6C dHs lQj
open scoped nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial
abbrev lQT:=MvPolynomial (Fin 4) Seeds
def lVw:dJB →+* lQT:=MvPolynomial.map MvPolynomial.C
def lVK(i:Fin 2):lQT:=MvPolynomial.C (MvPolynomial.X i)
def lVJ:lQT:=
 MvPolynomial.X 0+lVK 0*MvPolynomial.X 1-lVK 1
abbrev lVE(Q:Ideal dJB):Ideal lQT:=
 Q.map lVw⊔Ideal.span {lVJ}
abbrev lR8:Submonoid lQT:=
 (nonZeroDivisors Seeds).map MvPolynomial.C
private def lVV(Q:Ideal dJB):dJB →+* Polynomial (dJB ⧸ Q):=
 Polynomial.C.comp (Ideal.Quotient.mk Q)
def dK3(Q:Ideal dJB):Seeds →+* Polynomial (dJB ⧸ Q):=
 MvPolynomial.eval₂Hom ((lVV Q).comp MvPolynomial.C)
  ![Polynomial.X,lVV Q (MvPolynomial.X 0) +
   Polynomial.X*lVV Q (MvPolynomial.X 1)]
def lVy(Q:Ideal dJB):lQT →+* Polynomial (dJB ⧸ Q):=
 MvPolynomial.eval₂Hom (dK3 Q) (fun i=>lVV Q (MvPolynomial.X i))
private theorem lVD(Q:Ideal dJB):
  (lVy Q).comp lVw=lVV Q:=by
 apply MvPolynomial.ringHom_ext<;>intro r <;>
  simp[lVy,lVw,dK3]
private theorem lVH(Q:Ideal dJB):lVE Q≤RingHom.ker (lVy Q):=by
 apply sup_le
 · rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,lVD]
   intro r hr
   simp[RingHom.mem_ker,lVV,Ideal.Quotient.eq_zero_iff_mem.mpr hr]
 · rw[Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
   simp[lVJ,lVK,lVy,dK3]
private def lVW(Q:Ideal dJB):(dJB ⧸ Q) →+* (lQT ⧸ lVE Q):=
 Ideal.Quotient.lift Q ((Ideal.Quotient.mk (lVE Q)).comp lVw) fun _ hr=>
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem lVw hr))
private def lVz(Q:Ideal dJB):
  Polynomial (dJB ⧸ Q) →+* (lQT ⧸ lVE Q):=
 Polynomial.eval₂RingHom (lVW Q) (Ideal.Quotient.mk (lVE Q) (lVK 0))
private theorem lVB(Q:Ideal dJB):
  (lVz Q).comp (lVV Q)=(Ideal.Quotient.mk (lVE Q)).comp lVw:=by
 apply RingHom.ext
 intro r
 simp[lVz,lVV,lVW]
private theorem lVC(Q:Ideal dJB):
  (lVz Q).comp (dK3 Q) =
   (Ideal.Quotient.mk (lVE Q)).comp MvPolynomial.C:=by
 let m:=Ideal.Quotient.mk (lVE Q)
 have hline:m (MvPolynomial.X 0)+m (lVK 0)*m (MvPolynomial.X 1) =
   m (lVK 1):=by
  have h:m lVJ=0:=Ideal.Quotient.eq_zero_iff_mem.mpr
   (Ideal.mem_sup_right (Ideal.mem_span_singleton_self lVJ))
  simpa[lVJ,map_sub,map_add,map_mul,sub_eq_zero] using h
 have hconst (r:dJB):lVz Q (lVV Q r)=m (lVw r):=
  DFunLike.congr_fun (lVB Q) r
 apply MvPolynomial.ringHom_ext
 · intro r
   simpa only[RingHom.comp_apply,dK3,MvPolynomial.eval₂Hom_C,lVw,
    MvPolynomial.map_C] using hconst (MvPolynomial.C r)
 · intro i
   fin_cases i
   · simp[dK3,lVz,lVK]
   · change lVz Q (dK3 Q (MvPolynomial.X 1))=m (lVK 1)
     rw[dK3,MvPolynomial.eval₂Hom_X']
     change lVz Q (lVV Q (MvPolynomial.X 0) +
      Polynomial.X*lVV Q (MvPolynomial.X 1))=m (lVK 1)
     rw[RingHom.map_add,RingHom.map_mul,hconst,hconst]
     simpa[lVz,lVw,m] using hline
private theorem lVA(Q:Ideal dJB):
  (lVz Q).comp (lVy Q)=Ideal.Quotient.mk (lVE Q):=by
 rw[lVy,MvPolynomial.comp_eval₂Hom,lVC]
 apply MvPolynomial.ringHom_ext
 · intro r
   simp
 · intro i
   have h:=DFunLike.congr_fun (lVB Q) (MvPolynomial.X i)
   simpa[lVw] using h
theorem lVG(Q:Ideal dJB):lVE Q=RingHom.ker (lVy Q):=by
 apply le_antisymm (lVH Q)
 intro r hr
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 have h:=DFunLike.congr_fun (lVA Q) r
 simpa only[RingHom.comp_apply,RingHom.mem_ker.mp hr,map_zero] using h.symm
private theorem lVx:(algebraMap lQT lQY).comp lVw=lWd:=by
 rw[lWd,IsScalarTower.algebraMap_eq FX Seeds SeedField,MvPolynomial.algebraMap_def]
 exact RingHom.ext (MvPolynomial.map_map MvPolynomial.C _)
theorem lVI(Q:Ideal dJB):
  (lVE Q).map (algebraMap lQT lQY)=lWr Q:=by
 have hline:algebraMap lQT lQY lVJ=lF8 0 1:=by
  simp[lVJ,lVK,lF8,dIt]
 simp only[lVE,Ideal.map_sup,Ideal.map_map,lVx,Ideal.map_span,
  Set.image_singleton,hline]
private theorem lVF(Q:Ideal dJB):(lVE Q).comap lVw=Q:=by
 ext r
 rw[Ideal.mem_comap,lVG,RingHom.mem_ker]
 have h:=DFunLike.congr_fun (lVD Q) r
 change lVy Q (lVw r)=lVV Q r at h
 rw[h]
 simp[lVV,Ideal.Quotient.eq_zero_iff_mem]
theorem proof:lQj.c5:=by
 intro Q hQ hproper
 let:Q.IsPrime:=hQ
 let:IsLocalization lR8 lQY:=
  MvPolynomial.isLocalization (nonZeroDivisors Seeds) SeedField
 have hprime:(lVE Q).IsPrime:=by
  rw[lVG]
  exact RingHom.ker_isPrime (lVy Q)
 have hdisjoint:=(IsLocalization.map_algebraMap_ne_top_iff_disjoint
  lR8 lQY (lVE Q)).mp ((lVI Q).trans_ne hproper)
 have hcontract:=IsLocalization.under_map_of_isPrime_disjoint
  lR8 lQY hprime hdisjoint
 constructor
 · rw[←lVI Q]
   exact IsLocalization.isPrime_of_isPrime_disjoint lR8 lQY _ hprime hdisjoint
 · rw[←lVI Q, ←lVx, ←Ideal.comap_comap]
   exact(congrArg (Ideal.comap lVw) hcontract).trans (lVF Q)
end
end lQo
end
section
namespace lQC
noncomputable section
open lQA
open IsLocalRing WithZero
open scoped Polynomial
variable{F:Type} [Field F]
local notation "Oinf" => lP4 F
local notation "vInf" => @RatFunc.inftyValuation F _ (Classical.decEq _)
private theorem lXJ{x:RatFunc F}(hx:x≠0):
  vInf x=exp x.intDegree:=by
 exact @RatFunc.inftyValuation_of_nonzero F _ (Classical.decEq _) x hx
private theorem lUk(a:Oinf):
  a∈maximalIdeal Oinf↔vInf (algebraMap Oinf (RatFunc F) a)<1:=
 Valuation.mem_maximalIdeal_iff (RatFunc F) vInf
private def parameter:Oinf:=
 ⟨1/RatFunc.X,by
  change vInf (1/RatFunc.X)≤1
  rw[RatFunc.inftyValuation.X_inv,WithZero.exp_le_one_iff]
  omega⟩
private theorem lXK(n:ℕ):
  vInf (algebraMap Oinf (RatFunc F) ((parameter:Oinf)^n))=exp (-(n:ℤ)):=by
 rw[map_pow,map_pow]
 change vInf (1/RatFunc.X)^n=_
 rw[RatFunc.inftyValuation.X_inv, ←WithZero.exp_nsmul]
 congr 1
 simp
private theorem lUi:
  maximalIdeal Oinf=Ideal.span ({parameter}:Set Oinf):=by
 have ht:vInf (algebraMap Oinf (RatFunc F) (parameter:Oinf))=exp (-1):=by
  simpa only[pow_one,Nat.cast_one] using lXK (F:=F) 1
 ext a
 rw[lUk,Ideal.mem_span_singleton,
  (Valuation.valuationSubring.integers vInf).dvd_iff_le,ht]
 by_cases ha:algebraMap Oinf (RatFunc F) a=0
 · simp[ha]
 · rw[lXJ ha,WithZero.exp_lt_one_iff,WithZero.exp_le_exp]
   omega
private theorem lVP(a:Oinf)(ha:a≠0):
  ∃n:ℕ,(n:ℤ)= -(algebraMap Oinf (RatFunc F) a).intDegree ∧
   Ideal.span ({a}:Set Oinf)=maximalIdeal Oinf^n:=by
 let x:=algebraMap Oinf (RatFunc F) a
 have hv:=Valuation.valuationSubring.integers vInf
 have hx:x≠0:=(map_ne_zero_iff _ hv.hom_inj).mpr ha
 have hval:vInf x=exp x.intDegree:=lXJ hx
 have hle:vInf x≤1:=a.property
 rw[hval,WithZero.exp_le_one_iff] at hle
 let n:=(-x.intDegree).toNat
 have hn:(n:ℤ)= -x.intDegree:=Int.toNat_of_nonneg (neg_nonneg.mpr hle)
 refine⟨n,hn, ?_⟩
 rw[lUi,Ideal.span_singleton_pow,le_antisymm_iff,
  Ideal.span_singleton_le_span_singleton,Ideal.span_singleton_le_span_singleton]
 rw[hv.dvd_iff_le,hv.dvd_iff_le,
  lXK,hn,neg_neg]
 change (vInf x≤exp x.intDegree)∧(exp x.intDegree≤vInf x)
 simp[hval]
private theorem lXL{x:RatFunc F}(hx:x≠0)
  (hd:x.intDegree=0):
  vInf (x-RatFunc.C x.num.leadingCoeff)<1:=by
 let c:=x.num.leadingCoeff
 let p:=x.num-Polynomial.C c*x.denom
 let m:=algebraMap (Polynomial F) (RatFunc F)
 have hcn:c≠0:=Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hx)
 have hq:m x.denom≠0:=by
  exact(map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr x.denom_ne_zero
 have hsub:x-RatFunc.C c=m p/m x.denom:=by
  change x-RatFunc.C c=m (x.num-Polynomial.C c*x.denom)/m x.denom
  rw[map_sub,map_mul]
  change x-RatFunc.C c=(m x.num-m (Polynomial.C c)*m x.denom)/m x.denom
  simp only[m,RatFunc.algebraMap_C]
  rw[←div_sub_div_same,mul_div_cancel_right₀ _ hq,RatFunc.num_div_denom]
 change vInf (x-RatFunc.C c)<1
 rw[hsub]
 by_cases hp:p=0
 · simp[hp]
 have hnp:m p≠0:=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hp
 have hdegrees:x.num.natDegree=x.denom.natDegree:=by
  unfold RatFunc.intDegree at hd
  omega
 have hscaled:Polynomial.C c*x.denom≠0:=
  mul_ne_zero (Polynomial.C_ne_zero.mpr hcn) x.denom_ne_zero
 have hdegEq:x.num.degree=(Polynomial.C c*x.denom).degree:=by
  rw[Polynomial.degree_eq_natDegree (RatFunc.num_ne_zero hx),
   Polynomial.degree_eq_natDegree hscaled,Polynomial.natDegree_C_mul hcn,hdegrees]
 have hdeg:p.degree<x.num.degree:=
  Polynomial.degree_sub_lt_left hdegEq (RatFunc.num_ne_zero hx)
   ((RatFunc.monic_denom x).leadingCoeff_C_mul c).symm
 have hlt:p.natDegree<x.denom.natDegree:=
  hdegrees ▸ Polynomial.natDegree_lt_natDegree hp hdeg
 rw[lXJ (div_ne_zero hnp hq),WithZero.exp_lt_one_iff,
  RatFunc.intDegree_div hnp hq]
 change (algebraMap (Polynomial F) (RatFunc F) p).intDegree -
  (algebraMap (Polynomial F) (RatFunc F) x.denom).intDegree<0
 rw[RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
 omega
private theorem lV8:
  Function.Surjective (algebraMap F (ResidueField Oinf)):=by
 intro z
 obtain⟨a,rfl⟩:=residue_surjective (R:=Oinf) z
 change ∃c:F,residue Oinf (algebraMap F Oinf c)=residue Oinf a
 have hle:vInf (algebraMap Oinf (RatFunc F) a)≤1:=a.property
 rcases hle.lt_or_eq with hlt | heq
 · refine⟨0, ?_⟩
   rw[map_zero,map_zero,eq_comm,residue_eq_zero_iff,lUk]
   exact hlt
 · let x:=algebraMap Oinf (RatFunc F) a
   have hx:x≠0:=by
    intro h
    have hv:vInf x=1:=heq
    simp[h] at hv
   have hd:x.intDegree=0:=by
    have h:exp x.intDegree=1:=(lXJ hx).symm.trans heq
    exact WithZero.exp_injective (h.trans (WithZero.exp_zero (M:=ℤ)).symm)
   refine⟨x.num.leadingCoeff, ?_⟩
   apply Eq.symm
   rw[←sub_eq_zero, ←map_sub,residue_eq_zero_iff,lUk]
   rw[map_sub, ←IsScalarTower.algebraMap_apply F Oinf (RatFunc F),RatFunc.algebraMap_eq_C]
   exact lXL hx hd
private theorem lRV(a:Oinf)(ha:a≠0):
  Module.Finite F (Oinf ⧸ Ideal.span {a}) ∧
   (Module.finrank F (Oinf ⧸ Ideal.span {a}):ℤ) =
    -(algebraMap Oinf (RatFunc F) a).intDegree:=by
 let _:=lSX F
 let _:IsLocalHom (algebraMap F Oinf):=⟨fun c hc=>isUnit_iff_ne_zero.mpr
  (fun h=>hc.ne_zero (by rw[h,map_zero]))⟩
 have hsurj:Function.Surjective (algebraMap (ResidueField F) (ResidueField Oinf)):=by
  intro z
  obtain⟨c,rfl⟩:=lV8 z
  exact⟨residue F c,ResidueField.algebraMap_residue c⟩
 have hres:Module.length (ResidueField F) (ResidueField Oinf)=1:=
  (Module.length_eq_of_surjective (M:=ResidueField Oinf) hsurj).trans (Module.length_eq_one _ _)
 obtain⟨n,hn,hI⟩:=lVP a ha
 let Q:=Oinf ⧸ Ideal.span ({a}:Set Oinf)
 have hO:Module.length Oinf Q=n:=by
  change Module.length Oinf (Oinf ⧸ Ideal.span ({a}:Set Oinf))=n
  rw[hI,IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
 have hF:Module.length F Q=n:=by
  rw[length_restrictScalars F Oinf Q,hO,hres,mul_one]
 have hfinlen:IsFiniteLength F Q:=Module.length_ne_top_iff.mp (by rw[hF];simp)
 let _:IsNoetherian F Q:=(isFiniteLength_iff_isNoetherian_isArtinian.mp hfinlen).1
 have hrank:=congrArg ENat.toNat ((Module.length_eq_finrank F Q).symm.trans hF)
 refine⟨inferInstance, ?_⟩
 change (Module.finrank F Q:ℤ)=_
 have hrank':Module.finrank F Q=n:=by simpa only[ENat.toNat_natCast] using hrank
 exact(congrArg (fun k:ℕ=>(k:ℤ)) hrank').trans hn
theorem proof:lQA.c2:=
 fun _ _ a ha=>lRV a ha
end
end lQC
end
section
set_option backward.isDefEq.respectTransparency false
namespace lQB
noncomputable section
open lQv lQA
open IsDedekindDomain IsLocalRing UniqueFactorizationMonoid
open scoped Classical
variable{F B K:Type} [Field F][CommRing B][IsDedekindDomain B][Field K]
 [Algebra F B][Algebra F K][Algebra B K][IsScalarTower F B K][IsFractionRing B K]
private theorem lRz(p:HeightOneSpectrum B){a:B}(ha:a≠0):
  boN (lRw p:Place F K) (algebraMap B K a) =
   multiplicity p.asIdeal (Ideal.span {a}):=by
 change (-WithZero.log (p.valuation K (algebraMap B K a))).toNat=_
 simp only[p.valuation_of_algebraMap,p.intValuation_eq_exp_neg_multiplicity ha,
  WithZero.log_exp,neg_neg,Int.toNat_natCast]
private theorem lVN(p:HeightOneSpectrum B)(n:ℕ):
  Module.finrank F (B ⧸ p.asIdeal^n) =
   residueDegree (lRw p:Place F K)*n:=by
 let w:Place F K:=lRw p
 let V:=w.val.valuationSubring
 let:Algebra B V:=((algebraMap B K).codRestrict V.toSubring
  (p.valuation_le_one (K:=K))).toAlgebra
 let:IsScalarTower F B V:=IsScalarTower.of_algebraMap_eq fun c=>by
  apply Subtype.ext
  exact IsScalarTower.algebraMap_apply F B K c
 let e:p.valuationSubringAtPrime K ≃ₐ[B] V:=
  { RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
     (p.valuationSubringAtPrime_eq_valuationSubring (K:=K))) with
    commutes':=fun _=>Subtype.ext rfl }
 let:IsLocalization p.asIdeal.primeCompl V:=
  IsLocalization.isLocalization_of_algEquiv p.asIdeal.primeCompl e
 let:IsDiscreteValuationRing V:=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B p.ne_bot V
 let q:=(IsLocalization.AtPrime.equivQuotMaximalIdealPow p.asIdeal V n).restrictScalars F
 have hres:(Module.length (ResidueField F) (ResidueField V)).toNat =
   Module.finrank F (ResidueField V):=by
  rw[←Module.length_eq_of_surjective (R:=ResidueField F)
   (residue_surjective (R:=F)),Module.length_eq_rank,Cardinal.toNat_toENat]
  rfl
 have hlen:=IsLocalRing.length_restrictScalars F V (V ⧸ maximalIdeal V^n)
 rw[IsDiscreteValuationRing.length_quotient_pow_maximalIdeal] at hlen
 have hd:=congrArg ENat.toNat hlen
 simp only[ENat.toNat_mul,ENat.toNat_natCast] at hd
 rw[hres,Module.length_eq_rank,Cardinal.toNat_toENat] at hd
 change Module.finrank F (B ⧸ p.asIdeal^n)=Module.finrank F (ResidueField V)*n
 rw[q.toLinearEquiv.finrank_eq,mul_comm]
 exact hd
private abbrev lP2(I:Ideal B):=(factors I).toFinset
private def lSp{I:Ideal B}(p:lP2 I):HeightOneSpectrum B:=
 HeightOneSpectrum.ofPrime (prime_of_factor p.val (Multiset.mem_toFinset.mp p.property))
theorem proof:lQA.c1:=by
 classical
 intro F B K _ _ _ _ _ _ _ _ _ a ha hfin
 let I:Ideal B:=Ideal.span {a}
 have hI:I≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr ha
 let n (p:lP2 I):=(factors I).count p.val
 let e:=IsDedekindDomain.quotientEquivPiFactors hI
 let eF:(B ⧸ I) ≃ₐ[F] ∀p:lP2 I,B ⧸ p.val^n p:=
  { e with
    commutes':=fun c=>by
     funext p
     change e (Ideal.Quotient.mk _ (algebraMap F B c)) p =
      Ideal.Quotient.mk _ (algebraMap F B c)
     rw[IsDedekindDomain.quotientEquivPiFactors_mk] }
 let primes:lP2 I ↪ HeightOneSpectrum B:=
  ⟨lSp,fun _ _ h=>Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)⟩
 have support (p:HeightOneSpectrum B):p.asIdeal∈(factors I).toFinset↔a∈p.asIdeal:=by
  rw[Multiset.mem_toFinset,factors_eq_normalizedFactors,Ideal.mem_normalizedFactors_iff hI]
  exact(and_iff_right p.isPrime).trans (Ideal.span_singleton_le_iff_mem p.asIdeal)
 refine⟨Finset.univ.map primes, ?_, ?_⟩
 · intro p
   constructor
   · intro hp
     obtain⟨q,_,rfl⟩:=Finset.mem_map.mp hp
     exact(support (primes q)).mp q.property
   · intro hp
     let q:lP2 I:=⟨p.asIdeal,(support p).mpr hp⟩
     exact Finset.mem_map.mpr ⟨q,Finset.mem_univ q,HeightOneSpectrum.ext rfl⟩
 · let:Module.Finite F (B ⧸ I):=hfin
   let:Module.Finite F (∀p:lP2 I,B ⧸ p.val^n p):=
    Module.Finite.equiv eF.toLinearEquiv
   have(p:lP2 I):Module.Finite F (B ⧸ p.val^n p):=by
    let proj:(∀q:lP2 I,B ⧸ q.val^n q) →ₗ[F] B ⧸ p.val^n p:=
     LinearMap.proj p
    exact Module.Finite.of_surjective proj (LinearMap.proj_surjective p)
   change Module.finrank F (B ⧸ I)=_
   rw[eF.toLinearEquiv.finrank_eq,Module.finrank_pi_fintype,Finset.sum_map]
   apply Finset.sum_congr rfl
   intro p _
   have hn:boN (lRw (primes p):Place F K) (algebraMap B K a)=n p:=by
    rw[lRz _ ha]
    change multiplicity (primes p).asIdeal I=(factors I).count (primes p).asIdeal
    rw[factors_eq_normalizedFactors,HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hI]
   rw[hn]
   exact lVN (F:=F) (K:=K) (primes p) (n p)
end
end lQB
end
section
namespace lQn
open lQj Polynomial
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin nonZeroDivisors
noncomputable section
variable{k A:Type} [Field k][CommRing A][IsDomain A][Algebra k A]
private theorem lXD[Algebra.FiniteType k A](hdim:ringKrullDim A=1):
  Algebra.trdeg k (FractionRing A)≤1:=by
 obtain⟨n,g,hg,hint⟩:=exists_integral_inj_algHom_of_fg k A
 let P:=MvPolynomial (Fin n) k
 let F:=FractionRing A
 let:Algebra P A:=g.toRingHom.toAlgebra
 have:Algebra.IsIntegral P A:=⟨hint⟩
 have hnP:(n:WithBot ℕ∞)≤ringKrullDim P:=by
  simpa only[P,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin] using
   (ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R:=k) (Fin n))
 obtain⟨l,hl⟩:=Order.le_krullDim_iff.mp hnP
 have hker:RingHom.ker (algebraMap P A)= ⊥ :=
  (RingHom.injective_iff_ker_eq_bot _).mp hg
 obtain⟨J,hJ,hover⟩:=Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
  (S:=A) l.head.asIdeal (by rw[hker];exact bot_le)
 let:J.IsPrime:=hJ
 let:J.LiesOver l.head.asIdeal:=⟨hover.symm⟩
 obtain⟨L,hL,_,_⟩:=Ideal.exists_ltSeries_of_hasGoingUp l J
 have hlen:(n:WithBot ℕ∞)≤1:=by
  rw[←hl, ←hL, ←hdim]
  exact Order.LTSeries.length_le_krullDim L
 have hn:n≤1:=by exact_mod_cast hlen
 have:IsScalarTower k P F:=IsScalarTower.of_algebraMap_eq fun c=>by
  rw[IsScalarTower.algebraMap_apply P A F,IsScalarTower.algebraMap_apply k A F]
  exact congrArg (algebraMap A F) (g.commutes c).symm
 have:FaithfulSMul P A:=(faithfulSMul_iff_algebraMap_injective P A).mpr hg
 have:Algebra.IsAlgebraic A F:=IsLocalization.isAlgebraic F A⁰
 have:Algebra.IsAlgebraic P F:=Algebra.IsAlgebraic.trans P A F
 have hb:=(IsTranscendenceBasis.mvPolynomial (Fin n) k).algebraMap_comp (A:=F)
 have htr:Algebra.trdeg k F=(n:Cardinal):=by
  simpa using hb.cardinalMk_eq_trdeg.symm
 rw[htr]
 exact_mod_cast hn
private theorem lSz[Algebra.FiniteType k A](hdim:ringKrullDim A=1)
  {x:FractionRing A}(hx:Transcendental k x):
  Module.Finite (IntermediateField.adjoin k ({x}:Set (FractionRing A))) (FractionRing A):=by
 let F:=FractionRing A
 let E:=IntermediateField.adjoin k ({x}:Set F)
 have hx_ind:AlgebraicIndependent k (fun _:Unit=>x):=
  (algebraicIndependent_singleton_iff ()).2 hx
 have hx_basis:=hx_ind.isTranscendenceBasis_of_trdeg_le_of_finite
  (by simpa using lXD (k:=k) hdim)
 have hx_range:Set.range (fun _:Unit=>x)={x}:=Set.range_const
 have:Algebra.IsAlgebraic E F:=Eq.mp
  (congrArg (fun s=>Algebra.IsAlgebraic (IntermediateField.adjoin k s) F) hx_range)
  hx_basis.isAlgebraic_field
 have:Algebra.EssFiniteType A F:=
  Algebra.EssFiniteType.of_isLocalization F A⁰
 have:Algebra.EssFiniteType k F:=Algebra.EssFiniteType.comp k A F
 have:Algebra.EssFiniteType E F:=Algebra.EssFiniteType.of_comp k E F
 exact Algebra.finite_of_essFiniteType_of_isAlgebraic
private theorem polynomial_relation{f:A}{ι:Type}{v:ι→ A}(hf:f≠0)
  (hv:LinearIndependent k (fun i=>Ideal.Quotient.mk (Ideal.span {f}) (v i)))
  (s:Finset ι)(p:ι→ Polynomial k)
  (h: ∑i∈s,aeval f (p i)*v i=0):
  ∀i∈s,p i=0:=by
 classical
 intro i hi
 by_contra hpi
 have hex:∃d:ℕ, ∃j∈s,(p j).coeff d≠0:=
  ⟨(p i).natTrailingDegree,i,hi,coeff_natTrailingDegree_ne_zero.mpr hpi⟩
 let m:=Nat.find hex
 obtain⟨j,hj,hcoeff⟩:=Nat.find_spec hex
 have hd:∀l∈s,(Polynomial.X:Polynomial k)^m∣p l:=by
  intro l hl
  apply X_pow_dvd_iff.mpr
  intro d hd
  by_contra hne
  exact Nat.find_min hex hd ⟨l,hl,hne⟩
 choose! q hq using hd
 have hmul:f^m*(∑l∈s,aeval f (q l)*v l)=0:=by
  rw[←h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  simp[hq l hl,mul_assoc]
 have hqsum:=(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hf)
 let π:=Ideal.Quotient.mkₐ k (Ideal.span ({f}:Set A))
 have hπf:π f=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
 have hred:=congrArg π hqsum
 simp only[map_sum,map_mul,map_zero, ←aeval_algHom_apply,hπf,
  ←coeff_zero_eq_aeval_zero', ←Algebra.smul_def] at hred
 have hzero:(q j).coeff 0=0:=(linearIndependent_iff'.mp hv) s _ hred j hj
 apply hcoeff
 change (p j).coeff m=0
 rw[hq j hj,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,hzero]
set_option backward.isDefEq.respectTransparency false in
private theorem lST{f:A}{ι:Type}{v:ι→ A}(hf:f≠0)
  (hv:LinearIndependent k (fun i=>Ideal.Quotient.mk (Ideal.span {f}) (v i))):
  LinearIndependent (IntermediateField.adjoin k {algebraMap A (FractionRing A) f})
   (fun i=>algebraMap A (FractionRing A) (v i)):=by
 let F:=FractionRing A
 let x:F:=algebraMap A F f
 let B:=Algebra.adjoin k ({x}:Set F)
 let E:=IntermediateField.adjoin k ({x}:Set F)
 apply(LinearIndependent.iff_fractionRing B E).mp
 rw[linearIndependent_iff']
 intro s c hc i hi
 have hcoef (j:ι):∃p:Polynomial k,aeval x p=(c j:F):=
  Algebra.adjoin_eq_exists_aeval k x (c j)
 choose p hp using hcoef
 let embed:=IsScalarTower.toAlgHom k A F
 have h: ∑j∈s,aeval f (p j)*v j=0:=by
  apply(IsFractionRing.injective A F)
  change embed (∑j∈s,aeval f (p j)*v j)=embed 0
  simp only[map_sum,map_mul,map_zero, ←aeval_algHom_apply]
  change (∑j∈s,aeval x (p j)*algebraMap A F (v j))=0
  simp only[Algebra.smul_def] at hc
  change (∑j∈s,(c j:F)*algebraMap A F (v j))=0 at hc
  simpa only[hp] using hc
 apply Subtype.ext
 change (c i:F)=0
 rw[←hp i,polynomial_relation hf hv s p h i hi,map_zero]
theorem proof:lQj.c4:=by
 classical
 intro k A _ _ _ _ _ hdim f hf
 let F:=FractionRing A
 let x:F:=algebraMap A F f
 let Q:=PrincipalCut f
 by_cases hx:Transcendental k x
 · let E:=IntermediateField.adjoin k ({x}:Set F)
   have:Module.Finite E F:=lSz hdim hx
   let b:=Module.Basis.ofVectorSpace k Q
   choose v hv using fun i=>Ideal.Quotient.mk_surjective (b i)
   have hli:LinearIndependent k (fun i=>Ideal.Quotient.mk (Ideal.span {f}) (v i)):=by
    simpa only[hv] using b.linearIndependent
   have hLift:LinearIndependent E (fun i=>algebraMap A F (v i)):=lST hf hli
   let:Finite (Module.Basis.ofVectorSpaceIndex k Q):=hLift.finite
   let:Fintype (Module.Basis.ofVectorSpaceIndex k Q):=Fintype.ofFinite _
   change Module.finrank k Q≤lSL k F x
   rw[Module.finrank_eq_card_basis b,lSL,ite_eq_left hx]
   exact hLift.fintype_card_le_finrank
 · have hfa:IsAlgebraic k f:=(isAlgebraic_algebraMap_iff (R:=k)
    (IsFractionRing.injective A F)).mp (not_not.mp hx)
   have hu:IsUnit f:=IsArtinianRing.isUnit_of_isIntegral_of_nonZeroDivisor
    hfa.isIntegral (mem_nonZeroDivisors_of_ne_zero hf)
   have:Subsingleton Q:=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hu)
   change Module.finrank k Q≤lRZ k A f
   rw[Module.finrank_zero_of_subsingleton]
   exact Nat.zero_le _
end
end lQn
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace lQl
noncomputable section
open a6C dHs lEQ MvPolynomial
open scoped Polynomial RatFunc nonZeroDivisors
attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra
private abbrev lQ1:=MvPolynomial Unit Seeds
private abbrev lQG:=MvPolynomial Unit SeedField
private abbrev lQL:=RatFunc SeedField
private abbrev Parameters:=MvPolynomial (Fin 4) FX
private def lUS:Unit ⊕ Fin 2→Fin 4:=
 Sum.elim (fun _=>3) ![0,2]
private theorem lUT:Function.Injective lUS:=by decide
private def lUV:lQ1 →+* Parameters:=
 (rename lUS).toRingHom.comp (sumRingEquiv FX Unit (Fin 2)).symm.toRingHom
private theorem lUW:Function.Injective lUV:=
 (rename_injective _ lUT).comp (sumRingEquiv FX Unit (Fin 2)).symm.injective
private local instance lT7:Algebra lQG lQL:=
 Algebra.compHom _ (uniqueAlgEquiv SeedField Unit).toRingEquiv.toRingHom
private local instance lT6:IsFractionRing lQG lQL:=
 IsFractionRing.of_ringEquiv_left (uniqueAlgEquiv SeedField Unit).toRingEquiv fun _=>rfl
private abbrev lR8:Submonoid lQ1:=Seeds⁰.map MvPolynomial.C
private local instance:IsLocalization lR8 lQG:=
 MvPolynomial.isLocalization Seeds⁰ SeedField
private def lUX:lQ1 →+* lE7:=
 (algebraMap Parameters lE7).comp lUV
private theorem lUY:Function.Injective lUX:=by
 change Function.Injective (fun p=>algebraMap Parameters lE7 (lUV p))
 exact(IsFractionRing.injective Parameters lE7).comp lUW
private theorem lUZ(y:lR8):IsUnit (lUX y):=by
 obtain⟨c,hc,he⟩:=y.property
 refine isUnit_iff_ne_zero.mpr fun hz=> ?_
 have hzero:(y:lQ1)=0:=
  lUY (hz.trans (map_zero lUX).symm)
 exact(map_ne_zero_iff MvPolynomial.C (C_injective Unit Seeds)).mpr
  (mem_nonZeroDivisors_iff_ne_zero.mp hc) (he.trans hzero)
private def lT8:lQG →+* lE7:=
 IsLocalization.lift (M:=lR8) (g:=lUX) lUZ
private theorem lT9:Function.Injective lT8:=by
 apply(IsLocalization.lift_injective_iff (S:=lQG) lUZ).mpr
 intro p q
 have hi:Function.Injective (algebraMap lQ1 lQG):=
  MvPolynomial.map_injective _ (IsFractionRing.injective Seeds SeedField)
 rw[hi.eq_iff,lUY.eq_iff]
private abbrev lS5(p:lQ1):lQL:=
 algebraMap lQG lQL (algebraMap lQ1 lQG p)
private theorem lWw(p:Seeds):
  lS5 (C p)=RatFunc.C (algebraMap Seeds SeedField p):=by
 change algebraMap (Polynomial SeedField) lQL
  (uniqueAlgEquiv SeedField Unit (MvPolynomial.map (algebraMap Seeds SeedField) (C p)))=_
 simp[uniqueAlgEquiv_apply,RatFunc.algebraMap_C]
private theorem lWx:lS5 (MvPolynomial.X ())=RatFunc.X:=by
 change algebraMap (Polynomial SeedField) lQL
  (uniqueAlgEquiv SeedField Unit (MvPolynomial.map (algebraMap Seeds SeedField) (MvPolynomial.X ())))=_
 simp[uniqueAlgEquiv_apply,RatFunc.algebraMap_X]
def lUz:lQL →+* lE7:=
 IsFractionRing.lift (K:=lQL)
  (g:=lT8) lT9
private theorem lUB(p:lQ1):
  lUz (lS5 p)=algebraMap Parameters lE7 (lUV p):=by
 change IsFractionRing.lift lT9
  (algebraMap lQG lQL (algebraMap lQ1 lQG p)) =
   lUX p
 rw[IsFractionRing.lift_algebraMap]
 exact IsLocalization.lift_eq lUZ p
def lWh:SeedField →+* lE7:=
 lUz.comp RatFunc.C
theorem lWj(c:FX):
  lWh (algebraMap FX SeedField c)=algebraMap FX lE7 c:=by
 change lUz (RatFunc.C (algebraMap Seeds SeedField (C c))) =
  algebraMap Parameters lE7 (C c)
 rw[←lWw,lUB]
 simp[lUV]
theorem lWi(i:Fin 2):
  lWh (dIt i)=lGe (![0,2] i):=by
 change lUz (RatFunc.C (algebraMap Seeds SeedField (MvPolynomial.X i)))=_
 rw[←lWw,lUB]
 simp[lUV,lUS,lGe]
theorem lUA:lUz RatFunc.X=lGe 3:=by
 rw[←lWx,lUB]
 simp[lUV,lUS,lGe]
end
end lQl
end
section
set_option maxHeartbeats 1200000
namespace lQl
noncomputable section
open scoped Polynomial TensorProduct
open Algebra.TensorProduct
variable{k F σ:Type} [Field k][Field F][Algebra k F]
abbrev lR3(J:Ideal (MvPolynomial σ k)) (j:σ) (u:F):
  Ideal (MvPolynomial σ F):=
 J.map (MvPolynomial.map (algebraMap k F))⊔Ideal.span {MvPolynomial.X j-MvPolynomial.C u}
def lSr{P A:Type} [CommRing P][CommRing A][Algebra k P]
  [Algebra k A][Algebra P A][Algebra P F][IsScalarTower k P A][IsScalarTower k P F]
  (J:Ideal (MvPolynomial σ k))(e:(MvPolynomial σ k ⧸ J) ≃ₐ[k] A)
  (j:σ)(t:P)(u:F)
  (hext:∀{B:Type} [CommRing B][Algebra k B]{f g:P →ₐ[k] B},f t=g t→f=g)
  (hq:algebraMap P A t=e (Ideal.Quotient.mk J (MvPolynomial.X j)))
  (hu:algebraMap P F t=u):
  F ⊗[P] A ≃ₐ[F] (MvPolynomial σ F ⧸ lR3 J j u):=by
 let q:MvPolynomial σ k →ₐ[k] A:=e.toAlgHom.comp (Ideal.Quotient.mkₐ k J)
 let T:=F ⊗[P] A
 let S:=MvPolynomial σ F ⧸ lR3 J j u
 let:IsScalarTower k F T:=inferInstance
 let:IsScalarTower k F S:=inferInstance
 letI algebraPS:Algebra P S:=Algebra.compHom S (algebraMap P F)
 let:SMul P S:=algebraPS.toSMul
 let:IsScalarTower P F S:=IsScalarTower.of_algebraMap_eq' (R:=P) (S:=F) (A:=S) rfl
 let:IsScalarTower k P T:=IsScalarTower.to₁₂₄ k P F T
 let right:A →ₐ[P] T:=includeRight
 let rightk:A →ₐ[k] T:=right.restrictScalars k
 let m:MvPolynomial σ F →ₐ[F] S:=Ideal.Quotient.mkₐ F _
 let ext:MvPolynomial σ k →ₐ[k] MvPolynomial σ F:=
  MvPolynomial.mapAlgHom (Algebra.ofId k F)
 let eval:MvPolynomial σ F →ₐ[F] T:=
  MvPolynomial.aeval fun i=>right (q (MvPolynomial.X i))
 have heval:(eval.restrictScalars k).comp ext=rightk.comp q:=by
  apply MvPolynomial.algHom_ext
  intro i
  simp[eval,ext,rightk]
 have hxt:right (q (MvPolynomial.X j))=algebraMap F T u:=by
  change right (e (Ideal.Quotient.mk J (MvPolynomial.X j)))=_
  rw[←hq,right.commutes,IsScalarTower.algebraMap_apply P F T,hu]
 have hkill:lR3 J j u≤RingHom.ker eval.toRingHom:=by
  apply sup_le
  · rw[Ideal.map_le_iff_le_comap]
    intro p hp
    change eval (ext p)=0
    have h:=AlgHom.congr_fun heval p
    change eval (ext p)=right (q p) at h
    have hp₀:Ideal.Quotient.mk J p=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rw[h,show q p=e (Ideal.Quotient.mk J p) from rfl,hp₀,map_zero,map_zero]
  · rw[Ideal.span_le]
    intro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    change eval (MvPolynomial.X j-MvPolynomial.C u)=0
    rw[map_sub,sub_eq_zero,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
    exact hxt
 let forward:S →ₐ[F] T:=Ideal.Quotient.liftₐ _ eval fun p hp=>hkill hp
 let qext:MvPolynomial σ k →ₐ[k] S:=(m.restrictScalars k).comp ext
 let fromQuotient:=Ideal.Quotient.liftₐ J qext fun p hp=>by
  have hle:J.map (MvPolynomial.map (algebraMap k F))≤lR3 J j u:=le_sup_left
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_map_of_mem _ hp))
 let fromA:A →ₐ[k] S:=fromQuotient.comp e.symm.toAlgHom
 have hfromA (p:MvPolynomial σ k):fromA (q p)=qext p:=by
  change fromQuotient (e.symm (e (Ideal.Quotient.mk J p)))=qext p
  rw[e.symm_apply_apply]
  rfl
 have hxs:fromA (q (MvPolynomial.X j))=algebraMap F S u:=by
  rw[hfromA]
  change m (ext (MvPolynomial.X j))=m (MvPolynomial.C u)
  rw[show ext (MvPolynomial.X j)=MvPolynomial.X j by simp[ext],
   ←sub_eq_zero, ←map_sub]
  have hle:Ideal.span {MvPolynomial.X j-MvPolynomial.C u}≤lR3 J j u:=le_sup_right
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
 let fromAP:A →ₐ[P] S:=
  { fromA.toRingHom with
    commutes':=by
     have h:fromA.comp (IsScalarTower.toAlgHom k P A) =
       (IsScalarTower.toAlgHom k F S).comp (IsScalarTower.toAlgHom k P F):=by
      apply hext
      change fromA (algebraMap P A t)=algebraMap F S (algebraMap P F t)
      rw[hq,hu]
      exact hxs
     exact AlgHom.congr_fun h }
 let backward:T →ₐ[F] S:=AlgHom.liftEquiv P F A S fromAP
 have hbackward (a:A):backward (right a)=fromA a:=by
  change backward (1 ⊗ₜ[P] a)=fromA a
  exact(AlgHom.liftEquiv_tmul (R:=P) fromAP (1:F) a).trans (one_smul F _)
 have hforward (p:MvPolynomial σ k):forward (qext p)=right (q p):=
  AlgHom.congr_fun heval p
 have hST:(forward.comp backward:T →ₐ[F] T)=AlgHom.id F T:=by
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext
  have hqsurj:Function.Surjective q:=e.surjective.comp Ideal.Quotient.mk_surjective
  rintro a
  obtain⟨p,rfl⟩:=hqsurj a
  change forward (backward (right (q p)))=right (q p)
  rw[hbackward,hfromA]
  exact hforward p
 have hTS:(backward.comp forward:S →ₐ[F] S)=AlgHom.id F S:=by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change backward (forward (m (MvPolynomial.X i)))=m (MvPolynomial.X i)
  rw[show m (MvPolynomial.X i)=qext (MvPolynomial.X i) by simp[qext,ext],
   hforward,hbackward,hfromA]
 exact(AlgEquiv.ofAlgHom forward backward hST hTS).symm
end
end lQl
end
section
set_option backward.isDefEq.respectTransparency false
namespace kW9
theorem proof:lQv.c6:=by
 intro F A _ _ _ _ _ hfinite hdedekind a ha
 let K:=FractionRing A
 let B:=integralClosure A K
 let:Module.Finite A B:=hfinite
 let:IsDedekindDomain B:=hdedekind
 let:Algebra.FiniteType F B:=Algebra.FiniteType.trans ‹Algebra.FiniteType F A› inferInstance
 let:IsFractionRing B K:=integralClosure.isFractionRing_of_finite_extension K K
 obtain⟨hf,heq⟩:=kXi (F:=F) a ha
 have hb:algebraMap A B a≠0:=by
  intro h
  have hK:algebraMap A K a=0:=congrArg Subtype.val h
  exact ha (IsFractionRing.injective A K (hK.trans (map_zero _).symm))
 obtain⟨S,hS⟩:=lUp (F:=F) (K:=K) (algebraMap A B a) hb
 rw[←IsScalarTower.algebraMap_apply A B K] at hS
 exact⟨hf,S,(heq.trans hS).le⟩
end kW9
end
section
set_option maxHeartbeats 1200000
namespace lQl
noncomputable section
open a6C dHs lEQ lQj lQk
open scoped Polynomial TensorProduct
attribute [local instance] Polynomial.algebra
private theorem lSF(I:Ideal dJB):
  let:Algebra SeedField lE7:=lWh.toAlgebra
  lR3 (lWr I) 2 (lGe 3) =
   I.map lF1 ⊔
    Ideal.span {lF4,MvPolynomial.X 2-MvPolynomial.C (lGe 3)}:=by
 let:Algebra SeedField lE7:=lWh.toAlgebra
 change (lWr I).map (MvPolynomial.map lWh)⊔_=_
 have hbase:(MvPolynomial.map lWh).comp lWd=lF1:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[lWd,lF1,lWj]
  · intro j
    simp[lWd,lF1]
 have hline:MvPolynomial.map lWh (lF8 (n:=4) 0 1)=lF4:=by
  have h₀:lWh (dIt 0)=lGe 0:=lWi 0
  have h₁:lWh (dIt 1)=lGe 2:=lWi 1
  simp[lF8,lF4,h₀,h₁]
 rw[lWr,Ideal.map_sup,Ideal.map_map,hbase,Ideal.map_span,Set.image_singleton,
  hline,sup_assoc, ←Ideal.span_insert]
private theorem lSs{k F A σ:Type} [Field k][Field F][CommRing A]
  [Algebra k A][Algebra k F][Algebra (RatFunc k) F]
  (J:Ideal (MvPolynomial σ k))(q:(MvPolynomial σ k ⧸ J) ≃ₐ[k] A)(j:σ)(u:F)
  (hC:∀c:k,algebraMap k F c=algebraMap (RatFunc k) F (RatFunc.C c))
  (hX:algebraMap (RatFunc k) F RatFunc.X=u):
  Module.finrank (RatFunc (RatFunc k))
    (lQV (RatFunc k) (dHq k A (q (Ideal.Quotient.mk J (MvPolynomial.X j))))) =
   Module.finrank F (MvPolynomial σ F ⧸ lR3 J j u):=by
 let P:=Polynomial k
 let U:=RatFunc k
 let x:=q (Ideal.Quotient.mk J (MvPolynomial.X j))
 let:Algebra P A:=(Polynomial.aeval x:P →ₐ[k] A).toRingHom.toAlgebra
 let:Algebra P F:=Algebra.compHom F (algebraMap P U)
 let:SMul P A:=(inferInstance:Algebra P A).toSMul
 let:SMul P F:=(inferInstance:Algebra P F).toSMul
 let:IsScalarTower P U F:=
  IsScalarTower.of_algebraMap_eq' (R:=P) (S:=U) (A:=F) rfl
 let:IsScalarTower k P A:=IsScalarTower.of_algebraMap_eq (R:=k) (S:=P) (A:=A)
  fun c=>(Polynomial.aeval_C x c).symm
 let:IsScalarTower k P F:=IsScalarTower.of_algebraMap_eq (R:=k) (S:=P) (A:=F) <| by
  intro c
  change algebraMap k F c=algebraMap U F (algebraMap P U (Polynomial.C c))
  rw[RatFunc.algebraMap_C,hC]
 have hparam:algebraMap P F Polynomial.X=u:=by
  change algebraMap U F (algebraMap P U Polynomial.X)=u
  rw[RatFunc.algebraMap_X,hX]
 let G:=dHq k A x
 let e:F ⊗[U] G ≃ₐ[F] F ⊗[P] A:=
  Algebra.TensorProduct.cancelBaseChange P U F F A
 let f:F ⊗[P] A ≃ₐ[F] (MvPolynomial σ F ⧸ lR3 J j u):=
  lSr J q j (Polynomial.X:P) u
   (fun h=>Polynomial.algHom_ext h) (Polynomial.aeval_X x) hparam
 change Module.finrank (RatFunc U) (lQV U G) =
  Module.finrank F (MvPolynomial σ F ⧸ lR3 J j u)
 calc
  _=Module.finrank U G:=Module.finrank_baseChange
  _=Module.finrank F (F ⊗[U] G):=Module.finrank_baseChange.symm
  _=Module.finrank F (MvPolynomial σ F ⧸ lR3 J j u):=
   (e.trans f).toLinearEquiv.finrank_eq
theorem proof:lQk.c2:=by
 intro I
 let:Algebra SeedField lE7:=lWh.toAlgebra
 let:Algebra (RatFunc SeedField) lE7:=lUz.toAlgebra
 have h:=lSs (F:=lE7) (lWr I) (AlgEquiv.refl (R:=SeedField) (A₁:=dJM I))
  2 (lGe 3) (fun _=>rfl) lUA
 exact h.trans (Ideal.quotientEquivAlgOfEq lE7 (lSF I)).toLinearEquiv.finrank_eq
end
end lQl
end
end
section
namespace lQd
noncomputable section
open a6C dHs
def lWy:dJB ≃+* MvPolynomial (Fin 2) Seeds:=
 ((MvPolynomial.renameEquiv FX (finSumFinEquiv (m:=2) (n:=2)).symm).trans
  (MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2))).toRingEquiv
def lTs:Seeds →+* dJB:=
 (MvPolynomial.rename (Fin.natAdd 2:Fin 2→Fin 4)).toRingHom
def lXj{A:Type*} [CommRing A](a:Seeds →+* A):
  dJB →+* MvPolynomial (Fin 2) A:=
 (MvPolynomial.map a).comp lWy.toRingHom
abbrev lP9(I:Ideal dJB):=CoordinateRing (I.comap lTs)
abbrev lP8(I:Ideal dJB):=FractionRing (lP9 I)
def lTq(I:Ideal dJB):Seeds →+* lP8 I:=
 (algebraMap (lP9 I) (lP8 I)).comp
  (Ideal.Quotient.mk (I.comap lTs))
def lSR(I:Ideal dJB):
  dJB →+* MvPolynomial (Fin 2) (lP8 I):=
 lXj (lTq I)
def lVe{A:Type*} [CommRing A](f:MvPolynomial (Fin 2) A):
  List (Fin 2)→MvPolynomial (Fin 2) A
 | []=>f
 | i :: t=>MvPolynomial.pderiv i (lVe f t)
def lSq{A:Type*} [CommRing A](J:Ideal (MvPolynomial (Fin 2) A))
  (f:MvPolynomial (Fin 2) A)(r:ℕ):Prop:=
 ∀t:List (Fin 2),t.length≤r→lVe f t∈J
end
end lQd
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace lQd
noncomputable section
open a6C dHs lEQ Polynomial
section
open MvPolynomial (pderiv)
@[simp] theorem lWz (c:FX):
  lWy (MvPolynomial.C c)=MvPolynomial.C (MvPolynomial.C c):=by
 simp[lWy]
@[simp] theorem lWB (i:Fin 2):
  lWy (MvPolynomial.X (Fin.castAdd 2 i))=MvPolynomial.X i:=by
 change MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
  (MvPolynomial.renameEquiv FX (finSumFinEquiv (m:=2) (n:=2)).symm
   (MvPolynomial.X (Fin.castAdd 2 i)))=_
 rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,
  finSumFinEquiv_symm_apply_castAdd,MvPolynomial.sumAlgEquiv_X_inl]
@[simp] theorem lWA (i:Fin 2):
  lWy (MvPolynomial.X (Fin.natAdd 2 i))=MvPolynomial.C (MvPolynomial.X i):=by
 change MvPolynomial.sumAlgEquiv FX (Fin 2) (Fin 2)
  (MvPolynomial.renameEquiv FX (finSumFinEquiv (m:=2) (n:=2)).symm
   (MvPolynomial.X (Fin.natAdd 2 i)))=_
 rw[MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,
  finSumFinEquiv_symm_apply_natAdd,MvPolynomial.sumAlgEquiv_X_inr]
@[simp] theorem lXk {A:Type*} [CommRing A] (a:Seeds →+* A) (c:FX):
  lXj a (MvPolynomial.C c)=MvPolynomial.C (a (MvPolynomial.C c)):=by
 simp[lXj]
@[simp] theorem lXq {A:Type*} [CommRing A] (a:Seeds →+* A) (i:Fin 2):
  lXj a (MvPolynomial.X (Fin.castAdd 2 i))=MvPolynomial.X i:=by
 change MvPolynomial.map a (lWy (MvPolynomial.X (Fin.castAdd 2 i)))=_
 rw[lWB,MvPolynomial.map_X]
@[simp] theorem lXm {A:Type*} [CommRing A] (a:Seeds →+* A) (i:Fin 2):
  lXj a (MvPolynomial.X (Fin.natAdd 2 i))=MvPolynomial.C (a (MvPolynomial.X i)):=by
 change MvPolynomial.map a (lWy (MvPolynomial.X (Fin.natAdd 2 i)))=_
 rw[lWA,MvPolynomial.map_C]
theorem lUd:lFO=lXj (algebraMap Seeds SeedField):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp only[lXk,lFO,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
   exact congrArg MvPolynomial.C (IsScalarTower.algebraMap_apply FX Seeds SeedField c)
 · intro i
   obtain⟨i | i,rfl⟩:=(finSumFinEquiv (m:=2) (n:=2)).surjective i
   · rw[finSumFinEquiv_apply_left,lXq]
     fin_cases i<;>simp[lFO]
   · rw[finSumFinEquiv_apply_right,lXm]
     fin_cases i<;>simp[lFO,dIt]
private theorem lWE(i:Fin 2)(c:Seeds):
  (lGj i c).coeff 0=c:=by
 have h:(constantCoeff:Polynomial Seeds →+* Seeds).comp (lGj i)=RingHom.id _:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[lGj]
  · intro j
    by_cases hji:j=i<;>simp[lGj,hji]
 exact DFunLike.congr_fun h c
private theorem lWD(i:Fin 2)(c:Seeds):
  (lGj i c).coeff 1=pderiv i c:=by
 classical
 induction c using MvPolynomial.induction_on with
 | C a=>simp[lGj]
 | add a b ha hb=>simp[map_add,ha,hb]
 | mul_X a j ha=>
  have hx:lGj i (MvPolynomial.X j) =
    C (MvPolynomial.X j:Seeds)+if j=i then Polynomial.X else 0:=by
   simp[lGj]
  rw[map_mul,hx,MvPolynomial.pderiv_mul]
  by_cases hji:j=i
  · subst j
    have hcoef:(lGj i a*Polynomial.X).coeff 1=(lGj i a).coeff 0:=
     coeff_mul_X (lGj i a) 0
    rw[ite_eq_left rfl,mul_add,coeff_add,coeff_mul_C,hcoef,
     ha,lWE,MvPolynomial.pderiv_X_self,mul_one]
  · rw[ite_eq_right hji,add_zero,coeff_mul_C,ha,MvPolynomial.pderiv_X_of_ne hji,
     mul_zero,add_zero]
private theorem lXo{A:Type*} [CommRing A](a:Seeds →+* A):
  (lXj a).comp (dLk.comp dLl) =
   MvPolynomial.map (a.comp MvPolynomial.C):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[dLk,dLl,lXj]
 · intro i
   have hidx:Fin.castLE (by decide:3≤4) (Fin.castLE (by decide:2≤3) i) =
     Fin.castAdd 2 i:=rfl
   simp only[RingHom.comp_apply,dLk,dLl,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,MvPolynomial.rename_X,MvPolynomial.map_X]
   rw[hidx,lXq]
private theorem lVg{A R:Type*} [CommSemiring A][Semiring R]
  (i:Fin 2)(g:R →+* MvPolynomial (Fin 2) A)(x:A)(f:(Polynomial R)):
  pderiv i (f.eval₂ g (MvPolynomial.C x)) =
   f.sum (fun j c=>pderiv i (g c)*(MvPolynomial.C x)^j):=by
 simp[eval₂_eq_sum,Polynomial.sum,map_sum,mul_comm]
theorem lXp{A:Type*} [CommRing A](a:Seeds →+* A)
  (i:Fin 2)(P:Jet):
  lXj a (toJet (lF7 i 1 P)) =
   pderiv i (lXj a (toJet P)):=by
 let t:=lXj a
 let e:Seeds →+* MvPolynomial (Fin 2) A:=MvPolynomial.map (a.comp MvPolynomial.C)
 let y:A:=a (MvPolynomial.X 0)
 let v:A:=a (MvPolynomial.X 1)
 let b:Equation →+* MvPolynomial (Fin 2) A:=eval₂RingHom e (MvPolynomial.C y)
 have hroot:t.comp (dLk.comp toRoot)=b:=by
  apply Polynomial.ringHom_ext
  · intro c
    simp only[RingHom.comp_apply,toRoot,b,coe_eval₂RingHom,eval₂_C]
    exact RingHom.congr_fun (lXo a) c
  · simp only[RingHom.comp_apply,toRoot,b,coe_eval₂RingHom,eval₂_X,dLk,
     AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.rename_X]
    rw[show Fin.castLE (by decide:3≤4) (2:Fin 3)=Fin.natAdd 2 (0:Fin 2) from rfl]
    exact lXm a 0
 have hjetHom:t.comp toJet=eval₂RingHom b (MvPolynomial.C v):=by
  apply Polynomial.ringHom_ext
  · intro Q
    simpa only[RingHom.comp_apply,toJet,coe_eval₂RingHom,eval₂_C] using
     RingHom.congr_fun hroot Q
  · simp only[RingHom.comp_apply,toJet,coe_eval₂RingHom,eval₂_X]
    rw[show(3:Fin 4)=Fin.natAdd 2 (1:Fin 2) from rfl]
    exact lXm a 1
 have hjet (Q:Jet):t (toJet Q) =
   Q.eval₂ b (MvPolynomial.C v):=
  RingHom.congr_fun hjetHom Q
 have hInner (Q:Equation):
   (Q.sum fun k c=>monomial k ((lGj i c).coeff 1)).eval₂
    e (MvPolynomial.C y)=pderiv i (Q.eval₂ e (MvPolynomial.C y)):=by
  refine Eq.trans ?_ (lVg i e y Q).symm
  rw[eval₂_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only[eval₂_monomial,lWD,e,MvPolynomial.pderiv_map]
 calc
  t (toJet (lF7 i 1 P))=(lF7 i 1 P).eval₂
    b (MvPolynomial.C v):=hjet _
  _=P.sum (fun j Q=>pderiv i (b Q)*(MvPolynomial.C v)^j):=by
   rw[lF7,eval₂_sum]
   apply Finset.sum_congr rfl
   intro j hj
   simp only[eval₂_monomial,b,coe_eval₂RingHom,hInner]
  _=pderiv i (P.eval₂ b (MvPolynomial.C v)):=by
   simp[eval₂_eq_sum,Polynomial.sum,map_sum]
   exact Finset.sum_congr rfl fun x _=>mul_comm _ _
  _=pderiv i (t (toJet P)):=congrArg (pderiv i) (hjet P).symm
def lWN(P:Jet):List (Fin 2)→Jet
 | []=>P
 | i :: t=>lF7 i 1 (lWN P t)
theorem lWM{h:ℕ}{rows:lEB}{s:Shape}
  (hshift:lER.lFb h rows s){W:ℕ}{P:Jet}(hP:P∈rows s W)
  (t:List (Fin 2)):
  lWN P t∈rows s (W+2*h*t.length):=by
 induction t with
 | nil=>simpa[lWN] using hP
 | cons i t ih=>
  have hs:=hshift _ _ ih i 1
  simpa[lWN,Nat.mul_succ,Nat.add_assoc] using hs
theorem lXr{A:Type*} [CommRing A](a:Seeds →+* A)
  (P:Jet)(t:List (Fin 2)):
  lXj a (toJet (lWN P t)) =
   lVe (lXj a (toJet P)) t:=by
 induction t with
 | nil=>rfl
 | cons i t ih=>simp only[lWN,lVe,lXp,ih]
end
section
open scoped nonZeroDivisors
private theorem lVL:
  lWy.toRingHom.comp lTs=MvPolynomial.C:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[lTs]
 · intro i
   change lWy ((MvPolynomial.rename (Fin.natAdd 2)) (MvPolynomial.X i))=_
   rw[MvPolynomial.rename_X]
   exact lWA i
private theorem lXl{A:Type*} [CommRing A](q:Seeds →+* A)(s:Seeds):
  lXj q (lTs s)=MvPolynomial.C (q s):=by
 have h:=RingHom.congr_fun lVL s
 change lWy (lTs s)=MvPolynomial.C s at h
 simp[lXj,h]
private def lUs:ODE →+* Seeds:=
 eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)
private theorem lUt:Function.Surjective lUs:=by
 let e:Seeds →+* ODE:=
  MvPolynomial.eval₂Hom (C.comp C) ![C (Polynomial.X:Polynomial FX),Polynomial.X]
 have he:lUs.comp e=RingHom.id Seeds:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[e,lUs]
  · intro i
    fin_cases i<;>simp[e,lUs]
 intro s
 exact⟨e s,RingHom.congr_fun he s⟩
private theorem lTv:lFD=lTs.comp lUs:=by
 apply Polynomial.ringHom_ext
 · intro f
   have h:lFD.comp C=(lTs.comp lUs).comp C:=by
    apply Polynomial.ringHom_ext
    · intro c
      simp[lFD,lFw,lER.lFv,toJet,toRoot,
       dLk,dLl,lTs,lUs]
    · simp[lFD,lFw,lER.lFv,toJet,toRoot,
       dLk,lTs,lUs,AlgHom.toRingHom_eq_coe]
   exact RingHom.congr_fun h f
 · simp[lFD,lFw,lER.lFv,toJet,lTs,lUs]
theorem lSS(I:Ideal dJB):
  (I.comap lFD).map lFD=(I.comap lTs).map lTs:=by
 rw[lTv, ←Ideal.comap_comap, ←Ideal.map_map,
  Ideal.map_comap_of_surjective _ lUt]
private theorem lXn{A:Type*} [CommRing A](q:Seeds →+* A):
  RingHom.ker (lXj q)=(RingHom.ker q).map lTs:=by
 rw[lXj, ←RingHom.comap_ker,MvPolynomial.ker_map, ←lVL,
  ←Ideal.map_map,
  Ideal.comap_map_of_bijective lWy.toRingHom lWy.bijective]
attribute [local instance] MvPolynomial.algebraMvPolynomial
private theorem lRB{A:Type*} [CommRing A][Nontrivial A]
  (q:Seeds →+* A)(hq:Function.Surjective q)(J:Ideal dJB)(f:dJB)
  (hf:lXj ((algebraMap A (FractionRing A)).comp q) f ∈
   J.map (lXj ((algebraMap A (FractionRing A)).comp q))):
  ∃s:Seeds,q s≠0∧lTs s*f∈J⊔(RingHom.ker q).map lTs:=by
 let e:=lXj q
 let a:=algebraMap (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) (FractionRing A))
 have he:Function.Surjective e:=
  (MvPolynomial.map_surjective _ hq).comp lWy.surjective
 have hcomp:lXj ((algebraMap A (FractionRing A)).comp q)=a.comp e:=by
  apply RingHom.ext
  intro f
  change MvPolynomial.map ((algebraMap A (FractionRing A)).comp q) (lWy f)=_
  rw[←MvPolynomial.map_map]
  rfl
 rw[hcomp, ←Ideal.map_map] at hf
 change a (e f)∈(J.map e).map a at hf
 obtain⟨_,⟨d,hd,rfl⟩,hmem⟩:=
  (IsLocalization.algebraMap_mem_map_algebraMap_iff
   ((nonZeroDivisors A).map (MvPolynomial.C (σ:=Fin 2))) _ (J.map e) (e f)).mp hf
 obtain⟨s,hs⟩:=hq d
 rw[←hs, ←lXl, ←map_mul] at hmem
 rw[←Ideal.mem_comap,Ideal.comap_map_of_surjective _ he,
  ←RingHom.ker_eq_comap_bot,lXn] at hmem
 exact⟨s,hs.symm ▸ nonZeroDivisors.ne_zero hd,hmem⟩
theorem lRC{I:Ideal dJB}(hd:dual I){m:ℕ}{P:Jet}
  (hf:lFO (toJet P)∈(I.map lFO)^m):
  lFU I P m:=by
 have hproper:I.map lFO≠ ⊤ := by
  intro ht
  have hsub:Subsingleton (lEY I):=by
   change Subsingleton (CoordinateRing (I.map lFO))
   rw[ht]
   infer_instance
  exact(Nat.ne_of_gt hd) Module.finrank_zero_of_subsingleton
 rw[←Ideal.map_pow,lUd] at hf
 have h:=lRB (RingHom.id Seeds) Function.surjective_id (I^m) (toJet P)
  (by simpa only[RingHom.comp_id] using hf)
 obtain⟨s,hs,hmem⟩:=h
 have hnot:lTs s∉I:=by
  intro hin
  apply hproper
  have hm:=Ideal.mem_map_of_mem lFO hin
  rw[lUd,lXl] at hm
  rw[lUd]
  apply Ideal.eq_top_of_isUnit_mem _ hm
  have hz:algebraMap Seeds SeedField s≠0:=by
   intro he
   apply hs
   exact(IsFractionRing.injective Seeds SeedField)
    (he.trans ((algebraMap Seeds SeedField).map_zero).symm)
  exact(isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C
 refine⟨lTs s,hnot, ?_⟩
 simpa[hd,RingHom.ker_eq_comap_bot] using hmem
end
end
end lQd
end
section
namespace lQd
noncomputable section
open K1 a6C dHs lEQ
def c1:Prop:=
 ∀I:Ideal dJB,I.IsPrime →
  Module.Finite SeedField (lEY I)→dual I →
  Module.finrank SeedField (lEY I)<p →
  ∀(f:lEH) (r:ℕ),r<p →
   lSq (I.map lFO) f r →
   f∈(I.map lFO)^(r+1)
end
end lQd
end
section
namespace lQe
noncomputable section
open K1 a6C dHs lEQ lQd MvPolynomial
open scoped nonZeroDivisors
private theorem natCast_ne_zero{A:Type*} [Field A][CharP A p]{n:ℕ}
  (hpos:0<n)(hlt:n<p):(n:A)≠0:=by
 intro h
 exact(not_le_of_gt hlt) (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff _ _ _).mp h))
private theorem lWK{A E:Type*} [Field A][Field E][CharP A p]
  [Algebra A E][Module.Finite A E](hsize:Module.finrank A E<p):
  Algebra.IsSeparable A E:=by
 constructor
 intro x
 have hx:IsIntegral A x:=Algebra.IsIntegral.isIntegral x
 let f:=minpoly A x
 have hpos:0<f.natDegree:=minpoly.natDegree_pos hx
 have hlt:f.natDegree<p:=(minpoly.natDegree_le x).trans_lt hsize
 change f.Separable
 apply(Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hx)).2
 intro hzero
 obtain⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero hpos.ne'
 have hcoeff:=congrArg (fun q:Polynomial A=>q.coeff n) hzero
 change f.derivative.coeff n=(0:Polynomial A).coeff n at hcoeff
 have hmonic:f.coeff f.natDegree=1:=(minpoly.monic hx).leadingCoeff
 rw[hn] at hmonic
 rw[Polynomial.coeff_derivative,Polynomial.coeff_zero, ←Nat.cast_succ,
  ←hn,hmonic,one_mul] at hcoeff
 exact natCast_ne_zero hpos hlt hcoeff
attribute [local instance] MvPolynomial.algebraMvPolynomial
private theorem lTI{I:Ideal dJB}(hI:I.IsPrime)(hd:dual I):
  (I.map lFO).IsPrime:=by
 let R:=MvPolynomial (Fin 2) Seeds
 let S:Submonoid R:=(nonZeroDivisors Seeds).map MvPolynomial.C
 let J:=I.map lWy.toRingHom
 have hJ:J.IsPrime:=by
  change (I.map (lWy:dJB →+* R)).IsPrime
  rw[Ideal.map_comap_of_equiv lWy]
  exact hI.comap _
 have hm:I.map lFO=J.map (algebraMap R lEH):=by
  rw[Ideal.map_map,lUd]
  rfl
 have hproper:I.map lFO≠ ⊤ := by
  intro ht
  let:Subsingleton (lEY I):=Ideal.Quotient.subsingleton_iff.mpr ht
  exact(Nat.ne_of_gt hd) (Module.finrank_eq_zero_of_subsingleton SeedField (lEY I))
 have hdisj:Disjoint (S:Set R) (J:Set R):=
  (IsLocalization.map_algebraMap_ne_top_iff_disjoint S lEH J).mp (hm ▸ hproper)
 rw[hm]
 exact IsLocalization.isPrime_of_isPrime_disjoint S lEH J hJ hdisj
private def translate{A:Type*} [CommRing A](a:Fin 2→ A):
  MvPolynomial (Fin 2) A →+* MvPolynomial (Fin 2) A:=
 eval₂Hom C (fun i=>MvPolynomial.X i+C (a i))
private theorem lXB{A:Type*} [CommRing A](a:Fin 2→ A)
  (f:MvPolynomial (Fin 2) A)(i:Fin 2):
  translate a (pderiv i f)=pderiv i (translate a f):=by
 classical
 induction f using MvPolynomial.induction_on with
 | C c=>simp[translate]
 | add f g hf hg=>simp[hf,hg]
 | mul_X f j hf=>
  rw[pderiv_mul,map_add,map_mul,map_mul,hf,map_mul,pderiv_mul]
  by_cases hj:j=i
  · subst j
    simp[translate]
  · simp[translate,pderiv_X_of_ne hj]
private theorem lXC{A E:Type*} [CommRing A][CommRing E]
  (c:A →+* E)(a:Fin 2→E)(f:MvPolynomial (Fin 2) A)(t:List (Fin 2)):
  lVe (translate a (map c f)) t=translate a (map c (lVe f t)):=by
 induction t with
 | nil=>rfl
 | cons i t ih=>rw[lVe,lVe,ih, ←lXB,pderiv_map]
theorem lVf{A:Type*} [CommRing A](f:MvPolynomial (Fin 2) A)
  (i:Fin 2)(t:List (Fin 2)):
  lVe f (t ++ [i])=lVe (pderiv i f) t:=by
 induction t with
 | nil=>rfl
 | cons j t ih=>simp only[List.cons_append,lVe,ih]
private theorem lUK{E:Type*} [CommRing E]
  (hunit:∀n:ℕ,0<n→n<p→IsUnit (n:E))(r:ℕ)
  (hr:r<p)(f:MvPolynomial (Fin 2) E)
  (hf:∀t:List (Fin 2),t.length≤r→(lVe f t).coeff 0=0):
  f∈idealOfVars (Fin 2) E^(r+1):=by
 classical
 induction r generalizing f with
 | zero=>
  apply(mem_pow_idealOfVars_iff' _ _).mpr
  intro m hm
  have hz:m=0:=(Finsupp.degree_eq_zero_iff m).mp (by omega)
  subst m
  exact hf [] (by simp)
 | succ r ih=>
  apply(mem_pow_idealOfVars_iff' _ _).mpr
  intro m hm
  by_cases hz:m=0
  · subst m
    exact hf [] (by simp)
  obtain⟨i,hi⟩:=Finsupp.ne_iff.mp hz
  change m i≠0 at hi
  have hs:Finsupp.single i 1≤ m:=Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
  obtain⟨k,hk⟩:=le_iff_exists_add'.mp hs
  have hdeg:m.degree=k.degree+1:=by rw[hk,map_add,Finsupp.degree_single]
  have hsmall:k.degree<r+1:=by omega
  have hmem:=ih (Nat.lt_of_succ_lt hr) (pderiv i f) (fun t ht=>by
   rw[←lVf]
   apply hf
   simpa using Nat.succ_le_succ ht)
  have hc:=(mem_pow_idealOfVars_iff' _ _).mp hmem k hsmall
  rw[coeff_pderiv, ←hk] at hc
  have hcast:IsUnit ((k i:E)+1):=by
   rw[←Nat.cast_succ]
   apply hunit _ (Nat.succ_pos _)
   have hle:=Finsupp.le_degree i k
   omega
  exact hcast.mul_left_eq_zero.mp hc
set_option maxHeartbeats 500000 in
private theorem lRY{A:Type*} [Field A][CharP A p]
  (J:Ideal (MvPolynomial (Fin 2) A))
  [Algebra.FormallySmooth A (MvPolynomial (Fin 2) A ⧸ J)]
  (f:MvPolynomial (Fin 2) A)(r:ℕ)(hr:r<p)(hf:lSq J f r):
  f∈J^(r+1):=by
 let R:=MvPolynomial (Fin 2) A
 let E:=R ⧸ J
 let B:=R ⧸ J^(r+1)
 let q:R →ₐ[A] E:=Ideal.Quotient.mkₐ A J
 let b:R →ₐ[A] B:=Ideal.Quotient.mkₐ A (J^(r+1))
 have hle:J^(r+1)≤J:=Ideal.pow_le_self (Nat.succ_ne_zero r)
 let g:B →ₐ[A] E:=Ideal.Quotient.factorₐ A hle
 have hker:RingHom.ker g=J.map b:=by
  change RingHom.ker (Ideal.Quotient.factor hle)=J.map (Ideal.Quotient.mk _)
  calc
   _=(RingHom.ker (Ideal.Quotient.mk J)).map (Ideal.Quotient.mk (J^(r+1))):=
    Ideal.ker_quotient_lift (Ideal.Quotient.mk J) _
   _=_:=by rw[Ideal.mk_ker]
 have hnil:(RingHom.ker g)^(r+1)= ⊥ := by
  rw[hker, ←Ideal.map_pow]
  exact Ideal.map_quotient_self (J^(r+1))
 have hn:IsNilpotent (RingHom.ker g):=⟨r+1,hnil⟩
 have hg:Function.Surjective g:=Ideal.Quotient.factor_surjective hle
 let s:=Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) g hg hn
 have hs (x:E):g (s x)=x:=
  Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A E) g hg hn x
 let a (i:Fin 2):=q (MvPolynomial.X i)
 let F:=translate a (map (algebraMap A E) f)
 have he:(constantCoeff.comp ((translate a).comp (map (algebraMap A E))))=q.toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[translate,q,E,R, ←MvPolynomial.algebraMap_eq]
  · intro i
    simp[translate,a]
 have hunit (n:ℕ) (hpos:0<n) (hlt:n<p):IsUnit (n:E):=by
  rw[←map_natCast (algebraMap A E)]
  exact(isUnit_iff_ne_zero.mpr (natCast_ne_zero hpos hlt:(n:A)≠0)).map (algebraMap A E)
 have hF:F∈idealOfVars (Fin 2) E^(r+1):=by
  refine lUK hunit r hr F ?_
  intro t ht
  change constantCoeff (lVe F t)=0
  rw[show F=translate a (map (algebraMap A E) f) from rfl,lXC]
  change (constantCoeff.comp ((translate a).comp (map (algebraMap A E)))) (lVe f t)=0
  rw[he]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hf t ht)
 let w (i:Fin 2):=b (MvPolynomial.X i)-s (a i)
 let ev:MvPolynomial (Fin 2) E →+* B:=eval₂Hom s.toRingHom w
 have hw:(idealOfVars (Fin 2) E).map ev≤RingHom.ker g:=by
  rw[Ideal.map_le_iff_le_comap,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  change g (ev (MvPolynomial.X i))=0
  rw[show ev (MvPolynomial.X i)=w i by simp[ev]]
  change g (b (MvPolynomial.X i)-s (a i))=0
  rw[map_sub,hs]
  exact sub_self (a i)
 have hzero:ev F=0:=by
  have hm:=Ideal.mem_map_of_mem ev hF
  rw[Ideal.map_pow] at hm
  have hm':ev F∈(RingHom.ker g)^(r+1):=(pow_left_mono (r+1) hw) hm
  rw[hnil] at hm'
  exact Ideal.mem_bot.mp hm'
 have hcomp:(ev.comp (translate a)).comp (map (algebraMap A E))=b.toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only[RingHom.comp_apply,map_C,translate,ev,eval₂Hom_C]
    change s (algebraMap A E c)=b (C c)
    rw[s.commutes, ←MvPolynomial.algebraMap_eq,b.commutes]
  · intro i
    simp[translate,ev,w]
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 change b f=0
 exact(RingHom.congr_fun hcomp f).symm.trans hzero
theorem proof:lQd.c1:=by
 intro I hI hfinite hd hsize f r hr hf
 let J:=I.map lFO
 let:J.IsPrime:=lTI hI hd
 let:Module.Finite SeedField (lEH ⧸ J):=hfinite
 let:Field (lEH ⧸ J):=fieldOfFiniteDimensional SeedField _
 let:CharP SeedField p:=charP_of_injective_ringHom
  ((algebraMap FX SeedField).comp dLt).injective p
 let:Algebra.IsSeparable SeedField (lEH ⧸ J):=lWK hsize
 let:Algebra.FormallyEtale SeedField (lEH ⧸ J):=
  Algebra.FormallyEtale.of_isSeparable SeedField (lEH ⧸ J)
 exact lRY J f r hr hf
end
end lQe
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
section
namespace lQh
noncomputable section
open a6C dHs lEQ Polynomial
def lUF(G:ODE):(Polynomial lE7):=
 G.map (eval₂RingHom (algebraMap FX lE7) (lGe 3))
def lUl(G:ODE):(Polynomial lE7):=
 G.eval₂
  (eval₂RingHom (Polynomial.C.comp (algebraMap FX lE7))
   (Polynomial.C (lGe 3)-Polynomial.C (lGe 1) *
    (Polynomial.X:(Polynomial lE7))))
  (Polynomial.X:(Polynomial lE7))
abbrev lP7(I:Ideal dJB):=
 CoordinateRing (R:=ODE) (I.comap lFD)
def lWt(I:Ideal dJB):
  MvPolynomial (Fin 3) (lP7 I) →+* MvPolynomial (Fin 2) (CoordinateRing I):=
 MvPolynomial.eval₂Hom
  (MvPolynomial.C.comp (Ideal.quotientMap I lFD le_rfl))
  ![MvPolynomial.X 0,MvPolynomial.X 1,
   MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X 0)) +
    MvPolynomial.X 0*MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X 1))]
end
end lQh
end
section
set_option maxHeartbeats 800000
namespace lQh
noncomputable section
open a6C dHs lEQ Polynomial
open scoped BigOperators
theorem lU1(i:Fin 4):
  Function.Injective (eval₂RingHom (algebraMap FX lE7) (lGe i)):=by
 let e:(Polynomial FX) →+* MvPolynomial (Fin 4) FX:=eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
 let r:MvPolynomial (Fin 4) FX →+* (Polynomial FX):=MvPolynomial.eval₂Hom Polynomial.C fun _=>(Polynomial.X:(Polynomial FX))
 have hr:r.comp e=RingHom.id _:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp[r,e]
  · simp[r,e]
 have hh:eval₂RingHom (algebraMap FX lE7) (lGe i) =
   (algebraMap (MvPolynomial (Fin 4) FX) lE7).comp e:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,e,coe_eval₂RingHom,eval₂_C]
    exact IsScalarTower.algebraMap_apply FX (MvPolynomial (Fin 4) FX) lE7 a
  · simp[e,lGe]
 have he:Function.Injective e:=
  (show Function.LeftInverse r e from fun p=>RingHom.congr_fun hr p).injective
 rw[hh]
 exact(IsFractionRing.injective (MvPolynomial (Fin 4) FX) lE7).comp he
theorem lUG(G:ODE):
  (lUF G).natDegree=G.natDegree:=
 natDegree_map_eq_of_injective (lU1 3) _
theorem lUm{G:ODE}(hG:G≠0){j i:ℕ}
  (hij:(G.coeff j).coeff i≠0):i+j≤(lUl G).natDegree:=by
 classical
 let k:=algebraMap FX lE7
 let a:=lGe 1
 let b:=lGe 3
 let z:(Polynomial lE7):=C b-C a*(Polynomial.X:(Polynomial lE7))
 let e:(Polynomial FX) →+* (Polynomial lE7):=eval₂RingHom (C.comp k) z
 have ha:a≠0:=by
  have h:=(lU1 1).ne (X_ne_zero (R:=FX))
  simpa[a] using h
 have hz:z.natDegree=1:=by
  change (C b-C a*(Polynomial.X:(Polynomial lE7))).natDegree=1
  rw[sub_eq_add_neg,add_comm, ←neg_mul, ←RingHom.map_neg]
  exact natDegree_linear (neg_ne_zero.mpr ha)
 have hz':z.leadingCoeff= -a:=by
  rw[leadingCoeff,hz]
  simp[z,coeff_mul_X]
 have he (p:(Polynomial FX)):e p=(p.map k).comp z:=by
  change p.eval₂ (C.comp k) z=_
  rw[Polynomial.comp,eval₂_map]
 have hd (p:(Polynomial FX)):(e p).natDegree=p.natDegree:=by
  rw[he,natDegree_comp,hz,mul_one,natDegree_map_eq_of_injective k.injective]
 have hcoeff (p:(Polynomial FX)) (n:ℕ) (hpn:p.natDegree≤n):
   (e p).coeff n=k (p.coeff n*(-1)^n)*a^n:=by
  by_cases hp:p.natDegree=n
  · subst n
    calc
     (e p).coeff p.natDegree=(e p).leadingCoeff:=by rw[leadingCoeff,hd]
     _=k (p.coeff p.natDegree)*(-a)^p.natDegree:=by
      rw[he,leadingCoeff_comp (by simp[hz]),hz',leadingCoeff_map,
       natDegree_map_eq_of_injective k.injective,coeff_natDegree]
     _=k (p.coeff p.natDegree*(-1)^p.natDegree)*a^p.natDegree:=by
      rw[map_mul,map_pow,map_neg,map_one,mul_assoc, ←mul_pow,neg_one_mul]
  · have hp':p.natDegree<n:=lt_of_le_of_ne hpn hp
    rw[coeff_eq_zero_of_natDegree_lt (by rwa[hd]),coeff_eq_zero_of_natDegree_lt hp']
    simp
 let D:=G.support.sup (fun v=>(G.coeff v).natDegree+v)
 have hD (v:ℕ) (hv:v∈G.support):(G.coeff v).natDegree+v≤D:=
  Finset.le_sup (f:=fun v=>(G.coeff v).natDegree+v) hv
 obtain⟨v₀,hv₀,hD₀⟩:=G.support.exists_mem_eq_sup (support_nonempty.mpr hG)
  (fun v=>(G.coeff v).natDegree+v)
 change D=(G.coeff v₀).natDegree+v₀ at hD₀
 set top:(Polynomial FX):= ∑v∈G.support,
  monomial (D-v) ((G.coeff v).coeff (D-v)*(-1)^(D-v)) with htopDef
 have htop:top≠0:=by
  have htop':top.coeff (D-v₀)≠0:=by
   rw[htopDef,finsetSum_coeff,Finset.sum_eq_single_of_mem v₀ hv₀]
   · rw[coeff_monomial_same,show D-v₀=(G.coeff v₀).natDegree by omega,
      coeff_natDegree]
     exact mul_ne_zero (leadingCoeff_ne_zero.mpr (mem_support_iff.mp hv₀))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
   · intro v hv hne
     have:=hD v hv
     exact coeff_monomial_of_ne _ (by omega)
  intro h
  exact htop' (by simp[h])
 let t:=eval₂RingHom k a
 have ht:t top≠0:=by
  have h:t top≠t 0:=(lU1 1).ne htop
  simpa only[map_zero] using h
 have hcoeffD:(lUl G).coeff D=t top:=by
  change (G.eval₂ e (Polynomial.X:(Polynomial lE7))).coeff D=t top
  rw[eval₂_eq_sum,Polynomial.sum,finsetSum_coeff,htopDef,map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hb:=hD v hv
  rw[coeff_mul_X_pow',ite_eq_left (show v≤D by omega),hcoeff _ _ (by omega)]
  simp[t,eval₂_monomial]
 have hDle:D≤(lUl G).natDegree:=
  le_natDegree_of_ne_zero (hcoeffD.trans_ne ht)
 have hj:j∈G.support:=by
  apply mem_support_iff.mpr
  intro h
  exact hij (by simp[h])
 exact((Nat.add_le_add_right (le_natDegree_of_ne_zero hij) j).trans (hD _ hj)).trans hDle
end
end lQh
end
section
namespace lQh
noncomputable section
open a6C dHs lEQ Polynomial
open scoped nonZeroDivisors
private def lTg:Seeds →+* dJB:=
 (MvPolynomial.rename (fun i:Fin 2=>(Fin.castLE (by decide:2≤4) i)+2)).toRingHom
private def toODE:Seeds →+* ODE:=
 MvPolynomial.eval₂Hom
  ((Polynomial.C:(Polynomial FX) →+* ODE).comp (Polynomial.C:FX →+* (Polynomial FX)))
  ![(Polynomial.C:(Polynomial FX) →+* ODE) (Polynomial.X:(Polynomial FX)),(Polynomial.X:ODE)]
private theorem lTw(f:(Polynomial FX)):
  lFD (C f)=lFW f:=by
 have h:(dLk.comp toRoot).comp (Polynomial.mapRingHom MvPolynomial.C) =
   lFW:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp[lFW,dLk,toRoot,dLl]
  · simp[lFW,dLk,toRoot]
 simpa[lFD,toJet,lFw,lER.lFv] using
  RingHom.congr_fun h f
private theorem lTx:lFD (Polynomial.X:ODE)=MvPolynomial.X 3:=by
 change ((Polynomial.X:ODE).map (Polynomial.mapRingHom MvPolynomial.C)).eval₂
  (dLk.comp toRoot) (MvPolynomial.X 3)=_
 rw[Polynomial.map_X,Polynomial.eval₂_X]
private theorem lTh:lTg=lFD.comp toODE:=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[lTg,toODE,lTw,lFW]
 · intro i
   fin_cases i<;>simp[lTg,toODE,lTw,lTx,lFW]
private theorem lTi:Function.Injective lTg:=
 MvPolynomial.rename_injective _ (by
  intro i j h
  fin_cases i<;>fin_cases j<;>first | rfl | contradiction)
private abbrev lQN(I:Ideal dJB):=FractionRing (dJB ⧸ I)
private def lVc(I:Ideal dJB):dJB →+* lQN I:=by
 let q:dJB →+* (dJB ⧸ I):=Ideal.Quotient.mk I
 let f:(dJB ⧸ I) →+* lQN I:=algebraMap _ _
 exact f.comp q
private theorem comap_ne_bot{I:Ideal dJB}(hI:Active I)(hn:¬ dual I):
  I.comap lFD≠ ⊥ := by
 intro hz
 have:I.IsPrime:=hI.prime
 let q:=lVc I
 have hq:Function.Injective ((Ideal.Quotient.mk I).comp lTg):=by
  have hjet:Function.Injective ((Ideal.Quotient.mk I).comp lFD):=by
   apply(RingHom.injective_iff_ker_eq_bot _).2
   simpa[←RingHom.comap_ker,Ideal.mk_ker] using hz
  rw[lTh, ←RingHom.comp_assoc]
  refine hjet.comp ?_
  intro x y hxy
  apply lTi
  rw[lTh]
  exact congrArg lFD hxy
 have hj:Function.Injective (q.comp lTg):=
  (IsFractionRing.injective (dJB ⧸ I) (lQN I)).comp hq
 let t:SeedField →+* lQN I:=IsFractionRing.lift hj
 let e:lEH →+* lQN I:=
  MvPolynomial.eval₂Hom t ![q (MvPolynomial.X 0),q (MvPolynomial.X 1)]
 have hC (a:FX):t (algebraMap FX SeedField a)=q (MvPolynomial.C a):=by
  rw[IsScalarTower.algebraMap_apply FX Seeds SeedField]
  simp[t,lTg]
 have hX (i:Fin 2):t (dIt i)=q (MvPolynomial.X
   (Fin.castLE (by decide:2≤4) i+2)):=by
  simp[t,dIt,lTg]
 have he:e.comp lFO=q:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simpa[e,lFO] using hC c
  · intro i
    fin_cases i<;>simp[e,lFO,hX]
 have:Module.Finite SeedField (lEY I):=hI.lFE
 have hzero:Module.finrank SeedField (lEY I)=0:=Nat.eq_zero_of_not_pos hn
 have:Subsingleton (lEY I):=
  (Module.finrank_eq_zero_iff_of_free SeedField (lEY I)).mp hzero
 have htop:(1:lEH)∈I.map lFO:=
  Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _)
 have hle:I.map lFO≤RingHom.ker e:=by
  rw[Ideal.map_le_iff_le_comap,RingHom.comap_ker,he]
  intro x hx
  change q x=0
  simp[q,lVc,Ideal.Quotient.eq_zero_iff_mem.mpr hx]
 have hbad:e 1=0:=RingHom.mem_ker.mp (hle htop)
 rw[map_one] at hbad
 exact(one_ne_zero:(1:lQN I)≠0) hbad
attribute [local instance] Polynomial.algebra in
theorem lTJ{I:Ideal dJB}(hI:Active I)(hn:¬ dual I):
  ∃G:ODE,G≠0∧I.comap lFD=Ideal.span {G}:=by
 let P:=I.comap lFD
 have:I.IsPrime:=hI.prime
 have:P.IsPrime:=Ideal.comap_isPrime lFD I
 let F:=FractionRing ((Polynomial FX))
 let M:Submonoid ODE:=(nonZeroDivisors ((Polynomial FX))).map (Polynomial.C:(Polynomial FX) →+* ODE)
 have:=Polynomial.isLocalization (nonZeroDivisors ((Polynomial FX))) F
 have hdisj:Disjoint (M:Set ODE) (P:Set ODE):=by
  rw[Set.disjoint_left]
  rintro _ ⟨a,ha,rfl⟩ h
  change lFD (C a)∈I at h
  rw[lTw] at h
  have hq:((Ideal.Quotient.mk I).comp lFW) a=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr h
  exact(mem_nonZeroDivisors_iff_ne_zero.mp ha)
   (hI.lFX (hq.trans (map_zero _).symm))
 let Q:=P.map (algebraMap ODE (Polynomial F))
 have:Q.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint M (Polynomial F) P inferInstance hdisj
 have hle₀:=Ideal.height_le_ringKrullDim_of_isPrime (I:=Q)
 have hdim:ringKrullDim (Polynomial F)=1:=by simp[ringKrullDim_eq_zero_of_field]
 rw[hdim] at hle₀
 have hle:P.height≤1:=by
  rw[←IsLocalization.height_map_of_disjoint (S:=(Polynomial F)) M P hdisj]
  exact WithBot.coe_le_coe.mp hle₀
 have hp:P≠ ⊥ := comap_ne_bot hI hn
 have hone:1≤P.height:=by
  simpa using Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hp)
 obtain⟨G,hG⟩:=(UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
  (le_antisymm hle hone)).principal
 refine⟨G, ?_,hG⟩
 intro hzero
 exact hp (by simpa[hzero] using hG)
end
end lQh
end
end
section
namespace lQh
noncomputable section
open dHs lEQ Polynomial
open scoped BigOperators
private theorem lRu:lEU (1:ODE) 0 0:=by
 refine⟨one_ne_zero,by simp, ?_⟩
 intro j i h
 by_cases hj:j=0
 · subst j
   by_cases hi:i=0
   · simp[hi]
   · simp[coeff_one,hi] at h
 · simp[coeff_one,hj] at h
private theorem lRt{F G:ODE}{B J B' J':ℕ}
  (hF:lEU F B J)(hG:lEU G B' J'):
  lEU (F*G) (B+B') (J+J'):=by
 classical
 refine⟨mul_ne_zero hF.1 hG.1,natDegree_mul_le_of_le hF.2.1 hG.2.1, ?_⟩
 intro j i h
 by_contra! hdeg
 apply h
 rw[coeff_mul,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro v hv
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro y hy
 have hv':=Finset.HasAntidiagonal.mem_antidiagonal.mp hv
 have hy':=Finset.HasAntidiagonal.mem_antidiagonal.mp hy
 by_cases h1:(F.coeff v.1).coeff y.1=0
 · rw[h1,zero_mul]
 by_cases h2:(G.coeff v.2).coeff y.2=0
 · rw[h2,mul_zero]
 have hF':=hF.2.2 _ _ h1
 have hG':=hG.2.2 _ _ h2
 omega
theorem lVQ{α:Type*}(S:Finset α)(g:α→ODE)(b j:α→ℕ)
  (h:∀i∈S,lEU (g i) (b i) (j i)):
  lEU (∏i∈S,g i) (∑i∈S,b i) (∑i∈S,j i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simpa using lRu
 | @insert a S ha ih=>
  rw[Finset.prod_insert ha,Finset.sum_insert ha,Finset.sum_insert ha]
  exact lRt (h _ (Finset.mem_insert_self _ _))
   (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
theorem lVR{α:Type*}{S:Finset α}{a:α}(ha:a∈S)
  (g:α→ODE){I:Ideal dJB}(h:lFx (g a) I):
  lFx (∏i∈S,g i) I:=by
 obtain⟨q,hq⟩:=Finset.dvd_prod_of_mem g ha
 change lFD (∏i∈S,g i)∈I
 rw[hq,map_mul,mul_comm]
 exact I.mul_mem_left _ h
end
end lQh
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
namespace lQh
noncomputable section
open dHs lEQ Polynomial
open scoped BigOperators
def c1:Prop:=
 ∀(I:Ideal dJB) (G:ODE),Active I→G≠0 →
  I.comap lFD=Ideal.span {G} →
  Function.Injective (lWt I)
def c2:Prop:=
 ∀(I:Ideal dJB) (G:ODE),
  I.comap lFD=Ideal.span {G}→Function.Injective (lWt I) →
  (∃f:((Polynomial lE7) ⧸ Ideal.span {lUF G}) →ₗ[lE7]
   lE0 I,Function.Injective f) ∧
  (∃f:((Polynomial lE7) ⧸ Ideal.span {lUl G}) →ₗ[lE7]
   lEZ I,Function.Injective f)
theorem lVd(h1:c1)(h2:c2){I:Ideal dJB}
  (hI:Active I)(hn:¬ dual I):
  ∃G:ODE,lEU G (lF2 I 2) (lF2 I 1)∧lFx G I:=by
 obtain⟨G,hG,hi⟩:=lTJ hI hn
 obtain⟨⟨f,hf⟩,⟨g,hg⟩⟩:=h2 I G hi (h1 I G hI hG hi)
 have:=hI.lFY
 have:=hI.lFR
 have ho:=LinearMap.finrank_le_finrank_of_injective (f:=f) hf
 have hm:=LinearMap.finrank_le_finrank_of_injective (f:=g) hg
 rw[finrank_quotient_span_eq_natDegree,lUG] at ho
 rw[finrank_quotient_span_eq_natDegree] at hm
 refine⟨G,⟨hG,ho,fun j i h=>(lUm hG h).trans hm⟩, ?_⟩
 change G∈I.comap lFD
 rw[hi]
 exact Ideal.subset_span rfl
end
end lQh
end
section
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
namespace kW7
noncomputable section
open a6C dHs lEQ lQh Polynomial
private abbrev lWs:Seeds →+* dJB:=dLk.comp dLl
private theorem lWF{I:Ideal dJB}(hI:Active I):
  Function.Injective ((Ideal.Quotient.mk I).comp lWs):=by
 let q:=(Ideal.Quotient.mk (I.map lFP)).comp lFP
 let e:SeedField →+* lE1 I:=algebraMap SeedField (lE1 I)
 have he:q.comp lWs=e.comp (algebraMap Seeds SeedField):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only[RingHom.comp_apply]
    rw[←MvPolynomial.algebraMap_eq, ←IsScalarTower.algebraMap_apply FX Seeds SeedField]
    simp[q,dLk,dLl,lFP]
    rfl
  · intro i
    fin_cases i<;>simp[q,lWs,dLk,dLl,lFP,e,dIt]<;>rfl
 let:Nontrivial (lE1 I):=Module.nontrivial_of_finrank_pos hI.lGc.1
 apply(injective_iff_map_eq_zero ((Ideal.Quotient.mk I).comp lWs)).2
 intro f hf
 have hmem:lWs f∈I:=Ideal.Quotient.eq_zero_iff_mem.mp hf
 have hz:q (lWs f)=0:=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem lFP hmem)
 have hzero:(e.comp (algebraMap Seeds SeedField)) f=0:=by
  rw[←he]
  exact hz
 have hinj:Function.Injective (e.comp (algebraMap Seeds SeedField)):=
  e.injective.comp (IsFractionRing.injective Seeds SeedField)
 exact hinj (hzero.trans (map_zero (e.comp (algebraMap Seeds SeedField))).symm)
private theorem lTw(f:(Polynomial FX)):
  lFD (C f)=lFW f:=by
 have h:(dLk.comp toRoot).comp (Polynomial.mapRingHom MvPolynomial.C) =
   lFW:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp[lFW,dLk,toRoot,dLl]
  · simp[lFW,dLk,toRoot]
 simpa[lFD,toJet,lFw,lER.lFv] using
  RingHom.congr_fun h f
private instance lTr (I:Ideal dJB)[I.IsPrime]:
  (I.comap lFD).IsPrime:=
 (inferInstance:I.IsPrime).comap lFD
private abbrev JetField(I:Ideal dJB):=FractionRing (lP7 I)
private abbrev lQN(I:Ideal dJB):=FractionRing (CoordinateRing I)
private def lTu(I:Ideal dJB):ODE →+* JetField I:=
 (algebraMap (lP7 I) (JetField I)).comp (Ideal.Quotient.mk _)
private def lVc(I:Ideal dJB):dJB →+* lQN I:=
 (algebraMap (CoordinateRing I) (lQN I)).comp (Ideal.Quotient.mk I)
private def lTG(I:Ideal dJB)[I.IsPrime]:JetField I →+* lQN I:=
 IsFractionRing.lift (K:=JetField I)
  (g:=(algebraMap (CoordinateRing I) (lQN I)).comp
   (Ideal.quotientMap I lFD le_rfl))
  ((IsFractionRing.injective (CoordinateRing I) (lQN I)).comp
   Ideal.quotientMap_injective)
private theorem lTH(I:Ideal dJB)[I.IsPrime](f:ODE):
  lTG I (lTu I f)=lVc I (lFD f):=by
 simp[lTG,lTu,lVc,Ideal.quotientMap_mk]
private theorem lUH{I:Ideal dJB} [I.IsPrime](hI:Active I):
  Function.Injective ((lTu I).comp (C:(Polynomial FX) →+* ODE)):=by
 intro f g h
 apply hI.lFX
 have h':=congrArg (lTG I) h
 simp only[RingHom.comp_apply,lTH,lTw,lVc] at h'
 exact IsFractionRing.injective (CoordinateRing I) (lQN I) h'
private theorem lTL{I:Ideal dJB} [I.IsPrime](hI:Active I)
  {G:ODE}(hG:G≠0)(hGI:G∈I.comap lFD):
  Algebra.trdeg FX (JetField I)=1:=by
 let:FaithfulSMul ((Polynomial FX)) (JetField I):=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (lUH hI)
 let v:=lTu I (Polynomial.X:ODE)
 have hπ:(aeval v:ODE →ₐ[(Polynomial FX)] JetField I).toRingHom=lTu I:=by
  apply Polynomial.ringHom_ext
  · intro a
    change aeval v (C a)=_
    rw[aeval_C]
    rfl
  · change aeval v (Polynomial.X:ODE)=lTu I (Polynomial.X:ODE)
    exact aeval_X v
 have hv:IsAlgebraic ((Polynomial FX)) v:=by
  refine⟨G,hG, ?_⟩
  change (aeval v:ODE →ₐ[(Polynomial FX)] JetField I).toRingHom G=0
  rw[hπ]
  change algebraMap (lP7 I) (JetField I) (Ideal.Quotient.mk _ G)=0
  rw[Ideal.Quotient.eq_zero_iff_mem.mpr hGI,map_zero]
 have hpoly (f:ODE):IsAlgebraic ((Polynomial FX)) (lTu I f):=by
  rw[←hπ]
  exact(Algebra.isAlgebraic_adjoin_singleton_iff.mpr hv) _
   (Polynomial.aeval_mem_adjoin_singleton _ _)
 let:Algebra.IsAlgebraic ((Polynomial FX)) (JetField I):=by
  constructor
  intro z
  obtain⟨f,g, -,rfl⟩:=IsFractionRing.div_surjective (lP7 I) z
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective f
  obtain⟨g,rfl⟩:=Ideal.Quotient.mk_surjective g
  rw[div_eq_mul_inv]
  exact(hpoly f).mul (hpoly g).inv
 rw[←trdeg_add_eq FX ((Polynomial FX)),
  Polynomial.trdeg_of_isDomain,trdeg_eq_zero (R:=(Polynomial FX)),add_zero]
private theorem lS9(I:Ideal dJB)[I.IsPrime](a:FX):
  lTG I (algebraMap FX (JetField I) a)=lVc I (MvPolynomial.C a):=by
 change lTG I (lTu I (C (C a)))=_
 rw[lTH,lTw]
 simp[lFW]
private theorem lUr{k M E:Type} [Field k][Field M][Field E]
  [Algebra k M][Algebra M E](hM:Algebra.trdeg k M=1)(x y:E)
  (hseed:Function.Injective
   (MvPolynomial.eval₂Hom ((algebraMap M E).comp (algebraMap k M)) (![x,y]:Fin 2→E))):
  ¬ (IsAlgebraic M x∧IsAlgebraic M y):=by
 intro h
 let F:=algebraicClosure M E
 let:Algebra k F:=((algebraMap M F).comp (algebraMap k M)).toAlgebra
 let:IsScalarTower k M F:=IsScalarTower.of_algebraMap_eq fun _=>rfl
 let t:Fin 2→F:=
  ![⟨x,mem_algebraicClosure_iff.mpr h.1⟩,⟨y,mem_algebraicClosure_iff.mpr h.2⟩]
 let f:MvPolynomial (Fin 2) k →ₐ[k] F:=MvPolynomial.aeval t
 have he:F.subtype.comp f.toRingHom =
   MvPolynomial.eval₂Hom ((algebraMap M E).comp (algebraMap k M)) ![x,y]:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change F.subtype (MvPolynomial.aeval t (MvPolynomial.C a))=_
    rw[MvPolynomial.aeval_C,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
    rfl
  · intro i
    change F.subtype (MvPolynomial.aeval t (MvPolynomial.X i))=_
    rw[MvPolynomial.aeval_X,MvPolynomial.eval₂Hom_X']
    fin_cases i<;>rfl
 have hinj:Function.Injective f:=by
  intro p q hpq
  apply hseed
  rw[←he]
  exact congrArg F.subtype hpq
 have htr:=trdeg_le_of_injective f hinj
 rw[←trdeg_add_eq k M (A:=F),hM,trdeg_eq_zero (R:=M),add_zero,
  MvPolynomial.trdeg_of_isDomain] at htr
 have hbad:(2:Cardinal.{0})≤1:=by
  simpa only[Cardinal.lift_id,Cardinal.mk_fin,Nat.cast_ofNat] using htr
 have hn:(2:ℕ)≤1:=by exact_mod_cast hbad
 omega
theorem proof:lQh.c1:=by
 intro I G hI hG he
 let:I.IsPrime:=hI.prime
 let:Algebra (JetField I) (lQN I):=(lTG I).toAlgebra
 let:Infinite (JetField I):=Infinite.of_injective _ (lUH hI)
 have hGI:G∈I.comap lFD:=by
  rw[he]
  exact Ideal.subset_span rfl
 let x:=lVc I (MvPolynomial.X 0)
 let y:=lVc I (MvPolynomial.X 1)
 let m:lP7 I →+* JetField I:=algebraMap _ _
 let n:CoordinateRing I →+* lQN I:=algebraMap _ _
 have hcomp:(MvPolynomial.map n).comp (lWt I) =
   (kXB (M:=JetField I) x y).comp (MvPolynomial.map m):=by
  letI:AddMonoidHomClass (MvPolynomial (Fin 2) (CoordinateRing I) →+* MvPolynomial (Fin 2) (lQN I)) (MvPolynomial (Fin 2) (CoordinateRing I)) (MvPolynomial (Fin 2) (lQN I)):=RingHomClass.toAddMonoidHomClass
  letI:MonoidHomClass (MvPolynomial (Fin 2) (CoordinateRing I) →+* MvPolynomial (Fin 2) (lQN I)) (MvPolynomial (Fin 2) (CoordinateRing I)) (MvPolynomial (Fin 2) (lQN I)):=RingHomClass.toMonoidHomClass
  apply MvPolynomial.ringHom_ext
  · intro b
    simp[lWt,kXB,m,n,lTG,RingHom.algebraMap_toAlgebra]
  · intro i
    fin_cases i<;>simp[lWt,kXB,x,y,n,lVc]
 have hseed:MvPolynomial.eval₂Hom
   ((algebraMap (JetField I) (lQN I)).comp (algebraMap FX (JetField I)))
    (![x,y]:Fin 2→lQN I)=(lVc I).comp lWs:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only[MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
    change lTG I (algebraMap FX (JetField I) a) =
     lVc I (lWs (MvPolynomial.C a))
    rw[lS9]
    simp[lWs,dLk,dLl]
  · intro i
    fin_cases i<;>simp[x,y,lWs,dLk,dLl]
 have hseed_inj:Function.Injective (MvPolynomial.eval₂Hom
   ((algebraMap (JetField I) (lQN I)).comp (algebraMap FX (JetField I)))
    (![x,y]:Fin 2→lQN I)):=by
  rw[hseed]
  exact(IsFractionRing.injective (CoordinateRing I) (lQN I)).comp (lWF hI)
 have ht:¬ (IsAlgebraic (JetField I) x∧IsAlgebraic (JetField I) y):=
  lUr (k:=FX) (M:=JetField I) (E:=lQN I)
   (lTL hI hG hGI) x y hseed_inj
 have hinj:Function.Injective ((MvPolynomial.map n).comp (lWt I)):=by
  rw[hcomp]
  exact(kXC (M:=JetField I) (E:=lQN I) x y ht).comp
   (MvPolynomial.map_injective m (IsFractionRing.injective (lP7 I) (JetField I)))
 intro p q hpq
 apply hinj
 exact congrArg (MvPolynomial.map n) hpq
end
end kW7
end
section
namespace lQg
noncomputable section
open a6C dHs lEQ
abbrev Plane(F:Type) [Field F]:=MvPolynomial (Fin 2) F
abbrev lQR{F:Type} [Field F] (φ:dJB →+* Plane F) (I:Ideal dJB):=
 Plane F ⧸ I.map φ
abbrev lQW(P Q:Jet):Ideal dJB:=Ideal.span {toJet P,toJet Q}
abbrev lQQ{F:Type} [Field F] (f g:Plane F):=
 Plane F ⧸ Ideal.span {f,g}
def lT4(mixed:Bool):Fin 4→Plane lE7:=
 ![MvPolynomial.C (lGe 2)-MvPolynomial.C (lGe 0)*MvPolynomial.X 0,
  MvPolynomial.X 0,
  if mixed then
   MvPolynomial.C (lGe 3)-MvPolynomial.C (lGe 1)*MvPolynomial.X 1
  else MvPolynomial.C (lGe 3),
  MvPolynomial.X 1]
def lineMap(mixed:Bool):dJB →+* Plane lE7:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap FX lE7)) (lT4 mixed)
structure lQX(F:Type) [Field F] (φ:dJB →+* Plane F) (k:Fin 4):Prop where
 flat:letI:=φ.toAlgebra;Module.Flat dJB (Plane F)
 lSC:∀I:Ideal dJB,Active I →
  Module.Finite F (lQR φ I) ∧
   Module.finrank F (lQR φ I)=lF2 I k
 lVM:∀I:Ideal dJB,I.IsPrime→I.map φ≠ ⊤ →
  (I.map φ).IsPrime∧(I.map φ).comap φ=I
 lV6:∀a b:dJB,IsRelPrime a b→IsRelPrime (φ a) (φ b)
end
end lQg
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace lQf
open a6C dHs lEQ Polynomial
noncomputable def lUx:Equation →+* dJB:=toJet.comp C
@[simp] theorem lUy (f:Equation):
  lUx f=toJet (C f):=rfl
abbrev lQO(I:Ideal dJB) [I.IsPrime]:=Localization.AtPrime I
noncomputable abbrev lVb(I:Ideal dJB)[I.IsPrime]:
  dJB →+* lQO I:=algebraMap dJB (lQO I)
noncomputable def lTp(I:Ideal dJB):Ideal dJB:=
 (I.comap lFD).map lFD
noncomputable abbrev lQb(I:Ideal dJB)[I.IsPrime]:=
 let R:=lQO I
 letI:CommRing R:=inferInstanceAs (CommRing (Localization.AtPrime I))
 let J:Ideal R:=(lTp I).map (lVb I)
 R ⧸ (J:Submodule R R)
noncomputable abbrev lTD(I:Ideal dJB)[I.IsPrime]:
  lQO I →+* lQb I:=Ideal.Quotient.mk _
end lQf
end
end
