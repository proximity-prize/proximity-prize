-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart104
import ProximityPrize.SubmissionLower.LegacyPart135
import ProximityPrize.SubmissionLower.LegacyPart136
import ProximityPrize.SubmissionLower.LegacyPart144
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
namespace l8v
noncomputable section
open dZV MvPolynomial
open scoped Polynomial TensorProduct nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
section ScalarExtension
variable{F E σ:Type*} [Field F][Field E][Algebra F E]
private def l97(I:Ideal (MvPolynomial σ F)):
  E ⊗[F] (MvPolynomial σ F ⧸ I) ≃ₐ[E]
   MvPolynomial σ E ⧸ I.map (MvPolynomial.map (algebraMap F E)):=by
 let e:=MvPolynomial.algebraTensorAlgEquiv (σ:=σ) F E
 let ι:MvPolynomial σ F →ₐ[F] E ⊗[F] MvPolynomial σ F:=Algebra.TensorProduct.includeRight
 have hcomp:e.toRingHom.comp ι.toRingHom=MvPolynomial.map (algebraMap F E):=by
  apply RingHom.ext
  intro p
  change e (1 ⊗ₜ[F] p)=_
  simp[e]
 refine(Algebra.TensorProduct.tensorQuotientEquiv (R:=F) E _ E I).trans
  (Ideal.quotientEquivAlg _ _ e ?_)
 exact((Ideal.map_map (I:=I) ι.toRingHom e.toRingHom).trans
  (congrArg (fun f=>I.map f) hcomp)).symm
private theorem l99(I:Ideal (MvPolynomial σ F))(p:MvPolynomial σ F):
  l97 (E:=E) I (1 ⊗ₜ[F] (Ideal.Quotient.mk I p)) =
   Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap F E) p):=by
 simp[l97]
theorem l9C(I:Ideal (MvPolynomial σ F))(n:ℕ):
  affineHilbertFunction (I.map (MvPolynomial.map (algebraMap F E))) n =
   affineHilbertFunction I n:=by
 let e:=(l97 (E:=E) I).toLinearEquiv
 let V:=quotientDegreeLE I n
 have h:(V.baseChange E).map e.toLinearMap =
   quotientDegreeLE (I.map (MvPolynomial.map (algebraMap F E))) n:=by
  dsimp only[V,quotientDegreeLE,restrictTotalDegree]
  simp only[restrictSupport_eq_span,Submodule.map_span,Submodule.baseChange_span,
   Set.image_image]
  congr 1
  apply Set.image_congr
  intro m hm
  change l97 (E:=E) I (1 ⊗ₜ[F] (Ideal.Quotient.mk I (monomial m 1))) =
   Ideal.Quotient.mk _ (monomial m 1)
  rw[l99,MvPolynomial.map_monomial,map_one]
 rw[affineHilbertFunction, ←h,
  ←(Submodule.equivMapOfInjective e.toLinearMap e.injective (V.baseChange E)).finrank_eq,
  ←(Submodule.toBaseChange.toLinearEquiv E V).finrank_eq,Module.finrank_baseChange]
 rfl
theorem l9D[Finite σ](I:Ideal (MvPolynomial σ F)):
  affineHilbertPolynomial (I.map (MvPolynomial.map (algebraMap F E))) =
   affineHilbertPolynomial I:=by
 obtain⟨n,hn⟩:=exists_eval_affineHilbertPolynomial I
 symm
 apply eq_affineHilbertPolynomial_of_eval_eq (N₀:=n)
 intro m hm
 rw[l9C]
 exact hn m hm
end ScalarExtension
attribute [local instance] MvPolynomial.algebraMvPolynomial
end
end l8v
end
section
namespace dJP
noncomputable section
open a6C dHs dHt dHu MvPolynomial
def c1:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g n:ℕ)
  (R:dHG C₀ J g)(A:dHj R n),
  (affineHilbertPolynomial (dKg A)).natDegree≤1 →
  dJY (extendedIdeal (dHM n) (dKg A)) (dKf n) ∧
   dJY (extendedIdeal SeedField (dKg A)) (dKZ A.equation)
def c2:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g n:ℕ)
  (R:dHG C₀ J g)(A:dHj R n),
  Module.Finite (dHM n) (dJC A) →
  Module.Finite (dHM n) (dHh (dHW A)) ∧
   Module.finrank (dHM n) (dHh (dHW A)) ≤
    a8L A*Module.finrank (dHM n) (dJC A)
def c3:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g n:ℕ)
  (R:dHG C₀ J g)(A:dHj R n),
  0<g→Module.Finite SeedField (dHJ J) →
  Module.Finite SeedField (dJV A) →
  a8L A*Module.finrank SeedField (dJV A) ≤
   Module.finrank SeedField (dHJ J)
theorem dIQ(h1:c1)(h2:c2)(h3:c3):dHu.c3:=by
 intro C₀ _ J g H n R A hg hroot hH
 obtain⟨hdBase,hdCoeff⟩:=dKb A
 obtain⟨hparam,hord⟩:=h1 C₀ J g n R A hdCoeff
 have hp:affineHilbertPolynomial (extendedIdeal (dHM n) (dKg A)) =
   affineHilbertPolynomial (dKg A):=
  l8v.l9D _
 have hy:affineHilbertPolynomial (extendedIdeal SeedField (dKg A)) =
   affineHilbertPolynomial (dKg A):=
  l8v.l9D _
 have hpdim:(affineHilbertPolynomial (extendedIdeal (dHM n) (dKg A))).natDegree
   ≤ 1:=by rwa[hp]
 have hydim:(affineHilbertPolynomial (extendedIdeal SeedField (dKg A))).natDegree
   ≤ 1:=by rwa[hy]
 obtain⟨hpf,hplen⟩:=dKN hpdim hparam
 obtain⟨hyf,hylen⟩:=dKN hydim hord
 have hlen:Module.finrank (dHM n) (dJC A) =
   Module.finrank SeedField (dJV A):=by
  rw[hp] at hplen
  rw[hy] at hylen
  exact_mod_cast hplen.trans hylen.symm
 obtain⟨hfin,hbudget⟩:=h2 C₀ J g n R A hpf
 refine⟨hdBase,hfin,hbudget.trans ?_⟩
 rw[hlen]
 exact(h3 C₀ J g n R A hg hroot hyf).trans hH
end
end dJP
end
section
set_option maxHeartbeats 600000
namespace l8z
noncomputable section
section
section OffsetLocalization
set_option linter.unusedSectionVars false
open MvPolynomial
open scoped nonZeroDivisors
abbrev l8I(k:Type*) [CommRing k] (n:ℕ):=
 MvPolynomial (Option (Fin n)) k
variable{k σ S:Type*} [CommRing k]{n:ℕ}
variable[CommRing S][Algebra k S][Algebra (l8I k n) S]
variable[IsScalarTower k (l8I k n) S][IsFractionRing (l8I k n) S]
abbrev l8J(I:Ideal (MvPolynomial σ k)):=
 MvPolynomial (Fin n) (MvPolynomial σ k ⧸ I)
def maY(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  l8J (n:=n) I:=
 ∑i,MvPolynomial.X i*C (Ideal.Quotient.mk I (MvPolynomial.X (j i)))
def substitute(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  l8I k n →+* l8J (n:=n) I:=
 eval₂Hom (C.comp ((Ideal.Quotient.mk I).comp C)) (fun i=>
  i.elim (maY I j) MvPolynomial.X)
abbrev maP(I:Ideal (MvPolynomial σ k)) (j:Fin n→σ):
  Submonoid (l8J (n:=n) I):=
 (l8I k n)⁰ |>.map (substitute I j).toMonoidHom
abbrev l8D(I:Ideal (MvPolynomial σ k)) (j:Fin n→σ):=
 Localization (M:=l8J (n:=n) I) (maP I j)
instance l9J (I:Ideal (MvPolynomial σ k)) (j:Fin n→σ):
  CommRing (l8D I j):=
 @OreLocalization.instCommRing (l8J (n:=n) I) inferInstance
  (maP I j) inferInstance
private def l9G(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  S →+* l8D I j:=
 IsLocalization.lift (M:=(l8I k n)⁰)
  (g:=(algebraMap _ (l8D I j)).comp (substitute I j))
  (fun y=>IsLocalization.map_units (M:=maP I j)
   (l8D I j) ⟨substitute I j y,y,y.property,rfl⟩)
instance l9I (I:Ideal (MvPolynomial σ k)) (j:Fin n→σ):
  Algebra S (l8D I j):=(l9G I j).toAlgebra
theorem l9K(I:Ideal (MvPolynomial σ k))(j:Fin n→σ)
  (r:l8I k n):
  algebraMap S (l8D I j) (algebraMap (l8I k n) S r) =
   algebraMap (l8J (n:=n) I) (l8D I j) (substitute I j r):=
 IsLocalization.lift_eq _ _
abbrev weight(i:Option (Fin n)):S:=
 algebraMap (l8I k n) S (MvPolynomial.X i)
def l9o(j:Fin n→σ):MvPolynomial σ S:=
 (∑i,C (weight (k:=k) (S:=S) (some i))*MvPolynomial.X (j i))-C (weight (k:=k) (S:=S) (n:=n) none)
abbrev lR3(I:Ideal (MvPolynomial σ k)) (j:Fin n→σ):
  Ideal (MvPolynomial σ S):=
 I.map (MvPolynomial.map (algebraMap k S))⊔Ideal.span {l9o (k:=k) j}
abbrev l8t(I:Ideal (MvPolynomial σ k)) (j:Fin n→σ):=
 MvPolynomial σ S ⧸ lR3 (S:=S) I j
private def l9d(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  (MvPolynomial σ k ⧸ I) →+* l8t (S:=S) I j:=
 Ideal.Quotient.lift I ((Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap k S)))
  (fun _p hp=>Ideal.Quotient.eq_zero_iff_mem.mpr
   (show _∈lR3 (S:=S) I j from
    (le_sup_left:I.map _≤lR3 (S:=S) I j) (Ideal.mem_map_of_mem _ hp)))
private def maZ(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  l8J (n:=n) I →+* l8t (S:=S) I j:=
 eval₂Hom (l9d I j) (fun i=>algebraMap S _ (weight (k:=k) (some i)))
private theorem ma0(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  (maZ (S:=S) I j).comp (substitute I j) =
   (algebraMap S (l8t (S:=S) I j)).comp (algebraMap (l8I k n) S):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp only[RingHom.comp_apply,substitute,eval₂Hom_C,maZ,
    l9d,Ideal.Quotient.lift_mk,MvPolynomial.map_C]
   change _=algebraMap S (l8t (S:=S) I j)
    (algebraMap (l8I k n) S (algebraMap k (l8I k n) a))
   rw[←IsScalarTower.algebraMap_apply k (l8I k n) S]
   rfl
 · intro i
   cases i with
   | some i=>simp[substitute,maZ]
   | none=>
    have hz:Ideal.Quotient.mk (lR3 (S:=S) I j) (l9o (k:=k) j)=0:=
     Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_right:Ideal.span {l9o (k:=k) j}≤lR3 (S:=S) I j)
      (Ideal.mem_span_singleton_self _))
    simp only[l9o,map_sub,map_sum,map_mul,sub_eq_zero] at hz
    simp only[RingHom.comp_apply,substitute,eval₂Hom_X',Option.elim_none,
     maY,maZ,map_sum,map_mul,eval₂Hom_C,l9d,
     Ideal.Quotient.lift_mk,MvPolynomial.map_X]
    exact hz
private def lT8(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  l8D I j →+* l8t (S:=S) I j:=
 IsLocalization.lift (M:=maP I j)
  (g:=maZ (S:=S) I j) (by
   rintro ⟨_,r,hr,rfl⟩
   have h:=DFunLike.congr_fun (ma0 (S:=S) I j) r
   change maZ I j (substitute I j r) =
    algebraMap S _ (algebraMap (l8I k n) S r) at h
   change IsUnit (maZ (S:=S) I j (substitute I j r))
   rw[h]
   exact(IsLocalization.map_units S (⟨r,hr⟩:(l8I k n)⁰)).map (algebraMap S _))
private theorem l9H(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  (lT8 (S:=S) I j).comp (algebraMap S (l8D I j)) =
   algebraMap S (l8t (S:=S) I j):=by
 apply IsLocalization.ringHom_ext (M:=(l8I k n)⁰)
 apply RingHom.ext
 intro r
 have h:=DFunLike.congr_fun (ma0 (S:=S) I j) r
 simpa[RingHom.comp_apply,l9K,lT8,
  IsLocalization.lift_eq] using h
private def l92(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  MvPolynomial σ S →+* l8D I j:=
 eval₂Hom (algebraMap S _) (fun i=>algebraMap (l8J (n:=n) I) _
  (C (Ideal.Quotient.mk I (MvPolynomial.X i))))
private theorem l93(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  (l92 (S:=S) I j).comp (MvPolynomial.map (algebraMap k S)) =
   (algebraMap (l8J (n:=n) I) _).comp (C.comp (Ideal.Quotient.mk I)):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp only[RingHom.comp_apply,MvPolynomial.map_C,l92,eval₂Hom_C]
   rw[IsScalarTower.algebraMap_apply k (l8I k n) S,l9K]
   simp[substitute]
 · simp[l92]
private def dLr(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  l8t (S:=S) I j →+* l8D I j:=
 Ideal.Quotient.lift _ (l92 (S:=S) I j) (by
  apply show lR3 (S:=S) I j≤RingHom.ker (l92 (S:=S) I j) from ?_
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro r hr
    change (l92 (S:=S) I j).comp (MvPolynomial.map (algebraMap k S)) r=0
    rw[l93]
    simp[Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  · intro r hr
    obtain rfl:=Set.mem_singleton_iff.mp hr
    change l92 (S:=S) I j (l9o (k:=k) j)=0
    rw[l9o,map_sub,sub_eq_zero]
    rw[map_sum (l92 (S:=S) I j)]
    simp only[map_mul]
    simp only[l92,eval₂Hom_C,eval₂Hom_X',weight,
     l9K,substitute,Option.elim_none,Option.elim_some,
     maY,map_sum,map_mul])
private theorem l9L(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  (dLr (S:=S) I j).comp (lT8 (S:=S) I j) =
   RingHom.id (l8D I j):=by
 apply IsLocalization.ringHom_ext (M:=maP I j)
 simp only[RingHom.comp_assoc,lT8,IsLocalization.lift_comp,
  RingHom.id_comp]
 apply MvPolynomial.ringHom_ext
 · intro r
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective r
   have h:=DFunLike.congr_fun (l93 (S:=S) I j) p
   simp only[maZ,l9d,RingHom.comp_apply,
    eval₂Hom_C,Ideal.Quotient.lift_mk]
   change l92 (S:=S) I j (MvPolynomial.map (algebraMap k S) p)=_
   exact h
 · intro i
   simp only[RingHom.comp_apply,maZ,eval₂Hom_X']
   change l92 (S:=S) I j (C (weight (k:=k) (some i))) =
    algebraMap (l8J (n:=n) I) _ (MvPolynomial.X i)
   simp[l92,l9K,substitute]
private theorem l9M(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  (lT8 (S:=S) I j).comp (dLr (S:=S) I j) =
   RingHom.id (l8t (S:=S) I j):=by
 apply RingHom.ext
 intro r
 obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective r
 have h:(lT8 (S:=S) I j).comp (l92 (S:=S) I j) =
   Ideal.Quotient.mk (lR3 (S:=S) I j):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change lT8 (S:=S) I j (l92 I j (C a)) =
     algebraMap S (l8t (S:=S) I j) a
    simpa only[l92,eval₂Hom_C,RingHom.comp_apply] using
     DFunLike.congr_fun (l9H (S:=S) I j) a
  · intro i
    simp[l92,lT8,IsLocalization.lift_eq,
     maZ,l9d]
 exact DFunLike.congr_fun h p
def l9r(I:Ideal (MvPolynomial σ k))(j:Fin n→σ):
  l8t (S:=S) I j ≃ₐ[S] l8D I j where
 __:=RingEquiv.ofRingHom (dLr (S:=S) I j) (lT8 (S:=S) I j)
  (l9L I j) (l9M I j)
 commutes' a:=by
  change l92 (S:=S) I j (C a)=_
  simp[l92]
end OffsetLocalization
section RationalWeights
open a6C dHs dHt dHu
open MvPolynomial
open scoped Polynomial nonZeroDivisors
abbrev l8G(E:Type) [Field E] (n:ℕ):=
 MvPolynomial (Fin n) (FractionRing (Polynomial E))
abbrev l8F(E:Type) [Field E] (n:ℕ):=
 FractionRing (l8G E n)
def l8L{E F:Type} [Field E][Field F](f:E →+* F):
  FractionRing (Polynomial E) →+* FractionRing (Polynomial F):=
 IsFractionRing.map (j:=Polynomial.mapRingHom f) (Polynomial.map_injective f f.injective)
theorem l8M{E F G:Type} [Field E][Field F][Field G]
  (f:E →+* F)(g:F →+* G):
  (l8L g).comp (l8L f)=l8L (g.comp f):=by
 apply IsFractionRing.ringHom_ext (A:=(Polynomial E))
 intro p
 simp[l8L,IsFractionRing.map,IsLocalization.map_eq,Polynomial.map_map]
abbrev mad{E:Type} [Field E] (a:E):FractionRing (Polynomial E):=
 algebraMap (Polynomial E) (FractionRing (Polynomial E)) (Polynomial.C a)
def dK3{E:Type} [Field E]{n:ℕ}(f:L →+* E)(a:Fin n→E):
  SourceRing n →+* l8G E n:=
 eval₂Hom (C.comp (l8L f))
  (fun i=>i.elim (∑j,MvPolynomial.X j*C (mad (a j))) MvPolynomial.X)
theorem l9V{E F:Type} [Field E][Field F]{n:ℕ}
  (f:L →+* E)(g:E →+* F)(a:Fin n→E):
  (MvPolynomial.map (l8L g)).comp (dK3 f a) =
   dK3 (g.comp f) (g ∘ a):=by
 apply MvPolynomial.ringHom_ext
 · intro r
   simp only[RingHom.comp_apply,dK3,eval₂Hom_C,MvPolynomial.map_C]
   exact congrArg C (DFunLike.congr_fun (l8M f g) r)
 · intro i
   cases i with
   | some i=>simp[dK3]
   | none=>
    simp only[RingHom.comp_apply,dK3,eval₂Hom_X',Option.elim_none,
     map_sum,map_mul,MvPolynomial.map_X,MvPolynomial.map_C,l8L,
     IsFractionRing.map,IsLocalization.map_eq,Polynomial.coe_mapRingHom,Polynomial.map_C,
     Function.comp_apply]
abbrev l8q{E:Type} [Field E] [Algebra L E] {n:ℕ} (a:Fin n→E):=
 IntermediateField.adjoin L (Set.range a)
def l9a{E:Type} [Field E][Algebra L E]{n:ℕ}(a:Fin n→E):
  Fin n→l8q a:=
 fun i=>⟨a i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
abbrev l88{E:Type} [Field E] [Algebra L E] {n:ℕ} (a:Fin n→E):=
 dK3 (algebraMap L (l8q a)) (l9a a)
theorem l89{E:Type} [Field E][Algebra L E]{n:ℕ}
  (a:Fin n→E)(h:Function.Injective (dK3 (algebraMap L E) a)):
  Function.Injective (l88 a):=by
 let F:=l8q a
 let g:F →+* E:=F.val.toRingHom
 have he:(MvPolynomial.map (l8L g)).comp (l88 a) =
   dK3 (algebraMap L E) a:=by
  rw[l88,l9V]
  rfl
 have hi:Function.Injective ((MvPolynomial.map (l8L g)).comp (l88 a)):=
  he.symm ▸ h
 intro x y hxy
 apply hi
 exact congrArg (MvPolynomial.map (l8L g)) hxy
abbrev maM{E:Type} [Field E] {n:ℕ} (f:SourceRing n →+* l8G E n)
  (hf:Function.Injective f):Algebra (dHM n) (l8F E n):=
 (IsFractionRing.map (j:=f) hf).toAlgebra
theorem maN{E:Type} [Field E]{n:ℕ}(f:SourceRing n →+* l8G E n)
  (hf:Function.Injective f)(r:SourceRing n):
  @algebraMap (dHM n) (l8F E n) _ _ (maM f hf)
    (algebraMap (SourceRing n) (dHM n) r) =
   algebraMap (l8G E n) (l8F E n) (f r):=
 IsLocalization.map_eq (M:=(SourceRing n)⁰) (T:=(l8G E n)⁰)
  (g:=f) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective f hf) r
end RationalWeights
section SeedGraph
open a6C dHs dHt dHu
open MvPolynomial
open scoped nonZeroDivisors
variable{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
variable{R:dHG C₀ J g}(A:dHj R n)
private def l9u:
  l8J (n:=n) (dHW A) →+* l8G (dHl C₀) n:=
 MvPolynomial.map (RingHom.kerLift (dHX A))
private theorem l9x:Function.Injective (l9u A):=
 MvPolynomial.map_injective _ (RingHom.kerLift_injective (dHX A))
private theorem l9w(i:Fin n):
  l9u A (MvPolynomial.X i)=MvPolynomial.X i:=
 MvPolynomial.map_X _ _
private theorem l9v(p:dHi n):
  l9u A (C (Ideal.Quotient.mk (dHW A) p))=C (dHX A p):=
 MvPolynomial.map_C _ _
private theorem l9A:
  (l9u A).comp (substitute (dHW A) Sum.inr) =
   dK3 (dH9 C₀) A.coordinate:=by
 apply MvPolynomial.ringHom_ext
 · intro r
   simp only[RingHom.comp_apply,substitute,dK3,eval₂Hom_C,l9v,
    dHX]
   rfl
 · intro i
   cases i with
   | some i=>
    simp only[RingHom.comp_apply,substitute,dK3,eval₂Hom_X',Option.elim_some,
     l9w]
   | none=>
    simp only[RingHom.comp_apply,substitute,dK3,eval₂Hom_X',Option.elim_none,
     maY]
    rw[map_sum (l9u A)]
    apply Finset.sum_congr rfl
    intro i _
    rw[map_mul,l9w,l9v]
    simp only[dHX,eval₂Hom_X',Sum.elim_inr,Function.comp_apply]
    rfl
private def l9t:
  dHh (dHW A) ≃ₐ[dHM n] l8D (dHW A) Sum.inr:=
 l9r (k:=FX) (S:=dHM n) (dHW A) Sum.inr
theorem l9z(h:¬ Function.Injective
  (dK3 (dH9 C₀) A.coordinate)):
  Subsingleton (dHh (dHW A)):=by
 classical
 have hker:¬ ∀p:SourceRing n,
   dK3 (dH9 C₀) A.coordinate p=0→p=0:=
  fun hk=>h ((injective_iff_map_eq_zero _).mpr hk)
 obtain⟨p,hp⟩:=not_forall.mp hker
 obtain⟨hz,hp⟩:=not_imp.mp hp
 have hsub:substitute (dHW A) Sum.inr p=0:=by
  apply l9x A
  rw[map_zero, ←RingHom.comp_apply,l9A,hz]
 let d:maP (dHW A) Sum.inr:=
  ⟨substitute (dHW A) Sum.inr p,p,mem_nonZeroDivisors_iff_ne_zero.mpr hp,rfl⟩
 have hu:=IsLocalization.map_units (M:=maP (dHW A) Sum.inr)
  (l8D (dHW A) Sum.inr) d
 change IsUnit (algebraMap _ _ (substitute (dHW A) Sum.inr p)) at hu
 rw[hsub,map_zero] at hu
 let:Subsingleton (l8D (dHW A) Sum.inr):=
  subsingleton_iff_zero_eq_one.mp (isUnit_zero_iff.mp hu)
 exact(l9t A).injective.subsingleton
theorem l9y(h:Function.Injective
  (dK3 (dH9 C₀) A.coordinate)):
  letI:=maM (dK3 (dH9 C₀) A.coordinate) h
  ∃f:dHh (dHW A) →ₐ[dHM n]
   l8F (dHl C₀) n,Function.Injective f:=by
 let:=maM (dK3 (dH9 C₀) A.coordinate) h
 let B:=l8J (n:=n) (dHW A)
 let T:=l8D (dHW A) Sum.inr
 let E:=l8F (dHl C₀) n
 let M:=maP (dHW A) Sum.inr
 let q:B →+* E:=(algebraMap (l8G (dHl C₀) n) E).comp
  (l9u A)
 have hq:Function.Injective q:=by
  intro x y hxy
  apply l9x A
  exact IsFractionRing.injective (l8G (dHl C₀) n) E hxy
 have hu (p:M):IsUnit (q p):=by
  obtain⟨d,hd,hd'⟩:=p.property
  change substitute (dHW A) Sum.inr d=(p:B) at hd'
  rw[←hd']
  change IsUnit ((algebraMap (l8G (dHl C₀) n) E)
   (l9u A (substitute (dHW A) Sum.inr d)))
  have hs:l9u A (substitute (dHW A) Sum.inr d) =
    dK3 (dH9 C₀) A.coordinate d:=
   DFunLike.congr_fun (l9A A) d
  rw[hs]
  suffices hn:algebraMap (l8G (dHl C₀) n) E
    (dK3 (dH9 C₀) A.coordinate d)≠0 from hn.isUnit
  intro hz
  apply(mem_nonZeroDivisors_iff_ne_zero.mp hd)
  apply h
  apply IsFractionRing.injective (l8G (dHl C₀) n) E
  simpa only[map_zero] using hz
 let e:T →+* E:=IsLocalization.lift hu
 have he:Function.Injective e:=by
  apply(IsLocalization.lift_injective_iff hu).mpr
  intro x y
  exact⟨fun hxy=>by
   obtain⟨d,hd⟩:=IsLocalization.exists_of_eq (M:=M) hxy
   exact(hu d).mul_left_cancel (by rw[←map_mul, ←map_mul,hd]),
   fun hxy=>congrArg (algebraMap B T) (hq hxy)⟩
 have hc:e.comp (algebraMap (dHM n) T)=algebraMap (dHM n) E:=by
  apply IsLocalization.ringHom_ext (M:=(SourceRing n)⁰)
  apply RingHom.ext
  intro p
  simp only[RingHom.comp_apply]
  have hs:=l9K (S:=dHM n) (dHW A) Sum.inr p
  rw[hs]
  have hl:e (algebraMap B T (substitute (dHW A) Sum.inr p)) =
    q (substitute (dHW A) Sum.inr p):=
   IsLocalization.lift_eq hu _
  rw[hl,maN]
  exact congrArg (algebraMap (l8G (dHl C₀) n) E)
   (DFunLike.congr_fun (l9A A) p)
 let φ:T →ₐ[dHM n] E:=⟨e,DFunLike.congr_fun hc⟩
 exact⟨φ.comp (l9t A).toAlgHom,he.comp (l9t A).injective⟩
end SeedGraph
end
section
open a6C dHs dHt dHu dJP
def c1:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g n:ℕ)
  (R:dHG C₀ J g)(A:dHj R n)
  (h:Function.Injective (dK3 (dH9 C₀) A.coordinate)),
  letI:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
  letI:=maM (l88 A.coordinate)
   (l89 A.coordinate h)
  Module.Finite (dHM n) (dJC A) →
  ∃f:dJC A →ₐ[dHM n]
   l8F (l8q A.coordinate) n,Function.Surjective f
def c2:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g n:ℕ)
  (R:dHG C₀ J g)(A:dHj R n)
  (h:Function.Injective (dK3 (dH9 C₀) A.coordinate)),
  letI:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
  letI:=maM (l88 A.coordinate)
   (l89 A.coordinate h)
  letI:=maM (dK3 (dH9 C₀) A.coordinate) h
  ∃i:l8F (l8q A.coordinate) n →ₐ[dHM n]
    l8F (dHl C₀) n,
   letI:=i.toRingHom.toAlgebra
   Module.Finite (l8F (l8q A.coordinate) n)
     (l8F (dHl C₀) n) ∧
    Module.finrank (l8F (l8q A.coordinate) n)
     (l8F (dHl C₀) n)≤a8L A
private theorem maR{S B C F E:Type} [Field S][CommRing B][CommRing C]
  [Field F][Field E][Algebra S B][Algebra S C] [aF:Algebra S F] [aE:Algebra S E]
  (hC:Module.Finite S C)(f:C →ₐ[S] F)(hf:Function.Surjective f)
  (j:B →ₐ[S] E)(hj:Function.Injective j)(i:F →ₐ[S] E){d:ℕ}
  (hi:letI:=i.toRingHom.toAlgebra
   Module.Finite F E∧Module.finrank F E≤d):
  Module.Finite S B∧Module.finrank S B≤d*Module.finrank S C:=by
 let:=i.toRingHom.toAlgebra
 have:IsScalarTower S F E:=IsScalarTower.of_algHom i
 have:Module.Finite S C:=hC
 have:Module.Finite S F:=Module.Finite.of_surjective f.toLinearMap hf
 have:Module.Finite F E:=hi.1
 have:Module.Finite S E:=Module.Finite.trans F E
 refine⟨Module.Finite.of_injective j.toLinearMap hj, ?_⟩
 calc
  Module.finrank S B≤Module.finrank S E:=j.toLinearMap.finrank_le_finrank_of_injective hj
  _=Module.finrank S F*Module.finrank F E:=(Module.finrank_mul_finrank S F E).symm
  _≤d*Module.finrank S C:=by
   rw[mul_comm (Module.finrank S F)]
   exact Nat.mul_le_mul hi.2 (f.toLinearMap.finrank_le_finrank_of_surjective hf)
theorem dIQ(h1:c1)(h2:c2):dJP.c2:=by
 intro C₀ _ J g n R A hfinite
 classical
 by_cases h:Function.Injective (dK3 (dH9 C₀) A.coordinate)
 · let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
   let coeffScalars:=maM (l88 A.coordinate)
    (l89 A.coordinate h)
   let seedScalars:=maM (dK3 (dH9 C₀) A.coordinate) h
   obtain⟨f,hf⟩:=h1 C₀ J g n R A h hfinite
   obtain⟨i,hi⟩:=h2 C₀ J g n R A h
   obtain⟨j,hj⟩:=l9y A h
   exact maR (S:=dHM n) (B:=dHh (dHW A))
    (C:=dJC A) (F:=l8F (l8q A.coordinate) n)
    (E:=l8F (dHl C₀) n)
    (aF:=coeffScalars) (aE:=seedScalars) hfinite f hf j hj i hi
 · have:Subsingleton (dHh (dHW A)):=l9z A h
   exact⟨inferInstance,by simp[Module.finrank_zero_of_subsingleton]⟩
end
end
end l8z
end
section
namespace l8B
noncomputable section
open Algebra MvPolynomial a6C dHs dHt dHu dJP l8z
open scoped Polynomial BigOperators nonZeroDivisors
set_option maxHeartbeats 600000
private theorem dLK(k B:Type)[Field k][CommRing B][IsDomain B]
  [Algebra k B]:trdeg k (FractionRing B)=trdeg k B:=by
 let:Algebra.IsAlgebraic B (FractionRing B):=
  (IsFractionRing.comap_isAlgebraic_iff (K:=FractionRing B)).mpr inferInstance
 rw[←trdeg_add_eq k B,trdeg_eq_zero (R:=B),add_zero]
private theorem maS{k B:Type} [Field k][CommRing B][IsDomain B]
  [Algebra k B]{d:ℕ}(u:MvPolynomial (Fin d) k →ₐ[k] B)
  (hu:Function.Injective u)(hfin:u.Finite):trdeg k B=d:=by
 let P:=MvPolynomial (Fin d) k
 let:Algebra P B:=u.toRingHom.toAlgebra
 let:IsScalarTower k P B:=IsScalarTower.of_algHom u
 let:FaithfulSMul P B:=(faithfulSMul_iff_algebraMap_injective P B).mpr hu
 let:Module.Finite P B:=hfin
 rw[←trdeg_add_eq k P,trdeg_eq_zero (R:=P),add_zero,
  MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fin]
private theorem dLw(C₀:dHo) [hC:Fact (Irreducible C₀)]:
  trdeg L (dHl C₀)≤1:=by
 let B:=dHm C₀
 obtain⟨d,u,hu,hfin⟩:=exists_finite_inj_algHom_of_fg L B
 have hdim:(affineHilbertPolynomial (dIa C₀)).natDegree≤1:=by
  simpa using natDegree_affineHilbertPolynomial_le_of_mem (I:=dIa C₀)
   hC.out.ne_zero (Ideal.mem_span_singleton_self C₀)
 rw[natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective u hfin hu,
  Nat.card_fin] at hdim
 rw[dLK L B,maS u hu hfin]
 exact_mod_cast hdim
private theorem l8N{F E:Type} [Field F][Field E](f:F →+* E)
  (a:F):l8L f (mad a)=mad (f a):=by
 simp[l8L,IsFractionRing.map,IsLocalization.map_eq]
private theorem l9c{E:Type} [Field E][Algebra L E]{n:ℕ}
  (a:Fin n→E)(h:Function.Injective (dK3 (algebraMap L E) a)):
  1≤trdeg L (l8q a):=by
 classical
 apply Cardinal.one_le_iff_ne_zero.mpr
 intro hz
 let:Algebra.IsAlgebraic L (l8q a):=trdeg_eq_zero_iff.mp hz
 have he:l8q a= ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
 have ha (j:Fin n):∃b:L,algebraMap L E b=a j:=by
  have hm:a j∈l8q a:=IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)
  rw[he,IntermediateField.mem_bot] at hm
  exact hm
 choose b hb using ha
 have hrel:(MvPolynomial.X none:SourceRing n) =
   ∑j:Fin n,MvPolynomial.X (some j)*C (mad (b j)):=by
  apply h
  simp only[dK3,eval₂Hom_X',Option.elim_none,map_sum,map_mul,Option.elim_some,
   eval₂Hom_C,RingHom.comp_apply,l8N,hb]
 have hbad:=congrArg (MvPolynomial.eval (fun i:Option (Fin n)=>i.elim (1:FX) (fun _=>0)))
  hrel
 simp at hbad
private theorem lGa(C₀:dHo)[Fact (Irreducible C₀)]{n:ℕ}
  (a:Fin n→dHl C₀)
  (h:Function.Injective (dK3 (dH9 C₀) a)):
  letI:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
  Module.Finite (l8q a) (dHl C₀):=by
 let standardAlgebra:Algebra L (dHl C₀):=inferInstance
 have hstandard: @Algebra.EssFiniteType L (dHl C₀) _ _ standardAlgebra:=by
  let:Algebra.EssFiniteType (dHm C₀) (dHl C₀):=
   Algebra.EssFiniteType.of_isLocalization _ (dHm C₀)⁰
  exact Algebra.EssFiniteType.comp L (dHm C₀) (dHl C₀)
 have halgebra:standardAlgebra=(dH9 C₀).toAlgebra:=
  Algebra.algebra_ext _ _ fun _=>rfl
 let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 let F:=l8q a
 let:FaithfulSMul L F:=
  (faithfulSMul_iff_algebraMap_injective L F).mpr (algebraMap L F).injective
 let:FaithfulSMul F (dHl C₀):=
  (faithfulSMul_iff_algebraMap_injective F _).mpr (algebraMap F (dHl C₀)).injective
 have hF:1≤trdeg L F:=l9c a h
 have hE:trdeg L (dHl C₀)≤1:=
  Eq.mp (congrArg (fun alg:Algebra L (dHl C₀)=>
   letI:=alg
   trdeg L (dHl C₀)≤1) halgebra) (dLw C₀)
 have hsum:trdeg F (dHl C₀)+1≤0+1:=calc
  trdeg F (dHl C₀)+1≤trdeg F (dHl C₀)+trdeg L F:=
   add_le_add_right hF _
  _=trdeg L (dHl C₀):=by rw[add_comm,trdeg_add_eq L F]
  _≤0+1:=by simpa using hE
 let:Algebra.IsAlgebraic F (dHl C₀):=trdeg_eq_zero_iff.mp
  (le_antisymm ((Cardinal.add_le_add_iff_of_lt_aleph0 Cardinal.one_lt_aleph0).mp hsum) bot_le)
 let E:=dHl C₀
 let:Algebra.EssFiniteType L E:=
  Eq.mp (congrArg (fun alg=> @Algebra.EssFiniteType L (dHl C₀) _ _ alg)
   halgebra) hstandard
 let:Algebra.EssFiniteType F E:=Algebra.EssFiniteType.of_comp L F E
 exact Algebra.finite_of_essFiniteType_of_isAlgebraic
section RationalExtension
attribute [local instance] Polynomial.algebra MvPolynomial.algebraMvPolynomial
private abbrev l8K{F E:Type} [Field F][Field E][Algebra F E]:
  Algebra (FractionRing (Polynomial F)) (FractionRing (Polynomial E)):=
 FractionRing.liftAlgebra (Polynomial F) (FractionRing (Polynomial E))
attribute [local instance] l8K
private theorem maW{F E:Type} [Field F][Field E][Algebra F E]{n:ℕ}:
  Function.Injective (algebraMap (l8G F n) (l8F E n)):=by
 have h1:Function.Injective (algebraMap (l8G F n) (l8G E n)):=by
  rw[MvPolynomial.algebraMap_def]
  exact MvPolynomial.map_injective _ (algebraMap (FractionRing (Polynomial F))
   (FractionRing (Polynomial E))).injective
 have h2:Function.Injective (algebraMap (l8G E n) (l8F E n)):=
  IsFractionRing.injective _ _
 have he:algebraMap (l8G F n) (l8F E n) =
   (algebraMap (l8G E n) (l8F E n)).comp
    (algebraMap (l8G F n) (l8G E n)):=rfl
 rw[he]
 exact h2.comp h1
private instance maV {F E:Type} [Field F][Field E][Algebra F E]{n:ℕ}:
  FaithfulSMul (l8G F n) (l8F E n):=
 (faithfulSMul_iff_algebraMap_injective _ _).mpr maW
private abbrev maT{F E:Type} [Field F][Field E][Algebra F E]{n:ℕ}:
  Algebra (l8F F n) (l8F E n):=
 FractionRing.liftAlgebra (l8G F n) (l8F E n)
attribute [local instance] maT
private theorem l8O{F E:Type} [Field F][Field E][Algebra F E]:
  algebraMap (FractionRing (Polynomial F)) (FractionRing (Polynomial E))=l8L (algebraMap F E):=by
 apply IsFractionRing.ringHom_ext (A:=(Polynomial F))
 intro p
 change IsFractionRing.lift (FaithfulSMul.algebraMap_injective (Polynomial F) (FractionRing (Polynomial E)))
   (algebraMap (Polynomial F) (FractionRing (Polynomial F)) p)=_
 rw[IsFractionRing.lift_algebraMap,IsScalarTower.algebraMap_apply (Polynomial F) (Polynomial E) (FractionRing (Polynomial E))]
 simp[l8L,IsFractionRing.map,IsLocalization.map_eq]
private def maU{F E:Type} [Field F][Field E][Algebra F E]{n:ℕ}
  (p:SourceRing n →+* l8G F n)(hp:Function.Injective p)
  (q:SourceRing n →+* l8G E n)(hq:Function.Injective q)
  (h:(MvPolynomial.map (l8L (algebraMap F E))).comp p=q):
  letI:=maM p hp
  letI:=maM q hq
  l8F F n →ₐ[dHM n] l8F E n:=by
 let:=maM p hp
 let:=maM q hq
 let P:=l8G F n
 let Q:=l8G E n
 let F':=l8F F n
 let E':=l8F E n
 refine⟨algebraMap F' E', ?_⟩
 suffices he:(algebraMap F' E').comp (algebraMap (dHM n) F') =
   algebraMap (dHM n) E' from RingHom.congr_fun he
 apply IsFractionRing.ringHom_ext (A:=SourceRing n)
 intro r
 change algebraMap F' E' (algebraMap (dHM n) F'
  (algebraMap (SourceRing n) (dHM n) r))=_
 rw[maN,maN]
 change IsFractionRing.lift (FaithfulSMul.algebraMap_injective P E')
   (algebraMap P F' (p r))=_
 rw[IsFractionRing.lift_algebraMap,IsScalarTower.algebraMap_apply P Q E']
 rw[MvPolynomial.algebraMap_def,l8O]
 exact congrArg (algebraMap Q E') (DFunLike.congr_fun h r)
set_option synthInstance.maxHeartbeats 200000 in
private theorem maX{F E:Type} [Field F][Field E][Algebra F E]
  [Module.Finite F E](n:ℕ):
  Module.Finite (l8F F n) (l8F E n) ∧
   Module.finrank (l8F F n) (l8F E n) =
    Module.finrank F E:=by
 have hrX:Module.rank (FractionRing (Polynomial F)) (FractionRing (Polynomial E))=Module.rank F E:=
  Algebra.IsAlgebraic.rank_fractionRing_polynomial
 let:Module.Finite (FractionRing (Polynomial F)) (FractionRing (Polynomial E)):=by
  apply Module.rank_lt_aleph0_iff.mp
  rw[hrX]
  exact Module.rank_lt_aleph0_iff.mpr inferInstance
 have hrW:Module.rank (l8F F n) (l8F E n) =
   Module.rank F E:=by
  rw[Algebra.IsAlgebraic.rank_fractionRing_mvPolynomial (R:=FractionRing (Polynomial F))
   (S:=FractionRing (Polynomial E)) (Fin n),Cardinal.lift_id,hrX]
 refine⟨Module.rank_lt_aleph0_iff.mp ?_,congrArg Cardinal.toNat hrW⟩
 rw[hrW]
 exact Module.rank_lt_aleph0_iff.mpr inferInstance
end RationalExtension
theorem proof:l8z.c2:=by
 intro C₀ _ J g n R A h
 let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 let F:=l8q A.coordinate
 let E:=dHl C₀
 let p:=l88 A.coordinate
 let q:=dK3 (dH9 C₀) A.coordinate
 have hp:Function.Injective p:=l89 A.coordinate h
 have he:(MvPolynomial.map (l8L (algebraMap F E))).comp p=q:=by
  change (MvPolynomial.map (l8L (algebraMap F E))).comp
   (l88 A.coordinate)=q
  rw[l88,l9V]
  rfl
 let:Module.Finite F E:=lGa C₀ A.coordinate h
 refine⟨maU p hp q h he, ?_⟩
 have hw:=maX (F:=F) (E:=E) n
 exact⟨hw.1,hw.2.le⟩
end
end l8B
end
namespace dHw
noncomputable section
section
open a6C dHs dHt dHu dJP MvPolynomial
open scoped Polynomial
private theorem maO{n:ℕ}(P:dJL n)(t:Fin n→ L):
  MvPolynomial.eval (algebraMap L SeedField ∘ t) (dKZ P) =
   ((specialize P t).map (algebraMap (Polynomial L) FX)).eval₂
    (algebraMap FX SeedField) (dHs.dIt 1):=by
 let e:=MvPolynomial.eval (algebraMap L SeedField ∘ t)
 let m:=MvPolynomial.map (algebraMap FX SeedField) (σ:=Fin n)
 let v:=e.comp m
 let ξ:=algebraMap (Polynomial L) FX Polynomial.X
 let α:=(algebraMap FX SeedField).comp (algebraMap (Polynomial L) FX)
 have hC:v.comp (MvPolynomial.map (algebraMap L FX)) =
   (algebraMap L SeedField).comp (MvPolynomial.eval t):=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa only[v,e,m,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval_C]
     using (IsScalarTower.algebraMap_apply L FX SeedField a).symm
  · intro i
    simp[v,e,m]
 have hX:v.comp (Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX))
   (MvPolynomial.C ξ))=α.comp (Polynomial.mapRingHom (MvPolynomial.eval t)):=by
  apply Polynomial.ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
     Polynomial.coe_mapRingHom,Polynomial.map_C]
    rw[show v (MvPolynomial.map (algebraMap L FX) a) =
     algebraMap L SeedField (MvPolynomial.eval t a) from RingHom.congr_fun hC a]
    change algebraMap L SeedField (MvPolynomial.eval t a) =
     algebraMap FX SeedField (algebraMap (Polynomial L) FX (algebraMap L (Polynomial L) (MvPolynomial.eval t a)))
    rw[←IsScalarTower.algebraMap_apply L (Polynomial L) FX, ←IsScalarTower.algebraMap_apply L FX SeedField]
  · simp[v,m,e,ξ,α]
 change e ((dKt P).eval₂ m (MvPolynomial.C (dHs.dIt 1)))=_
 rw[Polynomial.hom_eval₂]
 rw[show e (MvPolynomial.C (dHs.dIt 1))=dHs.dIt 1 by simp[e]]
 change (dKt P).eval₂ v (dHs.dIt 1)=_
 unfold dKt specialize
 rw[Polynomial.eval₂_map]
 change P.eval₂ (v.comp (Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX))
  (MvPolynomial.C ξ))) (dHs.dIt 1)=_
 rw[hX,Polynomial.eval₂_map,Polynomial.eval₂_map]
private theorem l9s:
  Function.Injective (Polynomial.eval₂RingHom (algebraMap FX SeedField) (dHs.dIt 1)):=by
 let ι:=(algebraMap Seeds SeedField).comp (Polynomial.toMvPolynomial (R:=FX)
  (1:Fin 2)).toRingHom
 have he:Polynomial.eval₂RingHom (algebraMap FX SeedField) (dHs.dIt 1)=ι:=by
  apply Polynomial.ringHom_ext
  · intro a
    change (Polynomial.C a).eval₂ (algebraMap FX SeedField) (dHs.dIt 1) =
     algebraMap Seeds SeedField ((Polynomial.toMvPolynomial (1:Fin 2)) (Polynomial.C a))
    rw[Polynomial.eval₂_C,Polynomial.toMvPolynomial_C]
    exact IsScalarTower.algebraMap_apply FX Seeds SeedField a
  · simp[ι,dIt]
 rw[he]
 exact(IsFractionRing.injective Seeds SeedField).comp (Polynomial.toMvPolynomial_injective 1)
theorem l9T{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n)
  (q:dJX n)(hq:q∉dKg A):
  IsUnit (Ideal.Quotient.mk _
   (MvPolynomial.map (algebraMap L SeedField) q):dJV A):=by
 classical
 let I:=dKg A
 let s:=MvPolynomial.map (algebraMap L SeedField) (σ:=Fin n)
 let π:MvPolynomial (Fin n) SeedField →+* dJV A:=Ideal.Quotient.mk _
 change IsUnit (π (s q))
 by_contra hn
 obtain⟨M,hM,hqM⟩:=exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hn)
 let:M.IsMaximal:=hM
 let E:=dJV A ⧸ M
 let ψ:MvPolynomial (Fin n) SeedField →+* E:=(Ideal.Quotient.mk M).comp π
 let ρ:dJX n →+* E:=ψ.comp s
 let T:=RingHom.ker ρ
 let:T.IsPrime:=RingHom.ker_isPrime ρ
 have hIT:I≤T:=by
  intro r hr
  apply RingHom.mem_ker.mpr
  change Ideal.Quotient.mk M (π (s r))=0
  rw[show π (s r)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr ?_,map_zero]
  apply Ideal.mem_sup_left
  change MvPolynomial.map (algebraMap L SeedField) r ∈
   I.map (MvPolynomial.map (algebraMap L SeedField))
  exact Ideal.mem_map_of_mem _ hr
 have hle:I⊔Ideal.span {q}≤T:=
  sup_le hIT (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
   (RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hqM))))
 have hI:I.IsPrime:=RingHom.ker_isPrime _
 have hd:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
  hI hq (le_rfl:q.totalDegree≤q.totalDegree)).1
 have hdim:(affineHilbertPolynomial I).natDegree≤1:=(dKb A).2
 let:Module.Finite L (dJX n ⧸ (I⊔Ideal.span {q})):=
  natDegree_affineHilbertPolynomial_eq_zero_iff.mp (by omega)
 let B:=dJX n ⧸ T
 let:Module.Finite L B:=Module.Finite.of_surjective
  (Ideal.Quotient.factorₐ L hle).toLinearMap (Ideal.Quotient.factor_surjective hle)
 choose t ht using fun i:Fin n=>
  (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=L) (K:=B)).2
   (Ideal.Quotient.mk T (MvPolynomial.X i))
 let β:=ψ.comp MvPolynomial.C
 have hψ:ψ=β.comp (MvPolynomial.eval (algebraMap L SeedField ∘ t)):=by
  apply MvPolynomial.ringHom_ext
  · simp[β]
  · intro i
    simp only[β,RingHom.comp_apply,MvPolynomial.eval_X,Function.comp_apply]
    have hi:Ideal.Quotient.mk T (MvPolynomial.C (t i)) =
      Ideal.Quotient.mk T (MvPolynomial.X i):=ht i
    have he:=congrArg (Ideal.Quotient.lift T ρ (fun _ hx=>RingHom.mem_ker.mp hx)) hi
    simpa only[Ideal.Quotient.lift_mk,ρ,s,RingHom.comp_apply,
     MvPolynomial.map_C,MvPolynomial.map_X] using he.symm
 have htI (r:dJX n) (hr:r∈I):MvPolynomial.eval t r=0:=by
  have hz:ψ (s r)=0:=RingHom.mem_ker.mp (hIT hr)
  rw[hψ,RingHom.comp_apply,show s r=MvPolynomial.map (algebraMap L SeedField) r from rfl,
   MvPolynomial.eval_map, ←MvPolynomial.eval₂_comp] at hz
  exact(β.injective.comp (algebraMap L SeedField).injective) (by simpa using hz)
 have hnonzero:specialize A.equation t≠0:=by
  intro hzero
  have htzero:∀i,t i=0:=by
   intro i
   obtain⟨j,k,h⟩:=dKj A i
   have hp:=congrArg (fun P:(Polynomial ((Polynomial L)))=>(P.coeff j).coeff k) hzero
   simp only[specialize,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
    Polynomial.coeff_zero] at hp
   simpa[map_sub,hp] using htI _ h
  obtain⟨ℓ,hℓ⟩:=dKi A
  simpa[htzero] using htI _ hℓ
 have hcut:ψ (dKZ A.equation)=0:=by
  change Ideal.Quotient.mk M (π (dKZ A.equation))=0
  rw[show π (dKZ A.equation)=0 from
   Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)),
   map_zero]
 rw[hψ,RingHom.comp_apply] at hcut
 have hz:=β.injective (hcut.trans (map_zero β).symm)
 rw[maO] at hz
 apply hnonzero
 have hi:=Polynomial.map_injective (algebraMap (Polynomial L) FX) (IsFractionRing.injective (Polynomial L) FX)
 apply hi
 exact l9s (by simpa using hz)
end
section
open a6C dHs dHt dHu dHv dJP
def c1:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g n:ℕ)
  (R:dHG C₀ J g)(A:dHj R n),
  0<g→Module.Finite SeedField (dJV A)→Nontrivial (dJV A) →
  (∀q:dJX n,q∉dKg A →
   IsUnit (Ideal.Quotient.mk _
    (MvPolynomial.map (algebraMap L SeedField) q):dJV A)) →
  ∃e:dJV A ≃+* dHN (dHk A),
   dHr (dH5 A) (dH6 A)
    (e.toRingHom.comp (algebraMap SeedField (dJV A)))
def c2:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g:ℕ)
  (R:dHG C₀ J g),
  Module.Finite SeedField (dHJ J) →
  ∀b:SeedField →+* dHN (dHI R),
   dHr (dJh R) (dJk R) b →
   ∃e:dHJ J ≃+* dHN (dHI R),
    e.toRingHom.comp (algebraMap SeedField (dHJ J))=b
def c3:Prop:=
 ∀(C₀:dHo) [Fact (Irreducible C₀)] (J:Ideal dHH) (g n:ℕ)
  (R:dHG C₀ J g)(A:dHj R n),
  0<g→dIo (dII (dH8 A))=a8L A
private theorem maH{k U V D E:Type} [Field k][Field U][Field V]
  [CommRing D][CommRing E][Algebra k D][Algebra k E]
  (e:D ≃+* U)(e':E ≃+* V)(f:U →+* V)
  (h:e'.toRingHom.comp (algebraMap k E) =
   f.comp (e.toRingHom.comp (algebraMap k D))):
  Module.finrank k D*dIo f=Module.finrank k E:=by
 let a:k →+* U:=e.toRingHom.comp (algebraMap k D)
 let b:k →+* V:=f.comp a
 let:Algebra k U:=a.toAlgebra
 let:Algebra k V:=b.toAlgebra
 let:Algebra U V:=f.toAlgebra
 let:IsScalarTower k U V:=IsScalarTower.of_algebraMap_eq (R:=k) (S:=U) (A:=V)
  fun _=>rfl
 let eu:D ≃ₐ[k] U:={ e with commutes':=fun _=>rfl }
 let ev:E ≃ₐ[k] V:={ e' with commutes':=fun x=>RingHom.congr_fun h x }
 change Module.finrank k D*Module.finrank U V=Module.finrank k E
 rw[eu.toLinearEquiv.finrank_eq,ev.toLinearEquiv.finrank_eq]
 exact Module.finrank_mul_finrank k U V
theorem dIQ(h1:c1)(h2:c2)(h3:c3):
  dJP.c3:=by
 classical
 intro C₀ _ J g n R A hg hroot hord
 by_cases hne:Nontrivial (dJV A)
 · obtain⟨e,ha,hy,hs⟩:=h1 C₀ J g n R A hg hord hne (l9T A)
   let U:=dHN (dHk A)
   let V:=dHN (dHI R)
   let f:U →+* V:=dII (dH8 A)
   let a:SeedField →+* U:=e.toRingHom.comp (algebraMap SeedField (dJV A))
   let b:SeedField →+* V:=f.comp a
   have hb:dHr (dJh R) (dJk R) b:=by
    refine⟨?_, ?_, ?_⟩
    · intro x
      change f (a (algebraMap FX SeedField x))=_
      rw[show a (algebraMap FX SeedField x)=_ from ha x]
      exact dIK _ _
    · change f (a (dHs.dIt 1))=_
      rw[show a (dHs.dIt 1)=_ from hy]
      exact dIK _ _
    · change f (a (dHs.dIt 0))=_
      rw[show a (dHs.dIt 0)=_ from hs]
      exact dIM _
   obtain⟨e',he'⟩:=h2 C₀ J g R hroot b hb
   have hd:dIo f=a8L A:=h3 C₀ J g n R A hg
   apply le_of_eq
   rw[←hd,Nat.mul_comm]
   exact maH e e' f he'
 · let:Subsingleton (dJV A):=not_nontrivial_iff_subsingleton.mp hne
   rw[Module.finrank_eq_zero_of_subsingleton,Nat.mul_zero]
   exact Nat.zero_le _
end
end
end dHw
section
namespace dHx
noncomputable section
open a6C dHs dHt dHu dHv dJP dHw
open scoped Polynomial
set_option autoImplicit false
set_option maxHeartbeats 600000
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g n:ℕ}
variable{R:dHG C₀ J g}
private def dLu(A:dHj R n):
  letI:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
  IntermediateField L (dHl C₀):=
 letI:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 IntermediateField.adjoin L (Set.range A.coordinate)
private abbrev l8u(A:dHj R n):= ↥(dLu A)
private def l9E(A:dHj R n):L →+* l8u A:=
 let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 algebraMap L (l8u A)
private def fBh(A:dHj R n)(i:Fin n):l8u A:=by
 let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 exact⟨A.coordinate i,IntermediateField.subset_adjoin L _ ⟨i,rfl⟩⟩
private def dYC(A:dHj R n):
  dHN (l8u A) →+* dHn C₀:=by
 let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 exact dII (dLu A).val.toRingHom
private def l8R(A:dHj R n):(Polynomial (dHN (l8u A))):=
 (A.equation.map (Polynomial.mapRingHom
  (MvPolynomial.eval₂Hom (l9E A) (fBh A)))).map
   (algebraMap (Polynomial (l8u A)) (dHN (l8u A)))
private theorem l8U(A:dHj R n):
  (l8R A).map (dYC A) =
   Polynomial.C (dIB C₀ (A.scale:dHl C₀))*dJi R:=by
 let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 let u:dJX n →+* l8u A:=
  MvPolynomial.eval₂Hom (l9E A) (fBh A)
 let v:dJX n →+* dHl C₀:=
  MvPolynomial.eval₂Hom (dH9 C₀) A.coordinate
 have huv:(dLu A).val.toRingHom.comp u=v:=by
  dsimp only[u,v]
  rw[MvPolynomial.comp_eval₂Hom]
  rfl
 have hm:(dYC A).comp ((algebraMap (Polynomial (l8u A)) (dHN (l8u A))).comp
   (Polynomial.mapRingHom u))=(dIC C₀).comp (Polynomial.mapRingHom v):=by
  apply RingHom.ext
  intro p
  change dII (dLu A).val.toRingHom (algebraMap _ _ (p.map u)) =
   dIC C₀ (p.map v)
  rw[dIL,Polynomial.map_map,huv]
  rfl
 calc
  (l8R A).map (dYC A) =
    (A.equation.map (Polynomial.mapRingHom v)).map (dIC C₀):=by
   change ((A.equation.map (Polynomial.mapRingHom u)).map
    (algebraMap _ _)).map (dYC A)=_
   simp only[Polynomial.map_map,hm]
  _=_:=by
   rw[show A.equation.map (Polynomial.mapRingHom v)=_ from A.dKG,
    Polynomial.map_mul,Polynomial.map_C]
   rfl
private theorem l8T(A:dHj R n):
  Irreducible (l8R A):=by
 let f:=Polynomial.mapRingHom (dYC A)
 let:IsLocalHom f:=
  ⟨fun p hp=>Polynomial.isUnit_iff_degree_eq_zero.mpr <| by
   simpa only[f,Polynomial.coe_mapRingHom,Polynomial.degree_map] using
    (Polynomial.isUnit_iff_degree_eq_zero.mp hp)⟩
 apply Irreducible.of_map (f:=f)
 change Irreducible ((l8R A).map (dYC A))
 rw[l8U,irreducible_isUnit_mul]
 · exact R.irreducible
 · exact(A.scale.isUnit.map (dIB C₀)).map Polynomial.C
private theorem maw(R:dHG C₀ J g):
  (dJi R).natDegree=g:=
 (Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _).trans R.degree
private theorem l8S(A:dHj R n):
  (l8R A).natDegree=g:=by
 rw[←Polynomial.natDegree_map (p:=l8R A) (dYC A),l8U,
  Polynomial.natDegree_C_mul ((A.scale.isUnit.map (dIB C₀)).ne_zero),
  maw]
private def mas(A:dHj R n):
  dHN (l8u A) →+* dHI R:=
 (AdjoinRoot.of (dJi R)).comp (dYC A)
private theorem mau(A:dHj R n):
  (mas A).comp (dII (l9E A))=dJh R:=by
 let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 change (AdjoinRoot.of (dJi R)).comp
  ((dII (dLu A).val.toRingHom).comp (dII (l9E A)))=_
 rw[dIJ]
 rfl
private theorem l94{E F:Type} [Field E][Field F]
  (S:Subfield F)(f:(Polynomial E) →+* F)(hc:∀a,f (Polynomial.C a)∈S)
  (hx:f Polynomial.X∈S)(p:(Polynomial E)):f p∈S:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>exact(map_add f p q).symm ▸ S.add_mem hp hq
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
  exact S.mul_mem (hc a) (S.pow_mem hx n)
private theorem mav(A:dHj R n)(x:dHN (l8u A)):
  mas A x∈dH7 A:=by
 let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 let:Algebra FX (dHI R):=(dJh R).toAlgebra
 let B:=dH7 A
 have hcoef:(dLu A).toSubfield≤B.toSubfield.comap (dJr R):=by
  change (IntermediateField.adjoin L (Set.range A.coordinate)).toSubfield≤_
  rw[IntermediateField.adjoin_toSubfield,Subfield.closure_le]
  rintro _ (⟨a,rfl⟩ | ⟨i,rfl⟩)
  · change AdjoinRoot.of (dJi R) (dJt (dHl C₀) (dH9 C₀ a))∈B
    have ha:=B.algebraMap_mem (dJt L a)
    change dJh R (dJt L a)∈B at ha
    change AdjoinRoot.of (dJi R) (dII (dH9 C₀) (dJt L a))∈B at ha
    simpa only[dIK] using ha
  · exact IntermediateField.subset_adjoin FX _
     (Set.mem_union_left _ ⟨i,rfl⟩)
 let j:(Polynomial (l8u A)) →+* dHI R:=
  (mas A).comp (algebraMap _ _)
 have hp:∀p,j p∈B:=by
  apply l94 B.toSubfield j
  · intro a
    change mas A (dJt (l8u A) a)∈B
    change AdjoinRoot.of (dJi R)
     (dII (dLu A).val.toRingHom (dJt (l8u A) a))∈B
    rw[dIK]
    exact hcoef a.property
  · change mas A (dJu (l8u A))∈B
    have hx:=B.algebraMap_mem (dJu L)
    change dJh R (dJu L)∈B at hx
    have h:=RingHom.congr_fun (mau A) (dJu L)
    simp only[RingHom.comp_apply,dIM] at h
    exact(congrArg (fun z:dHI R=>z∈B) h).mpr hx
 obtain⟨p,q,_,rfl⟩:=IsFractionRing.div_surjective (Polynomial (l8u A)) x
 rw[map_div₀]
 exact B.div_mem (hp p) (hp q)
private theorem l9b(A:dHj R n):
  ∃j:dHN (l8u A) →+* dHk A,
   (dH8 A).comp j=mas A∧dIo j=g:=by
 let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 let:Algebra FX (dHI R):=(dJh R).toAlgebra
 let B:=dH7 A
 let q:=l8R A
 let:Fact (Irreducible q):=⟨l8T A⟩
 have hdvd:dJi R∣q.map (dYC A):=by
  rw[show q.map (dYC A)=_ from l8U A]
  exact dvd_mul_left _ _
 let f:=AdjoinRoot.map (dYC A) q (dJi R) hdvd
 have hconst (x:dHN (l8u A)):f (AdjoinRoot.of q x)=mas A x:=
  AdjoinRoot.map_of _ _ _ _ _
 have hy:f (AdjoinRoot.root q)=dJk R:=AdjoinRoot.map_root _ _ _ _
 have hf:∀w,f w∈B:=by
  intro w
  obtain⟨p,rfl⟩:=AdjoinRoot.mk_surjective w
  exact l94 B.toSubfield (f.comp (AdjoinRoot.mk q))
   (fun a=>by
    rw[RingHom.comp_apply,AdjoinRoot.mk_C,hconst,IntermediateField.mem_toSubfield]
    exact mav A a)
   (by
    rw[RingHom.comp_apply,AdjoinRoot.mk_X,hy,IntermediateField.mem_toSubfield]
    exact(dH6 A).property) p
 have hrange:B.toSubfield≤f.fieldRange:=by
  change (IntermediateField.adjoin FX
   (Set.range (fun i=>dJr R (A.coordinate i)) ∪ {dJk R})).toSubfield≤_
  rw[IntermediateField.adjoin_toSubfield,Subfield.closure_le]
  rintro _ (⟨x,rfl⟩ | (⟨i,rfl⟩ | hx))
  · change dJh R x∈f.fieldRange
    rw[←mau A,RingHom.comp_apply, ←hconst]
    exact f.mem_fieldRange_self _
  · let x:=dJt (l8u A) (fBh A i)
    refine⟨AdjoinRoot.of q x, ?_⟩
    rw[hconst]
    change AdjoinRoot.of (dJi R) (dII (dLu A).val.toRingHom x)=_
    rw[show x=dJt (l8u A) (fBh A i) from rfl,dIK]
    rfl
  · rcases Set.mem_singleton_iff.mp hx with rfl
    exact⟨AdjoinRoot.root q,hy⟩
 let j:=(mas A).codRestrict B (mav A)
 refine⟨j,rfl, ?_⟩
 let:Algebra (dHN (l8u A)) (dHk A):=j.toAlgebra
 let fB:=f.codRestrict B hf
 let fA:AdjoinRoot q →ₐ[dHN (l8u A)] dHk A:=
  { fB with
    commutes':=fun x=>Subtype.ext (hconst x) }
 let e:=AlgEquiv.ofBijective fA ⟨fB.injective,fun z=>by
  obtain⟨w,hw⟩:=hrange z.property
  exact⟨w,Subtype.ext hw⟩⟩
 change Module.finrank (dHN (l8u A)) (dHk A)=g
 rw[←e.toLinearEquiv.finrank_eq]
 exact finrank_quotient_span_eq_natDegree.trans (l8S A)
theorem proof:dHw.c3:=by
 intro C₀ _ J g n R A hg
 let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 have hseed:dIo (dYC A)=a8L A:=
  (dIf (dLu A).val.toRingHom).trans dIe
 have hroot:dIo (AdjoinRoot.of (dJi R))=g:=by
  rw[←AdjoinRoot.algebraMap_eq,dIe]
  exact finrank_quotient_span_eq_natDegree.trans (maw R)
 obtain⟨j,hj,hd⟩:=l9b A
 have hbig:=degree_comp (dYC A) (AdjoinRoot.of (dJi R))
 have hsmall:=degree_comp j (dH8 A)
 rw[hroot,hseed] at hbig
 rw[hd,hj] at hsmall
 rw[dIf]
 apply Nat.mul_left_cancel hg
 exact hsmall.trans (hbig.symm.trans (Nat.mul_comm _ _))
end
end dHx
end
section
namespace l8C
noncomputable section
open a6C dHs dHt dHu dHv dJP
open dHw
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g n:ℕ}
 {R:dHG C₀ J g}(A:dHj R n)
def dK3:dJX n →+* dHl C₀:=
 MvPolynomial.eval₂Hom (dH9 C₀) A.coordinate
instance:(dKg A).IsPrime:=RingHom.ker_isPrime (dK3 A)
abbrev l8p:=dJX n ⧸ dKg A
abbrev CoeffFrac:=FractionRing (l8p A)
def toCoeffFrac:dJX n →+* CoeffFrac A:=
 (algebraMap (l8p A) (CoeffFrac A)).comp (Ideal.Quotient.mk _)
private def mac:l8p A →+* dHl C₀:=
 RingHom.kerLift (dK3 A)
def l83:CoeffFrac A →+* dHl C₀:=
 IsFractionRing.lift (g:=mac A) (RingHom.kerLift_injective (dK3 A))
@[simp] theorem l84 (q:dJX n):
  l83 A (toCoeffFrac A q)=dK3 A q:=
 IsFractionRing.lift_algebraMap (g:=mac A)
  (RingHom.kerLift_injective (dK3 A)) _
def dJ2:FX:=algebraMap (Polynomial L) FX Polynomial.X
theorem l9m:dIi C₀ dJ2=dIC C₀ Polynomial.X:=by
 unfold dIi dJ2 IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[dIC]
theorem dKC(a:L):
  dIi C₀ (algebraMap L FX a)=dIB C₀ (dH9 C₀ a):=by
 rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX]
 unfold dIi IsFractionRing.map
 rw[IsLocalization.map_eq]
 simp[dIB,dIC]
def l87(i:Fin n):dHk A:=by
 letI:Algebra FX (dHI R):=(dJh R).toAlgebra
 exact⟨dJr R (A.coordinate i),IntermediateField.subset_adjoin FX _
  (Set.mem_union_left _ (Set.mem_range_self i))⟩
def l9X:dJX n →+* dHk A:=
 MvPolynomial.eval₂Hom ((dH5 A).comp (algebraMap L FX)) (l87 A)
theorem l9Y:
  (dH8 A).comp (l9X A) =
   (dJr R).comp (dK3 A):=by
 apply MvPolynomial.ringHom_ext
 · intro a
   simp only[l9X,dK3,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
   change AdjoinRoot.of _ (dIi C₀ (algebraMap L FX a)) =
    AdjoinRoot.of _ (dIB C₀ (dH9 C₀ a))
   rw[dKC]
 · intro i
   simp only[l9X,dK3,MvPolynomial.eval₂Hom_X',RingHom.comp_apply]
   rfl
theorem l9Z:RingHom.ker (l9X A)=dKg A:=by
 ext q
 rw[RingHom.mem_ker]
 change l9X A q=0↔dK3 A q=0
 rw[←(dH8 A).injective.eq_iff,map_zero,
  ←RingHom.comp_apply,l9Y,RingHom.comp_apply,
  ←(dJr R).injective.eq_iff,map_zero]
private def maa:l8p A →+* dHk A:=
 Ideal.Quotient.lift _ (l9X A)
  (fun _ h=>RingHom.mem_ker.mp ((l9Z A).symm ▸ h))
private theorem mab:Function.Injective (maa A):=by
   intro a b h
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective a
   obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective b
   apply Ideal.Quotient.eq.mpr
   rw[←l9Z A,RingHom.mem_ker,map_sub,sub_eq_zero]
   exact h
def l8Y:CoeffFrac A →+* dHk A:=
 IsFractionRing.lift (mab A)
@[simp] theorem l80 (q:dJX n):
  l8Y A (toCoeffFrac A q)=l9X A q:=
 IsFractionRing.lift_algebraMap (g:=maa A) (mab A) _
theorem l8Z:
  (dH8 A).comp (l8Y A)=(dJr R).comp (l83 A):=by
 apply IsFractionRing.ringHom_ext (A:=l8p A)
 intro a
 obtain⟨q,rfl⟩:=Ideal.Quotient.mk_surjective a
 change dH8 A (l8Y A (toCoeffFrac A q)) =
  dJr R (l83 A (toCoeffFrac A q))
 rw[l80,l84]
 exact RingHom.congr_fun (l9Y A) q
abbrev l8s:=(Polynomial ((Polynomial (CoeffFrac A))))
def l95:l8s A:=
 A.equation.map (Polynomial.mapRingHom (toCoeffFrac A))
def maf:l8s A →+* dHk A:=
 Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (l8Y A) (dH5 A dJ2))
  (dH6 A)
private theorem l9e:
  (l95 A).map (Polynomial.mapRingHom (l83 A)) =
   Polynomial.C (Polynomial.C (A.scale:dHl C₀))*R.equation:=by
 rw[l95,Polynomial.map_map,Polynomial.mapRingHom_comp, ←A.dKG]
 congr 2
 exact RingHom.ext (l84 A)
theorem l9f:(l95 A).IsPrimitive:=by
 let i:=Polynomial.mapRingHom (l83 A)
 have hprim:((l95 A).map i).IsPrimitive:=by
  rw[show i=Polynomial.mapRingHom (l83 A) from rfl,l9e]
  exact Polynomial.isPrimitive_of_dvd R.primitive
   (associated_unit_mul_left _ _ (A.scale.isUnit.map (Polynomial.C.comp Polynomial.C))).dvd
 refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun d hd=> ?_
 have hm:IsUnit (i d):=
  Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim _ (by simpa using map_dvd (Polynomial.mapRingHom i) hd)
 rw[Polynomial.isUnit_iff_degree_eq_zero] at hm ⊢
 simpa only[i,Polynomial.coe_mapRingHom,Polynomial.degree_map_eq_of_injective
  (l83 A).injective] using hm
private def l85:FractionRing (Polynomial (CoeffFrac A)) →+* dHn C₀:=
 IsFractionRing.map (j:=Polynomial.mapRingHom (l83 A))
  (Polynomial.map_injective _ (l83 A).injective)
private theorem l86(a:(Polynomial (CoeffFrac A))):
  l85 A (algebraMap _ (FractionRing (Polynomial (CoeffFrac A))) a) =
   dIC C₀ (a.map (l83 A)):=by
 unfold l85 IsFractionRing.map
 rw[IsLocalization.map_eq]
 rfl
private abbrev l9p:=
 (l95 A).map (algebraMap (Polynomial (CoeffFrac A)) (FractionRing (Polynomial (CoeffFrac A))))
private theorem l9q:
  (l9p A).map (l85 A) =
   Polynomial.C (dIB C₀ (A.scale:dHl C₀))*dJi R:=by
 rw[Polynomial.map_map,show(l85 A).comp
  (algebraMap (Polynomial (CoeffFrac A)) (FractionRing (Polynomial (CoeffFrac A)))) =
   (dIC C₀).comp (Polynomial.mapRingHom (l83 A)) from
  RingHom.ext (l86 A), ←Polynomial.map_map,
  l9e,Polynomial.map_mul,Polynomial.map_C]
 rfl
private theorem mai:
  (dH8 A).comp (maf A) =
   (AdjoinRoot.mk (dJi R)).comp
    (Polynomial.mapRingHom ((dIC C₀).comp (Polynomial.mapRingHom (l83 A)))):=by
 apply Polynomial.ringHom_ext
 · have h:(dH8 A).comp
     (Polynomial.eval₂RingHom (l8Y A) (dH5 A dJ2)) =
    (AdjoinRoot.of (dJi R)).comp
     ((dIC C₀).comp (Polynomial.mapRingHom (l83 A))):=by
    apply Polynomial.ringHom_ext
    · intro a
      simp only[RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
       Polynomial.coe_mapRingHom,Polynomial.map_C]
      exact RingHom.congr_fun (l8Z A) a
    · simp only[RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
       Polynomial.coe_mapRingHom,Polynomial.map_X]
      exact congrArg (AdjoinRoot.of (dJi R)) (l9m (C₀:=C₀))
   intro a
   simpa only[maf,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
    Polynomial.coe_mapRingHom,Polynomial.map_C,AdjoinRoot.of] using RingHom.congr_fun h a
 · simp only[maf,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
    Polynomial.coe_mapRingHom,Polynomial.map_X,AdjoinRoot.mk_X]
   rfl
theorem mah(q:l8s A):
  maf A q=0↔l95 A∣q:=by
 let k:=algebraMap (Polynomial (CoeffFrac A)) (FractionRing (Polynomial (CoeffFrac A)))
 rw[←(dH8 A).injective.eq_iff,map_zero, ←RingHom.comp_apply,
  mai,RingHom.comp_apply,Polynomial.coe_mapRingHom,
  ←show(q.map k).map (l85 A) =
   q.map ((dIC C₀).comp (Polynomial.mapRingHom (l83 A))) by
    rw[Polynomial.map_map]
    congr 1
    exact RingHom.ext (l86 A)]
 rw[AdjoinRoot.mk_eq_zero]
 have ha:Associated ((l9p A).map (l85 A)) (dJi R):=by
  rw[l9q]
  exact associated_unit_mul_left _ _ (A.scale.isUnit.map (Polynomial.C.comp (dIB C₀)))
 rw[←ha.dvd_iff_dvd_left,Polynomial.map_dvd_map']
 exact(Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map
  (FractionRing (Polynomial (CoeffFrac A))) (l9f A)).symm
end
end l8C
end
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace l8w
noncomputable section
open dZV lEO MvPolynomial
open scoped TensorProduct
variable{k E σ ι:Type*} [Field k][Field E][Algebra k E]
private abbrev dJn:MvPolynomial σ k →+* MvPolynomial σ E:=
 MvPolynomial.map (algebraMap k E)
private def l97(I:Ideal (MvPolynomial σ k)):
  E ⊗[k] (MvPolynomial σ k ⧸ I) ≃ₐ[E] MvPolynomial σ E ⧸ I.map dJn:=by
 let e:=MvPolynomial.algebraTensorAlgEquiv (σ:=σ) k E
 let ι':MvPolynomial σ k →ₐ[k] E ⊗[k] MvPolynomial σ k:=
  Algebra.TensorProduct.includeRight
 have hcomp:e.toRingHom.comp ι'.toRingHom=dJn:=by
  apply RingHom.ext
  intro p
  change e (1 ⊗ₜ[k] p)=_
  simp[e,dJn]
 refine(Algebra.TensorProduct.tensorQuotientEquiv (R:=k) E _ E I).trans
  (Ideal.quotientEquivAlg _ _ e ?_)
 exact((Ideal.map_map (I:=I) ι'.toRingHom e.toRingHom).trans
  (congrArg (fun f=>I.map f) hcomp)).symm
private theorem l98(I:Ideal (MvPolynomial σ k))
  (a:E)(p:MvPolynomial σ k):
  l97 I (a ⊗ₜ[k] Ideal.Quotient.mk I p) =
   Ideal.Quotient.mk (I.map dJn) (MvPolynomial.algebraTensorAlgEquiv k E (a ⊗ₜ[k] p)):=by
 simp only[l97,AlgEquiv.trans_apply,Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
 rfl
private def d4m[DecidableEq ι](b:Module.Basis ι k E)(p:MvPolynomial σ E)(i:ι):
  MvPolynomial σ k:=
 TensorProduct.equivFinsuppOfBasisLeft b ((MvPolynomial.algebraTensorAlgEquiv k E).symm p) i
private theorem mem_map_iff[DecidableEq ι](b:Module.Basis ι k E)
  (I:Ideal (MvPolynomial σ k))(p:MvPolynomial σ E):
  p∈I.map dJn↔ ∀i,d4m b p i∈I:=by
 let e:=MvPolynomial.algebraTensorAlgEquiv (σ:=σ) k E
 let eI:E ⊗[k] (MvPolynomial σ k ⧸ I) ≃ₐ[E] _:=l97 I
 let s:=TensorProduct.equivFinsuppOfBasisLeft (N:=MvPolynomial σ k ⧸ I) b
 obtain⟨t,rfl⟩:=e.surjective p
 have hc (i:ι):
   s (eI.symm (Ideal.Quotient.mk (I.map dJn) (e t))) i =
    Ideal.Quotient.mk I (TensorProduct.equivFinsuppOfBasisLeft b t i):=by
  induction t using TensorProduct.inductionOn with
  | tmul a q=>
   rw[←l98 I a q]
   simp only[eI,AlgEquiv.symm_apply_apply,s,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
   exact(map_smul (Ideal.Quotient.mkₐ k I) _ _).symm
  | add t u ht hu=>
   simp only[map_add,Finsupp.add_apply,ht,hu]
 simp only[d4m,show MvPolynomial.algebraTensorAlgEquiv k E=e from rfl,
  AlgEquiv.symm_apply_apply, ←Ideal.Quotient.eq_zero_iff_mem, ←hc]
 constructor
 · intro h i
   simp[h]
 · intro h
   have hz:s (eI.symm (Ideal.Quotient.mk (I.map dJn) (e t)))=0:=
    Finsupp.ext h
   exact eI.symm.injective (s.injective (hz.trans (by simp)))
private theorem l9k[DecidableEq ι](b:Module.Basis ι k E)(p:MvPolynomial σ E)
  (i:ι)(x:σ→k):
  eval x (d4m b p i)=b.coord i (eval ((algebraMap k E) ∘ x) p):=by
 let e:=MvPolynomial.algebraTensorAlgEquiv (σ:=σ) k E
 obtain⟨t,rfl⟩:=e.surjective p
 simp only[d4m,show MvPolynomial.algebraTensorAlgEquiv k E=e from rfl,
  AlgEquiv.symm_apply_apply]
 induction t using TensorProduct.inductionOn with
 | tmul a q=>
  simp only[TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,e,
   algebraTensorAlgEquiv_tmul, ←aeval_eq_eval,map_smul]
  have he:eval ((algebraMap k E) ∘ x) (dJn q)=algebraMap k E (eval x q):=by
   simpa only[dJn,eval_map,RingHom.comp_id,eval₂_id] using
    (eval₂_comp_left (algebraMap k E) (RingHom.id k) x q).symm
  rw[show MvPolynomial.map (algebraMap k E) q=dJn q from rfl]
  simp only[aeval_eq_eval,he]
  have hs:a•algebraMap k E (eval x q)=eval x q•a:=by
   rw[smul_eq_mul,Algebra.smul_def,mul_comm]
  simp only[hs,map_smul,Module.Basis.coord_apply,smul_eq_mul,mul_comm]
 | add t u ht hu=>
  simp only[map_add,Finsupp.add_apply,ht,hu]
private theorem l9P[Finite σ][IsAlgClosed k]
  (I:Ideal (MvPolynomial σ k))[I.IsPrime](p:MvPolynomial σ E):
  p∈I.map dJn↔
   ∀x∈zeroLocus k I,eval ((algebraMap k E) ∘ x) p=0:=by
 classical
 let b:=Module.Basis.ofVectorSpace k E
 rw[mem_map_iff b]
 constructor
 · intro h x hx
   apply b.forall_coord_eq_zero_iff.mp
   intro i
   rw[←l9k]
   exact hx _ (h i)
 · intro h i
   rw[←IsPrime.vanishingIdeal_zeroLocus (K:=k) I]
   intro x hx
   change eval x (d4m b p i)=0
   rw[l9k,h x hx,map_zero]
theorem l9F[Finite σ][IsAlgClosed k]
  (I:Ideal (MvPolynomial σ k))(hI:I.IsPrime):
  (I.map (MvPolynomial.map (algebraMap k E))).IsPrime:=by
 classical
 let b:=Module.Basis.ofVectorSpace k E
 apply Ideal.isPrime_iff.mpr
 constructor
 · intro htop
   have hz:=(l9P I (1:MvPolynomial σ E)).mp (by simp[htop])
   apply hI.ne_top
   apply I.eq_top_of_isUnit_mem _ isUnit_one
   rw[←IsPrime.vanishingIdeal_zeroLocus (K:=k) I]
   intro x hx
   exact(one_ne_zero ((eval _).map_one.symm.trans (hz x hx))).elim
 · intro p q hpq
   by_cases hp:p∈I.map (dJn (E:=E))
   · exact Or.inl hp
   right
   apply(mem_map_iff b I q).mpr
   obtain⟨i,hi⟩:=not_forall.mp fun h=>hp ((mem_map_iff b I p).mpr h)
   intro j
   apply(hI.mem_or_mem ?_).resolve_left hi
   rw[←IsPrime.vanishingIdeal_zeroLocus (K:=k) I]
   intro x hx
   have hz:=(l9P I (p*q)).mp hpq x hx
   rw[map_mul] at hz
   change eval x (d4m b p i*d4m b q j)=0
   rw[map_mul,l9k,l9k]
   rcases mul_eq_zero.mp hz with hz | hz<;>simp[hz]
end
end l8w
end
section
namespace l8C
noncomputable section
open a6C dHs dHt dHu dHv dJP
open dHw
open scoped Polynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
variable{C₀:dHo} [Fact (Irreducible C₀)]{J:Ideal dHH}{g n:ℕ}
 {R:dHG C₀ J g}(A:dHj R n)
private abbrev S:=dJV A
private abbrev E:=dHk A
private abbrev T:=dHN (E A)
private abbrev Raw:=(Polynomial (l8s A))
local instance:CommSemiring (Raw A):=
 @AddMonoidAlgebra.commSemiring (l8s A) ℕ
  (@AddMonoidAlgebra.commSemiring (Polynomial (CoeffFrac A)) ℕ
   (@AddMonoidAlgebra.commSemiring (CoeffFrac A) ℕ
    (inferInstance:Field (CoeffFrac A)).toCommRing.toCommSemiring _) _) _
private abbrev quotientMap:MvPolynomial (Fin n) SeedField →+* S A:=Ideal.Quotient.mk _
private abbrev dJn:SeedField →+* S A:=algebraMap SeedField (S A)
private abbrev maz:dJX n →+* S A:=
 (quotientMap A).comp (MvPolynomial.map (algebraMap L SeedField))
private abbrev l8r:Prop:=
 ∀q:dJX n,q∉dKg A→IsUnit (maz A q)
private def l9W:l8p A →+* S A:=
 Ideal.Quotient.lift _ (maz A) fun _ h=>
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h))
private def l81(h:l8r A):CoeffFrac A →+* S A:=
 IsLocalization.lift (M:=nonZeroDivisors (l8p A)) (g:=l9W A) fun d=>by
  obtain⟨q,hq⟩:=Ideal.Quotient.mk_surjective (d:l8p A)
  rw[←hq]
  apply h
  exact fun hq'=>(mem_nonZeroDivisors_iff_ne_zero.mp d.prop)
   (hq ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hq')
private theorem l82(h:l8r A)(q:dJX n):
  l81 A h (toCoeffFrac A q)=maz A q:=
 IsLocalization.lift_eq (M:=nonZeroDivisors (l8p A)) _ _
private def maG:=dJn A (algebraMap FX SeedField dJ2)
private def maj(h:l8r A):Raw A →+* S A:=
 Polynomial.eval₂RingHom
  (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (l81 A h) (maG A))
   (dJn A (dHs.dIt 1))) (dJn A (dHs.dIt 0))
private def maq:Raw A →+* T A:=
 (algebraMap (Polynomial (E A)) (T A)).comp (Polynomial.mapRingHom (maf A))
private abbrev l8H:=MvPolynomial (Fin 2) (Polynomial L)
attribute [local instance] MvPolynomial.algebraMvPolynomial
local instance:Algebra l8H SeedField:=
 ((algebraMap Seeds SeedField).comp (algebraMap l8H Seeds)).toAlgebra
local instance:SMul l8H SeedField:=(inferInstance:Algebra l8H SeedField).toSMul
local instance:SMul Seeds SeedField:=(inferInstance:Algebra Seeds SeedField).toSMul
local instance:IsScalarTower l8H Seeds SeedField:=
 IsScalarTower.of_algebraMap_eq (R:=l8H) (S:=Seeds) (A:=SeedField) fun _=>rfl
private instance mam:IsFractionRing l8H SeedField:=by
 let M:=(nonZeroDivisors (Polynomial L)).map (MvPolynomial.C (σ:=Fin 2))
 let N:=nonZeroDivisors Seeds
 have h:=IsLocalization.localization_localization_isLocalization_of_has_all_units
  M N SeedField (fun _ h=>h.mem_nonZeroDivisors)
 have he:N.comap (algebraMap l8H Seeds)=nonZeroDivisors l8H:=by
  ext s
  change (algebraMap l8H Seeds s)∈nonZeroDivisors Seeds↔s∈nonZeroDivisors l8H
  simp only[MvPolynomial.algebraMap_def,mem_nonZeroDivisors_iff_ne_zero,not_iff_not]
  exact(MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial L) FX)).eq_iff' (map_zero _)
 rw[he] at h
 exact h
@[simp] private theorem man (p:(Polynomial L)):
  algebraMap l8H SeedField (MvPolynomial.C p) =
   algebraMap FX SeedField (algebraMap (Polynomial L) FX p):=by
 rw[IsScalarTower.algebraMap_apply l8H Seeds SeedField,MvPolynomial.algebraMap_def,
  MvPolynomial.map_C]
 rfl
@[simp] private theorem mao (i:Fin 2):
  algebraMap l8H SeedField (MvPolynomial.X i)=dHs.dIt i:=by
 rw[IsScalarTower.algebraMap_apply l8H Seeds SeedField,MvPolynomial.algebraMap_def,
  MvPolynomial.map_X]
 rfl
private def mae:CoeffFrac A →+* Raw A:=
 Polynomial.C.comp (Polynomial.C.comp Polynomial.C)
private def mal:(Polynomial L) →+* Raw A:=
 Polynomial.eval₂RingHom (R:=L) (S:=Raw A)
  ((mae A).comp ((toCoeffFrac A).comp MvPolynomial.C))
  (Polynomial.C (Polynomial.C (Polynomial.X:(Polynomial (CoeffFrac A)))))
private def maI:l8H →+* Raw A:=
 MvPolynomial.eval₂Hom (σ:=Fin 2) (R:=(Polynomial L)) (S₁:=Raw A) (mal A)
  ![Polynomial.X,Polynomial.C Polynomial.X]
private theorem maA(h:l8r A):
  (maj A h).comp (maI A) =
   (dJn A).comp (algebraMap l8H SeedField):=by
 apply MvPolynomial.ringHom_ext
 · have hc:(maj A h).comp (mal A) =
     (dJn A).comp ((algebraMap FX SeedField).comp (algebraMap (Polynomial L) FX)):=by
    apply Polynomial.ringHom_ext
    · intro c
      simp only[maj,mal,mae,RingHom.comp_apply,
       Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,l82,MvPolynomial.map_C]
      change dJn A (algebraMap L SeedField c) =
       dJn A (algebraMap FX SeedField (algebraMap (Polynomial L) FX (algebraMap L (Polynomial L) c)))
      rw[←IsScalarTower.algebraMap_apply L (Polynomial L) FX, ←IsScalarTower.algebraMap_apply L FX SeedField]
    · simp[maj,mal,maG,dJ2]
   intro p
   simpa only[RingHom.comp_apply,maI,MvPolynomial.eval₂Hom_C,man]
    using RingHom.congr_fun hc p
 · intro i
   fin_cases i<;>simp[maI,maj]
private theorem l9U{B:Type*} [CommRing B](v:MvPolynomial (Fin n) SeedField →+* B)
  (p:dJL n):
  v (dKZ p) =
   p.eval₂ (Polynomial.eval₂RingHom (v.comp (MvPolynomial.map (algebraMap L SeedField)))
    (v (MvPolynomial.C (algebraMap FX SeedField dJ2))))
    (v (MvPolynomial.C (dHs.dIt 1))):=by
 rw[dKZ,Polynomial.hom_eval₂,dKt,Polynomial.eval₂_map]
 congr 1
 apply Polynomial.ringHom_ext
 · intro q
   change v (MvPolynomial.map (algebraMap FX SeedField)
    (Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C dJ2)
     (Polynomial.C q)))=_
   simp only[RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
    MvPolynomial.map_map, ←IsScalarTower.algebraMap_eq L FX SeedField]
 · change v (MvPolynomial.map (algebraMap FX SeedField)
    (Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C dJ2)
     Polynomial.X))=_
   simp
private theorem l96{B:Type*} [CommRing B]
  (v:CoeffFrac A →+* B)(x y:B):
  (l95 A).eval₂ (Polynomial.eval₂RingHom v x) y =
   A.equation.eval₂ (Polynomial.eval₂RingHom (v.comp (toCoeffFrac A)) x) y:=by
 rw[l95,Polynomial.eval₂_map]
 congr 1
 apply Polynomial.ringHom_ext<;>simp
private theorem mak(h:l8r A)(q:Raw A)
  (hq:maq A q=0):maj A h q=0:=by
 let v:=Polynomial.eval₂RingHom (l81 A h) (maG A)
 let y:=dJn A (dHs.dIt 1)
 have hp:(l95 A).eval₂ v y=0:=by
  rw[l96]
  have hc:(l81 A h).comp (toCoeffFrac A)=maz A:=
   RingHom.ext (l82 A h)
  rw[hc]
  exact(l9U (quotientMap A) A.equation).symm.trans
   (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
 have hm:q.map (maf A)=0:=
  IsFractionRing.injective (Polynomial (E A)) (T A) (hq.trans (map_zero _).symm)
 have hz:q.map (Polynomial.eval₂RingHom v y)=0:=by
  ext i
  rw[Polynomial.coeff_map,Polynomial.coeff_zero]
  have hi:=congrArg (fun p:(Polynomial (E A))=>p.coeff i) hm
  rw[Polynomial.coeff_map,Polynomial.coeff_zero] at hi
  obtain⟨r,hr⟩:=(mah A _).mp hi
  simp only[hr,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_mul,hp,zero_mul]
 change q.eval₂ (Polynomial.eval₂RingHom v y) _=0
 rw[Polynomial.eval₂_eq_eval_map,hz,Polynomial.eval_zero]
private def maJ(h:l8r A)(hne:Nontrivial (S A)):SeedField →+* T A:=
 IsFractionRing.lift (g:=(maq A).comp (maI A)) (by
  apply(RingHom.injective_iff_ker_eq_bot _).mpr
  rw[RingHom.ker_eq_bot_iff_eq_zero]
  intro p hp
  have hz:=mak A h (maI A p) hp
  rw[←RingHom.comp_apply,maA] at hz
  exact((dJn A).injective.comp (IsFractionRing.injective l8H SeedField))
   (hz.trans (map_zero ((dJn A).comp (algebraMap l8H SeedField))).symm))
private theorem maK(h:l8r A)(hne:Nontrivial (S A))(p:l8H):
  maJ A h hne (algebraMap l8H SeedField p)=maq A (maI A p):=
 IsFractionRing.lift_algebraMap (g:=(maq A).comp (maI A)) _ _
private theorem maL(h:l8r A)(hne:Nontrivial (S A)):
  dHr (dH5 A) (dH6 A) (maJ A h hne):=by
 refine⟨?_, ?_, ?_⟩
 · have hb:(maJ A h hne).comp (algebraMap FX SeedField) =
     (dJt (E A)).comp (dH5 A):=by
    apply IsFractionRing.ringHom_ext (A:=(Polynomial L))
    have hc:((maJ A h hne).comp (algebraMap l8H SeedField)).comp MvPolynomial.C =
      ((dJt (E A)).comp (dH5 A)).comp (algebraMap (Polynomial L) FX):=by
     apply Polynomial.ringHom_ext
     · intro c
       rw[RingHom.comp_apply,RingHom.comp_apply,maK]
       simp only[maI,mal,mae,maq,RingHom.comp_apply,
        MvPolynomial.eval₂Hom_C,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom,Polynomial.map_C,maf,l80,
        l9X]
       change dJt (E A) (dH5 A (algebraMap L FX c)) =
        dJt (E A) (dH5 A (algebraMap (Polynomial L) FX (algebraMap L (Polynomial L) c)))
       rw[←IsScalarTower.algebraMap_apply L (Polynomial L) FX]
     · rw[RingHom.comp_apply,RingHom.comp_apply,maK]
       simp[maI,mal,maq,maf,dJt,dJ2]
    intro p
    simpa only[RingHom.comp_apply,man] using RingHom.congr_fun hc p
   exact RingHom.congr_fun hb
 · rw[←mao 1,maK]
   simp[maI,maq,maf,dJt]
 · rw[←mao 0,maK]
   simp[maI,maq,dJu]
private def l9g(h:l8r A)(hne:Nontrivial (S A)):
  MvPolynomial (Fin n) SeedField →+* T A:=
 MvPolynomial.eval₂Hom (maJ A h hne) (dJt (E A) ∘ l87 A)
private theorem l9h(h:l8r A)(hne:Nontrivial (S A)):
  (l9g A h hne).comp (MvPolynomial.map (algebraMap L SeedField)) =
   (dJt (E A)).comp (l9X A):=by
 apply MvPolynomial.ringHom_ext
 · intro c
   simp only[RingHom.comp_apply,MvPolynomial.map_C,l9g,MvPolynomial.eval₂Hom_C,l9X]
   rw[IsScalarTower.algebraMap_apply L FX SeedField,(maL A h hne).1]
 · intro i
   simp[l9g,l9X]
private def maB(h:l8r A)(hne:Nontrivial (S A)):S A →+* T A:=
 Ideal.Quotient.lift _ (l9g A h hne) (by
  apply(show _≤RingHom.ker (l9g A h hne) from ?_)
  apply sup_le
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change ((l9g A h hne).comp (MvPolynomial.map (algebraMap L SeedField))) p=0
    rw[l9h,RingHom.comp_apply,
     RingHom.mem_ker.mp (show p∈RingHom.ker (l9X A) from (l9Z A).symm ▸ hp),
     map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟩
    change l9g A h hne (dKZ A.equation)=0
    rw[l9U,l9h]
    simp only[l9g,MvPolynomial.eval₂Hom_C,
     (maL A h hne).1,(maL A h hne).2.1]
    have hv:(dJt (E A)).comp (l9X A) =
      ((dJt (E A)).comp (l8Y A)).comp (toCoeffFrac A):=
     RingHom.ext fun p=>by simp
    rw[hv, ←l96]
    have hr:maf A (l95 A)=0:=(mah A _).mpr dvd_rfl
    have hx:Polynomial.eval₂RingHom ((dJt (E A)).comp (l8Y A))
      (dJt (E A) (dH5 A dJ2)) =
      (dJt (E A)).comp (Polynomial.eval₂RingHom (l8Y A) (dH5 A dJ2)):=by
     apply Polynomial.ringHom_ext<;>simp
    rw[hx, ←Polynomial.hom_eval₂]
    exact(dJt (E A)).map_zero' ▸ congrArg (dJt (E A)) hr)
private theorem maE(h:l8r A)(hne:Nontrivial (S A)):
  (maB A h hne).comp (dJn A)=maJ A h hne:=by
 ext p
 exact MvPolynomial.eval₂Hom_C _ _ _
private theorem maD(h:l8r A)(hne:Nontrivial (S A)):
  (maB A h hne).comp (maj A h)=maq A:=by
 let e:=maB A h hne
 let b:=maJ A h hne
 have hs:∀p,e (dJn A p)=b p:=RingHom.congr_fun (maE A h hne)
 have ho:=maL A h hne
 have hc:e.comp (l81 A h)=(dJt (E A)).comp (l8Y A):=by
  apply IsFractionRing.ringHom_ext (A:=l8p A)
  intro a
  obtain⟨q,rfl⟩:=Ideal.Quotient.mk_surjective a
  change e (l81 A h (toCoeffFrac A q)) =
   dJt (E A) (l8Y A (toCoeffFrac A q))
  rw[l82,l80]
  exact RingHom.congr_fun (l9h A h hne) q
 have hx:e.comp (Polynomial.eval₂RingHom (l81 A h) (maG A)) =
   (dJt (E A)).comp (Polynomial.eval₂RingHom (l8Y A) (dH5 A dJ2)):=by
  apply Polynomial.ringHom_ext
  · simpa only[RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C] using
     RingHom.congr_fun hc
  · simpa only[RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,maG,hs]
     using ho.1 dJ2
 have hy:e.comp (Polynomial.eval₂RingHom
   (Polynomial.eval₂RingHom (l81 A h) (maG A))
   (dJn A (dHs.dIt 1)))=(dJt (E A)).comp (maf A):=by
  apply Polynomial.ringHom_ext
  · simpa only[RingHom.comp_apply,maf,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C] using
     RingHom.congr_fun hx
  · simp only[RingHom.comp_apply,maf,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
    rw[hs]
    exact ho.2.1
 apply Polynomial.ringHom_ext
 · simpa only[RingHom.comp_apply,maj,maq,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C,Polynomial.coe_mapRingHom,Polynomial.map_C,dJt] using
    RingHom.congr_fun hy
 · simp only[RingHom.comp_apply,maj,maq,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X,Polynomial.coe_mapRingHom,Polynomial.map_X]
   change e (dJn A (dHs.dIt 0))=dJu (E A)
   rw[hs]
   exact ho.2.2
private theorem maC(h:l8r A)(hne:Nontrivial (S A)):
  Function.Injective (maB A h hne):=by
 rw[RingHom.injective_iff_ker_eq_bot,RingHom.ker_eq_bot_iff_eq_zero]
 intro s hs
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective s
 let M:=(nonZeroDivisors l8H).map (MvPolynomial.C (σ:=Fin n))
 obtain⟨⟨q,d⟩,hd⟩:=IsLocalization.surj M f
 obtain⟨a,ha,had⟩:=d.prop
 have he:(quotientMap A).comp (algebraMap (MvPolynomial (Fin n) l8H) (MvPolynomial (Fin n) SeedField)) =
   (maj A h).comp (MvPolynomial.eval₂Hom (maI A)
    (Polynomial.C ∘ Polynomial.C ∘ Polynomial.C ∘ toCoeffFrac A ∘ MvPolynomial.X)):=by
  apply MvPolynomial.ringHom_ext
  · intro p
    simp only[RingHom.comp_apply,MvPolynomial.algebraMap_def,MvPolynomial.map_C,
     MvPolynomial.eval₂Hom_C]
    exact(RingHom.congr_fun (maA A h) p).symm
  · intro i
    simp only[RingHom.comp_apply,MvPolynomial.algebraMap_def,MvPolynomial.map_X,
     MvPolynomial.eval₂Hom_X',Function.comp_apply,maj,Polynomial.coe_eval₂RingHom,
     Polynomial.eval₂_C,l82,maz]
 let r:Raw A:=MvPolynomial.eval₂Hom (maI A)
  (Polynomial.C ∘ Polynomial.C ∘ Polynomial.C ∘ toCoeffFrac A ∘ MvPolynomial.X) q
 have hmul:quotientMap A f*dJn A (algebraMap l8H SeedField a)=maj A h r:=by
  let m:=algebraMap (MvPolynomial (Fin n) l8H) (MvPolynomial (Fin n) SeedField)
  calc
   _=quotientMap A (f*m d):=by
    rw[map_mul, ←had,show m=MvPolynomial.map (algebraMap l8H SeedField) from rfl,
     MvPolynomial.map_C]
    rfl
   _=((quotientMap A).comp m) q:=congrArg (quotientMap A) hd
   _=_:=RingHom.congr_fun he q
 have hzero:maq A r=0:=by
  rw[←RingHom.congr_fun (maD A h hne) r,RingHom.comp_apply, ←hmul,map_mul]
  rw[show maB A h hne (quotientMap A f)=0 from hs,zero_mul]
 rw[mak A h r hzero] at hmul
 exact((IsLocalization.map_units SeedField ⟨a,ha⟩).map (dJn A)).mul_left_eq_zero.mp hmul
private theorem maF(h:l8r A)(hne:Nontrivial (S A))
  (hf:Module.Finite SeedField (S A)):Function.Surjective (maB A h hne):=by
 let e:=maB A h hne
 let:IsDomain (S A):=(maC A h hne).isDomain e
 let:Field (S A):=(IsField.of_isDomain_of_finite SeedField (S A)).toField
 let U:=e.fieldRange
 let:Algebra FX (dHI R):=(dJh R).toAlgebra
 let V:IntermediateField FX (dHI R):=
  { (U.comap (dJt (E A))).map (dH8 A) with
    algebraMap_mem':=fun x=>⟨dH5 A x,
     ⟨dJn A (algebraMap FX SeedField x),by
      rw[←(maL A h hne).1 x]
      exact RingHom.congr_fun (maE A h hne) _⟩,rfl⟩ }
 have hraw (q:l8s A):dJt (E A) (maf A q)∈U:=
  ⟨maj A h (Polynomial.C q),by
   simpa only[RingHom.comp_apply,maq,Polynomial.coe_mapRingHom,Polynomial.map_C,dJt]
    using RingHom.congr_fun (maD A h hne) (Polynomial.C q)⟩
 have hV:dH7 A≤V:=by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ (⟨i,rfl⟩ | hi)
  · refine⟨l87 A i, ?_,rfl⟩
    simpa[maf,l9X] using
     hraw (Polynomial.C (Polynomial.C (toCoeffFrac A (MvPolynomial.X i))))
  · obtain rfl:=Set.mem_singleton_iff.mp hi
    refine⟨dH6 A, ?_,rfl⟩
    simpa[maf] using hraw Polynomial.X
 have hconst (a:E A):dJt (E A) a∈U:=by
  obtain⟨v,hv,heq⟩:=hV a.property
  exact(dH8 A).injective heq ▸ hv
 have ht:dJu (E A)∈U:=
  ⟨dJn A (dHs.dIt 0),(RingHom.congr_fun (maE A h hne) _).trans
   (maL A h hne).2.2⟩
 intro z
 change z∈U
 have hpoly:Set.range (algebraMap (Polynomial (E A)) (T A))⊆U:=by
  rintro _ ⟨p,rfl⟩
  let v:=Polynomial.eval₂RingHom ((dJt (E A)).codRestrict U.toSubring hconst)
   (⟨dJu (E A),ht⟩:U.toSubring)
  have hv:U.toSubring.subtype.comp v=algebraMap (Polynomial (E A)) (T A):=by
   apply Polynomial.ringHom_ext
   · intro a
     simp only[v,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
     rfl
   · simp only[v,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
     rfl
  exact(RingHom.congr_fun hv p) ▸ (v p).property
 have hall:(⊤ : Subfield (T A))≤U:=by
  rw[←IsFractionRing.closure_range_algebraMap (Polynomial (E A)) (T A)]
  exact Subfield.closure_le.mpr hpoly
 exact hall (Subfield.mem_top _)
theorem proof:dHw.c1:=by
 intro C₀ _ J g n R A _ hfin hne hd
 let e:=maB A hd hne
 refine⟨RingEquiv.ofBijective e
  ⟨maC A hd hne,maF A hd hne hfin⟩, ?_⟩
 change dHr (dH5 A) (dH6 A)
  ((maB A hd hne).comp (dJn A))
 exact(maE A hd hne).symm ▸ maL A hd hne
end
end l8C
end
namespace l8y
noncomputable section
section
open MvPolynomial lYh dJP
set_option maxHeartbeats 1000000
private theorem l8Q{k σ:Type*} [Field k][Finite σ]
  {I:Ideal (MvPolynomial σ k)}{f:MvPolynomial σ k}(hf:f.totalDegree≤1)
  (hd:(affineHilbertPolynomial I).natDegree≤1)
  (h:lYn I (homogeneousComponent 1 f)):
  ∃N:ℕ, ∀d:ℕ,N≤d→ ∀x∈quotientDegreeLE I (d+1),
   Ideal.Quotient.mk I f*x∈quotientDegreeLE I (d+1)→x∈quotientDegreeLE I d:=by
 have hc:f-homogeneousComponent 1 f=MvPolynomial.C (f.coeff 0):=by
  classical
  ext m
  rw[coeff_sub,coeff_homogeneousComponent,coeff_C]
  by_cases hm:m=0
  · subst m
    simp
  by_cases hn:m.degree=1
  · simp[hn,Ne.symm hm]
  have hz:f.coeff m=0:=coeff_eq_zero_of_totalDegree_lt
   (show f.totalDegree< m.degree from by
    have h0:m.degree≠0:=fun he=>hm ((Finsupp.degree_eq_zero_iff m).mp he)
    omega)
  simp[hn,Ne.symm hm,hz]
 obtain⟨N,hN⟩:=h
 obtain⟨M,hM⟩:=exists_eval_affineHilbertPolynomial I
 refine⟨max N M,fun d hdm x hx hfx=> ?_⟩
 let U:=quotientDegreeLE I d
 let V:=quotientDegreeLE I (d+1)
 let W:=quotientDegreeLE I (d+2)
 let U':=U.comap V.subtype
 let V':=V.comap W.subtype
 have hUV:U≤V:=quotientDegreeLE_mono I (by omega)
 have hVW:V≤W:=quotientDegreeLE_mono I (by omega)
 let μ:V →ₗ[k] W:=((LinearMap.mulLeft k (Ideal.Quotient.mk I f)).domRestrict V).codRestrict W
  (fun z=>by
   change Ideal.Quotient.mk I f*z.val∈quotientDegreeLE I (d+2)
   simpa only[Nat.add_comm 1,Nat.add_assoc] using
    (mul_mem_quotientDegreeLE (mk_mem_quotientDegreeLE (I:=I) hf) z.property))
 let φ:=V'.mkQ.comp μ
 have hφ:Function.Surjective φ:=by
  intro q
  obtain⟨z,rfl⟩:=V'.mkQ_surjective q
  obtain⟨a,ha,b,hb,he⟩:=hN (d+1) (by omega) z.val z.property
  refine⟨⟨b,hb⟩, ?_⟩
  change V'.mkQ (μ ⟨b,hb⟩)=V'.mkQ z
  apply(Submodule.Quotient.eq V').mpr
  change Ideal.Quotient.mk I f*b-z.val∈V
  rw[he,sub_add_eq_sub_sub,sub_right_comm, ←sub_mul, ←map_sub,hc]
  have hC:Ideal.Quotient.mk I (MvPolynomial.C (f.coeff 0))∈quotientDegreeLE I 0:=
   mk_mem_quotientDegreeLE (totalDegree_C _).le
  exact V.sub_mem (by simpa only[zero_add] using mul_mem_quotientDegreeLE hC hb) ha
 have hk:U'≤LinearMap.ker φ:=by
  intro z hz
  rw[LinearMap.mem_ker]
  exact(Submodule.Quotient.mk_eq_zero _).mpr (by
   change Ideal.Quotient.mk I f*z.val∈quotientDegreeLE I (d+1)
   simpa only[Nat.add_comm 1] using
    (mul_mem_quotientDegreeLE (mk_mem_quotientDegreeLE (I:=I) hf) (show z.val∈U from hz)))
 have hnull:=φ.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr hφ,finrank_top] at hnull
 have hquot:=V'.finrank_quotient_add_finrank
 rw[(Submodule.comapSubtypeEquivOfLe hVW).finrank_eq] at hquot
 have hlinear:Module.finrank k W+Module.finrank k U=2*Module.finrank k V:=by
  change affineHilbertFunction I (d+2)+affineHilbertFunction I d =
   2*affineHilbertFunction I (d+1)
  have hP (z:ℚ):(affineHilbertPolynomial I).eval z =
    (affineHilbertPolynomial I).coeff 1*z+(affineHilbertPolynomial I).coeff 0:=by
   nth_rw 1 [Polynomial.eq_X_add_C_of_natDegree_le_one hd]
   simp
  have h (i:ℕ):(affineHilbertFunction I (d+i):ℚ) =
    (affineHilbertPolynomial I).coeff 1*((d:ℚ)+i) +
    (affineHilbertPolynomial I).coeff 0:=by
   rw[←hM (d+i) (by omega),hP,Nat.cast_add]
  have hr:=h 0
  simp only[Nat.cast_zero,add_zero] at hr
  exact_mod_cast (show(affineHilbertFunction I (d+2):ℚ)+affineHilbertFunction I d =
   2*affineHilbertFunction I (d+1) by rw[h 2,hr,h 1];push_cast;ring)
 have heq:U'=LinearMap.ker φ:=Submodule.eq_of_le_of_finrank_eq hk (by
  rw[(Submodule.comapSubtypeEquivOfLe hUV).finrank_eq]
  omega)
 have hx':(⟨x,hx⟩:V)∈LinearMap.ker φ:=LinearMap.mem_ker.mpr
  ((Submodule.Quotient.mk_eq_zero _).mpr hfx)
 rw[←heq] at hx'
 exact hx'
section Geometry
variable{k E F σ ι:Type*} [Field k][Field E][Field F]
private theorem l9O(a:k →+* E)(p:MvPolynomial σ k)(d:ℕ):
  map a (homogeneousComponent d p)=homogeneousComponent d (map a p):=by
 ext m
 by_cases hm:m.degree=d <;>
  simp only[coeff_map,coeff_homogeneousComponent,hm,ite_true,ite_false,map_zero]
private theorem lXA(a:k →+* E)(p:MvPolynomial σ k):
  (map a p).totalDegree≤p.totalDegree:=
 Finset.sup_mono (support_map_subset a p)
variable[Algebra k E][Algebra E F][Algebra k F][IsScalarTower k E F]
private theorem l8P(I:Ideal (MvPolynomial σ k)):
  (lYq I).map (map (algebraMap k E))≤lYq (extendedIdeal E I):=by
 apply Ideal.map_le_iff_le_comap.mpr
 apply Ideal.span_le.mpr
 rintro _ ⟨p,d,hp,hd,rfl⟩
 change map _ (homogeneousComponent d p)∈lYq _
 rw[l9O]
 exact Ideal.subset_span ⟨map _ p,d,Ideal.mem_map_of_mem _ hp,
  (lXA _ _).trans hd,rfl⟩
private theorem l9j(p:MvPolynomial σ k)(b:σ→F):
  aeval b (map (algebraMap k E) p)=(aeval b p:F):=by
 rw[aeval_def,eval₂_map, ←IsScalarTower.algebraMap_eq, ←aeval_def]
private theorem l9l[Fintype σ]{p:MvPolynomial σ k}{d:ℕ}
  (hp:p.IsHomogeneous d)(x:σ→F)(t:F):
  (aeval (fun i=>t*x i) p:F)=t^d*aeval x p:=by
 classical
 simp only[aeval_def,eval₂_eq',Finset.mul_sum]
 refine Finset.sum_congr rfl fun m hm=> ?_
 have he:m.degree=d:=by
  by_contra h
  exact(MvPolynomial.mem_support_iff.mp hm) (hp.coeff_eq_zero h)
 rw[show(∏i:σ,(t*x i)^m i)=t^d * ∏i:σ,x i^m i by
  simp only[mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
   ←Finsupp.degree_eq_sum,he]]
 ac_rfl
private theorem normalize[Fintype σ][LinearOrder σ][WellFoundedGT σ][IsAlgClosed k]
  (I:Ideal (MvPolynomial σ k))(hd:(affineHilbertPolynomial I).natDegree=1)
  {x:σ→F}(hx:x∈zeroLocus F (lYq (extendedIdeal E I)))
  {i:σ}(hi:x i≠0):
  ∃b:σ→k,b∈zeroLocus k (lYq I)∧b i=1 ∧
   (algebraMap k F ∘ b)=fun j=>(x i)⁻¹*x j:=by
 let y:σ→F:=fun j=>(x i)⁻¹*x j
 have hy:y i=1:=inv_mul_cancel₀ hi
 have hx':x∈zeroLocus F (lYq I):=by
  intro p hp
  rw[←l9j (E:=E)]
  exact hx _ (l8P I (Ideal.mem_map_of_mem _ hp))
 have hyB:lYq I≤RingHom.ker (aeval y).toRingHom:=by
  apply Ideal.span_le.mpr
  rintro _ ⟨p,d,hp,hn,rfl⟩
  change (aeval y (homogeneousComponent d p):F)=0
  rw[l9l (homogeneousComponent_isHomogeneous ..),hx' _ (Ideal.subset_span
   ⟨p,d,hp,hn,rfl⟩),mul_zero]
 have hyC:y∈zeroLocus F (lYo I i):=by
  change lYo I i≤RingHom.ker (aeval y).toRingHom
  refine sup_le hyB (Ideal.span_le.mpr ?_)
  rintro _ (rfl:_=MvPolynomial.X i-1)
  change (aeval y (MvPolynomial.X i-1:MvPolynomial σ k):F)=0
  simp[hy]
 let J:=lYo I i
 let:Module.Finite k (MvPolynomial σ k ⧸ J):=
  moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero
   (lYg.lYp I hd i)
 let e:(MvPolynomial σ k ⧸ J) →ₐ[k] F:=Ideal.Quotient.liftₐ J (aeval y) hyC
 have hroot (j:σ):IsIntegral k (y j):=by
  have h:=(Algebra.IsIntegral.isIntegral (R:=k)
   (Ideal.Quotient.mk J (MvPolynomial.X j))).map e
  change IsIntegral k ((aeval y) (MvPolynomial.X j:MvPolynomial σ k)) at h
  simpa only[aeval_X] using h
 have hconstant (j:σ):∃b:k,algebraMap k F b=y j:=by
  apply(hroot j).mem_range_algHom_of_minpoly_splits (K:=k) _ (Algebra.ofId k F)
  simpa only[Algebra.algebraMap_self,Polynomial.map_id] using IsAlgClosed.splits (minpoly k (y j))
 choose b hb using hconstant
 have hb':algebraMap k F ∘ b=y:=funext hb
 refine⟨b, ?_,(algebraMap k F).injective ((hb i).trans (hy.trans (map_one _).symm)),hb'⟩
 intro p hp
 apply(algebraMap k F).injective
 rw[map_zero]
 change (Algebra.ofId k F) (aeval b p)=0
 rw[MvPolynomial.comp_aeval_apply,show(fun i=>(Algebra.ofId k F) (b i))=y from hb']
 exact hyB hp
private theorem l91[Fintype σ][IsAlgClosed k]
  (I:Ideal (MvPolynomial σ k))(hI:I.IsPrime):
  ∃b:σ→k,b∈zeroLocus k I:=by
 by_contra! h
 have hZ:zeroLocus k I= ∅ := Set.eq_empty_iff_forall_notMem.mpr h
 let:I.IsPrime:=hI
 have he:=MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=k) I
 rw[hZ] at he
 apply hI.ne_top
 rw[←he]
 exact top_unique fun p _ b hb=>False.elim hb
private theorem l9i[Fintype ι](p:ι→MvPolynomial σ k)(w:ι→E)
  (hw:LinearIndependent k w)(b:σ→k)
  (h:(eval (algebraMap k E ∘ b))
   (∑s,MvPolynomial.C (w s)*map (algebraMap k E) (p s))=0):
  ∀s,eval b (p s)=0:=by
 apply(Fintype.linearIndependent_iff.mp hw) (fun s=>eval b (p s))
 rw[map_sum] at h
 simpa only[map_mul,eval_C,eval_map, ←MvPolynomial.eval₂_comp,
  Algebra.smul_def,mul_comm] using h
theorem mar[Fintype σ][LinearOrder σ][WellFoundedGT σ][Fintype ι]
  [IsAlgClosed k](I:Ideal (MvPolynomial σ k))(hI:I.IsPrime)
  (p:ι→MvPolynomial σ k)(w:ι→E)(hw:LinearIndependent k w)
  (hp:∀s,(p s).totalDegree≤1)
  (haff:∀b∈zeroLocus k I, ∃s,eval b (p s)≠0)
  (hinf:∀b∈zeroLocus k (lYq I),
   (∀s,eval b (homogeneousComponent 1 (p s))=0)→ b=0)
  (hd:(affineHilbertPolynomial I).natDegree≤1):
  dJY (extendedIdeal E I)
   (∑s,MvPolynomial.C (w s)*map (algebraMap k E) (p s)):=by
 let J:=extendedIdeal E I
 let f:MvPolynomial σ E:= ∑s,MvPolynomial.C (w s)*map (algebraMap k E) (p s)
 have hf:f.totalDegree≤1:=by
  apply totalDegree_finsetSum_le
  intro s _
  refine(totalDegree_mul _ _).trans ?_
  rw[totalDegree_C,zero_add]
  exact(lXA _ _).trans (hp s)
 have hJ:J.IsPrime:=l8w.l9F I hI
 have hne:Ideal.Quotient.mk J f≠0:=by
  obtain⟨b,hb⟩:=l91 I hI
  obtain⟨s,hs⟩:=haff b hb
  have hb':(algebraMap k E ∘ b)∈zeroLocus E J:=by
   change J≤RingHom.ker (aeval (algebraMap k E ∘ b)).toRingHom
   apply Ideal.map_le_iff_le_comap.mpr
   intro q hq
   change (aeval _ (map (algebraMap k E) q):E)=0
   rw[l9j]
   change (aeval (fun i=>(Algebra.ofId k E) (b i)) q:E)=0
   rw[←MvPolynomial.comp_aeval_apply b (Algebra.ofId k E),hb q hq,map_zero]
  intro hz
  apply hs
  exact l9i p w hw b (by
   rw[←aeval_eq_eval]
   exact hb' f (Ideal.Quotient.eq_zero_iff_mem.mp hz)) s
 refine⟨hf,(IsRegular.of_ne_zero hne).1, ?_⟩
 have hdJ:affineHilbertPolynomial J=affineHilbertPolynomial I:=
  l8v.l9D I
 by_cases hz:(affineHilbertPolynomial I).natDegree=0
 · let:Module.Finite E (MvPolynomial σ E ⧸ J):=
    moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (hdJ.symm ▸ hz)
   obtain⟨N,hN⟩:=exists_quotientDegreeLE_eq_top J
   exact⟨N,fun d hd x _ _=>by rw[hN d hd];trivial⟩
 have hdim:(affineHilbertPolynomial I).natDegree=1:=by omega
 let l:=homogeneousComponent 1 f
 have hreduce:lYn J l:=by
  apply lYg.lYR (K:=AlgebraicClosure E) _
   (homogeneousComponent_isHomogeneous ..)
  intro x hx hval
  funext i
  change x i=0
  by_contra hi
  obtain⟨b,hb,hbi,he⟩:=normalize I hdim hx hi
  have hcut:(aeval (algebraMap k (AlgebraicClosure E) ∘ b) l:AlgebraicClosure E)=0:=by
   rw[he,l9l (homogeneousComponent_isHomogeneous ..),hval,mul_zero]
  have heval:eval (algebraMap k E ∘ b) l=0:=by
   apply(algebraMap E (AlgebraicClosure E)).injective
   rw[map_zero, ←aeval_eq_eval]
   change (Algebra.ofId E (AlgebraicClosure E)) (aeval _ l)=0
   rw[MvPolynomial.comp_aeval_apply]
   change (aeval (fun i=>algebraMap E (AlgebraicClosure E) (algebraMap k E (b i))) l:
    AlgebraicClosure E)=0
   simp_rw [←IsScalarTower.algebraMap_apply k E (AlgebraicClosure E)]
   exact hcut
  have hl:l= ∑s,MvPolynomial.C (w s) *
    map (algebraMap k E) (homogeneousComponent 1 (p s)):=by
   simp only[l,f,map_sum,homogeneousComponent_C_mul,l9O]
  rw[hl] at heval
  have hb0:=hinf b hb (l9i _ w hw b heval)
  rw[hb0] at hbi
  exact zero_ne_one hbi
 exact l8Q hf (hdJ ▸ hd) hreduce
end Geometry
end
section
open a6C dHs dHt dHu dJP lYh MvPolynomial
open scoped Polynomial
set_option maxHeartbeats 1000000
private theorem l90{n:ℕ}(I:Ideal (dJX n))(hI:I.IsPrime)
  (hd:(affineHilbertPolynomial I).natDegree≤1):
  dJY (extendedIdeal (dHM n) I) (dKf n):=by
 let p:Option (Fin n)→dJX n:=fun i=>i.elim (-1) MvPolynomial.X
 have hw:LinearIndependent L (dLA (n:=n)):=by
  have h:=(MvPolynomial.linearIndependent_X (Option (Fin n)) FX).map'
   (IsScalarTower.toAlgHom FX (SourceRing n) (dHM n)).toLinearMap
   (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective (SourceRing n) (dHM n)))
  exact h.restrict_scalars' (R:=L)
 have hp (s:Option (Fin n)):(p s).totalDegree≤1:=by
  cases s<;>simp[p]
 have h:=mar I hI p _ hw hp
  (fun b _=>⟨none,by simp[p]⟩)
  (fun b _ hb=>funext fun i=>by simpa[p,(homogeneousComponent_eq_self
   (isHomogeneous_X L i))] using hb (some i)) hd
 simp only[Fintype.sum_option,p,Option.elim_none,Option.elim_some,map_neg,map_one,
  MvPolynomial.map_X,mul_neg,mul_one] at h
 unfold dKf
 convert h using 2
 ring
private theorem dKM{k E:Type*} [Field k][Field E][Algebra k E]
  {x:E}(h:Transcendental k x):
  LinearIndependent k (fun j:ℕ=>x^j):=by
 have h':=(Polynomial.basisMonomials k).linearIndependent.map'
  (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp h))
 simpa[Function.comp_def, ←Polynomial.C_mul_X_pow_eq_monomial] using h'
private def ma2:FX:=algebraMap (Polynomial L) FX Polynomial.X
private def l9R{a b:ℕ}(s:Fin a×Fin b):SeedField:=
 algebraMap FX SeedField (ma2^s.2.val)*dHs.dIt 1^s.1.val
private theorem l9S(a b:ℕ):
  LinearIndependent L (l9R (a:=a) (b:=b)):=by
 have hx:Transcendental L ma2:=
  (transcendental_algebraMap_iff (IsFractionRing.injective (Polynomial L) FX)).2
   (Polynomial.transcendental_X L)
 have hy:Transcendental FX (dHs.dIt 1):=
  (transcendental_algebraMap_iff (IsFractionRing.injective Seeds SeedField)).2
   (MvPolynomial.transcendental_X FX 1)
 have hX:=(dKM hx).comp (fun i:Fin b=>i.val) Fin.val_injective
 have hY:=(dKM hy).comp (fun j:Fin a=>j.val) Fin.val_injective
 apply Fintype.linearIndependent_iff.mpr
 intro c hc s
 have he: ∑j:Fin a,(∑i:Fin b,c (j,i)•ma2^i.val)•dHs.dIt 1^j.val=0:=by
  rw[Fintype.sum_prod_type] at hc
  simpa only[l9R,Algebra.smul_def,map_sum,map_mul,
   IsScalarTower.algebraMap_apply L FX SeedField,Finset.sum_mul,mul_assoc] using hc
 exact(Fintype.linearIndependent_iff.mp hX) (fun i=>c (s.1,i))
  ((Fintype.linearIndependent_iff.mp hY) _ he s.1) s.2
private def ma1{n:ℕ}(f:dJL n):ℕ:=
 (Finset.range (f.natDegree+1)).sup (fun j=>(f.coeff j).natDegree)+1
private theorem l9N{n:ℕ}(f:dJL n){j:ℕ}(hj:j<f.natDegree+1):
  (f.coeff j).natDegree< ma1 f:=
 Nat.lt_succ_of_le (Finset.le_sup (f:=fun j=>(f.coeff j).natDegree) (Finset.mem_range.mpr hj))
private def l9B{n:ℕ}(f:dJL n)
  (s:Fin (f.natDegree+1)×Fin (ma1 f)):dJX n:=
 (f.coeff s.1.val).coeff s.2.val
private theorem l9Q{n:ℕ}(f:dJL n):
  dKZ f= ∑s:Fin (f.natDegree+1)×Fin (ma1 f),
   MvPolynomial.C (l9R s)*map (algebraMap L SeedField) (l9B f s):=by
 let χ:(Polynomial (dJX n)) →+* dJW n:=
  Polynomial.eval₂RingHom (map (algebraMap L FX)) (MvPolynomial.C ma2)
 let ψ:dJW n →+* MvPolynomial (Fin n) SeedField:=
  map (algebraMap FX SeedField)
 let y:MvPolynomial (Fin n) SeedField:=MvPolynomial.C (dHs.dIt 1)
 have hC (q:dJX n):ψ (χ (Polynomial.C q))=map (algebraMap L SeedField) q:=by
  change (map (algebraMap FX SeedField))
   ((Polynomial.C q).eval₂ (map (algebraMap L FX)) (MvPolynomial.C ma2))=_
  rw[Polynomial.eval₂_C,MvPolynomial.map_map, ←IsScalarTower.algebraMap_eq]
 have hX:ψ (χ Polynomial.X)=MvPolynomial.C (algebraMap FX SeedField ma2):=by
  change (map (algebraMap FX SeedField))
   (Polynomial.X.eval₂ (map (algebraMap L FX)) (MvPolynomial.C ma2))=_
  rw[Polynomial.eval₂_X,map_C]
 have hout:
   f= ∑j:Fin (f.natDegree+1),Polynomial.C (f.coeff j.val)*Polynomial.X^j.val:=by
  rw[Fin.sum_univ_eq_sum_range (fun j=>Polynomial.C (f.coeff j)*Polynomial.X^j)]
  exact f.as_sum_range_C_mul_X_pow
 have hin (j:Fin (f.natDegree+1)):
   ψ (χ (f.coeff j.val)) =
    ∑i:Fin (ma1 f),MvPolynomial.C (algebraMap FX SeedField (ma2^i.val)) *
     map (algebraMap L SeedField) ((f.coeff j.val).coeff i.val):=by
  have hs:f.coeff j.val= ∑i:Fin (ma1 f),
    Polynomial.C ((f.coeff j.val).coeff i.val)*Polynomial.X^i.val:=by
   rw[Fin.sum_univ_eq_sum_range (fun i=>
    Polynomial.C ((f.coeff j.val).coeff i)*Polynomial.X^i)]
   exact(f.coeff j.val).as_sum_range_C_mul_X_pow' (l9N f j.isLt)
  calc
   _=ψ (χ (∑i:Fin (ma1 f),
     Polynomial.C ((f.coeff j.val).coeff i.val)*Polynomial.X^i.val)):=
    congrArg (ψ ∘ χ) hs
   _=_:=by
    simp only[map_sum,map_mul,map_pow,hC,hX]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
 change (f.map χ).eval₂ ψ y=_
 rw[Polynomial.eval₂_map]
 let ε:=Polynomial.eval₂RingHom (ψ.comp χ) y
 change ε f=_
 rw[congrArg ε hout,map_sum,Fintype.sum_prod_type]
 apply Finset.sum_congr rfl
 intro j _
 rw[map_mul,map_pow]
 simp only[ε,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,
  RingHom.comp_apply]
 rw[hin,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro i _
 simp only[y, ←map_pow MvPolynomial.C,l9B,l9R,map_mul]
 ac_rfl
private theorem l8W{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n)(i:Fin n):
  MvPolynomial.X i∈dKg A ∨
   ∃s:Fin (A.equation.natDegree+1)×Fin (ma1 A.equation),
    l9B A.equation s-MvPolynomial.X i∈dKg A:=by
 obtain⟨j,k,h⟩:=dKj A i
 by_cases hj:j<A.equation.natDegree+1
 · by_cases hk:k< ma1 A.equation
   · exact Or.inr ⟨(⟨j,hj⟩,⟨k,hk⟩),h⟩
   · have hz:(A.equation.coeff j).coeff k=0:=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (l9N _ hj) (by omega))
     left
     simpa[hz] using h
 · have hz:A.equation.coeff j=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
   left
   simpa[hz] using h
private theorem l8X{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n)
  (b:Fin n→ L)(hb:b∈zeroLocus L (dKg A)):
  ∃s:Fin (A.equation.natDegree+1)×Fin (ma1 A.equation),
   eval b (l9B A.equation s)≠0:=by
 by_contra! h
 have hb0 (i:Fin n):b i=0:=by
  rcases l8W A i with hi | ⟨s,hs⟩
  · simpa[aeval_eq_eval] using hb _ hi
  · have he:=hb _ hs
    simpa[aeval_eq_eval,h s] using he
 obtain⟨ℓ,hℓ⟩:=dKi A
 have hnorm:=hb _ hℓ
 simp[aeval_eq_eval,hb0] at hnorm
private theorem l8V{C₀:dHo} [Fact (Irreducible C₀)] {J g n}
  {R:dHG C₀ J g}(A:dHj R n)
  (b:Fin n→ L)(hb:b∈zeroLocus L (lYq (dKg A)))
  (h:∀s,eval b (homogeneousComponent 1 (l9B A.equation s))=0):
  b=0:=by
 funext i
 rcases l8W A i with hi | ⟨s,hs⟩
 · have hX:MvPolynomial.X i∈lYq (dKg A):=
    Ideal.subset_span ⟨MvPolynomial.X i,1,hi,(totalDegree_X i).le,
     (homogeneousComponent_eq_self (isHomogeneous_X L i)).symm⟩
   simpa[aeval_eq_eval] using hb _ hX
 · have hd:(l9B A.equation s-MvPolynomial.X i).totalDegree≤1:=
    (totalDegree_sub _ _).trans (max_le (A.degree.2 _ _) (totalDegree_X i).le)
   have he:=hb _ (Ideal.subset_span ⟨_,1,hs,hd,rfl⟩)
   simpa[aeval_eq_eval,homogeneousComponent_eq_self (isHomogeneous_X L i),h s] using he
theorem proof:dJP.c1:=by
 intro C₀ _ J g n R A hd
 have hI:(dKg A).IsPrime:=RingHom.ker_isPrime _
 refine⟨l90 _ hI hd, ?_⟩
 rw[l9Q]
 exact mar _ hI (l9B A.equation) _
  (l9S _ _) (fun s=>A.degree.2 s.1 s.2)
  (l8X A) (l8V A) hd
end
end
end l8y
section
set_option maxHeartbeats 600000
namespace l8A
noncomputable section
open a6C dHs dHt dHu dJP l8z
open MvPolynomial
open scoped Polynomial
private theorem l9n{P T:Type*} [CommRing P][Field T]
  [Algebra P T][IsFractionRing P T](U:Subfield T)
  (h:∀p:P,algebraMap P T p∈U)(x:T):x∈U:=by
 obtain⟨p,q,_,rfl⟩:=IsFractionRing.div_surjective P x
 exact U.div_mem (h p) (h q)
theorem proof:l8z.c1:=by
 intro C₀ _ J g n R A h
 let:Algebra L (dHl C₀):=(dH9 C₀).toAlgebra
 let:=maM (l88 A.coordinate)
  (l89 A.coordinate h)
 intro hfinite
 classical
 let S:=dHM n
 let F:=l8q A.coordinate
 let B:=FractionRing (Polynomial F)
 let W:=l8G F n
 let T:=l8F F n
 let a:=l9a A.coordinate
 let k:W →+* T:=algebraMap W T
 let b:B →+* T:=k.comp MvPolynomial.C
 let c:F →+* T:=b.comp ((algebraMap (Polynomial F) B).comp Polynomial.C)
 let ev:MvPolynomial (Fin n) S →ₐ[S] T:=aeval (c ∘ a)
 have hFX (x:FX):
   algebraMap S T (algebraMap FX S x)=b (l8L (algebraMap L F) x):=by
  rw[IsScalarTower.algebraMap_apply FX (SourceRing n) S]
  rw[MvPolynomial.algebraMap_eq,maN]
  exact congrArg k (eval₂Hom_C _ _ _)
 have hL (x:L):
   algebraMap S T (algebraMap L S x)=c (algebraMap L F x):=by
  rw[IsScalarTower.algebraMap_apply L FX S,hFX]
  rw[IsScalarTower.algebraMap_apply L (Polynomial L) FX,Polynomial.algebraMap_eq]
  simp only[c,RingHom.comp_apply,l8L,IsFractionRing.map,
   IsLocalization.map_eq,Polynomial.coe_mapRingHom,Polynomial.map_C]
  rfl
 have ev_coeff:
   ev.toRingHom.comp (MvPolynomial.map (algebraMap L S)) =
    c.comp (eval₂Hom (algebraMap L F) a):=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only[RingHom.comp_apply,MvPolynomial.map_C,eval₂Hom_C]
    change aeval (R:=S) (c ∘ a) (C (algebraMap L S x))=_
    rw[aeval_C,hL]
  · intro i
    simp only[RingHom.comp_apply,MvPolynomial.map_X,eval₂Hom_X']
    exact aeval_X (R:=S) (c ∘ a) i
 have coeff_compat:
   F.val.toRingHom.comp (eval₂Hom (algebraMap L F) a) =
    eval₂Hom (dH9 C₀) A.coordinate:=by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only[RingHom.comp_apply,eval₂Hom_C]
    rfl
  · intro i
    simp only[RingHom.comp_apply,eval₂Hom_X']
    rfl
 have hweight (i:Fin n):algebraMap S T (dLA (some i))=k (MvPolynomial.X i):=by
  rw[dLA,maN]
  simp only[l88,dK3,eval₂Hom_X',Option.elim_some]
  rfl
 have hoffset:algebraMap S T (dLA (n:=n) none) =
   ∑i,k (MvPolynomial.X i)*c (a i):=by
  rw[dLA,maN]
  simp only[l88,dK3,eval₂Hom_X',Option.elim_none,
   map_sum,map_mul]
  rfl
 have hcut:
   extendedIdeal S (dKg A)⊔Ideal.span {dKf n} ≤
    RingHom.ker ev.toRingHom:=by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
  · intro p hp
    have hz:eval₂Hom (algebraMap L F) a p=0:=by
     apply F.val.toRingHom.injective
     rw[map_zero, ←RingHom.comp_apply,coeff_compat]
     exact RingHom.mem_ker.mp hp
    change (ev.toRingHom.comp (MvPolynomial.map (algebraMap L S))) p=0
    rw[ev_coeff,RingHom.comp_apply,hz,map_zero]
  · intro p hp
    obtain rfl:=Set.mem_singleton_iff.mp hp
    change ev (dKf n)=0
    rw[dKf,map_sub,sub_eq_zero,map_sum]
    change _=aeval (R:=S) (c ∘ a) (C (dLA (n:=n) none))
    rw[aeval_C,hoffset]
    apply Finset.sum_congr rfl
    intro i _
    rw[map_mul]
    change aeval (R:=S) (c ∘ a) (C (dLA (some i))) *
     aeval (R:=S) (c ∘ a) (MvPolynomial.X i)=_
    rw[aeval_C,aeval_X,hweight]
    rfl
 let f:dJC A →ₐ[S] T:=
  Ideal.Quotient.liftₐ _ ev (fun p hp=>RingHom.mem_ker.mp (hcut hp))
 refine⟨f, ?_⟩
 let:Module.Finite S f.range:=
  Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
 let U:=f.range.toIntermediateField' (IsField.of_isDomain_of_finite S f.range)
 have hcoord (i:Fin n):c (a i)∈U:=by
  refine(AlgHom.mem_range f).mpr ⟨Ideal.Quotient.mk _ (MvPolynomial.X i), ?_⟩
  change ev (MvPolynomial.X i)=_
  exact aeval_X (c ∘ a) i
 let V:Subfield B:=U.toSubfield.comap b
 let D:Subfield F:=V.comap ((algebraMap (Polynomial F) B).comp Polynomial.C)
 let D':IntermediateField L (dHl C₀):=
  (D.map F.val.toRingHom).toIntermediateField (fun x=>
   ⟨algebraMap L F x,by
    change c (algebraMap L F x)∈U
    rw[←hL]
    exact U.algebraMap_mem _,rfl⟩)
 have hF:F≤D':=IntermediateField.adjoin_le_iff.mpr (by
  rintro _ ⟨i,rfl⟩
  exact⟨a i,hcoord i,rfl⟩)
 have hconst (x:F):(algebraMap (Polynomial F) B) (Polynomial.C x)∈V:=by
  obtain⟨y,hy,hyx⟩:=hF x.property
  exact(F.val.toRingHom.injective hyx:y=x) ▸ hy
 have hx:algebraMap (Polynomial F) B Polynomial.X∈V:=by
  change b (algebraMap (Polynomial F) B Polynomial.X)∈U
  have he:=hFX (algebraMap (Polynomial L) FX Polynomial.X)
  simp only[l8L,IsFractionRing.map,IsLocalization.map_eq,
   Polynomial.coe_mapRingHom,Polynomial.map_X] at he
  rw[←he]
  exact U.algebraMap_mem _
 have hB (x:B):x∈V:=by
  apply l9n (P:=(Polynomial F)) V _ x
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
   rw[map_add]
   exact V.add_mem hp hq
  | monomial m y=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
   exact V.mul_mem (hconst y) (V.pow_mem hx m)
 intro x
 apply(AlgHom.mem_range f).mp
 change x∈U.toSubfield
 apply l9n (P:=W) U.toSubfield _ x
 intro p
 change k p∈U
 induction p using MvPolynomial.induction_on with
 | C y=>exact hB y
 | add p q hp hq=>
  rw[map_add]
  exact U.add_mem hp hq
 | mul_X p i hp=>
  rw[map_mul, ←hweight]
  exact U.mul_mem hp (U.algebraMap_mem _)
end
end l8A
end
section
set_option autoImplicit false
namespace l8x
noncomputable section
open a6C dHs
abbrev l8E(J:Ideal Seeds):=
 CoordinateRing (J.map (MvPolynomial.map (algebraMap FX SeedField)) ⊔
  Ideal.span {lF8 0 1})
end
end l8x
end
end
