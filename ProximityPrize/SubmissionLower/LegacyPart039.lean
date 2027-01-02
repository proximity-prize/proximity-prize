-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart038
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.RingTheory.Conductor
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace gfo
set_option autoImplicit false
open k4t gfm gfn k8T gfq
open IsLocalRing
open scoped Polynomial
section FieldDerivations
private lemma lbr{A:Type*} [CommRing A](f:A→ A)(hf0:f 0=0)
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
noncomputable def lcw{C A:Type*} [CommRing C][CommRing A][Algebra C A]
  (D:Derivation C A A):Derivation C A[X] A[X] where
 toFun p:=p.sum (fun j a=>Polynomial.monomial j (D a))
 map_add' p q:=by
  ext i
  rw[Polynomial.coeff_add,lbr D (map_zero D),
   lbr D (map_zero D),lbr D (map_zero D),
   Polynomial.coeff_add,map_add]
 map_smul' c p:=by
  ext i
  rw[RingHom.id_apply,lbr D (map_zero D)]
  have h1:(c•p).coeff i=c•p.coeff i:=by
   rw[Algebra.smul_def,Algebra.smul_def]
   change (Polynomial.C (algebraMap C A c)*p).coeff i=algebraMap C A c*p.coeff i
   exact Polynomial.coeff_C_mul p
  have h2:(c•p.sum (fun j a=>Polynomial.monomial j (D a))).coeff i=c•D (p.coeff i):=by
   rw[Algebra.smul_def,Algebra.smul_def]
   change (Polynomial.C (algebraMap C A c) *
    p.sum (fun j a=>Polynomial.monomial j (D a))).coeff i=algebraMap C A c*D (p.coeff i)
   rw[Polynomial.coeff_C_mul,lbr D (map_zero D)]
  rw[h1,h2,D.map_smul]
 map_one_eq_zero':=by
  ext i
  change ((1:A[X]).sum (fun j a=>Polynomial.monomial j (D a))).coeff i=0
  rw[lbr D (map_zero D)]
  rcases eq_or_ne i 0 with rfl | hi0
  · rw[AddMonoidAlgebra.coeff_one_zero,D.map_one_eq_zero]
  · simp[Polynomial.coeff_one,hi0]
 leibniz' p q:=by
  ext i
  simp only[LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,Polynomial.coeff_add]
  rw[mul_comm q,lbr D (map_zero D),
   Polynomial.coeff_mul,Polynomial.coeff_mul,Polynomial.coeff_mul,map_sum,
   ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _=> ?_
  rw[lbr D (map_zero D),lbr D (map_zero D),
   D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (q.coeff x.2)]
lemma lbq{C A:Type*} [CommRing C][CommRing A][Algebra C A]
  (D:Derivation C A A)(p:A[X])(i:ℕ):
  (lcw D p).coeff i=D (p.coeff i):=
 lbr D (map_zero D) p i
lemma lcx{C A:Type*} [CommRing C][CommRing A][Algebra C A]
  (D:Derivation C A A)(a:A):
  lcw D (Polynomial.C a)=Polynomial.C (D a):=by
 ext i
 rw[lbq,Polynomial.coeff_C,Polynomial.coeff_C]
 split_ifs<;>simp
lemma lcy{C A:Type*} [CommRing C][CommRing A][Algebra C A]
  (D:Derivation C A A):
  lcw D (Polynomial.X:A[X])=0:=by
 ext i
 rw[lbq,Polynomial.coeff_X,Polynomial.coeff_zero]
 split_ifs<;>simp
lemma lcz{C A:Type*} [CommRing C][CommRing A][Algebra C A]
  (D:Derivation C A A)(p:C[X]):
  lcw D (p.map (algebraMap C A))=0:=by
 ext i
 rw[lbq,Polynomial.coeff_map,D.map_algebraMap,Polynomial.coeff_zero]
lemma lbH{C A B:Type*} [CommRing C][CommRing A][CommRing B]
  [Algebra C A][Algebra C B][Algebra A B][IsScalarTower C A B]
  (D_A:Derivation C A A)(D_B:Derivation C B B)
  (hext:∀a:A,D_B (algebraMap A B a)=algebraMap A B (D_A a))
  (p:A[X])(x:B):
  D_B (Polynomial.aeval x p) =
   Polynomial.aeval x (lcw D_A p)+Polynomial.aeval x p.derivative*D_B x:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  simp only[map_add,hp,hq]
  ring
 | monomial n a=>
  rw[Polynomial.aeval_monomial,Polynomial.derivative_monomial,Polynomial.aeval_monomial]
  have hcoeff:lcw D_A (Polynomial.monomial n a)=Polynomial.monomial n (D_A a):=by
   ext i
   rw[lbq,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
   by_cases h:n=i
   · simp[h]
   · simp[h]
  rw[hcoeff,Polynomial.aeval_monomial,D_B.leibniz,hext a,D_B.leibniz_pow]
  simp only[smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast]
  cases n with
  | zero=>simp
  | succ k=>simp;ring
noncomputable def lcA{C A:Type*} [CommRing C][CommRing A][Algebra C A]:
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
private lemma lb1{C A L:Type*} [CommRing C][CommRing A][IsDomain A][Field L]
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
noncomputable def lbZ{C A L:Type*} [CommRing C][CommRing A][IsDomain A][Field L]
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
  exact lb1 D a₀ b₀ a b hb₀ hb hspec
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
noncomputable def lbY{C A L:Type*} [CommRing C][CommRing A][IsDomain A][Field L]
  [Algebra C A][Algebra C L][Algebra A L][IsScalarTower C A L][IsFractionRing A L]
  (D:Derivation C A A):Derivation C L L:=
 (lbZ (L:=L) D).1
lemma lb0{C A L:Type*} [CommRing C][CommRing A][IsDomain A][Field L]
  [Algebra C A][Algebra C L][Algebra A L][IsScalarTower C A L][IsFractionRing A L]
  (D:Derivation C A A)(a:A):
  lbY (L:=L) D (algebraMap A L a)=algebraMap A L (D a):=
 (lbZ (L:=L) D).2 a
noncomputable def lbt(C:Type*)[Field C]:Derivation C (RatFunc C) (RatFunc C):=
 lbY (C:=C) (A:=C[X]) (L:=RatFunc C) (lcA (C:=C) (A:=C))
lemma lbu(C:Type*)[Field C]:
  lbt C (RatFunc.X:RatFunc C)=1:=by
 unfold lbt
 have hX:(RatFunc.X:RatFunc C)=algebraMap C[X] (RatFunc C) Polynomial.X:=rfl
 rw[hX,lb0]
 change algebraMap C[X] (RatFunc C) Polynomial.X.derivative=1
 rw[Polynomial.derivative_X,map_one]
private noncomputable def lbs(C:Type*)[Field C]
  (Dpoly:Derivation C (RatFunc C)[X] (RatFunc C)[X]):
  { D':Derivation C (k74 C) (k74 C) //
     ∀p:(RatFunc C)[X],
      D' ((k74.k8k C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) p)) =
       (k74.k8k C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Dpoly p)) }:=by
 let φ:(RatFunc C)[X] →+* k74 C:=
  (k74.k8k C).symm.toRingHom.comp (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)))
 letI:Algebra (RatFunc C)[X] (k74 C):=φ.toAlgebra
 haveI:IsScalarTower C (RatFunc C)[X] (k74 C):=IsScalarTower.of_algebraMap_eq fun c=>by
  change algebraMap C (k74 C) c =
   (k74.k8k C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C))
    (Polynomial.C (algebraMap C (RatFunc C) c)))
  change algebraMap (RatFunc C) (k74 C) (algebraMap C (RatFunc C) c)=_
  rw[←(k74.k8k C).symm.commutes]
  rfl
 haveI:IsFractionRing (RatFunc C)[X] (k74 C):=by
  let e:RatFunc (RatFunc C) ≃ₐ[(RatFunc C)[X]] k74 C:=
   { toRingEquiv:=(k74.k8k C).symm.toRingEquiv
     commutes':=fun _=>rfl }
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (RatFunc C)[X]) e
 exact lbZ (C:=C) (A:=(RatFunc C)[X]) (L:=k74 C) Dpoly
noncomputable def lbw(C:Type*)[Field C]:Derivation C (k74 C) (k74 C):=
 (lbs C (lcw (lbt C))).1
noncomputable def lbC(C:Type*)[Field C]:Derivation C (k74 C) (k74 C):=
 (lbs C (lcA (C:=C) (A:=RatFunc C))).1
lemma lbx(C:Type*)[Field C]:lbw C (k74.X0 C)=1:=by
 have h1:k74.X0 C=(k74.k8k C).symm
   (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Polynomial.C (RatFunc.X:RatFunc C))):=rfl
 rw[h1]
 unfold lbw
 rw[(lbs C (lcw (lbt C))).2,lcx,lbu,
  map_one,map_one,map_one]
lemma lby(C:Type*)[Field C]:lbw C (k74.z0 C)=0:=by
 have h1:k74.z0 C=(k74.k8k C).symm
   (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) Polynomial.X):=rfl
 rw[h1]
 unfold lbw
 rw[(lbs C (lcw (lbt C))).2,lcy,map_zero,map_zero]
lemma lbD(C:Type*)[Field C]:lbC C (k74.X0 C)=0:=by
 have h1:k74.X0 C=(k74.k8k C).symm
   (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) (Polynomial.C (RatFunc.X:RatFunc C))):=rfl
 rw[h1]
 unfold lbC
 rw[(lbs C (lcA (C:=C) (A:=RatFunc C))).2]
 change (k74.k8k C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C))
  (Polynomial.C (RatFunc.X:RatFunc C)).derivative)=0
 rw[Polynomial.derivative_C,map_zero,map_zero]
lemma lbE(C:Type*)[Field C]:lbC C (k74.z0 C)=1:=by
 have h1:k74.z0 C=(k74.k8k C).symm
   (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C)) Polynomial.X):=rfl
 rw[h1]
 unfold lbC
 rw[(lbs C (lcA (C:=C) (A:=RatFunc C))).2]
 change (k74.k8k C).symm (algebraMap (RatFunc C)[X] (RatFunc (RatFunc C))
  (Polynomial.X:(RatFunc C)[X]).derivative)=1
 rw[Polynomial.derivative_X,map_one,map_one]
theorem lbK{C E L:Type*} [Field C][Field E][Field L]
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
 have hchain:=lbH (0:Derivation C E E) Ddiff (fun e=>by simp[hdiffE e])
  (minpoly E x) x
 have hzero_coeff:lcw (0:Derivation C E E) (minpoly E x)=0:=by
  ext i;rw[lbq];simp
 rw[h0,hzero_coeff,map_zero,zero_add] at hchain
 have hdx:Ddiff x=0:=(mul_eq_zero.mp hchain.symm).resolve_left hderiv_ne
 exact sub_eq_zero.mp hdx
noncomputable def lbV{C E L:Type*} [Field C][Field E][Field L]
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
 let dα:L:= - Polynomial.aeval α (lcw D p)/Polynomial.aeval α p.derivative
 let Dpoly:E[X]→ L:=fun g=>
  Polynomial.aeval α (lcw D g)+Polynomial.aeval α g.derivative*dα
 have hDpoly_p:Dpoly p=0:=by
  dsimp only[Dpoly,dα]
  rw[mul_div_cancel₀ _ hp_deriv]
  ring
 have hDpoly_leibniz:∀f g:E[X],
   Dpoly (f*g)=Polynomial.aeval α f*Dpoly g+Polynomial.aeval α g*Dpoly f:=by
  intro f g
  dsimp only[Dpoly]
  rw[(lcw D).leibniz,Polynomial.derivative_mul]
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
     rw[(lcw D).map_smul,hder_smul,hsm_aeval,hsm_aeval,smul_add,smul_mul_assoc]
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
   rw[lcx,Polynomial.aeval_C,Polynomial.derivative_C,map_zero,zero_mul,add_zero]⟩
noncomputable def lbU{C E L:Type*} [Field C][Field E][Field L]
  [Algebra C E][Algebra C L][Algebra E L][IsScalarTower C E L]
  [FiniteDimensional E L][Algebra.IsSeparable E L]
  (D:Derivation C E E):Derivation C L L:=
 (lbV (L:=L) D).1
lemma lbW{C E L:Type*} [Field C][Field E][Field L]
  [Algebra C E][Algebra C L][Algebra E L][IsScalarTower C E L]
  [FiniteDimensional E L][Algebra.IsSeparable E L]
  (D:Derivation C E E)(e:E):
  lbU (L:=L) D (algebraMap E L e)=algebraMap E L (D e):=
 (lbV (L:=L) D).2 e
theorem lbI{C L:Type*} [Field C][Field L]
  [Algebra C L][Algebra (RatFunc C) L][IsScalarTower C (RatFunc C) L]
  [FiniteDimensional (RatFunc C) L][Algebra.IsSeparable (RatFunc C) L]
  (D:Derivation C L L):
  D=D (algebraMap (RatFunc C) L RatFunc.X)•lbU (L:=L) (lbt C):=by
 let dt:Derivation C L L:=lbU (L:=L) (lbt C)
 let c:L:=D (algebraMap (RatFunc C) L RatFunc.X)
 apply lbK (E:=RatFunc C)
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
    rw[lbW,lbu,map_one]
   rw[hdtX,mul_one]
 intro r
 obtain⟨p,q,_,rfl⟩:=IsFractionRing.div_surjective (A:=C[X]) r
 rw[map_div₀,D.leibniz_div,(c•dt).leibniz_div,hpoly p,hpoly q]
noncomputable def lbv(C K:Type*)[Field C][Field K][Algebra C K]
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]:
  Derivation C K K:=
 lbU (C:=C) (E:=k74 C) (L:=K) (lbw C)
noncomputable def lbB(C K:Type*)[Field C][Field K][Algebra C K]
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]:
  Derivation C K K:=
 lbU (C:=C) (E:=k74 C) (L:=K) (lbC C)
noncomputable def jac{C K:Type*} [Field C][Field K][Algebra C K]
  [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
  [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
  (u v:K):K:=
 lbv C K u*lbB C K v-lbB C K u*lbv C K v
section JacIdentities
variable{C K:Type*} [Field C][Field K][Algebra C K]
variable[Algebra (k74 C) K][IsScalarTower C (k74 C) K]
variable[FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
lemma lbz:lbv C K (algebraMap (k74 C) K (k74.X0 C))=1:=by
 unfold lbv;rw[lbW,lbx,map_one]
lemma lbA:lbv C K (algebraMap (k74 C) K (k74.z0 C))=0:=by
 unfold lbv;rw[lbW,lby,map_zero]
lemma lbF:lbB C K (algebraMap (k74 C) K (k74.X0 C))=0:=by
 unfold lbB;rw[lbW,lbD,map_zero]
lemma lbG:lbB C K (algebraMap (k74 C) K (k74.z0 C))=1:=by
 unfold lbB;rw[lbW,lbE,map_one]
lemma lce(u:K):jac (C:=C) u u=0:=by unfold jac;ring
lemma lb4(u v₁ v₂:K):jac (C:=C) u (v₁+v₂)=jac (C:=C) u v₁+jac (C:=C) u v₂:=by
 unfold jac;simp only[map_add];ring
lemma lcg(u v₁ v₂:K):jac (C:=C) u (v₁-v₂)=jac (C:=C) u v₁-jac (C:=C) u v₂:=by
 unfold jac;simp only[map_sub];ring
lemma lcf(c:C)(u v:K):jac (C:=C) u (c•v)=c•jac (C:=C) u v:=by
 unfold jac;rw[(lbv C K).map_smul,(lbB C K).map_smul];simp only[Algebra.smul_def];ring
lemma lb6(u:K)(c:C):jac (C:=C) u (algebraMap C K c)=0:=by
 unfold jac;simp
lemma lcb(a b v:K):
  jac (C:=C) (a*b) v=a*jac (C:=C) b v+b*jac (C:=C) a v:=by
 unfold jac;simp only[Derivation.leibniz,smul_eq_mul];ring
lemma lcc(u a b:K):
  jac (C:=C) u (a*b)=a*jac (C:=C) u b+b*jac (C:=C) u a:=by
 unfold jac;simp only[Derivation.leibniz,smul_eq_mul];ring
lemma lb7(a₁ b₁ a₂ b₂:K)(hb₁:b₁≠0)(hb₂:b₂≠0):
  b₁^2*b₂^2*jac (C:=C) (a₁/b₁) (a₂/b₂) =
   b₁*b₂*jac (C:=C) a₁ a₂-b₁*a₂*jac (C:=C) a₁ b₂ -
   a₁*b₂*jac (C:=C) b₁ a₂+a₁*a₂*jac (C:=C) b₁ b₂:=by
 unfold jac
 simp only[Derivation.leibniz_div,smul_eq_mul]
 field_simp [hb₁,hb₂]
 ring
lemma lb5(u v:K)(hv:v≠0):
  jac (C:=C) v (u/v)= - jac (C:=C) u v/v:=by
 unfold jac
 simp only[Derivation.leibniz_div,smul_eq_mul]
 field_simp [hv]
 ring
lemma lb3:
  jac (C:=C) (algebraMap (k74 C) K (k74.X0 C))
   (algebraMap (k74 C) K (k74.z0 C))=1:=by
 unfold jac;rw[lbz,lbG,lbF,lbA];ring
lemma lca:
  jac (C:=C) (algebraMap (k74 C) K (k74.X0 C))⁻¹
   (algebraMap (k74 C) K (k74.z0 C)) =
   - (algebraMap (k74 C) K (k74.X0 C))⁻¹^2:=by
 unfold jac
 rw[Derivation.leibniz_inv,Derivation.leibniz_inv,lbz,lbF,lbG,lbA]
 simp only[smul_eq_mul];ring
lemma lb2:
  jac (C:=C) (algebraMap (k74 C) K (k74.X0 C))
   (algebraMap (k74 C) K (k74.z0 C))⁻¹ =
   - (algebraMap (k74 C) K (k74.z0 C))⁻¹^2:=by
 unfold jac
 rw[Derivation.leibniz_inv,Derivation.leibniz_inv,lbz,lbF,lbG,lbA]
 simp only[smul_eq_mul];ring
lemma lb9:
  jac (C:=C) (algebraMap (k74 C) K (k74.X0 C))⁻¹
   (algebraMap (k74 C) K (k74.z0 C))⁻¹ =
   (algebraMap (k74 C) K (k74.X0 C))⁻¹^2 *
    (algebraMap (k74 C) K (k74.z0 C))⁻¹^2:=by
 unfold jac
 rw[Derivation.leibniz_inv,Derivation.leibniz_inv,Derivation.leibniz_inv,Derivation.leibniz_inv,
  lbz,lbF,lbG,lbA]
 simp only[smul_eq_mul];ring
end JacIdentities
end FieldDerivations
section OrdValHelpers
variable{C K:Type*} [Field C][Field K][Algebra C K]
lemma lcq(S:k6J C K)(D:S.toProjModel.gfg):
  S.k7P D 1=0:=k66 D.1
lemma lco(S:k6J C K)(D:S.toProjModel.gfg)
  {f g:K}(hf:f≠0)(hg:g≠0):
  S.k7P D (f*g)=S.k7P D f+S.k7P D g:=k63 D.1 hf hg
lemma lcj(S:k6J C K)(D:S.toProjModel.gfg)
  {f:K}(_:f≠0):
  S.k7P D f⁻¹= - S.k7P D f:=k62 D.1 f
lemma lci(S:k6J C K)(D:S.toProjModel.gfg)
  {f g:K}(hf:f≠0)(hg:g≠0):
  S.k7P D (f/g)=S.k7P D f-S.k7P D g:=k6Z D.1 hf hg
lemma lcr(S:k6J C K)(D:S.toProjModel.gfg)
  {f:K}(hf:f≠0):∀n:ℕ,S.k7P D (f^n)=(n:ℤ)*S.k7P D f
 | 0=>by simp[lcq]
 | n+1=>by
   rw[pow_succ,lco S D (pow_ne_zero n hf) hf,lcr S D hf n,Nat.cast_add,Nat.cast_one]
   ring
lemma lcp(S:k6J C K)(D:S.toProjModel.gfg)(f:K):
  S.k7P D (-f)=S.k7P D f:=by
 by_cases hf:f=0
 · subst hf;simp
 · have hm1:(-1:K)≠0:=neg_ne_zero.mpr one_ne_zero
   have h1:S.k7P D (-1)=0:=by
    have hsq:(-1:K)*(-1)=1:=by ring
    have h:=lco S D hm1 hm1
    rw[hsq,lcq] at h
    omega
   rw[show -f=(-1)*f by ring,lco S D hm1 hf,h1,zero_add]
lemma lbS(A:Subalgebra C K)[Algebra.FiniteType C A][IsFractionRing A K]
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
lemma lch{A:Subalgebra C K}{p:Ideal A} [p.IsPrime]
  {D:Derivation C K K}{s:A}(hA:∀a:A,s.1*D a.1∈A)
  {x:K}(hx:x∈k7A A p):
  s.1*D x∈k7A A p:=by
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
noncomputable def lbN{R:Type*} [CommRing R][Algebra C R]
  (F:C[X][X])(u v:R):R:=
 Polynomial.eval₂ (Polynomial.aeval u).toRingHom v F
lemma lbO{R:Type*} [CommRing R][Algebra C R](F G:C[X][X])(u v:R):
  lbN (C:=C) (F+G) u v=lbN (C:=C) F u v+lbN (C:=C) G u v:=by
 unfold lbN;exact Polynomial.eval₂_add _ _
lemma lbR{R:Type*} [CommRing R][Algebra C R](i j:ℕ)(c:C)(u v:R):
  lbN (C:=C) (Polynomial.monomial j (Polynomial.monomial i c)) u v =
   algebraMap C R c*u^i*v^j:=by
 unfold lbN
 rw[Polynomial.eval₂_monomial]
 change Polynomial.aeval u (Polynomial.monomial i c)*v^j=_
 rw[Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
lemma lbT[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E){u v:P.1}
  (hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1)):
  ∀(n:ℕ) (x:P.1), ∃F:C[X][X],x-lbN (C:=C) F u v∈maximalIdeal P.1^n:=by
 classical
 intro n
 induction n with
 | zero=>
  intro x;exact⟨0,by simp[lbN]⟩
 | succ n ih=>
  intro x
  obtain⟨F,hF⟩:=ih x
  set r:P.1:=x-lbN (C:=C) F u v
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
    ∃G:C[X][X],z-lbN (C:=C) G u v∈maximalIdeal P.1^(n+1):=by
   intro z hz
   refine Submodule.span_induction ?_ ⟨0,by simp[lbN]⟩ ?_ ?_ hz
   · intro y hy
     rw[Finset.mem_coe,Finset.mem_image] at hy
     rcases hy with ⟨i,_,rfl⟩
     refine⟨Polynomial.monomial (n-i) (Polynomial.monomial i (1:C)), ?_⟩
     rw[lbR,map_one,one_mul,sub_self]
     exact Ideal.zero_mem _
   · rintro z₁ z₂ _ _ ⟨G₁,hG₁⟩ ⟨G₂,hG₂⟩
     refine⟨G₁+G₂, ?_⟩
     rw[lbO,show z₁+z₂-(lbN (C:=C) G₁ u v+lbN (C:=C) G₂ u v) =
      (z₁-lbN (C:=C) G₁ u v)+(z₂-lbN (C:=C) G₂ u v) by ring]
     exact Ideal.add_mem _ hG₁ hG₂
   · rintro c z₁ hz₁ ⟨G₁,hG₁⟩
     let c₀:C:=P.ev c
     have hc_m:c-algebraMap C P.1 c₀∈maximalIdeal P.1:=
      (ProjModel.k6E.k7c P _).mp (by simp[c₀,map_sub,P.ev.commutes])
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
     have hev_smul:lbN (C:=C) (Polynomial.C (Polynomial.C c₀)*G₁) u v =
       algebraMap C P.1 c₀*lbN (C:=C) G₁ u v:=by
      unfold lbN
      rw[Polynomial.eval₂_mul,Polynomial.eval₂_C]
      simp
     rw[smul_eq_mul,hev_smul]
     have hdecomp:c*z₁-algebraMap C P.1 c₀*lbN (C:=C) G₁ u v =
       (c-algebraMap C P.1 c₀)*z₁+algebraMap C P.1 c₀*(z₁-lbN (C:=C) G₁ u v):=by ring
     rw[hdecomp]
     refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hG₁)
     have hmul:=Ideal.mul_mem_mul hc_m hz₁_m
     rwa[pow_succ']
  obtain⟨G,hG⟩:=hstep r hr_span
  refine⟨F+G, ?_⟩
  rw[lbO,show x-(lbN (C:=C) F u v+lbN (C:=C) G u v) =
   r-lbN (C:=C) G u v by dsimp only[r];ring]
  exact hG
noncomputable def lbP{R:Type*} [CommRing R][Algebra C R]
  (F:C[X][X])(u v:R):R:=
 lbN (C:=C) (lcw (lcA (C:=C) (A:=C)) F) u v
noncomputable def lbQ{R:Type*} [CommRing R][Algebra C R]
  (F:C[X][X])(u v:R):R:=
 lbN (C:=C) F.derivative u v
lemma lbJ{R:Type*} [CommRing R][Algebra C R]
  (D:Derivation C R R)(F:C[X][X])(u v:R):
  D (lbN (C:=C) F u v)=lbP (C:=C) F u v*D u+lbQ (C:=C) F u v*D v:=by
 induction F using Polynomial.induction_on' with
 | add F₁ F₂ h₁ h₂=>
  rw[lbO,map_add,h₁,h₂]
  unfold lbP lbQ
  rw[map_add,Polynomial.derivative_add,lbO,lbO]
  ring
 | monomial j p=>
  unfold lbP lbQ
  have hcoeff:lcw (lcA (C:=C) (A:=C)) (Polynomial.monomial j p) =
    Polynomial.monomial j p.derivative:=by
   ext k
   rw[lbq,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
   by_cases h:j=k
   · subst h;simp[lcA]
   · simp[h]
  rw[hcoeff,Polynomial.derivative_monomial]
  unfold lbN
  rw[Polynomial.eval₂_monomial,Polynomial.eval₂_monomial,Polynomial.eval₂_monomial]
  simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe]
  rw[D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
  have hDp:D (Polynomial.aeval u p)=Polynomial.aeval u p.derivative*D u:=by
   have h:=lbH (0:Derivation C C C) D (fun c=>by simp) p u
   have h0:lcw (0:Derivation C C C) p=0:=by
    ext k;rw[lbq];simp
   rw[h0,map_zero,zero_add] at h
   exact h
  rw[hDp]
  cases j with
  | zero=>simp
  | succ k=>
   simp only[Nat.add_sub_cancel,map_mul,map_natCast]
   ring
lemma lbL{R:Type*} [CommRing R][Algebra C R]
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
variable[Algebra (k74 C) K][IsScalarTower C (k74 C) K]
variable[FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
theorem lcd[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E){u v:P.1}
  (hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1)):
  jac (C:=C) u.1 v.1≠0 ∧
   ∀x y:P.1,jac (C:=C) x.1 y.1/jac (C:=C) u.1 v.1∈P.1:=by
 obtain⟨j,mj,hmj,hPj⟩:=P.2
 have:mj.IsPrime:=hmj.isPrime
 have:Algebra.FiniteType C (S.k6K j):=S.k6L j
 have:IsFractionRing (S.k6K j) K:=S.k6M j
 obtain⟨s,hs0,hsX,hsZ⟩:=lbS (S.k6K j) (lbv C K) (lbB C K)
 have hAj_le_P:S.k6K j≤P.1:=
  hPj.symm ▸ @k7z C K _ _ _ (S.k6K j) mj hmj.isPrime
 have hs_ne0:s.1≠0:=fun h0=>hs0 (Subtype.ext h0)
 have hP_derX:∀x:P.1,s.1*lbv C K x.1∈P.1:=fun x=>by
  have hx:x.1∈k7A (S.k6K j) mj:=(SetLike.ext_iff.mp hPj x.1).mp x.2
  exact(SetLike.ext_iff.mp hPj _).mpr (lch (p:=mj) (D:=lbv C K) hsX hx)
 have hP_derZ:∀x:P.1,s.1*lbB C K x.1∈P.1:=fun x=>by
  have hx:x.1∈k7A (S.k6K j) mj:=(SetLike.ext_iff.mp hPj x.1).mp x.2
  exact(SetLike.ext_iff.mp hPj _).mpr (lch (p:=mj) (D:=lbB C K) hsZ hx)
 let D₁:Derivation C P.1 P.1:=
  { toFun:=fun x=>⟨s.1*lbv C K x.1,hP_derX x⟩
    map_add':=fun x y=>Subtype.ext (by
     change s.1*lbv C K (x.1+y.1)=s.1*lbv C K x.1+s.1*lbv C K y.1
     rw[map_add,mul_add])
    map_smul':=fun c x=>Subtype.ext (by
     change s.1*lbv C K (c•x.1)=c•(s.1*lbv C K x.1)
     rw[(lbv C K).map_smul,Algebra.smul_def,Algebra.smul_def];ring)
    map_one_eq_zero':=Subtype.ext (by change s.1*lbv C K 1=0;simp)
    leibniz':=fun x y=>Subtype.ext (by
     change s.1*lbv C K (x.1*y.1)=x.1*(s.1*lbv C K y.1)+y.1*(s.1*lbv C K x.1)
     rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring) }
 let D₂:Derivation C P.1 P.1:=
  { toFun:=fun x=>⟨s.1*lbB C K x.1,hP_derZ x⟩
    map_add':=fun x y=>Subtype.ext (by
     change s.1*lbB C K (x.1+y.1)=s.1*lbB C K x.1+s.1*lbB C K y.1
     rw[map_add,mul_add])
    map_smul':=fun c x=>Subtype.ext (by
     change s.1*lbB C K (c•x.1)=c•(s.1*lbB C K x.1)
     rw[(lbB C K).map_smul,Algebra.smul_def,Algebra.smul_def];ring)
    map_one_eq_zero':=Subtype.ext (by change s.1*lbB C K 1=0;simp)
    leibniz':=fun x y=>Subtype.ext (by
     change s.1*lbB C K (x.1*y.1)=x.1*(s.1*lbB C K y.1)+y.1*(s.1*lbB C K x.1)
     rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul];ring) }
 let J:P.1→ P.1→ P.1:=fun x y=>D₁ x*D₂ y-D₂ x*D₁ y
 have hJ_val:∀x y:P.1,(J x y).1=s.1^2*jac (C:=C) x.1 y.1:=fun x y=>by
  change (s.1*lbv C K x.1)*(s.1*lbB C K y.1) -
   (s.1*lbB C K x.1)*(s.1*lbv C K y.1)=_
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
  obtain⟨F,hF⟩:=lbT S P hmax (n+1) x
  obtain⟨G,hG⟩:=lbT S P hmax (n+1) y
  set r₁:P.1:=x-lbN (C:=C) F u v
  set r₂:P.1:=y-lbN (C:=C) G u v
  have hx_eq:x=lbN (C:=C) F u v+r₁:=by dsimp only[r₁];ring
  have hy_eq:y=lbN (C:=C) G u v+r₂:=by dsimp only[r₂];ring
  have hDr₁1:D₁ r₁∈maximalIdeal P.1^n:=lbL D₁ (maximalIdeal P.1) n hF
  have hDr₁2:D₂ r₁∈maximalIdeal P.1^n:=lbL D₂ (maximalIdeal P.1) n hF
  have hDr₂1:D₁ r₂∈maximalIdeal P.1^n:=lbL D₁ (maximalIdeal P.1) n hG
  have hDr₂2:D₂ r₂∈maximalIdeal P.1^n:=lbL D₂ (maximalIdeal P.1) n hG
  have hJ_poly:J (lbN (C:=C) F u v) (lbN (C:=C) G u v) =
    (lbP (C:=C) F u v*lbQ (C:=C) G u v -
     lbQ (C:=C) F u v*lbP (C:=C) G u v)*J u v:=by
   dsimp only[J]
   rw[lbJ D₁ F u v,lbJ D₂ F u v,
    lbJ D₁ G u v,lbJ D₂ G u v]
   ring
  have hJ_diff:J x y-J (lbN (C:=C) F u v) (lbN (C:=C) G u v)∈maximalIdeal P.1^n:=by
   have hsplit:J x y-J (lbN (C:=C) F u v) (lbN (C:=C) G u v) =
     (D₁ r₁*D₂ y-D₂ r₁*D₁ y) +
     (D₁ (lbN (C:=C) F u v)*D₂ r₂-D₂ (lbN (C:=C) F u v)*D₁ r₂):=by
    dsimp only[J]
    rw[hx_eq,hy_eq,map_add,map_add,map_add,map_add]
    ring
   rw[hsplit]
   refine Ideal.add_mem _
    (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hDr₁1) (Ideal.mul_mem_right _ _ hDr₁2))
    (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hDr₂2) (Ideal.mul_mem_left _ _ hDr₂1))
  set d:P.1:=J x y-J (lbN (C:=C) F u v) (lbN (C:=C) G u v)
  have hmk_eq:Ideal.Quotient.mk I (J x y)=d•Ideal.Quotient.mk I (1:P.1):=by
   have hI_mem:J (lbN (C:=C) F u v) (lbN (C:=C) G u v)∈I:=by
    rw[hJ_poly];exact Ideal.mul_mem_left I _ (Ideal.subset_span rfl)
   have h0:Ideal.Quotient.mk I (J (lbN (C:=C) F u v) (lbN (C:=C) G u v))=0:=
    Ideal.Quotient.eq_zero_iff_mem.mpr hI_mem
   have h1:J x y=d+J (lbN (C:=C) F u v) (lbN (C:=C) G u v):=by dsimp only[d];ring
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
  obtain⟨a₁,b₁,hb₁',hX0⟩:=IsFractionRing.div_surjective (A:=P.1) (algebraMap (k74 C) K (k74.X0 C))
  obtain⟨a₂,b₂,hb₂',hz0⟩:=IsFractionRing.div_surjective (A:=P.1) (algebraMap (k74 C) K (k74.z0 C))
  have hb₁0:b₁.1≠0:=fun h=>nonZeroDivisors.ne_zero hb₁' (Subtype.ext h)
  have hb₂0:b₂.1≠0:=fun h=>nonZeroDivisors.ne_zero hb₂' (Subtype.ext h)
  have h1:=lb7 (C:=C) a₁.1 b₁.1 a₂.1 b₂.1 hb₁0 hb₂0
  have hX0':a₁.1/b₁.1=algebraMap (k74 C) K (k74.X0 C):=hX0
  have hz0':a₂.1/b₂.1=algebraMap (k74 C) K (k74.z0 C):=hz0
  rw[hX0',hz0',lb3,mul_one,hJ0 a₁ a₂,hJ0 a₁ b₂,hJ0 b₁ a₂,hJ0 b₁ b₂] at h1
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
theorem lb8[IsAlgClosed C](S:k6J C K)
  {P:S.toProjModel.k6E}{D:S.toProjModel.gfg}(hPD:P.k7O D)
  {u v:P.1}(hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1))
  (x y:D.1):
  jac (C:=C) x.1 y.1/jac (C:=C) u.1 v.1∈D.1:=by
 have⟨hjac_ne0,hP_mem⟩:=lcd S P hmax
 obtain⟨j,mj,hmj,hPj⟩:=P.2
 have hAj_le_P:S.k6K j≤P.1:=
  hPj.symm ▸ @k7z C K _ _ _ (S.k6K j) mj hmj.isPrime
 have hAj_le_D:S.k6K j≤D.1:=hAj_le_P.trans hPD
 obtain⟨hp,_,_,hD_loc⟩:=D.k7a j hAj_le_D
 set p:=(maximalIdeal D.1).comap (Subalgebra.inclusion hAj_le_D).toRingHom
 have:p.IsPrime:=hp
 have hx_loc:x.1∈k7A (S.k6K j) p:=hD_loc ▸ x.2
 have hy_loc:y.1∈k7A (S.k6K j) p:=hD_loc ▸ y.2
 obtain⟨a₁,b₁,hb₁,hx_eq⟩:=hx_loc
 obtain⟨a₂,b₂,hb₂,hy_eq⟩:=hy_loc
 have hb₁0:b₁.1≠0:=fun h0=>hb₁ (by have:b₁=0:=Subtype.ext h0;rw[this];exact p.zero_mem)
 have hb₂0:b₂.1≠0:=fun h0=>hb₂ (by have:b₂=0:=Subtype.ext h0;rw[this];exact p.zero_mem)
 have hb₁_inv:b₁.1⁻¹∈D.1:=hD_loc.symm ▸ ⟨1,b₁,hb₁,by simp[one_div]⟩
 have hb₂_inv:b₂.1⁻¹∈D.1:=hD_loc.symm ▸ ⟨1,b₂,hb₂,by simp[one_div]⟩
 have hquot:=lb7 (C:=C) a₁.1 b₁.1 a₂.1 b₂.1 hb₁0 hb₂0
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
theorem lcl[IsAlgClosed C](S:k6J C K)
  {P:S.toProjModel.k6E}{D:S.toProjModel.gfg}(hPD:P.k7O D)
  {u v:P.1}(hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1))
  {x y:D.1}(hxy:jac (C:=C) x.1 y.1≠0):
  S.k7P D (jac (C:=C) u.1 v.1)≤S.k7P D (jac (C:=C) x.1 y.1):=by
 have hjac_ne0:=(lcd S P hmax).1
 have hmem:=lb8 S hPD hmax x y
 have hnn:0≤S.k7P D (jac (C:=C) x.1 y.1/jac (C:=C) u.1 v.1):=
  (k64 D.1 (div_ne_zero hxy hjac_ne0)).mpr hmem
 rw[lci S D hxy hjac_ne0] at hnn
 omega
theorem lck[IsAlgClosed C](S:k6J C K)
  {D:S.toProjModel.gfg}
  {P₁ P₂:S.toProjModel.k6E}(hP₁:P₁.k7O D)(hP₂:P₂.k7O D)
  {u₁ v₁:P₁.1}(hmax₁:maximalIdeal P₁.1=Ideal.span ({u₁,v₁}:Set P₁.1))
  {u₂ v₂:P₂.1}(hmax₂:maximalIdeal P₂.1=Ideal.span ({u₂,v₂}:Set P₂.1)):
  S.k7P D (jac (C:=C) u₁.1 v₁.1)=S.k7P D (jac (C:=C) u₂.1 v₂.1):=by
 have h1:=(lcd S P₁ hmax₁).1
 have h2:=(lcd S P₂ hmax₂).1
 exact le_antisymm
  (lcl S hP₁ hmax₁ (x:=⟨u₂.1,hP₂ u₂.2⟩) (y:=⟨v₂.1,hP₂ v₂.2⟩) h2)
  (lcl S hP₂ hmax₂ (x:=⟨u₁.1,hP₁ u₁.2⟩) (y:=⟨v₁.1,hP₁ v₁.2⟩) h1)
noncomputable def lbj[IsAlgClosed C](S:k6J C K)
  (D:S.toProjModel.gfg):ℤ:=
 - S.k7P D (jac (C:=C)
   (k4s.k4w (R:=D.k7e.choose.1)).choose.1
   (k4s.k4w (R:=D.k7e.choose.1)).choose_spec.choose.1)
lemma lbm[IsAlgClosed C](S:k6J C K)
  {P:S.toProjModel.k6E}{D:S.toProjModel.gfg}(hPD:P.k7O D)
  {u v:P.1}(hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1)):
  lbj S D= - S.k7P D (jac (C:=C) u.1 v.1):=by
 unfold lbj
 have hP0:=D.k7e.choose_spec
 have hmax0:=
  (k4s.k4w (R:=D.k7e.choose.1)).choose_spec.choose_spec.2.1
 rw[lck S hP0 hPD hmax0 hmax]
lemma lbk[IsAlgClosed C]{S₁ S₂:k6J C K}
  {D₁:S₁.toProjModel.gfg}{D₂:S₂.toProjModel.gfg}
  (hD:D₁.1=D₂.1):
  lbj S₁ D₁=lbj S₂ D₂:=by
 obtain⟨P₁,hP₁⟩:=D₁.k7e
 obtain⟨P₂,hP₂⟩:=D₂.k7e
 obtain⟨u₁,v₁,_,hmax₁,_,_⟩:=k4s.k4w (R:=P₁.1)
 obtain⟨u₂,v₂,_,hmax₂,_,_⟩:=k4s.k4w (R:=P₂.1)
 rw[lbm S₁ hP₁ hmax₁,
  lbm S₂ hP₂ hmax₂]
 have h1:=(lcd S₁ P₁ hmax₁).1
 have h2:=(lcd S₂ P₂ hmax₂).1
 have hle1:S₁.k7P D₁ (jac (C:=C) u₁.1 v₁.1)≤S₁.k7P D₁ (jac (C:=C) u₂.1 v₂.1):=
  lcl S₁ hP₁ hmax₁ (x:=⟨u₂.1,hD.symm ▸ hP₂ u₂.2⟩) (y:=⟨v₂.1,hD.symm ▸ hP₂ v₂.2⟩) h2
 have hle2:S₂.k7P D₂ (jac (C:=C) u₂.1 v₂.1)≤S₂.k7P D₂ (jac (C:=C) u₁.1 v₁.1):=
  lcl S₂ hP₂ hmax₂ (x:=⟨u₁.1,hD ▸ hP₁ u₁.2⟩) (y:=⟨v₁.1,hD ▸ hP₁ v₁.2⟩) h1
 have h1eq:S₁.k7P D₁ (jac (C:=C) u₁.1 v₁.1)=S₂.k7P D₂ (jac (C:=C) u₁.1 v₁.1):=
  laW hD _
 have h2eq:S₁.k7P D₁ (jac (C:=C) u₂.1 v₂.1)=S₂.k7P D₂ (jac (C:=C) u₂.1 v₂.1):=
  laW hD _
 omega
lemma lbX[IsAlgClosed C](S:k6J C K):
  { D:S.toProjModel.gfg | lbj S D≠0 }.Finite:=by
 classical
 have hchart:∀j:Fin (S.k7N+1),
   ∃F:Finset S.toProjModel.gfg,
    ∀D:S.toProjModel.gfg,S.k6K j≤D.1→D∉F→lbj S D=0:=by
  intro j
  have:Algebra.FiniteType C (S.k6K j):=S.k6L j
  have:IsFractionRing (S.k6K j) K:=S.k6M j
  obtain⟨s,hs0,hsX,hsZ⟩:=lbS (S.k6K j) (lbv C K) (lbB C K)
  obtain⟨a₁,b₁,hb₁',hX0⟩:=IsFractionRing.div_surjective (A:=S.k6K j)
   (algebraMap (k74 C) K (k74.X0 C))
  obtain⟨a₂,b₂,hb₂',hz0⟩:=IsFractionRing.div_surjective (A:=S.k6K j)
   (algebraMap (k74 C) K (k74.z0 C))
  have hs_ne0:s.1≠0:=fun h=>hs0 (Subtype.ext h)
  have hb₁_ne0:b₁.1≠0:=fun h=>nonZeroDivisors.ne_zero hb₁' (Subtype.ext h)
  have hb₂_ne0:b₂.1≠0:=fun h=>nonZeroDivisors.ne_zero hb₂' (Subtype.ext h)
  refine⟨(S.k3D s.1).support ∪ (S.k3D b₁.1).support ∪ (S.k3D b₂.1).support, ?_⟩
  intro D hAj_le_D hnotF
  have hs_ord:S.k7P D s.1=0:=by
   by_contra hne
   exact hnotF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finsupp.mem_support_iff.mpr (by rw[S.k3E hs_ne0];exact hne))))
  have hb₁_ord:S.k7P D b₁.1=0:=by
   by_contra hne
   exact hnotF (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finsupp.mem_support_iff.mpr (by rw[S.k3E hb₁_ne0];exact hne))))
  have hb₂_ord:S.k7P D b₂.1=0:=by
   by_contra hne
   exact hnotF (Finset.mem_union_right _
    (Finsupp.mem_support_iff.mpr (by rw[S.k3E hb₂_ne0];exact hne)))
  obtain⟨hp,_,_,hD_loc⟩:=D.k7a j hAj_le_D
  set p:=(maximalIdeal D.1).comap (Subalgebra.inclusion hAj_le_D).toRingHom
  obtain⟨m,hm,hpm⟩:=Ideal.exists_le_maximal p hp.ne_top
  have:m.IsPrime:=hm.isPrime
  let P:S.toProjModel.k6E:=⟨k7A (S.k6K j) m,j,m,hm,rfl⟩
  have:k4s P.1:=S.k71 P
  have hPD:P.k7O D:=by
   change k7A (S.k6K j) m≤D.1
   rw[hD_loc]
   rintro x ⟨a,t,ht,rfl⟩
   exact⟨a,t,fun htp=>ht (hpm htp),rfl⟩
  obtain⟨u,v,_,hmax,_,_⟩:=k4s.k4w (R:=P.1)
  rw[lbm S hPD hmax]
  have hX0_in:algebraMap (k74 C) K (k74.X0 C)∈D.1:=by
   have hX0_ne:algebraMap (k74 C) K (k74.X0 C)≠0:=
    (map_ne_zero_iff _ (algebraMap (k74 C) K).injective).mpr (k74.k78 C)
   have ha₁_ne:a₁.1≠0:=fun h0=>hX0_ne (by rw[←hX0];change a₁.1/b₁.1=0;rw[h0,zero_div])
   refine(k64 D.1 hX0_ne).mp ?_
   rw[←hX0];change 0≤S.k7P D (a₁.1/b₁.1)
   rw[lci S D ha₁_ne hb₁_ne0,hb₁_ord,sub_zero]
   exact(k64 D.1 ha₁_ne).mpr (hAj_le_D a₁.2)
  have hz0_in:algebraMap (k74 C) K (k74.z0 C)∈D.1:=by
   have hz0_ne:algebraMap (k74 C) K (k74.z0 C)≠0:=
    (map_ne_zero_iff _ (algebraMap (k74 C) K).injective).mpr (k74.k8S C)
   have ha₂_ne:a₂.1≠0:=fun h0=>hz0_ne (by rw[←hz0];change a₂.1/b₂.1=0;rw[h0,zero_div])
   refine(k64 D.1 hz0_ne).mp ?_
   rw[←hz0];change 0≤S.k7P D (a₂.1/b₂.1)
   rw[lci S D ha₂_ne hb₂_ne0,hb₂_ord,sub_zero]
   exact(k64 D.1 ha₂_ne).mpr (hAj_le_D a₂.2)
  have hle0:S.k7P D (jac (C:=C) u.1 v.1)≤0:=by
   have h:=lcl S hPD hmax (x:=⟨_,hX0_in⟩) (y:=⟨_,hz0_in⟩)
    (by rw[lb3];exact one_ne_zero)
   rw[lb3,lcq] at h
   exact h
  have hs2_jac_in:s.1^2*jac (C:=C) u.1 v.1∈D.1:=by
   have h1:s.1*lbv C K u.1∈P.1:=lch (p:=m) (D:=lbv C K) hsX u.2
   have h2:s.1*lbB C K v.1∈P.1:=lch (p:=m) (D:=lbB C K) hsZ v.2
   have h3:s.1*lbB C K u.1∈P.1:=lch (p:=m) (D:=lbB C K) hsZ u.2
   have h4:s.1*lbv C K v.1∈P.1:=lch (p:=m) (D:=lbv C K) hsX v.2
   have heq:s.1^2*jac (C:=C) u.1 v.1 =
     (s.1*lbv C K u.1)*(s.1*lbB C K v.1)-(s.1*lbB C K u.1)*(s.1*lbv C K v.1):=by
    unfold jac;ring
   rw[heq]
   exact hPD (P.1.sub_mem (P.1.mul_mem h1 h2) (P.1.mul_mem h3 h4))
  have hjac_ne0:=(lcd S P hmax).1
  have hge0:0≤S.k7P D (jac (C:=C) u.1 v.1):=by
   have h:=(k64 D.1 (mul_ne_zero (pow_ne_zero 2 hs_ne0) hjac_ne0)).mpr hs2_jac_in
   change 0≤S.k7P D (s.1^2*jac (C:=C) u.1 v.1) at h
   rw[lco S D (pow_ne_zero 2 hs_ne0) hjac_ne0,lcr S D hs_ne0 2,hs_ord] at h
   omega
  omega
 let F_all:Finset S.toProjModel.gfg:=Finset.univ.biUnion fun j=>(hchart j).choose
 refine F_all.finite_toSet.subset fun D hD=> ?_
 obtain⟨j,p,hp,_,_,hD_eq⟩:=D.2
 have hAj_le_D:S.k6K j≤D.1:=
  hD_eq.symm ▸ @k7z C K _ _ _ (S.k6K j) p hp
 by_contra hnot
 apply hD
 exact(hchart j).choose_spec D hAj_le_D fun hmem=>
  hnot (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hmem⟩))
noncomputable def k1G[IsAlgClosed C](S:k6J C K):S.Div:=
  open scoped Classical in
 Finsupp.onFinset (lbX S).toFinset (lbj S)
  (fun _ h=>(Set.Finite.mem_toFinset _).mpr h)
lemma lbo[IsAlgClosed C](S:k6J C K)
  {P:S.toProjModel.k6E}{D:S.toProjModel.gfg}(hPD:P.k7O D)
  {u v:P.1}(hmax:maximalIdeal P.1=Ideal.span ({u,v}:Set P.1)):
  k1G S D= - S.k7P D (jac (C:=C) u.1 v.1):=
 lbm S hPD hmax
end SurfaceJacobianCanonical
section PoleDivs
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K][Algebra (k74 C) K]
noncomputable def gf0(S:k6J C K):S.Div:=
 let f:K:=algebraMap (k74 C) K (k74.X0 C)
  open scoped Classical in
 Finsupp.onFinset (S.k3D f).support (fun D=>max 0 (- S.k7P D f))
  (fun D h=>by
   have hf0:f≠0:=(map_ne_zero_iff _ (algebraMap (k74 C) K).injective).mpr (k74.k78 C)
   rw[Finsupp.mem_support_iff,S.k3E hf0]
   intro h0;exact h (by simp[h0]))
noncomputable def gf1(S:k6J C K):S.Div:=
 let f:K:=algebraMap (k74 C) K (k74.z0 C)
  open scoped Classical in
 Finsupp.onFinset (S.k3D f).support (fun D=>max 0 (- S.k7P D f))
  (fun D h=>by
   have hf0:f≠0:=(map_ne_zero_iff _ (algebraMap (k74 C) K).injective).mpr (k74.k8S C)
   rw[Finsupp.mem_support_iff,S.k3E hf0]
   intro h0;exact h (by simp[h0]))
lemma lct(S:k6J C K)(D:S.toProjModel.gfg):
  gf0 S D=max 0 (- S.k7P D (algebraMap (k74 C) K (k74.X0 C))):=rfl
lemma lcv(S:k6J C K)(D:S.toProjModel.gfg):
  gf1 S D=max 0 (- S.k7P D (algebraMap (k74 C) K (k74.z0 C))):=rfl
lemma lcu(S:k6J C K):0≤gf0 S:=
 fun D=>by rw[Finsupp.zero_apply,lct];exact le_max_left 0 _
end PoleDivs
section SurfaceCanonicalTheorems
variable{C K:Type*} [Field C][Field K][Algebra C K]
variable[Algebra (k74 C) K][IsScalarTower C (k74 C) K]
variable[FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
theorem lbM[IsAlgClosed C](S:k6J C K):
  0≤k1G S+(2:ℤ)•gf0 S+(2:ℤ)•gf1 S:=by
 intro D
 rw[Finsupp.zero_apply,Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
  smul_eq_mul,smul_eq_mul,lct,lcv]
 obtain⟨P,hPD⟩:=D.k7e
 obtain⟨u,v,_,hmax,_,_⟩:=k4s.k4w (R:=P.1)
 rw[lbo S hPD hmax]
 let Xk:K:=algebraMap (k74 C) K (k74.X0 C)
 let zk:K:=algebraMap (k74 C) K (k74.z0 C)
 have hXk0:Xk≠0:=(map_ne_zero_iff _ (algebraMap (k74 C) K).injective).mpr (k74.k78 C)
 have hzk0:zk≠0:=(map_ne_zero_iff _ (algebraMap (k74 C) K).injective).mpr (k74.k8S C)
 by_cases hX:0≤S.k7P D Xk
 · have hX_in:Xk∈D.1:=(k64 D.1 hXk0).mp hX
   by_cases hz:0≤S.k7P D zk
   · have hz_in:zk∈D.1:=(k64 D.1 hzk0).mp hz
     have hle:=lcl S hPD hmax (x:=⟨Xk,hX_in⟩) (y:=⟨zk,hz_in⟩)
      (by rw[lb3];exact one_ne_zero)
     rw[lb3,lcq] at hle
     have hmX:max 0 (- S.k7P D Xk)=0:=max_eq_left (by omega)
     have hmz:max 0 (- S.k7P D zk)=0:=max_eq_left (by omega)
     rw[hmX,hmz];omega
   · have hz_inv_in:zk⁻¹∈D.1:=
      (k64 D.1 (inv_ne_zero hzk0)).mp (by change 0≤S.k7P D zk⁻¹;rw[lcj S D hzk0];omega)
     have hne:jac (C:=C) Xk zk⁻¹≠0:=by rw[lb2];exact neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hzk0))
     have hle:=lcl S hPD hmax (x:=⟨Xk,hX_in⟩) (y:=⟨zk⁻¹,hz_inv_in⟩) hne
     rw[lb2,lcp,lcr S D (inv_ne_zero hzk0) 2,lcj S D hzk0] at hle
     have hmX:max 0 (- S.k7P D Xk)=0:=max_eq_left (by omega)
     have hmz:max 0 (- S.k7P D zk)= - S.k7P D zk:=max_eq_right (by omega)
     rw[hmX,hmz];omega
 · have hX_inv_in:Xk⁻¹∈D.1:=
    (k64 D.1 (inv_ne_zero hXk0)).mp (by change 0≤S.k7P D Xk⁻¹;rw[lcj S D hXk0];omega)
   by_cases hz:0≤S.k7P D zk
   · have hz_in:zk∈D.1:=(k64 D.1 hzk0).mp hz
     have hne:jac (C:=C) Xk⁻¹ zk≠0:=by rw[lca];exact neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hXk0))
     have hle:=lcl S hPD hmax (x:=⟨Xk⁻¹,hX_inv_in⟩) (y:=⟨zk,hz_in⟩) hne
     rw[lca,lcp,lcr S D (inv_ne_zero hXk0) 2,lcj S D hXk0] at hle
     have hmX:max 0 (- S.k7P D Xk)= - S.k7P D Xk:=max_eq_right (by omega)
     have hmz:max 0 (- S.k7P D zk)=0:=max_eq_left (by omega)
     rw[hmX,hmz];omega
   · have hz_inv_in:zk⁻¹∈D.1:=
      (k64 D.1 (inv_ne_zero hzk0)).mp (by change 0≤S.k7P D zk⁻¹;rw[lcj S D hzk0];omega)
     have hne:jac (C:=C) Xk⁻¹ zk⁻¹≠0:=by
      rw[lb9];exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hXk0)) (pow_ne_zero 2 (inv_ne_zero hzk0))
     have hle:=lcl S hPD hmax (x:=⟨Xk⁻¹,hX_inv_in⟩) (y:=⟨zk⁻¹,hz_inv_in⟩) hne
     rw[lb9,lco S D (pow_ne_zero 2 (inv_ne_zero hXk0)) (pow_ne_zero 2 (inv_ne_zero hzk0)),
      lcr S D (inv_ne_zero hXk0) 2,lcr S D (inv_ne_zero hzk0) 2,
      lcj S D hXk0,lcj S D hzk0] at hle
     have hmX:max 0 (- S.k7P D Xk)= - S.k7P D Xk:=max_eq_right (by omega)
     have hmz:max 0 (- S.k7P D zk)= - S.k7P D zk:=max_eq_right (by omega)
     rw[hmX,hmz];omega
omit [Algebra (k74 C) K] [IsScalarTower C (k74 C) K] [FiniteDimensional (k74 C) K]
 [Algebra.IsSeparable (k74 C) K] in
lemma lcB[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E)(E:S.Div)(D:S.toProjModel.gfg):
  k8J (k89 S P) S E
   (laa (k89 S P) S (k9e S P) D)=E D:=by
 let S':=k89 S P
 let hdom:=k9e S P
 let Ds:=laa S' S hdom
 induction E using Finsupp.induction_linear with
 | zero=>simp
 | add E₁ E₂ h₁ h₂=>simp[map_add,h₁,h₂]
 | single D₀ n=>
  rw[show Finsupp.single D₀ n=n•Finsupp.single D₀ 1 by rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_smul,Finsupp.smul_apply,Finsupp.smul_apply,k9g S P D₀,
   Finsupp.add_apply,Finsupp.smul_apply,
   Finsupp.single_eq_of_ne (lbe S P D),smul_zero,add_zero]
  by_cases hEq:D=D₀
  · subst hEq;simp
  · rw[Finsupp.single_eq_of_ne (fun h=>hEq (lab S' S hdom h)),
     Finsupp.single_eq_of_ne hEq]
theorem lbn[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E):
  k1G (k89 S P) =
   k8J (k89 S P) S (k1G S)+Finsupp.single (k9n S P) 1:=by
 let S':=k89 S P
 let hdom:=k9e S P
 let Ds:=laa S' S hdom
 let E:=k9n S P
 ext D'
 rw[Finsupp.add_apply]
 by_cases hD'E:D'=E
 · subst hD'E
   rw[Finsupp.single_eq_same]
   obtain⟨u,v,_,hmax,_,_⟩:=k4s.k4w (R:=P.1)
   have hmax':maximalIdeal P.1=Ideal.span ({v,u}:Set P.1):=by rw[hmax,Set.pair_comm]
   have⟨hv0,_,_,_,_⟩:=k4s.k4P hmax'
   have hv0K:v.1≠0:=fun h0=>hv0 (Subtype.ext h0)
   have hjac_ne0:=(lcd S P hmax).1
   let g:K:=(jac (C:=C) u.1 v.1)⁻¹
   have hg0:g≠0:=inv_ne_zero hjac_ne0
   let K_away:S.Div:=k1G S-S.k3D g
   have haway_not:∀D∈K_away.support, ¬ P.k7O D:=by
    intro D hD hPD
    apply Finsupp.mem_support_iff.mp hD
    dsimp only[K_away]
    rw[Finsupp.sub_apply,S.k3E hg0,lcj S D hjac_ne0,
     lbo S hPD hmax,sub_self]
   have hpull_away:k8J S' S K_away E=0:=by
    have hsum:K_away= ∑D∈K_away.support,(K_away D)•Finsupp.single D 1:=by
     conv_lhs=>rw[←Finsupp.sum_single K_away]
     refine Finset.sum_congr rfl fun D _=> ?_
     rw[Finsupp.smul_single,smul_eq_mul,mul_one]
    have hsum_apply:∀(s:Finset S.toProjModel.gfg) (f:S.toProjModel.gfg→ S'.Div),
      (∑D∈s,f D) E= ∑D∈s,f D E:=fun s f=>by
     induction s using Finset.cons_induction with
     | empty=>simp
     | cons a s ha ih=>simp
    rw[hsum,map_sum,hsum_apply]
    refine Finset.sum_eq_zero fun D hD=> ?_
    rw[map_smul,Finsupp.smul_apply,lba S P (haway_not D hD),
     Finsupp.single_eq_of_ne (lbe S P D).symm,smul_zero]
   have hpull_E:k8J S' S (k1G S) E= - S'.k7P E (jac (C:=C) u.1 v.1):=by
    have hsplit:k1G S=S.k3D g+K_away:=by dsimp only[K_away];abel
    rw[hsplit,map_add,Finsupp.add_apply,hpull_away,add_zero,k8L S' S g,
     S'.k3E hg0,lcj S' E hjac_ne0]
   obtain⟨P₀,hP₀_le,ht_in,hP₀_E,hmax₀⟩:=k9p S P hmax
   rw[lbo S' hP₀_E hmax₀,hpull_E]
   change-S'.k7P E (jac (C:=C) v.1 (u.1/v.1))= - S'.k7P E (jac (C:=C) u.1 v.1)+1
   rw[lb5 u.1 v.1 hv0K,lci S' E (neg_ne_zero.mpr hjac_ne0) hv0K,
    lcp,k9O S P hv0]
   have hv_mult:k9H P.1 v=1:=by
    have hv_in:v∈maximalIdeal P.1:=hmax.symm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hv_not2:v∉maximalIdeal P.1^2:=by
     intro hv2
     have hsf:(maximalIdeal P.1).spanFinrank=2:=by
      have h:=IsRegularLocalRing.spanFinrank_maximalIdeal (R:=P.1)
      rw[k4s.k4Q (R:=P.1)] at h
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
    have hge1:1≤k9H P.1 v:=(k9A hv0 1).mpr (by simpa using hv_in)
    have hlt2:k9H P.1 v<2:=by
     by_contra hge2;push Not at hge2
     exact hv_not2 ((k9A hv0 2).mp hge2)
    omega
   rw[hv_mult,Nat.cast_one]
   ring
 · rw[Finsupp.single_eq_of_ne hD'E,add_zero]
   obtain⟨D,rfl⟩:=laj S P hD'E
   rw[lcB S P (k1G S) D]
   exact lbk (lad S' S hdom D)
theorem lbi[IsAlgClosed C](S:k6J C K)
  (P:S.toProjModel.k6E)(D:S.toProjModel.gfg):
  let S':=k89 S P
  let Ds:=laa S' S (k9e S P)
  let m:ℤ:=(k9H P.1 (kZy S P D):ℤ)
  inter S (k1G S+Finsupp.single D 1) (Finsupp.single D 1) =
   inter S' (k1G S'+Finsupp.single (Ds D) 1) (Finsupp.single (Ds D) 1) +
    m*(m-1):=by
 dsimp only
 let S':=k89 S P
 let hdom:=k9e S P
 let Ds:=laa S' S hdom
 let E:=k9n S P
 let m:ℤ:=(k9H P.1 (kZy S P D):ℤ)
 have hDs:Finsupp.single (Ds D) 1=k8J S' S (Finsupp.single D 1)-m•Finsupp.single E 1:=by
  rw[k9g S P D];abel
 rw[lbn S P,hDs]
 simp only[map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
  LinearMap.smul_apply,smul_eq_mul]
 rw[laB S P,laB S P,laC S P,laC S P,
  inter_comm S' (Finsupp.single E 1) (k8J S' S (Finsupp.single D 1)),
  laC S P,lav S P]
 ring
end SurfaceCanonicalTheorems
end gfo
