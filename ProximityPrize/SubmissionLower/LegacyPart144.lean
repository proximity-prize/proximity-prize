-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart143
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit true
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace dZW
noncomputable section
open K1 a6C Polynomial
open scoped BigOperators Polynomial
abbrev ftJ:=MvPolynomial (Fin 2) L
abbrev SeedField:=FractionRing ftJ
abbrev Source:=Polynomial (Polynomial (Polynomial ftJ))
abbrev l2Q:=Polynomial (Polynomial (Polynomial SeedField))
def ke9(i:Fin 2):Fin 2:=if i=0 then 1 else 0
structure dZ0(h:ℕ) where
 block:Fin 2→(Polynomial L)
 offset:Fin 2→(Polynomial L)
 constant:Fin 2→(Polynomial L)
 slope:Fin 2→(Polynomial L)
 monic:∀i,(block i).Monic
 degree:∀i,(block i).natDegree=h
 coprime:IsCoprime (block 0) (block 1)
 determinant:∀i,IsCoprime (offset i*constant i) (block i)
def kfk{h}(D:dZ0 h):(Polynomial L):=D.block 0*D.block 1
structure dZR{h:ℕ} (D:dZ0 h) where
 denominator:Fin 2→(Polynomial L)
 abE:Fin 2→ Polynomial (Polynomial L)
 denominator_ne_zero:∀i,denominator i≠0
 l5Y:∀i,(abE i).degree<(2*h:ℕ)
 l50:∀i,(D.block (ke9 i)).map (Polynomial.C (R:=L))∣abE i
 congruence:∀i,(D.block i).map (Polynomial.C (R:=L)) ∣
   ((D.constant i).map (Polynomial.C (R:=L)) +
    (@Polynomial.C (Polynomial L) _) (Polynomial.X (R:=L))*(D.slope i).map (Polynomial.C (R:=L)))*abE i +
    (@Polynomial.C (Polynomial L) _) (denominator i*Polynomial.X)*(D.offset i).map (Polynomial.C (R:=L))
 regular:∀i z,IsCoprime (D.constant i+C z*D.slope i) (D.block i) →
  (denominator i).eval z≠0
def kfW(i:Fin 2):(Polynomial L) →ₐ[L] SeedField:=
 Polynomial.aeval (algebraMap ftJ SeedField (MvPolynomial.X i))
def l3Y{h}{D:dZ0 h}(Crt:dZR D):(Polynomial SeedField):=
 ∑i,(kfW i (Crt.denominator i))⁻¹•(Crt.abE i).map (kfW i)
def l5f{R:Type*} [CommSemiring R]:
  R →+* Polynomial (Polynomial R):=
 C.comp C
private def l5o{R S A:Type*} [CommSemiring R][CommSemiring S]
  [CommSemiring A][Algebra R S][Algebra R A]
  (base:S →ₐ[R] A)(y v:A):Polynomial (Polynomial S) →ₐ[R] A:=
 eval₂AlgHom (eval₂AlgHom base y (fun _=>Commute.all _ _))
  v (fun _=>Commute.all _ _)
def l4Y:(Polynomial ftJ) →ₐ[L] (Polynomial SeedField):=
 Polynomial.mapAlgHom (IsScalarTower.toAlgHom L ftJ SeedField)
def l6k{h}(D:dZ0 h):(Polynomial SeedField):=
 (kfk D).map (algebraMap L SeedField)
def forward{h}{D:dZ0 h}(Crt:dZR D):Source →ₐ[L] l2Q:=
 let H:=l6k D
 let lift:=l3Y Crt
 let c:(Polynomial SeedField) →+* l2Q:=l5f
 let rawOrd:l2Q:=(@Polynomial.C (Polynomial (Polynomial SeedField)) _)
  (Polynomial.X (R:=Polynomial SeedField))
 let rawDeriv:l2Q:=Polynomial.X
 l5o (R:=L) (S:=(Polynomial ftJ)) (A:=l2Q)
  ((IsScalarTower.toAlgHom L (Polynomial SeedField) l2Q).comp l4Y)
  (c H*rawOrd+c lift) (c H*rawDeriv+c H.derivative*rawOrd+c lift.derivative)
def l25(x r:L):Source →ₐ[L] Source:=
 let c:(Polynomial ftJ) →+* Source:=l5f
 let base:(Polynomial ftJ) →ₐ[L] (Polynomial ftJ):=
  eval₂AlgHom (IsScalarTower.toAlgHom L ftJ (Polynomial ftJ))
   (Polynomial.X (R:=ftJ)+(@Polynomial.C ftJ _) (MvPolynomial.C x))
   (fun _=>Commute.all _ _)
 let η:Source:=(@Polynomial.C (Polynomial (Polynomial ftJ)) _)
  (Polynomial.X (R:=Polynomial ftJ))
 let deriv:Source:=Polynomial.X
 l5o (R:=L) (S:=(Polynomial ftJ)) (A:=Source)
  ((IsScalarTower.toAlgHom L (Polynomial ftJ) Source).comp base)
  (c ((@Polynomial.C ftJ _) (MvPolynomial.C r))+c (Polynomial.X (R:=ftJ))*deriv+η) deriv
def l3E(P:Source)(j i a:ℕ)(e:Fin 2 →₀ ℕ):L:=
 (((P.coeff j).coeff i).coeff a).coeff e
def l67(e:Fin 2 →₀ ℕ):ℕ:=e.sum fun _ n=>n
def l75(h:ℕ)(s:Shape)(W j i a:ℕ)(e:Fin 2 →₀ ℕ):Prop:=
 i+j≤ s.B∧j≤ s.J∧l67 e≤ s.U ∧
  a+(i+j)*(131071+h)≤W+(s.B+s.J)*(2*h)+j
def aB9(h:ℕ)(s:Shape)(W:ℕ):Submodule L Source where
 carrier:={P | ∀j i a e, ¬ l75 h s W j i a e→l3E P j i a e=0}
 zero_mem':=by simp[l3E]
 add_mem':=by
  intro P Q hP hQ j i a e he
  have hp:=hP j i a e he
  have hq:=hQ j i a e he
  unfold l3E at hp hq ⊢
  simp[hp,hq]
 smul_mem':=by
  intro b P hP j i a e he
  have hp:=hP j i a e he
  unfold l3E at hp ⊢
  simp[Polynomial.coeff_smul,hp]
def d0b(i:I):L:=algebraMap K L (node i)
def awu(word:I→ L)(s:Shape):Submodule L Source where
 carrier:={P | ∀i a b j e,a+2*b<s.m →
  l3E (l25 (d0b i) (word i) P) j b a e=0}
 zero_mem':=by simp[l3E]
 add_mem':=by
  intro P Q hP hQ i a b j e he
  have hp:=hP i a b j e he
  have hq:=hQ i a b j e he
  unfold l3E at hp hq ⊢
  simp[hp,hq]
 smul_mem':=by
  intro b P hP i a k j e he
  have hp:=hP i a k j e he
  unfold l3E at hp ⊢
  simp[Polynomial.coeff_smul,hp]
def l6f{h}{D:dZ0 h}(Crt:dZR D)(s:Shape):Submodule L Source where
 carrier:={P | (l5f ((l6k D)^(s.B+s.J)):l2Q)∣forward Crt P}
 zero_mem':=by simp
 add_mem':=by
  intro P Q hP hQ
  change _∣forward Crt (P+Q)
  rw[map_add]
  exact dvd_add hP hQ
 smul_mem':=by
  intro b P hP
  change _∣forward Crt (b•P)
  rw[map_smul,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hP _
def l3R(h:ℕ)(word:I→ L)(s:Shape)(W:ℕ):Submodule L Source:=
 aB9 h s W⊓awu word s
def complete{h}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (s:Shape)(W:ℕ):Submodule L Source:=
 l3R h word s W⊓l6f Crt s
def l3t:Source →ₐ[L] Jet:=
 let ξ:=algebraMap (Polynomial L) FX (Polynomial.X (R:=L))
 let base:(Polynomial ftJ) →ₐ[L] Seeds:=
  eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
   (MvPolynomial.C ξ) (fun _=>Commute.all _ _)
 Polynomial.mapAlgHom (Polynomial.mapAlgHom base)
def l4p{h}{D:dZ0 h}(Crt:dZR D)(word:I→ L):lEB:=
 fun s W=>Submodule.span FX (l3t '' (complete Crt word s W:Set Source))
def l6z(h:ℕ)(s:Shape)(W:ℕ):Prop:=
 ∀q≤ s.B, ∀j≤ min q s.J,q*(131071-h)≤W+1+j
def l6y(h:ℕ)(s:Shape)(W:ℕ):ℕ:=
 triangle s.U*lGd s (fun q j=>W+1+j-q*(131071-h))
def l6e(h:ℕ)(s:Shape):ℕ:=
 triangle s.U*(2*h)*lGd s (fun q _=>s.B+s.J-q)
def l56(s:Shape):ℕ:=
 triangle s.U*262144*lGd s (fun q i=>s.m+min q s.J-(q+2*i))
def kfX(z:K):Fin 2→ L:=
 ![algebraMap K L z,(algebraMap K L z)^p]
def kfL{h}(D:dZ0 h)(i:Fin 2)(z:L):(Polynomial L):=
 D.constant i+(@Polynomial.C L _) z*D.slope i
def kbG{h}(D:dZ0 h)(z:K)(S:(Polynomial K)):Prop:=
 ∀i,IsCoprime (kfL D i (kfX z i)) (D.block i) ∧
  D.block i∣kfL D i (kfX z i)*a7X S +
   (@Polynomial.C L _) (kfX z i)*D.offset i
end
end dZW
end
section
namespace dZW
noncomputable section
open K1 a6C Polynomial
open scoped Polynomial
theorem l3L{h}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  {s s':Shape}(hm:s.m=s'.m)(hB:s.B=s'.B)(hJ:s.J=s'.J)
  (hU:s.U≤ s'.U){W W':ℕ}(hW:W≤W'):
  complete Crt word s W≤complete Crt word s' W':=by
 intro P hP
 rcases SetLike.mem_coe.mp hP with ⟨⟨ha,hp⟩,hc⟩
 refine⟨⟨?_, ?_⟩, ?_⟩
 · intro j i a e hn
   apply ha j i a e
   intro ⟨hb,hj,hu,hw⟩
   apply hn
   exact⟨hB ▸ hb,hJ ▸ hj,hu.trans hU,by
    rw[←hB, ←hJ]
    omega⟩
 · intro i a b j e he
   exact hp i a b j e (hm ▸ he)
 · change (l5f ((l6k D)^(s'.B+s'.J)):l2Q)∣forward Crt P
   rw[←hB, ←hJ]
   exact hc
theorem l4t{h}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  {s s':Shape}(hm:s.m=s'.m)(hB:s.B=s'.B)(hJ:s.J=s'.J)
  (hU:s.U≤ s'.U){W W':ℕ}(hW:W≤W'):
  l4p Crt word s W≤l4p Crt word s' W':=
 Submodule.span_mono (Set.image_mono (l3L Crt word hm hB hJ hU hW))
def l3q(j i:ℕ)(e:Fin 2 →₀ ℕ):Jet →ₗ[FX] FX where
 toFun P:=((P.coeff j).coeff i).coeff e
 map_add' P Q:=by simp
 map_smul' b P:=by simp[Polynomial.coeff_smul]
theorem l3r(P:Source)(j i:ℕ)(e:Fin 2 →₀ ℕ)
  (hz:∀a,l3E P j i a e=0):
  l3q j i e (l3t P)=0:=by
 let ξ:=algebraMap (Polynomial L) FX (Polynomial.X (R:=L))
 let g:=(P.coeff j).coeff i
 change (((l3t P).coeff j).coeff i).coeff e=0
 simp only[l3t,Polynomial.coeff_mapAlgHom_apply]
 change (g.eval₂ (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C ξ)).coeff e=0
 rw[Polynomial.eval₂_eq_sum]
 simp only[Polynomial.sum,MvPolynomial.coeff_sum]
 apply Finset.sum_eq_zero
 intro a _
 have he:(g.coeff a).coeff e=0:=hz a
 rw[←map_pow,mul_comm,MvPolynomial.coeff_C_mul]
 change ξ^a*(MvPolynomial.map (algebraMap L FX) (g.coeff a)).coeff e=0
 rw[MvPolynomial.coeff_map,he,map_zero,mul_zero]
private theorem l3s{h}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  {s W P}(hP:P∈l4p Crt word s W)
  (j i:ℕ)(e:Fin 2 →₀ ℕ)(hf:¬ (i+j≤ s.B∧j≤ s.J∧l67 e≤ s.U)):
  l3q j i e P=0:=by
 have hsub:l4p Crt word s W≤LinearMap.ker (l3q j i e):=
  Submodule.span_le.mpr (by
   rintro _ ⟨Q,hQ,rfl⟩
   apply LinearMap.mem_ker.mpr
   apply l3r
   intro a
   exact hQ.1.1 j i a e (fun hh=>hf ⟨hh.1,hh.2.1,hh.2.2.1⟩))
 exact LinearMap.mem_ker.mp (hsub hP)
theorem l4u{h}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  {s W P}(hP:P∈l4p Crt word s W)(j i:ℕ)
  (hne:((P.coeff j).coeff i)≠0):
  i+j≤ s.B∧j≤ s.J∧((P.coeff j).coeff i).totalDegree≤ s.U:=by
 classical
 let g:=(P.coeff j).coeff i
 have he (e) (hes:e∈g.support):
   i+j≤ s.B∧j≤ s.J∧l67 e≤ s.U:=by
  by_contra hbad
  exact(MvPolynomial.mem_support_iff.mp hes) (l3s Crt word hP j i e hbad)
 obtain⟨e,heS⟩:=Finset.nonempty_iff_ne_empty.mpr (by simpa[g] using hne:
  g.support≠ ∅)
 refine⟨(he e heS).1,(he e heS).2.1, ?_⟩
 rw[MvPolynomial.totalDegree,Finset.sup_le_iff]
 exact fun a ha=>(he a ha).2.2
end
end dZW
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 16
namespace l2B
noncomputable section
open K1 a6C dZW Polynomial
open scoped BigOperators
def l4e{A R:Type*} [CommSemiring A][CommSemiring R]
  (f:A →+* R)(x y v:R):Polynomial (Polynomial (Polynomial A)) →+* R:=
 eval₂RingHom (eval₂RingHom (eval₂RingHom f x) y) v
def l3M(t:Fin 2→ L)(S:(Polynomial L)):Source →+* (Polynomial L):=
 l4e (C.comp (MvPolynomial.eval t)) Polynomial.X S S.derivative
theorem l4j{A R:Type*} [CommSemiring A][CommSemiring R]
  {f g:Polynomial (Polynomial (Polynomial A)) →+* R}
  (hc:∀a:A,f (C (C (C a)))=g (C (C (C a))))
  (hx:f (C (C Polynomial.X))=g (C (C Polynomial.X)))
  (hy:f (C Polynomial.X)=g (C Polynomial.X))
  (hv:f Polynomial.X=g Polynomial.X):f=g:=by
 apply Polynomial.ringHom_ext _ hv
 have hbase:(f.comp C).comp C=(g.comp C).comp C:=
  Polynomial.ringHom_ext hc hx
 have hinner:f.comp C=g.comp C:=
  Polynomial.ringHom_ext (DFunLike.congr_fun hbase) hy
 exact DFunLike.congr_fun hinner
@[simp] theorem l4i {A R:Type*} [CommSemiring A] [CommSemiring R]
  (f:A →+* R)(x y v:R)(a:A):
  l4e f x y v (C (C (C a)))=f a:=by
 simp[l4e]
@[simp] theorem l4g {A R:Type*} [CommSemiring A] [CommSemiring R]
  (f:A →+* R)(x y v:R):
  l4e f x y v (C (C Polynomial.X))=x:=by
 simp[l4e]
@[simp] theorem l4h {A R:Type*} [CommSemiring A] [CommSemiring R]
  (f:A →+* R)(x y v:R):
  l4e f x y v (C Polynomial.X)=y:=by
 simp[l4e]
@[simp] theorem l4f {A R:Type*} [CommSemiring A] [CommSemiring R]
  (f:A →+* R)(x y v:R):
  l4e f x y v Polynomial.X=v:=by
 simp[l4e]
theorem l4l{A R:Type*} [CommSemiring A][CommSemiring R]
  (f:A →+* R)(x y v:R)(P:Polynomial (Polynomial (Polynomial A))):
  l4e f x y v P =
   ∑j∈P.support,(∑i∈(P.coeff j).support,(∑a∈((P.coeff j).coeff i).support,
    f (((P.coeff j).coeff i).coeff a)*x^a)*y^i)*v^j:=by
 simp only[l4e,coe_eval₂RingHom,eval₂_eq_sum,Polynomial.sum]
theorem l3P {h : ℕ} {s : Shape} {W : ℕ} {P : Source}
    (hP : P ∈ aB9 h s W) (t : Fin 2 → L) (S : (Polynomial L))
    (hd : S.natDegree ≤ 131071+h) :
    (l3M t S P).natDegree ≤ W+(s.B+s.J)*(2*h) := by
  let d := 131071+h
  change S.natDegree ≤ d at hd
  have hd' : S.derivative.natDegree ≤ d-1 :=
    (natDegree_derivative_le S).trans (Nat.sub_le_sub_right hd _)
  have hpred : d-1+1 = d := by dsimp [d]; omega
  rw [l3M, l4l]
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw [Finset.sum_mul]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [Finset.sum_mul, Finset.sum_mul]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hne : ((P.coeff j).coeff i).coeff a ≠ 0 :=
    mem_support_iff.mp ha
  have hw : a+(i+j)*d ≤ W+(s.B+s.J)*(2*h)+j := by
    by_contra hn
    apply hne
    ext e
    exact hP j i a e (fun he => hn he.2.2.2)
  refine (natDegree_mul_le_of_le (natDegree_mul_le_of_le
    (natDegree_mul_le_of_le (by simp : (C _ : (Polynomial L)).natDegree ≤ 0) (by simp : (Polynomial.X ^ a : (Polynomial L)).natDegree ≤ a))
    (natDegree_pow_le_of_le i hd)) (natDegree_pow_le_of_le j hd')).trans ?_
  have hj : j*(d-1)+j = j*d := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hpred]
  rw [Nat.add_mul] at hw
  omega
theorem l3N(z:K)(S:(Polynomial K))(P:Source):
  gbv (l3t P) z S=algebraMap (Polynomial L) FX (l3M (kfX z) (a7X S) P):=by
 let ev:=eval₂RingHom (eval₂RingHom (lFz z) (atX S)) (atX S.derivative)
 let f:=algebraMap (Polynomial L) FX
 change (ev.comp l3t.toRingHom) P=(f.comp (l3M (kfX z) (a7X S))) P
 apply DFunLike.congr_fun
 apply l4j
 · intro g
   have he:
     (lFz z).comp (MvPolynomial.map (algebraMap L FX)) =
      (f.comp C).comp (MvPolynomial.eval (kfX z)):=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp[lFz,RingHom.comp_apply,f]
      rfl
    · intro i
      fin_cases i<;>simp[lFz,kfX,dLt,f]
   simpa[RingHom.comp_apply,l3t,ev,l3M] using DFunLike.congr_fun he g
 · simp[RingHom.comp_apply,l3t,ev,l3M,lFz,f]
 · simp[RingHom.comp_apply,l3t,ev,l3M,f,atX]
 · simp[RingHom.comp_apply,l3t,ev,l3M,f,atX,a7X,derivative_map]
theorem l7B{h:ℕ}{D:dZ0 h}{Crt:dZR D}
  {word:I→ L}{s:Shape}{W:ℕ}(z:K)(S:(Polynomial K))
  (hz:∀P∈complete Crt word s W,l3M (kfX z) (a7X S) P=0)
  {P:Jet}(hP:P∈l4p Crt word s W):gbv P z S=0:=by
 let ev:=eval₂RingHom (eval₂RingHom (lFz z) (atX S)) (atX S.derivative)
 change P∈Submodule.span FX _ at hP
 change ev P=0
 induction hP using Submodule.span_induction with
 | mem P hP=>
  obtain⟨Q,hQ,rfl⟩:=hP
  change gbv (l3t Q) z S=0
  rw[l3N,hz Q hQ,map_zero]
 | zero=>exact map_zero ev
 | add A B _ _ hA hB=>rw[map_add,hA,hB,add_zero]
 | smul r A _ hA=>rw[Algebra.smul_def,map_mul,hA,mul_zero]
private theorem l6a(t:Fin 2→ L)(S:(Polynomial L))(x r:L):
  (l4e (C.comp (MvPolynomial.eval t)) (Polynomial.X-C x)
   (S-C r-(Polynomial.X-C x)*S.derivative) S.derivative).comp (l25 x r).toRingHom =
   l3M t S:=by
 let δ:(Polynomial L):=Polynomial.X-C x
 let η:(Polynomial L):=S-C r-δ*S.derivative
 let E:=l4e (C.comp (MvPolynomial.eval t)) δ η S.derivative
 let c:(Polynomial ftJ) →+* Source:=l5f
 let u:(Polynomial ftJ):=Polynomial.X+C (MvPolynomial.C x)
 let b:(Polynomial ftJ) →+* Source:=c.comp (eval₂RingHom C u)
 let y:Source:=c (C (MvPolynomial.C r))+c Polynomial.X*Polynomial.X+C Polynomial.X
 let _:CommSemiring Source:=inferInstanceAs (CommSemiring (Polynomial (Polynomial (Polynomial ftJ))))
 have hform:(l25 x r).toRingHom=eval₂RingHom (eval₂RingHom b y) Polynomial.X:=rfl
 change E.comp (l25 x r).toRingHom=l3M t S
 rw[hform]
 apply l4j
 · intro g
   simp[E,l3M,b,c,l5f,RingHom.comp_apply]
 · simp[E,l3M,b,c,u,δ,l5f,RingHom.comp_apply]
 · simp[E,l3M,y,c,η,l5f,RingHom.comp_apply]
 · simp[E,l3M,RingHom.comp_apply]
private theorem l6H(S:(Polynomial L))(x r:L)(hx:S.eval x=r):
  (Polynomial.X-C x)^2∣S-C r-(Polynomial.X-C x)*S.derivative:=by
 rw[X_sub_C_pow_dvd_iff_hasseDeriv_eval_eq_zero]
 intro k hk
 have he:k=0∨k=1:=by omega
 rcases he with rfl | rfl
 · simp[hx]
 · simp[hasseDeriv_one,derivative_sub,derivative_mul]
theorem l3O{word:I→ L}{s:Shape}{P:Source}
  (hP:P∈awu word s)(t:Fin 2→ L)(S:(Polynomial L))
  (k:I)(hk:S.eval (d0b k)=word k):
  (Polynomial.X-C (d0b k))^s.m∣l3M t S P:=by
 let x:=d0b k
 let r:=word k
 let δ:(Polynomial L):=Polynomial.X-C x
 let η:(Polynomial L):=S-C r-δ*S.derivative
 let E:=l4e (C.comp (MvPolynomial.eval t)) δ η S.derivative
 let Q:=l25 x r P
 change δ^s.m∣l3M t S P
 have he:E Q=l3M t S P:=
  DFunLike.congr_fun (l6a t S x r) P
 rw[←he]
 dsimp only[E]
 rw[l4l]
 apply Finset.dvd_sum
 intro j _
 apply Dvd.dvd.mul_right
 apply Finset.dvd_sum
 intro b _
 rw[Finset.sum_mul]
 apply Finset.dvd_sum
 intro a ha
 have hw:s.m≤a+2*b:=by
  by_contra hn
  apply mem_support_iff.mp ha
  ext e
  exact hP k a b j e (by omega)
 have hη:δ^2∣η:=l6H S x r hk
 have hpow:δ^(a+2*b)∣δ^a*η^b:=by
  rw[pow_add,pow_mul]
  exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hη b)
 exact(pow_dvd_pow _ hw).trans (by simpa only[mul_assoc] using hpow.mul_left _)
def l5K{h:ℕ}{D:dZ0 h}(Crt:dZR D)(t:Fin 2→ L):(Polynomial L):=
 ∑i,C (((Crt.denominator i).eval (t i))⁻¹)*(Crt.abE i).map (evalRingHom (t i))
private theorem l5E(t:L)(P:(Polynomial L)):
  (P.map (C:L →+* (Polynomial L))).map (evalRingHom t)=P:=by
 rw[map_map]
 have he:(evalRingHom t).comp (C:L →+* (Polynomial L))=RingHom.id L:=by ext a;simp
 simp[he]
theorem l5L{h:ℕ}{D:dZ0 h}(Crt:dZR D)
  {z:K}{S:(Polynomial K)}(hm:kbG D z S):
  kfk D∣a7X S-l5K Crt (kfX z):=by
 let t:=kfX z
 let d (i:Fin 2):=(Crt.denominator i).eval (t i)
 let N (i:Fin 2):=(Crt.abE i).map (evalRingHom (t i))
 let U (i:Fin 2):=C (d i)⁻¹*N i
 have hd (i:Fin 2):d i≠0:=Crt.regular i (t i) (hm i).1
 have hc (i:Fin 2):D.block i∣kfL D i (t i)*U i+C (t i)*D.offset i:=by
  have h0:=map_dvd (mapRingHom (evalRingHom (t i))) (Crt.congruence i)
  have h1:D.block i∣kfL D i (t i)*N i+C (d i*t i)*D.offset i:=by
   simpa[kfL,N,d,l5E] using h0
  have he:(C (d i)⁻¹:(Polynomial L))*C (d i*t i)=C (t i):=by
   rw[←map_mul, ←mul_assoc,inv_mul_cancel₀ (hd i),one_mul]
  simpa only[mul_add, ←mul_assoc,mul_comm (C (d i)⁻¹) (kfL D i (t i)),he,U] using
   h1.mul_left (C (d i)⁻¹)
 have ho (i:Fin 2):D.block (ke9 i)∣U i:=by
  apply Dvd.dvd.mul_left
  simpa[N,l5E] using map_dvd (mapRingHom (evalRingHom (t i))) (Crt.l50 i)
 have hsum (i:Fin 2):l5K Crt t=U i+U (ke9 i):=by
  rw[l5K,Fin.sum_univ_two]
  fin_cases i
  · rfl
  · exact add_comm _ _
 have hblock (i:Fin 2):D.block i∣a7X S-l5K Crt t:=by
  apply(hm i).1.symm.dvd_of_dvd_mul_left
  have hoi:D.block i∣U (ke9 i):=by
   have hother:ke9 (ke9 i)=i:=by fin_cases i<;>decide
   simpa only[hother] using ho (ke9 i)
  have hmark:D.block i∣kfL D i (t i)*l5K Crt t+C (t i)*D.offset i:=by
   rw[hsum,mul_add,add_right_comm]
   exact dvd_add (hc i) (hoi.mul_left _)
  have hactual:D.block i∣kfL D i (t i)*a7X S+C (t i)*D.offset i:=
   (hm i).2
  change D.block i∣kfL D i (t i)*(a7X S-l5K Crt t)
  simpa only[mul_sub,add_sub_add_right_eq_sub] using dvd_sub hactual hmark
 exact D.coprime.mul_dvd (hblock 0) (hblock 1)
def l6G(t:Fin 2→ L):Submonoid ftJ where
 carrier:={a | MvPolynomial.eval t a≠0}
 one_mem':=by simp
 mul_mem':=by
  intro a b ha hb
  change MvPolynomial.eval t (a*b)≠0
  exact(map_mul (MvPolynomial.eval t) a b).symm ▸ mul_ne_zero ha hb
abbrev l2S(t:Fin 2→ L):=Localization (l6G t)
def specialize(t:Fin 2→ L):l2S t →+* L:=
 IsLocalization.lift (g:=MvPolynomial.eval t)
  (fun a:l6G t=>isUnit_iff_ne_zero.mpr a.property)
def l46(t:Fin 2→ L):l2S t →+* SeedField:=
 IsLocalization.lift (g:=algebraMap ftJ SeedField)
  (fun a:l6G t=>isUnit_iff_ne_zero.mpr
   (fun he=>a.property (by
    have hzero:=(IsFractionRing.injective ftJ SeedField) (he.trans (map_zero _).symm)
    simp[hzero])))
theorem l47(t:Fin 2→ L):
  Function.Injective (l46 t):=by
 unfold l46
 apply(IsLocalization.lift_injective_iff _).mpr
 intro a b
 have h:l6G t≤nonZeroDivisors ftJ:=fun x hx=>
  mem_nonZeroDivisors_iff_ne_zero.mpr (fun he=>hx (by simp[he]))
 rw[(IsLocalization.injective (l2S t) h).eq_iff,
  (IsFractionRing.injective ftJ SeedField).eq_iff]
private def l61(i:Fin 2):(Polynomial L) →+* ftJ:=
 eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
private theorem l5I(i:Fin 2):
  (algebraMap ftJ SeedField).comp (l61 i)=(kfW i).toRingHom:=by
 apply Polynomial.ringHom_ext <;>
  simp[l61,kfW,aeval_def,RingHom.comp_apply,MvPolynomial.algebraMap_eq,
   IsScalarTower.algebraMap_apply L ftJ SeedField]
private theorem l4o(t:Fin 2→ L)(i:Fin 2):
  (MvPolynomial.eval t).comp (l61 i)=evalRingHom (t i):=by
 apply Polynomial.ringHom_ext<;>simp[l61,RingHom.comp_apply]
def l5w{h:ℕ}{D:dZ0 h}(Crt:dZR D)(t:Fin 2→ L)
  (hd:∀i,(Crt.denominator i).eval (t i)≠0):(Polynomial (l2S t)):=
 ∑i,C (IsLocalization.mk' (l2S t) 1
   (⟨l61 i (Crt.denominator i),by
    change (MvPolynomial.eval t).comp (l61 i) (Crt.denominator i)≠0
    rw[l4o]
    exact hd i⟩:l6G t)) *
  (Crt.abE i).map ((algebraMap ftJ (l2S t)).comp (l61 i))
theorem l5H{h:ℕ}{D:dZ0 h}(Crt:dZR D)(t:Fin 2→ L)
  (hd:∀i,(Crt.denominator i).eval (t i)≠0):
  (l5w Crt t hd).map (l46 t)=l3Y Crt:=by
 rw[l5w,l3Y,Polynomial.map_sum]
 apply Finset.sum_congr rfl
 intro i _
 have he:algebraMap ftJ SeedField (l61 i (Crt.denominator i)) =
   kfW i (Crt.denominator i):=
  RingHom.congr_fun (l5I i) (Crt.denominator i)
 simp only[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,l46,
  IsLocalization.lift_mk',IsLocalization.lift_comp, ←RingHom.comp_assoc,l5I,
  smul_eq_C_mul,map_one,Units.val_inv_eq_inv_val,one_mul,
  IsUnit.liftRight_apply,IsUnit.unit_spec,MonoidHom.domRestrict_apply]
 change C ((algebraMap ftJ SeedField (l61 i (Crt.denominator i)))⁻¹)*_=_
 rw[he]
 rfl
theorem l7F{h:ℕ}{D:dZ0 h}(Crt:dZR D)(t:Fin 2→ L)
  (hd:∀i,(Crt.denominator i).eval (t i)≠0):
  (l5w Crt t hd).map (specialize t)=l5K Crt t:=by
 rw[l5w,l5K,Polynomial.map_sum]
 apply Finset.sum_congr rfl
 intro i _
 have he:MvPolynomial.eval t (l61 i (Crt.denominator i)) =
   (Crt.denominator i).eval (t i):=
  RingHom.congr_fun (l4o t i) (Crt.denominator i)
 simp only[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,specialize,
  IsLocalization.lift_mk',IsLocalization.lift_comp, ←RingHom.comp_assoc,l4o,
  map_one,Units.val_inv_eq_inv_val,one_mul,IsUnit.liftRight_apply,IsUnit.unit_spec,
  MonoidHom.domRestrict_apply]
 change C ((MvPolynomial.eval t (l61 i (Crt.denominator i)))⁻¹)*_=_
 rw[he]
private def l6p(T:(Polynomial SeedField)):l2Q →+* (Polynomial SeedField):=
 eval₂RingHom (eval₂RingHom (RingHom.id _) T) T.derivative
private theorem l4P{h:ℕ}{D:dZ0 h}(Crt:dZR D)
  (T:(Polynomial SeedField)):
  (l6p T).comp (forward Crt).toRingHom =
   l4e (C.comp (algebraMap ftJ SeedField)) Polynomial.X
    (l6k D*T+l3Y Crt)
    (l6k D*T.derivative+(l6k D).derivative*T+(l3Y Crt).derivative):=by
 let c:(Polynomial SeedField) →+* l2Q:=l5f
 let H:=l6k D
 let lift:=l3Y Crt
 let o:l2Q:=C (Polynomial.X (R:=Polynomial SeedField))
 let v:l2Q:=Polynomial.X
 let b:(Polynomial ftJ) →+* l2Q:=c.comp (mapRingHom (algebraMap ftJ SeedField))
 let _:CommSemiring l2Q:=inferInstanceAs (CommSemiring (Polynomial (Polynomial (Polynomial SeedField))))
 have hf:(forward Crt).toRingHom =
   eval₂RingHom (eval₂RingHom b (c H*o+c lift)) (c H*v+c H.derivative*o+c lift.derivative):=rfl
 rw[hf]
 apply l4j<;>simp[l6p,c,l5f,H,lift,o,v,b,RingHom.comp_apply]
private theorem l4k{R A B:Type*} [CommRing R][CommRing A][CommRing B]
  (f:R →+* A)(g:A →+* B)(jetY jetV:(Polynomial A)):
  (mapRingHom g).comp (l4e (C.comp f) Polynomial.X jetY jetV) =
   l4e (C.comp (g.comp f)) Polynomial.X (jetY.map g) (jetV.map g):=by
 apply l4j<;>simp[RingHom.comp_apply]
theorem l7I{h:ℕ}{D:dZ0 h}(Crt:dZR D)
  {z:K}{S:(Polynomial K)}(hm:kbG D z S){s:Shape}{P:Source}
  (hP:P∈l6f Crt s):
  kfk D^(s.B+s.J)∣l3M (kfX z) (a7X S) P:=by
 let t:=kfX z
 let A:=l2S t
 let f:=algebraMap ftJ A
 let e:=specialize t
 let g:=l46 t
 let j:L →+* A:=f.comp MvPolynomial.C
 have hef:e.comp f=MvPolynomial.eval t:=IsLocalization.lift_comp _
 have hgf:g.comp f=algebraMap ftJ SeedField:=IsLocalization.lift_comp _
 have hej:e.comp j=RingHom.id L:=by
  change (e.comp f).comp MvPolynomial.C=_
  rw[hef]
  ext a
  simp
 have hgj:g.comp j=algebraMap L SeedField:=by
  change (g.comp f).comp MvPolynomial.C=_
  rw[hgf]
  ext a
  simp[IsScalarTower.algebraMap_apply L ftJ SeedField,MvPolynomial.algebraMap_eq]
 have hd (i:Fin 2):(Crt.denominator i).eval (t i)≠0:=Crt.regular i _ (hm i).1
 obtain⟨T,hT⟩:=l5L Crt hm
 have hS:kfk D*T+l5K Crt t=a7X S:=by
  rw[←hT]
  abel
 let H:=(kfk D).map j
 let U:=T.map j
 let lift:=l5w Crt t hd
 let jetY:=H*U+lift
 let Q:=l4e (C.comp f) Polynomial.X jetY jetY.derivative P
 let F:=H^(s.B+s.J)
 have hFm:F.Monic:=((D.monic 0).mul (D.monic 1) |>.map j).pow _
 have egH:H.map g=l6k D:=by rw[map_map,hgj];rfl
 have eeH:H.map e=kfk D:=by rw[map_map,hej,map_id]
 have eeU:U.map e=T:=by rw[map_map,hej,map_id]
 have egY:jetY.map g=l6k D*U.map g+l3Y Crt:=by
  rw[Polynomial.map_add,Polynomial.map_mul,egH,l5H]
 have eeY:jetY.map e=a7X S:=by
  rw[Polynomial.map_add,Polynomial.map_mul,eeH,eeU,l7F,hS]
 have hgQ:
   Q.map g=l6p (U.map g) (forward Crt P):=by
  change ((mapRingHom g).comp (l4e (C.comp f) Polynomial.X jetY jetY.derivative)) P =
   ((l6p (U.map g)).comp (forward Crt).toRingHom) P
  rw[l4k,hgf, ←derivative_map,egY,l4P,derivative_add,derivative_mul]
  rw[add_comm (derivative (l6k D)*map g U)]
 have hgF:F.map g=l6k D^(s.B+s.J):=by rw[Polynomial.map_pow,egH]
 have hdiv:F.map g∣Q.map g:=by
  rw[hgF,hgQ]
  have h:=map_dvd (l6p (U.map g)) hP
  simpa[l6p,l5f,eval₂_pow] using h
 have hlocal:F∣Q:=by
  apply(modByMonic_eq_zero_iff_dvd hFm).mp
  apply map_injective g (l47 t)
  rw[map_modByMonic g hFm,Polynomial.map_zero]
  exact(modByMonic_eq_zero_iff_dvd (hFm.map g)).mpr hdiv
 have heQ:Q.map e=l3M t (a7X S) P:=by
  change ((mapRingHom e).comp (l4e (C.comp f) Polynomial.X jetY jetY.derivative)) P=_
  rw[l4k,hef, ←derivative_map,eeY]
  rfl
 have heF:F.map e=kfk D^(s.B+s.J):=by rw[Polynomial.map_pow,eeH]
 have hmapped:=map_dvd (mapRingHom e) hlocal
 change F.map e∣Q.map e at hmapped
 rwa[heF,heQ] at hmapped
end
end l2B
end
section
namespace kbD
noncomputable section
open K1 a6C dZW Polynomial
open scoped Polynomial
def translation{R:Type*} [CommSemiring R](i:Fin 2):
  MvPolynomial (Fin 2) R →ₐ[R] (Polynomial (MvPolynomial (Fin 2) R)):=
 MvPolynomial.aeval fun j=>
  C (MvPolynomial.X j)+if j=i then Polynomial.X else 0
def kfS{R:Type*} [CommSemiring R](i:Fin 2)(r:ℕ):
  MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R where
 toFun P:=(translation i P).coeff r
 map_add' P Q:=by simp
 map_smul' a P:=by simp
def mapCoeffs{R A B:Type*} [Semiring R][Semiring A][Semiring B]
  [Module R A][Module R B](f:A →ₗ[R] B):(Polynomial A) →ₗ[R] (Polynomial B):=
 Polynomial.lsum fun n=>
  { toFun:=fun a=>monomial n (f a)
    map_add':=fun a b=>by rw[map_add,map_add]
    map_smul':=fun c a=>by rw[map_smul, ←smul_monomial];rfl }
@[simp] theorem l5B {R A B:Type*} [Semiring R] [Semiring A] [Semiring B]
  [Module R A][Module R B](f:A →ₗ[R] B)(Q:(Polynomial A))(n:ℕ):
  (mapCoeffs f Q).coeff n=f (Q.coeff n):=by
 change (Q.sum fun j a=>monomial j (f a)).coeff n=f (Q.coeff n)
 classical
 simp only[Polynomial.sum,Polynomial.finsetSum_coeff,coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,map_zero]
@[simp] theorem mapCoeffs_monomial {R A B:Type*} [Semiring R] [Semiring A] [Semiring B]
  [Module R A][Module R B](f:A →ₗ[R] B)(n:ℕ)(a:A):
  mapCoeffs f (monomial n a)=monomial n (f a):=by
 ext m
 simp only[l5B,coeff_monomial,Finsupp.single_apply]
 split<;>simp
def l7u(i:Fin 2)(r:ℕ):Source →ₗ[L] Source:=
 mapCoeffs (mapCoeffs (mapCoeffs (kfS i r)))
def l7y(E:(Polynomial L)):(Polynomial ftJ):=
 E.map MvPolynomial.C
def asp{h:ℕ}(D:dZ0 h)(i:Fin 2)(r:ℕ)(Q:Source):Source:=
 l5f (l7y (D.block i^(2*r)))*l7u i r Q
end
end kbD
end
section
set_option backward.isDefEq.respectTransparency false
section
namespace kbD
noncomputable section
open K1 a6C dZW Polynomial
open scoped BigOperators Polynomial
private theorem l6V(i:Fin 2)(r:ℕ)(P:ftJ):
  (kfS i r P).totalDegree≤P.totalDegree:=by
 classical
 let g:Fin 2→MvPolynomial (Option (Fin 2)) L:=
  fun j=>MvPolynomial.X (some j)+if j=i then MvPolynomial.X none else 0
 let f:ftJ →ₐ[L] MvPolynomial (Option (Fin 2)) L:=MvPolynomial.aeval g
 have htrans:translation i=(MvPolynomial.optionEquivLeft L (Fin 2)).toAlgHom.comp f:=by
  apply MvPolynomial.algHom_ext
  intro j
  by_cases hj:j=i<;>simp[translation,f,g,hj]
 have hg (j:Fin 2):(g j).totalDegree≤1:=by
  by_cases hj:j=i
  · simpa[g,hj] using (MvPolynomial.totalDegree_add
     (MvPolynomial.X (some j):MvPolynomial (Option (Fin 2)) L)
     (MvPolynomial.X none))
  · simp[g,hj]
 have hf:(f P).totalDegree≤P.totalDegree:=by
  conv_lhs=>rw[P.as_sum]
  rw[map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  change (MvPolynomial.aeval g (MvPolynomial.monomial m (P.coeff m))).totalDegree≤_
  rw[MvPolynomial.aeval_monomial]
  refine(MvPolynomial.totalDegree_mul _ _).trans ?_
  rw[MvPolynomial.algebraMap_eq,MvPolynomial.totalDegree_C,zero_add,Finsupp.prod]
  refine(MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun j _=> ?_)) (MvPolynomial.le_totalDegree hm)
  exact(MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m j) (hg j))
 change ((translation i P).coeff r).totalDegree≤_
 rw[htrans]
 exact(MvPolynomial.totalDegree_coeff_optionEquivLeft_le L (Fin 2) (f P) r).trans hf
theorem l23{h:ℕ}(D:dZ0 h){s:Shape}{W:ℕ}{Q:Source}
  (hQ:Q∈aB9 h s W)(i:Fin 2)(r:ℕ):
  asp D i r Q∈aB9 h s (W+2*h*r):=by
 classical
 intro j k a e he
 simp only[asp,l3E,l5f,RingHom.comp_apply]
 rw[coeff_C_mul,coeff_C_mul,coeff_mul,MvPolynomial.coeff_sum]
 simp only[l7y,coeff_map,MvPolynomial.coeff_C_mul,l7u,l5B]
 apply Finset.sum_eq_zero
 rintro ⟨b,c⟩ hbc
 by_cases hb:(D.block i^(2*r)).coeff b=0
 · simp[hb]
 have hbdeg:b≤2*h*r:=by
  have hb':=le_natDegree_of_ne_zero hb
  rw[natDegree_pow,D.degree] at hb'
  simpa[Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hb'
 have hbc':b+c=a:=by
  simpa only[Finset.HasAntidiagonal.mem_antidiagonal] using hbc
 let A:=((Q.coeff j).coeff k).coeff c
 change (D.block i^(2*r)).coeff b*(kfS i r A).coeff e=0
 by_contra hne
 have hseed:(kfS i r A).coeff e≠0:=fun hz=>hne (by simp[hz])
 have ht:l67 e≤A.totalDegree:=
  (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hseed)).trans
   (l6V i r A)
 have hAnz:A≠0:=fun hz=>hseed (by simp[hz])
 have hshape:∃d,l75 h s W j k c d:=by
  by_contra hall
  apply hAnz
  apply MvPolynomial.ext
  intro d
  simpa[l3E,A] using hQ j k c d (fun hd=>hall ⟨d,hd⟩)
 obtain⟨d,hs,hj,_,hw⟩:=hshape
 have hseedCap:A.totalDegree≤ s.U:=by
  rw[MvPolynomial.totalDegree,Finset.sup_le_iff]
  intro d hd
  by_contra hbad
  exact(MvPolynomial.mem_support_iff.mp hd) (hQ j k c d (fun hd'=>hbad hd'.2.2.1))
 exact he ⟨hs,hj,ht.trans hseedCap,by omega⟩
end
end kbD
end
section
set_option maxSynthPendingDepth 16
namespace kbE
noncomputable section
open K1 a6C dZW Polynomial
open scoped BigOperators Polynomial
section
abbrev Seed(R:Type) [CommSemiring R]:=MvPolynomial (Fin 2) R
abbrev kbN(F:Type) [Field F]:=FractionRing (Seed F)
abbrev l2z(R:Type) [Semiring R]:=Polynomial (Polynomial (Polynomial R))
abbrev l2Y(R:Type) [CommSemiring R]:=l2z (Seed R)
abbrev Exponent:=Fin 2 →₀ ℕ
def l7r{R:Type} [CommSemiring R](P:l2Y R)
  (j i a:ℕ)(e:Exponent):R:=
 (((P.coeff j).coeff i).coeff a).coeff e
def l2W{R:Type} [CommSemiring R](s:Shape)(P:l2Y R):Prop:=
 ∀j i a e,l7r P j i a e≠0→i+j≤ s.B∧j≤ s.J∧l67 e≤ s.U
def l5C{R S:Type} [CommSemiring R][CommSemiring S](f:R →+* S):
  l2Y R →+* l2Y S:=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (MvPolynomial.map f)))
def l2V{F:Type} [Field F](U d:ℕ)(side:Fin 2)(g:Seed F):Prop:=
 ∀e,g.coeff e≠0→e (ke9 side)≤U∧e side+e (ke9 side)≤U+d
private def l7K{R S A:Type} [CommSemiring R][CommSemiring S]
  [CommSemiring A][Algebra R S][Algebra R A]
  (base:S →ₐ[R] A)(y v:A):Polynomial (Polynomial S) →ₐ[R] A:=
 eval₂AlgHom (eval₂AlgHom base y (fun _=>Commute.all _ _))
  v (fun _=>Commute.all _ _)
def forward{F:Type} [Field F](H:(Polynomial F))(lift:(Polynomial (kbN F))):
  l2Y F →ₐ[F] l2z (kbN F):=
 let H':=H.map (algebraMap F (kbN F))
 let c:(Polynomial (kbN F)) →+* l2z (kbN F):=l5f
 let l6A:l2z (kbN F):=C (Polynomial.X (R:=Polynomial (kbN F)))
 let d0D:l2z (kbN F):=Polynomial.X
 let coeffs:(Polynomial (Seed F)) →ₐ[F] (Polynomial (kbN F)):=
  Polynomial.mapAlgHom (IsScalarTower.toAlgHom F (Seed F) (kbN F))
 let base:=(IsScalarTower.toAlgHom F (Polynomial (kbN F)) (l2z (kbN F))).comp coeffs
 l7K base (c H'*l6A+c lift)
  (c H'*d0D+c H'.derivative*l6A+c lift.derivative)
def l2P{F:Type} [Field F](s:Shape)(H:(Polynomial F))
  (lift:(Polynomial (kbN F)))(P:l2Y F):Prop:=
 (l5f ((H.map (algebraMap F (kbN F)))^(s.B+s.J)):
  l2z (kbN F))∣forward H lift P
abbrev Grade(s:Shape):=Fin (s.B+1)
abbrev l2y(s:Shape) (q:ℕ):=Fin (min q s.J+1)
abbrev l2N(s:Shape) (q:ℕ):=Fin (s.B+s.J-q)×l2y s q
def l8g{F:Type} [Field F](s:Shape)(q:ℕ)
  (f:l2y s q→(Polynomial F))(k:l2y s q):(Polynomial F):=
 ∑j,if k.val≤j.val then
  f j*Polynomial.C (R:=F) (j.val.choose k.val:F) *
   (Polynomial.X (R:=F))^(q-j.val+k.val) else 0
def residue{F:Type} [Field F](side:Fin 2)(a b c:F):kbN F:=
 let z:=algebraMap (Seed F) (kbN F) (MvPolynomial.X side)
 algebraMap F (kbN F) a*z /
  (algebraMap F (kbN F) b+algebraMap F (kbN F) c*z)
structure l2X{F:Type} [Field F] (h:ℕ) (H:(Polynomial F))
  (lift:(Polynomial (kbN F))) where
 root:Fin (2*h)→F
 side:Fin (2*h)→Fin 2
 a:Fin (2*h)→F
 b:Fin (2*h)→F
 c:Fin (2*h)→F
 distinct:Function.Injective root
 factorization:H= ∏t,(Polynomial.X (R:=F)-Polynomial.C (root t))
 afN:∀t,H.eval (root t)=0
 simple:∀t,H.derivative.eval (root t)≠0
 dNz:∀t,b t≠0
 l3z:∀t,lift.eval (algebraMap F (kbN F) (root t)) =
  residue (side t) (a t) (b t) (c t)
abbrev Parameter:=(Polynomial L)
abbrev kbC:=AlgebraicClosure (FractionRing Parameter)
def kgn:Parameter →+* L:=Polynomial.evalRingHom 0
def genericPoint:Parameter →+* kbC:=
 (algebraMap (FractionRing Parameter) kbC).comp
  (algebraMap Parameter (FractionRing Parameter))
def liftAt{F:Type} [Field F](point:Parameter →+* F)(num:(Polynomial (Seed Parameter)))
  (den:Seed Parameter):(Polynomial (kbN F)):=
 (algebraMap (Seed F) (kbN F) (MvPolynomial.map point den))⁻¹ •
  num.map ((algebraMap (Seed F) (kbN F)).comp (MvPolynomial.map point))
structure l2R{h:ℕ} (D:dZ0 h) (Crt:dZR D) where
 H:(Polynomial Parameter)
 num:(Polynomial (Seed Parameter))
 den:Seed Parameter
 monic:H.Monic
 l7C:H.map kgn=kfk D
 kgl:MvPolynomial.map kgn den≠0
 kgm:liftAt kgn num den=l3Y Crt
 l4Z:MvPolynomial.map genericPoint den≠0
 l40:l2X h (H.map genericPoint) (liftAt genericPoint num den)
end
section
def l6B{F:Type} [Field F](j i a:ℕ)(e:Exponent):
  l2Y F →ₗ[F] F where
 toFun P:=l7r P j i a e
 map_add' P Q:=by simp[l7r]
 map_smul' b P:=by simp[l7r,Polynomial.coeff_smul]
theorem l7m{R S:Type} [CommSemiring R][CommSemiring S]
  (f:R →+* S){s:Shape}{P:l2Y R}(h:l2W s P):
  l2W s (l5C f P):=by
 intro j i a e hne
 apply h j i a e
 intro hz
 apply hne
 simpa[l7r,l5C,Polynomial.coeff_map,MvPolynomial.coeff_map] using
  (congrArg f hz).trans (map_zero f)
theorem l7l{F ι:Type} [Field F][Fintype ι]
  {s:Shape}{P:ι→l2Y F}(hP:∀i,l2W s (P i))(v:ι→F):
  l2W s (Fintype.linearCombination F P v):=by
 intro j i a e hne
 by_contra hbad
 apply hne
 change l6B j i a e (Fintype.linearCombination F P v)=0
 rw[Fintype.linearCombination_apply,map_sum]
 apply Finset.sum_eq_zero
 intro k _
 have he:l7r (P k) j i a e=0:=by
  by_contra hz
  exact hbad (hP k j i a e hz)
 rw[map_smul]
 change v k•l7r (P k) j i a e=0
 rw[he,smul_zero]
private abbrev l2v(B M U:ℕ):=
 Fin (B+1)×Fin (B+1)×Fin (M+1)×(Fin 2→Fin (U+1))
theorem l3S(h:ℕ)(word:I→ L)(s:Shape)(W:ℕ):
  Module.Finite L (l3R h word s W):=by
 classical
 let M:=W+(s.B+s.J)*(2*h)+s.J
 let f:l3R h word s W →ₗ[L] (l2v s.B M s.U→ L):=
  LinearMap.pi fun u=>
   (l6B u.1.val u.2.1.val u.2.2.1.val
    (Finsupp.equivFunOnFinite.symm fun k=>(u.2.2.2 k).val)).comp
     (l3R h word s W).subtype
 have hzero (Q:l3R h word s W) (hQ:f Q=0):Q=0:=by
  obtain⟨P,hP⟩:=Q
  have hA:P∈aB9 h s W:=hP.1
  apply Subtype.ext
  change P=0
  apply Polynomial.ext
  intro j
  rw[Polynomial.coeff_zero]
  apply Polynomial.ext
  intro i
  rw[Polynomial.coeff_zero]
  apply Polynomial.ext
  intro a
  rw[Polynomial.coeff_zero]
  apply MvPolynomial.ext
  intro e
  simp only[AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  change l3E P j i a e=0
  by_cases he:l75 h s W j i a e
  · obtain⟨hB,hJ,hU,hW⟩:=he
    have hM:a≤M:=by dsimp[M];omega
    have hU' (k:Fin 2):e k≤ s.U:=by
     apply le_trans _ hU
     rw[l67,Finsupp.sum_fintype _ _ (by simp)]
     exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ k)
    let u:l2v s.B M s.U:=
     (⟨j,by omega⟩,⟨i,by omega⟩,⟨a,by omega⟩,
      fun k=>⟨e k,Nat.lt_succ_of_le (hU' k)⟩)
    have hz:=congrFun hQ u
    change l3E P j i a (Finsupp.equivFunOnFinite.symm (fun k=>e k))=0 at hz
    exact(Finsupp.equivFunOnFinite.symm_apply_apply e) ▸ hz
  · exact hA j i a e he
 apply Module.Finite.of_injective f
 intro P Q hPQ
 apply sub_eq_zero.mp
 exact hzero (P-Q) (by rw[map_sub,hPQ,sub_self])
theorem l3T{h:ℕ}{word:I→ L}{s:Shape}{W:ℕ}
  {P:Source}(hP:P∈l3R h word s W):l2W s P:=by
 intro j i a e hn
 have he:l75 h s W j i a e:=by
  by_contra hf
  exact hn (hP.1 j i a e hf)
 exact⟨he.1,he.2.1,he.2.2.1⟩
private abbrev l2Z(U d:ℕ):=
 Σ k:Fin (U+1),Fin (d+k.val+1)
private def l8e{U d:ℕ}(side:Fin 2)(k:l2Z U d):Exponent:=
 Finsupp.equivFunOnFinite.symm (fun t=>if t=side then k.2.val else U-k.1.val)
private theorem l8d(U d:ℕ):
  Fintype.card (l2Z U d)=triangle U+(U+1)*d:=by
 rw[Fintype.card_sigma]
 simp only[Fintype.card_fin]
 simp_rw [show ∀k:Fin (U+1),d+k.val+1=(k.val+1)+d by omega]
 rw[Finset.sum_add_distrib]
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 congr 1
 rw[Fin.sum_univ_eq_sum_range (fun k:ℕ=>k+1)]
 have hsum:=Finset.sum_range_id (U+2)
 rw[Finset.sum_range_succ'] at hsum
 simpa[triangle,Nat.mul_comm (U+2) (U+1),Nat.add_comm 1] using hsum
theorem l7b(F:Type)[Field F](U d:ℕ)(side:Fin 2):
  ∃read:Seed F →ₗ[F] (Fin (triangle U+(U+1)*d)→F),
   ∀g,l2V U d side g→ read g=0→ g=0:=by
 classical
 let eq:=Fintype.equivFinOfCardEq (l8d U d)
 let read:Seed F →ₗ[F] (Fin (triangle U+(U+1)*d)→F):=
  LinearMap.pi fun k=>MvPolynomial.lcoeff F (l8e side (eq.symm k))
 refine⟨read, ?_⟩
 intro g hg hzero
 apply MvPolynomial.ext
 intro e
 simp only[AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
 by_contra hn
 obtain⟨ho,ht⟩:=hg e hn
 let k:l2Z U d:=
  ⟨⟨U-e (ke9 side),by omega⟩,⟨e side,by dsimp;omega⟩⟩
 have he:l8e side k=e:=by
  ext t
  simp only[l8e,Finsupp.coe_equivFunOnFinite_symm]
  by_cases hts:t=side
  · simp[hts,k]
  · have hto:t=ke9 side:=by
     fin_cases t<;>fin_cases side<;>simp_all[ke9]
    rw[ite_eq_right hts,hto]
    exact Nat.sub_sub_self ho
 have hz:=congrFun hzero (eq k)
 change g.coeff (l8e side (eq.symm (eq k)))=0 at hz
 rw[eq.symm_apply_apply,he] at hz
 exact hn hz
end
end
end kbE
end
section
namespace kbD
noncomputable section
open K1 a6C dZW Polynomial
open scoped Polynomial
def c1:Prop:=
 ∀h (D:dZ0 h) (word:I→ L) s, ∀Q∈awu word s, ∀i r,
  asp D i r Q∈awu word s
def c2:Prop:=
 ∀h (D:dZ0 h) (Crt:dZR D) s, ∀Q∈l6f Crt s, ∀i r,
  asp D i r Q∈l6f Crt s
def l4r(i:Fin 2)(r:ℕ):Jet →ₗ[FX] Jet:=
 mapCoeffs (mapCoeffs (kfS i r))
theorem l4s(i:Fin 2)(r:ℕ)(P:Jet):
  l4r i r P=lF7 i r P:=rfl
private theorem l74{R S:Type*} [CommSemiring R][CommSemiring S]
  (f:R →+* S)(i:Fin 2)(P:MvPolynomial (Fin 2) R):
  (translation i P).map (MvPolynomial.map f)=translation i (MvPolynomial.map f P):=by
 let a:=(Polynomial.mapRingHom (MvPolynomial.map f)).comp (translation (R:=R) i).toRingHom
 let b:=(translation (R:=S) i).toRingHom.comp (MvPolynomial.map f)
 have hab:a=b:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[a,b,translation,MvPolynomial.algebraMap_eq]
  · intro j
    by_cases hj:j=i<;>simp[a,b,translation,hj]
 exact DFunLike.congr_fun hab P
private theorem l6U{R S:Type*} [CommSemiring R][CommSemiring S]
  (f:R →+* S)(i:Fin 2)(r:ℕ)(P:MvPolynomial (Fin 2) R):
  MvPolynomial.map f (kfS i r P)=kfS i r (MvPolynomial.map f P):=by
 change MvPolynomial.map f ((translation i P).coeff r) =
  (translation i (MvPolynomial.map f P)).coeff r
 rw[←coeff_map,l74]
private def ξ:FX:=algebraMap (Polynomial L) FX (Polynomial.X (R:=L))
private def l3n:(Polynomial ftJ) →ₐ[L] Seeds:=
 eval₂AlgHom (MvPolynomial.mapAlgHom (Algebra.ofId L FX))
  (MvPolynomial.C ξ) (fun _=>Commute.all _ _)
private theorem l3o(i:Fin 2)(r:ℕ)(Q:(Polynomial ftJ)):
  l3n (mapCoeffs (kfS i r) Q)=kfS i r (l3n Q):=by
 induction Q using Polynomial.induction_on' with
 | add P Q hp hq=>
  rw[map_add,map_add,map_add,map_add,hp,hq]
 | monomial n a=>
  rw[mapCoeffs_monomial]
  change (monomial n (kfS i r a)).eval₂ (MvPolynomial.map (algebraMap L FX))
   (MvPolynomial.C ξ)=kfS i r
   ((monomial n a).eval₂ (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C ξ))
  rw[eval₂_monomial,eval₂_monomial, ←map_pow]
  simp only[mul_comm _ (MvPolynomial.C (ξ^n)), ←MvPolynomial.smul_eq_C_mul,
   map_smul,l6U]
private theorem l3w(i:Fin 2)(r:ℕ)(Q:Source):
  l3t (l7u i r Q)=l4r i r (l3t Q):=by
 apply Polynomial.ext
 intro j
 apply Polynomial.ext
 intro k
 change ((Polynomial.mapAlgHom (Polynomial.mapAlgHom l3n)
  (l7u i r Q)).coeff j).coeff k =
   ((l4r i r (Polynomial.mapAlgHom (Polynomial.mapAlgHom l3n) Q)).coeff j).coeff k
 simp only[l7u,l4r,coeff_mapAlgHom_apply,l5B]
 exact l3o i r ((Q.coeff j).coeff k)
private theorem l3p(E:(Polynomial L)):
  l3n (l7y E)=MvPolynomial.C (algebraMap (Polynomial L) FX E):=by
 change (E.map MvPolynomial.C).eval₂ (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C ξ)=_
 rw[eval₂_map]
 have hc:(MvPolynomial.map (algebraMap L FX)).comp
   (MvPolynomial.C:L →+* ftJ)=MvPolynomial.C.comp (algebraMap L FX):=by
  ext a
  simp
 rw[hc]
 exact eval₂_algebraMap_X E
  ((IsScalarTower.toAlgHom L FX Seeds).comp (IsScalarTower.toAlgHom L (Polynomial L) FX))
theorem l3v{h:ℕ}(D:dZ0 h)(i:Fin 2)(r:ℕ)(Q:Source):
  l3t (asp D i r Q) =
   (algebraMap (Polynomial L) FX (D.block i^(2*r)))•l4r i r (l3t Q):=by
 rw[asp,map_mul,l3w]
 change Polynomial.map (Polynomial.mapRingHom l3n.toRingHom)
  (C (C (l7y (D.block i^(2*r)))))*_=_
 rw[Polynomial.map_C]
 change C (Polynomial.map l3n.toRingHom (C (l7y (D.block i^(2*r)))))*_=_
 rw[Polynomial.map_C]
 change C (C (l3n (l7y (D.block i^(2*r)))))*_=_
 rw[l3p,Algebra.smul_def]
 rfl
end
end kbD
end
section
set_option maxSynthPendingDepth 16
namespace kbE
noncomputable section
section
open a6C Polynomial
theorem kgp{m n:ℕ}(M:Matrix (Fin m) (Fin n) Parameter):
  (M.map kgn).rank≤(M.map genericPoint).rank:=by
 classical
 let B:=M.map kgn
 let f:=B.mulVecLin
 let k:=B.rank
 let e:LinearMap.range f ≃ₗ[L] (Fin k→ L):=
  (Module.finBasis L (LinearMap.range f)).equivFun
 obtain⟨right,hr⟩:=f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
 obtain⟨left,hl⟩:=(LinearMap.range f).subtype.exists_leftInverse_of_injective
  (LinearMap.range f).ker_subtype
 let U:Matrix (Fin k) (Fin m) L:=(e.toLinearMap.comp left).toMatrix'
 let V:Matrix (Fin n) (Fin k) L:=(right.comp e.symm.toLinearMap).toMatrix'
 have hB:U*B*V=1:=by
  apply(Matrix.toLin' (R:=L)).injective
  rw[Matrix.toLin'_one,Matrix.toLin'_mul,Matrix.toLin'_mul]
  simp only[U,V,Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  change e (left (f (right (e.symm v))))=v
  have hright:=LinearMap.congr_fun hr (e.symm v)
  have hleft:=LinearMap.congr_fun hl (e.symm v)
  change f.rangeRestrict (right (e.symm v))=e.symm v at hright
  change left (f.range.subtype (e.symm v))=e.symm v at hleft
  change e (left (f.range.subtype (f.rangeRestrict (right (e.symm v)))))=v
  rw[hright,hleft,e.apply_symm_apply]
 let U₀:=U.map (Polynomial.C (R:=L))
 let V₀:=V.map (Polynomial.C (R:=L))
 let S:=U₀*M*V₀
 have hS:S.map kgn=1:=by
  rw[Matrix.map_mul,Matrix.map_mul]
  have hU:U₀.map kgn=U:=by
   ext i j
   simp[U₀,Matrix.map_apply,kgn]
  have hV:V₀.map kgn=V:=by
   ext i j
   simp[V₀,Matrix.map_apply,kgn]
  rw[hU,hV]
  exact hB
 have amJ:S.det≠0:=by
  intro hz
  have he:=kgn.map_det S
  change kgn S.det=(S.map kgn).det at he
  rw[hS,hz,map_zero,Matrix.det_one] at he
  exact zero_ne_one he
 have hg:(S.map genericPoint).det≠0:=by
  change (genericPoint.mapMatrix S).det≠0
  rw[←genericPoint.map_det]
  have hinj:Function.Injective genericPoint:=
   (algebraMap (FractionRing Parameter) kbC).injective.comp
    (IsFractionRing.injective Parameter (FractionRing Parameter))
  intro hz
  exact amJ (hinj (hz.trans (map_zero genericPoint).symm))
 calc
  B.rank=(S.map genericPoint).rank:=by
   rw[Matrix.rank_of_det_ne_zero hg,Fintype.card_fin]
  _≤(M.map genericPoint).rank:=by
   rw[Matrix.map_mul,Matrix.map_mul]
   exact(Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
end
section
open K1 a6C dZW Polynomial
open scoped BigOperators Polynomial
def c4:Prop:=
 ∀{h:ℕ} {D:dZ0 h} {Crt:dZR D} (E:l2R D Crt)
  (s:Shape)(ι:Type)[Fintype ι](P:ι→ Source),
  (∀k,l2W s (P k)) →
  ∃n:ℕ, ∃M:Matrix (Fin n) ι Parameter,
   (∀v:ι→ L,(M.map kgn).mulVec v=0↔
    l2P s (kfk D) (l3Y Crt) (Fintype.linearCombination L P v)) ∧
   ∀v:ι→kbC,(M.map genericPoint).mulVec v=0↔
    l2P s (E.H.map genericPoint) (liftAt genericPoint E.num E.den)
     (Fintype.linearCombination kbC (fun k=>l5C (genericPoint.comp (Polynomial.C (R:=L))) (P k)) v)
theorem l6g{F:Type} [Field F](s:Shape){h:ℕ}
  {H:(Polynomial F)}{lift:(Polynomial (kbN F))}(G:l2X h H lift)
  (P:l2Y F)
  (hd:∀t,(l5f ((Polynomial.X (R:=kbN F) -
    Polynomial.C (algebraMap F (kbN F) (G.root t)))^(s.B+s.J)):
   l2z (kbN F))∣forward H lift P):
  l2P s H lift P:=by
 let r:Fin (2*h)→(Polynomial (kbN F)):=fun t=>
  Polynomial.X-Polynomial.C (algebraMap F (kbN F) (G.root t))
 have hr:Pairwise (Function.onFun IsCoprime r):=
  Polynomial.pairwise_coprime_X_sub_C
   ((algebraMap F (kbN F)).injective.comp G.distinct)
 have hcop:Pairwise (Function.onFun IsCoprime
   (fun t=>(l5f (r t^(s.B+s.J)):l2z (kbN F)))):=by
  intro t u hne
  exact((hr hne).pow).map l5f
 have hp:=Fintype.prod_dvd_of_coprime hcop hd
 have hprod:H.map (algebraMap F (kbN F))= ∏t,r t:=by
  rw[G.factorization,Polynomial.map_prod]
  simp[r]
 unfold l2P
 rw[hprod, ←Finset.prod_pow,map_prod]
 exact hp
end
end
end kbE
end
end
section
namespace l2D
noncomputable section
open K1 a6C dZW kbD Polynomial
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
def l7f{A B:Type*} [CommSemiring A][CommSemiring B]
  (f:A →+* PowerSeries B):(Polynomial A) →+* PowerSeries ((Polynomial B)):=
 eval₂RingHom ((PowerSeries.map Polynomial.C).comp f) (PowerSeries.C Polynomial.X)
@[simp] theorem l7g {A B:Type*} [CommSemiring A] [CommSemiring B]
  (f:A →+* PowerSeries B)(a:A):
  l7f f (C a)=PowerSeries.map Polynomial.C (f a):=
 eval₂_C _ _
@[simp] theorem l7h {A B:Type*} [CommSemiring A] [CommSemiring B]
  (f:A →+* PowerSeries B):
  l7f f Polynomial.X=PowerSeries.C Polynomial.X:=
 eval₂_X _ _
theorem l7i{A B R:Type*} [CommSemiring A][CommSemiring B]
  [Semiring R][Module R A][Module R B]
  (f:A →+* PowerSeries B)(g:A →ₗ[R] B)(r:ℕ)
  (hg:∀a,PowerSeries.coeff r (f a)=g a)(P:(Polynomial A)):
  PowerSeries.coeff r (l7f f P)=mapCoeffs g P:=by
 induction P using Polynomial.induction_on' with
 | add P Q hp hq=>simp only[map_add,hp,hq]
 | monomial n a=>
  rw[mapCoeffs_monomial, ←C_mul_X_pow_eq_monomial,map_mul,map_pow,l7g,
   l7h, ←map_pow,PowerSeries.coeff_mul_C,PowerSeries.coeff_map,hg,
   C_mul_X_pow_eq_monomial]
theorem l7k{A B:Type*} [CommSemiring A][CommSemiring B]
  (f:B →+* PowerSeries B)(g:A →+* B)
  (hf:∀a,f (g a)=PowerSeries.C (g a))(P:(Polynomial A)):
  l7f f (P.map g)=PowerSeries.C (P.map g):=by
 have he:(l7f f).comp (Polynomial.mapRingHom g) =
   PowerSeries.C.comp (Polynomial.mapRingHom g):=by
  apply Polynomial.ringHom_ext
  · intro a
    simp[hf]
  · simp
 exact DFunLike.congr_fun he P
theorem l7j{A:Type*} [CommSemiring A]
  (f:A →+* PowerSeries A)(hf:∀a,PowerSeries.constantCoeff (f a)=a)
  (P:(Polynomial A)):PowerSeries.constantCoeff (l7f f P)=P:=by
 have he:PowerSeries.constantCoeff.comp (l7f f)=RingHom.id (Polynomial A):=by
  apply Polynomial.ringHom_ext
  · intro a
    have hfa:PowerSeries.coeff 0 (f a)=a:=
     (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (hf a)
    simp[←PowerSeries.coeff_zero_eq_constantCoeff_apply,hfa]
  · simp
 exact DFunLike.congr_fun he P
def l7v(i:Fin 2):ftJ →+* PowerSeries ftJ:=
 Polynomial.coeToPowerSeries.ringHom.comp (translation i).toRingHom
def l7w(i:Fin 2):Source →+* PowerSeries Source:=
 l7f (l7f (l7f (l7v i)))
theorem l7x(i:Fin 2)(r:ℕ)(Q:Source):
  PowerSeries.coeff r (l7w i Q)=l7u i r Q:=by
 unfold l7w l7u
 apply l7i (R:=L)
 intro P
 apply l7i (R:=L)
 intro p
 apply l7i (R:=L)
 intro a
 exact Polynomial.coeff_coe (φ:=translation i a) r
def l41(i:Fin 2):ftJ →+* PowerSeries SeedField:=
 (PowerSeries.map (algebraMap ftJ SeedField)).comp (l7v i)
theorem l42(i:Fin 2)(P:ftJ):
  PowerSeries.constantCoeff (l41 i P)=algebraMap ftJ SeedField P:=by
 have he:PowerSeries.constantCoeff.comp (l41 i) =
   algebraMap ftJ SeedField:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp[l41,l7v,translation,MvPolynomial.algebraMap_eq]
  · intro j
    by_cases hj:j=i<;>simp[l41,l7v,translation,hj]
 exact DFunLike.congr_fun he P
def kfY(i:Fin 2):SeedField →+* PowerSeries SeedField:=
 IsLocalization.lift (M:=nonZeroDivisors ftJ) (S:=SeedField)
  (g:=l41 i) fun a=>
   PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw[l42,isUnit_iff_ne_zero]
    simpa only[map_zero] using
     (IsFractionRing.injective ftJ SeedField).ne (nonZeroDivisors.ne_zero a.prop))
@[simp] theorem l62 (i:Fin 2) (a:ftJ):
  kfY i (algebraMap ftJ SeedField a)=l41 i a:=
 IsLocalization.lift_eq _ _
theorem l64(i:Fin 2)(a:SeedField):
  PowerSeries.constantCoeff (kfY i a)=a:=by
 have he:PowerSeries.constantCoeff.comp (kfY i)=RingHom.id SeedField:=by
  apply IsLocalization.ringHom_ext (M:=nonZeroDivisors ftJ)
  apply RingHom.ext
  intro P
  simp[l42]
 exact DFunLike.congr_fun he a
theorem l63(i:Fin 2)(a:L):
  kfY i (algebraMap L SeedField a)=PowerSeries.C (algebraMap L SeedField a):=by
 rw[IsScalarTower.algebraMap_apply L ftJ SeedField,l62]
 simp[l41,l7v,translation,MvPolynomial.algebraMap_eq]
theorem l66(i j:Fin 2)(hji:j≠i)(P:(Polynomial L)):
  kfY i (kfW j P)=PowerSeries.C (kfW j P):=by
 have he:(kfY i).comp (kfW j).toRingHom =
   PowerSeries.C.comp (kfW j).toRingHom:=by
  apply Polynomial.ringHom_ext
  · intro a
    change kfY i (kfW j (C a))=PowerSeries.C (kfW j (C a))
    simpa[kfW] using l63 i a
  · change kfY i (kfW j Polynomial.X)=PowerSeries.C (kfW j Polynomial.X)
    simp[kfW,l41,l7v,translation,hji]
 exact DFunLike.congr_fun he P
theorem l65(i:Fin 2)(a:SeedField)
  (ha:kfY i a=PowerSeries.C a):
  kfY i a⁻¹=PowerSeries.C a⁻¹:=by
 by_cases hz:a=0
 · simp[hz]
 apply(isUnit_iff_ne_zero.mpr hz |>.map (PowerSeries.C (R:=SeedField))).mul_left_cancel
 rw[←ha, ←map_mul,mul_inv_cancel₀ hz,map_one,ha, ←map_mul,mul_inv_cancel₀ hz,map_one]
theorem l6I{R:Type*} [CommSemiring R](a b:R):
  PowerSeries.rescale a (PowerSeries.C b)=PowerSeries.C b:=by
 apply PowerSeries.ext
 intro n
 cases n<;>simp[PowerSeries.coeff_C]
theorem l6J{R:Type*} [CommRing R](a b:R)
  (F:PowerSeries R)(hF:PowerSeries.constantCoeff F=b):
  ∃B,PowerSeries.rescale a F=PowerSeries.C b+PowerSeries.C a*B:=by
 have hd:(PowerSeries.X:PowerSeries R)∣F-PowerSeries.C b:=by
  rw[PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,hF,sub_self]
 obtain⟨U,hU⟩:=hd
 have he:=congrArg (PowerSeries.rescale a) hU
 rw[map_sub,l6I,map_mul,PowerSeries.rescale_X,mul_assoc] at he
 exact⟨PowerSeries.X*PowerSeries.rescale a U,by rw[←he];ring⟩
end
end l2D
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
section
namespace kbF
noncomputable section
open K1 a6C dZW kbE Polynomial
open scoped BigOperators Polynomial
def keQ{h:ℕ}(D:dZ0 h)(i:Fin 2):(Polynomial Parameter):=
 (D.block i).map C+C (Polynomial.X (R:=L))
def l5R{h:ℕ}(D:dZ0 h):(Polynomial Parameter):=
 keQ D 0*keQ D 1
theorem keS{h:ℕ}(D:dZ0 h)(i:Fin 2):
  (keQ D i).map kgn=D.block i:=by
 have hc:kgn.comp (C (R:=L))=RingHom.id L:=
  RingHom.ext fun a=>eval_C
 rw[keQ,Polynomial.map_add,map_map,hc,map_id,Polynomial.map_C]
 simp[kgn]
theorem keR{h:ℕ}(hh:0<h)(D:dZ0 h)(i:Fin 2):
  IsMonicOfDegree (keQ D i) h:=by
 have hb:IsMonicOfDegree ((D.block i).map (C (R:=L))) h:=
  ⟨((D.monic i).natDegree_map _).trans (D.degree i),(D.monic i).map _⟩
 exact hb.add_right (by simpa using hh)
theorem fyV:Function.Injective genericPoint:=
 (algebraMap (FractionRing Parameter) kbC).injective.comp
  (IsFractionRing.injective Parameter (FractionRing Parameter))
abbrev kcC:L →+* kbC:=genericPoint.comp (C (R:=L))
abbrev kdv{h:ℕ} (D:dZ0 h) (i:Fin 2):(Polynomial kbC):=
 (keQ D i).map genericPoint
private theorem l4X{h:ℕ}(D:dZ0 h)(i:Fin 2):
  kdv D i=(D.block i).map kcC+C (genericPoint Polynomial.X):=by
 unfold kdv keQ
 rw[Polynomial.map_add,map_map,Polynomial.map_C]
theorem other_invol(i:Fin 2):ke9 (ke9 i)=i:=by
 fin_cases i<;>decide
theorem kgz{R:Type*} [AddCommMonoid R](f:Fin 2→R)(i:Fin 2):
  (∑j,f j)=f i+f (ke9 i):=by
 rw[Fin.sum_univ_two]
 fin_cases i
 · rfl
 · exact add_comm _ _
theorem l3X{h:ℕ}(D:dZ0 h)(i:Fin 2):
  IsCoprime (D.block i) (D.block (ke9 i)):=by
 fin_cases i
 · exact D.coprime
 · exact D.coprime.symm
private theorem l36{h:ℕ}(hlo:0<h)(hhi:h<K1.p)
  (D:dZ0 h)(i:Fin 2):(D.block i).derivative≠0:=by
 let _:CharP L K1.p:=charP_of_injective_ringHom (algebraMap K L).injective K1.p
 have hn:(h:L)≠0:=fun hz=>
  (not_le_of_gt hhi) (Nat.le_of_dvd hlo ((CharP.cast_eq_zero_iff _ _ _).mp hz))
 intro hd
 have he:=congrArg (fun f:(Polynomial L)=>f.coeff (h-1)) hd
 have hh:h-1+1=h:=by omega
 have hlead:(D.block i).coeff h=1:=by
  simpa only[←coeff_natDegree,D.degree i] using (D.monic i).leadingCoeff
 rw[coeff_derivative,hh,hlead,one_mul,coeff_zero] at he
 have hcast:((h-1:ℕ):L)+1=(h:L):=by
  simpa only[Nat.cast_add,Nat.cast_one] using congrArg (fun n:ℕ=>(n:L)) hh
 exact hn (hcast.symm.trans he)
private theorem l6K{h:ℕ}(D:dZ0 h)(i:Fin 2)(x:L):
  (kdv D i).eval (kcC x)≠0:=by
 rw[l4X,eval_add,eval_map_apply,eval_C]
 change genericPoint (C ((D.block i).eval x))+genericPoint Polynomial.X≠0
 rw[←map_add, ←map_zero kbE.genericPoint]
 intro he
 have hc:=congrArg (fun P:Parameter=>P.coeff 1) (fyV he)
 simp at hc
private theorem l4J{h:ℕ}(D:dZ0 h)(i:Fin 2)
  {α:kbC}(hr:(kdv D i).eval α=0)
  {f:(Polynomial L)}(hf:f≠0):(f.map kcC).eval α≠0:=by
 intro he
 obtain⟨x,rfl⟩:=(IsAlgClosed.splits f).mem_range_of_isRoot hf he
 exact l6K D i x hr
theorem l51{h:ℕ}(hh:0<h)(D:dZ0 h)
  (i:Fin 2){α:kbC}(hr:(kdv D i).eval α=0):
  (kdv D (ke9 i)).eval α≠0:=by
 have hdiff:D.block i-D.block (ke9 i)≠0:=by
  intro he
  have hu:=l3X D i
  rw[←sub_eq_zero.mp he] at hu
  exact not_isUnit_of_natDegree_pos _ (by simpa[D.degree] using hh) (isCoprime_self.mp hu)
 intro ho
 apply l4J D i hr hdiff
 rw[Polynomial.map_sub,eval_sub]
 rw[l4X,eval_add,eval_C] at hr ho
 exact sub_eq_zero.mpr (add_right_cancel (hr.trans ho.symm))
theorem kcP{h:ℕ}(hlo:0<h)(hhi:h<K1.p)
  (D:dZ0 h)(i:Fin 2){α:kbC}
  (hr:(kdv D i).eval α=0):(kdv D i).derivative.eval α≠0:=by
 rw[l4X,derivative_add,derivative_C,add_zero,derivative_map]
 exact l4J D i hr (l36 hlo hhi D i)
theorem kcD{h:ℕ}(hh:0<h)(D:dZ0 h)
  (i:Fin 2){α:kbC}(hr:(kdv D i).eval α=0):
  ((D.constant i).map kcC).eval α≠0:=by
 refine l4J D i hr ?_
 intro he
 have hc:=(D.determinant i).of_mul_left_right
 rw[he,isCoprime_zero_left] at hc
 exact not_isUnit_of_natDegree_pos _ (by simpa[D.degree] using hh) hc
def l7q{h:ℕ}(hlo:0<h)(hhi:h<K1.p)(D:dZ0 h)
  (lift:(Polynomial (kbN kbC)))
  (hcentre:∀i α,(kdv D i).eval α=0 →
   ((D.constant i).map kcC).eval α≠0 →
   lift.eval (algebraMap kbC (kbN kbC) α) =
    residue i (-((D.offset i).map kcC).eval α)
     (((D.constant i).map kcC).eval α) (((D.slope i).map kcC).eval α)):
  l2X h ((l5R D).map genericPoint) lift:=by
 classical
 let H:=(l5R D).map genericPoint
 have hblocks:H=kdv D 0*kdv D 1:=by
  simp only[H,l5R,Polynomial.map_mul]
 have hmonic:H.Monic:=
  (((keR hlo D 0).monic.mul (keR hlo D 1).monic).map _)
 have hdegree:H.natDegree=2*h:=by
  have hd (i:Fin 2):(kdv D i).natDegree=h:=
   ((keR hlo D i).monic.natDegree_map _).trans
    (keR hlo D i).natDegree_eq
  have hm (i:Fin 2):(kdv D i).Monic:=
   (keR hlo D i).monic.map _
  rw[hblocks,natDegree_mul (hm 0).ne_zero (hm 1).ne_zero,hd,hd]
  omega
 have hside (α:kbC) (hr:H.eval α=0):
   ∃i,(kdv D i).eval α=0:=by
  rw[hblocks,eval_mul,mul_eq_zero] at hr
  exact hr.elim (fun h=>⟨0,h⟩) (fun h=>⟨1,h⟩)
 have hsimple (α:kbC) (hr:H.eval α=0):H.derivative.eval α≠0:=by
  obtain⟨i,hi⟩:=hside α hr
  have hn:=kcP hlo hhi D i hi
  have ho:=l51 hlo D i hi
  rw[hblocks,derivative_mul,eval_add,eval_mul,eval_mul]
  fin_cases i
  · change (kdv D 0).eval α=0 at hi
    change (kdv D 1).eval α≠0 at ho
    rw[hi,zero_mul,add_zero]
    exact mul_ne_zero hn ho
  · change (kdv D 1).eval α=0 at hi
    change (kdv D 0).eval α≠0 at ho
    rw[hi,mul_zero,zero_add]
    exact mul_ne_zero ho hn
 have hsep:H.Separable:=by
  apply(isCoprime_iff_aeval_ne_zero_of_isAlgClosed kbC kbC H H.derivative).mpr
  intro α
  by_cases he:H.eval α=0
  · exact Or.inr (by simpa using hsimple α he)
  · exact Or.inl (by simpa using he)
 let s:=H.roots.toFinset
 have hcard:Fintype.card s=2*h:=by
  rw[Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots hsep),
   ←(IsAlgClosed.splits H).natDegree_eq_card_roots,hdegree]
 let e:Fin (2*h) ≃ s:=(Fintype.equivFinOfCardEq hcard).symm
 let α:Fin (2*h)→kbC:=fun t=>(e t).val
 have hroot (t:Fin (2*h)):H.eval (α t)=0:=
  (mem_roots hmonic.ne_zero).mp (Multiset.mem_toFinset.mp (e t).property)
 choose i hi using fun t=>hside (α t) (hroot t)
 refine⟨α,i,_,_,_,Subtype.val_injective.comp e.injective, ?_,hroot,
  fun t=>hsimple _ (hroot t),fun t=>kcD hlo D _ (hi t),
  fun t=>hcentre _ _ (hi t) (kcD hlo D _ (hi t))⟩
 rw[e.prod_comp (fun x=>Polynomial.X-C x.val)]
 rw[Finset.prod_coe_sort s (fun x=>Polynomial.X-C x)]
 have hs:s.val=H.roots:=by
  exact(Multiset.toFinset_val _).trans (nodup_roots hsep).dedup
 simpa only[Finset.prod,hs] using (IsAlgClosed.splits H).eq_prod_roots_of_monic hmonic
end
end kbF
end
section
namespace l2I
noncomputable section
open a6C dZW kbE Polynomial
open scoped BigOperators Polynomial
def substitute{R A:Type*} [CommSemiring R][CommSemiring A]
  (base:R →+* A)(y v:A):(Polynomial (Polynomial R)) →+* A:=
 eval₂RingHom (eval₂RingHom base y) v
def abZ{F:Type} [Field F](α:F)(z:kbN F):
  l2Y F →+* l2z (kbN F):=
 let xα:=algebraMap F (kbN F) α
 let coeffs:=(Polynomial.taylorAlgHom xα).toRingHom.comp
  (Polynomial.mapRingHom (algebraMap (Seed F) (kbN F)))
 substitute (l5f.comp coeffs)
  (Polynomial.C Polynomial.X+l5f (Polynomial.C z)) Polynomial.X
def l8j{R:Type} [CommSemiring R]:l2z R →+* l2z R:=
 let x:=l5f (Polynomial.X (R:=R))
 let y:l2z R:=Polynomial.C Polynomial.X
 substitute l5f (x*y) (x*Polynomial.X+y)
def l52{R:Type} [CommSemiring R](s:Shape)
  (f:(q:Grade s)→l2y s q.val→(Polynomial R)):l2z R:=
 ∑q:Grade s, ∑j:l2y s q.val,
  Polynomial.C (Polynomial.C (f q j)*Polynomial.X^(q.val-j.val)) *
   Polynomial.X^j.val
abbrev Shift(s:Shape) (q:Grade s):=Fin (s.B-q.val+1)
def l5b{s:Shape}(q:Grade s)(j:l2y s q.val)
  (p:Shift s q):ℕ:=
 q.val-j.val+p.val
def l5c{F:Type} [Field F](α:F)(P:l2Y F)(j i:ℕ):(Polynomial (Seed F)):=
 Polynomial.taylor (algebraMap F (Seed F) α) ((P.coeff j).coeff i)
def l5x{F:Type} [Field F](s:Shape)(α:F)(z:kbN F)
  (P:l2Y F)(q:Grade s)(j:l2y s q.val):(Polynomial (kbN F)):=
 ∑p:Shift s q,
  Polynomial.C ((Nat.choose (l5b q j p) (q.val-j.val):kbN F)*z^p.val) *
   (l5c α P j.val (l5b q j p)).map (algebraMap (Seed F) (kbN F))
def l5d{F:Type} [Field F](α:F)(j i t:ℕ):
  l2Y F →ₗ[F] Seed F:=
 ((Polynomial.lcoeff (Seed F) t).restrictScalars F).comp
  (((Polynomial.taylor (algebraMap F (Seed F) α)).restrictScalars F).comp
   (((Polynomial.lcoeff ((Polynomial (Seed F))) i).restrictScalars F).comp
    ((Polynomial.lcoeff ((Polynomial ((Polynomial (Seed F))))) j).restrictScalars F)))
end
end l2I
end
section
namespace kbF
noncomputable section
open a6C dZW kbE Module Polynomial
open scoped Polynomial
private def l6i{R:Type*} [CommRing R]{b:(Polynomial R)}{n:ℕ}
  (hb:b.Monic)(hd:b.natDegree=n):Basis (Fin n) R (AdjoinRoot b):=
 (AdjoinRoot.powerBasisAux' hb).reindex (finCongr hd)
private def l5S{R:Type*} [CommRing R]{b:(Polynomial R)}{n:ℕ}
  (hb:b.Monic)(hd:b.natDegree=n)(a:(Polynomial R)):Matrix (Fin n) (Fin n) R:=
 Algebra.leftMulMatrix (l6i hb hd) (AdjoinRoot.mk b a)
private theorem l5U{R:Type*} [CommRing R]{b:(Polynomial R)}{n:ℕ}
  (hb:b.Monic)(hd:b.natDegree=n)(a:(Polynomial R))(i j:Fin n):
  l5S hb hd a i j=((a*Polynomial.X (R:=R)^(j:ℕ)) %ₘ b).coeff i:=by
 have hpow (k:Fin b.natDegree):
   (AdjoinRoot.powerBasisAux' hb) k=AdjoinRoot.root b^(k:ℕ):=
  (AdjoinRoot.powerBasis' hb).basis_eq_pow k
 unfold l5S
 rw[Algebra.leftMulMatrix_eq_repr_mul]
 unfold l6i
 rw[Basis.reindex_apply,hpow, ←AdjoinRoot.mk_X, ←map_pow, ←map_mul,
  Basis.repr_reindex_apply,AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
  AdjoinRoot.modByMonicHom_mk]
 rfl
private theorem l6F{R S:Type*} [CommRing R][Field S]
  (point:R →+* S){b a:(Polynomial R)}(hb:b.Monic)
  (hcop:IsCoprime (a.map point) (b.map point)):
  ∃(d:R) (u:(Polynomial R)),point d≠0∧b∣a*u-C d:=by
 let basis:=l6i hb rfl
 let M:=l5S hb rfl a
 let d:=M.det
 let d':=(hb.natDegree_map point)
 have hmap:M.map point=l5S (hb.map point) d' (a.map point):=by
  ext i j
  change point (l5S hb rfl a i j)=_
  rw[l5U,l5U, ←coeff_map,map_modByMonic point hb,
   Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
 obtain⟨v,w,hvw⟩:=hcop
 have hinv:AdjoinRoot.mk (b.map point) v*AdjoinRoot.mk (b.map point) (a.map point)=1:=by
  simpa only[map_add,map_mul,AdjoinRoot.mk_self,mul_zero,add_zero,map_one] using
   congrArg (AdjoinRoot.mk (b.map point)) hvw
 have hmat:l5S (hb.map point) d' v*M.map point=1:=by
  rw[hmap]
  unfold l5S
  rw[←map_mul,hinv,map_one]
 have hd:point d≠0:=by
  have he:=congrArg Matrix.det hmat
  rw[Matrix.det_mul,Matrix.det_one] at he
  change _*(point.mapMatrix M).det=1 at he
  rw[←point.map_det] at he
  intro hz
  change point M.det=0 at hz
  rw[hz,mul_zero] at he
  exact zero_ne_one he
 let x:=basis.equivFun.symm (M.cramer (basis.equivFun 1))
 have hsol:AdjoinRoot.mk b a*x=d•(1:AdjoinRoot b):=by
  apply basis.equivFun.injective
  have hv:=Algebra.leftMulMatrix_mulVec_repr basis (AdjoinRoot.mk b a) x
  change M.mulVec (basis.repr x)= ⇑(basis.repr (AdjoinRoot.mk b a*x)) at hv
  rw[←Basis.equivFun_apply, ←Basis.equivFun_apply,
   show basis.equivFun x=M.cramer (basis.equivFun 1) from basis.equivFun.apply_symm_apply _,
   Matrix.mulVec_cramer] at hv
  rw[map_smul]
  exact hv.symm
 obtain⟨u,hu⟩:=AdjoinRoot.mk_surjective x
 refine⟨d,u,hd,AdjoinRoot.mk_eq_zero.mp ?_⟩
 rw[map_sub,map_mul,hu,hsol,AdjoinRoot.mk_C,Algebra.smul_def,mul_one]
 exact sub_self _
abbrev kgo:Seed Parameter →+* Seed L:=MvPolynomial.map kgn
private abbrev lOR:Seed L →+* Seed Parameter:=MvPolynomial.map (C (R:=L))
private theorem l7E:kgo.comp lOR=RingHom.id _:=by
 apply MvPolynomial.ringHom_ext<;>simp[RingHom.comp_apply,kgn]
private theorem l5G(f:(Polynomial (Seed L))):
  (f.map lOR).map kgo=f:=by
 rw[map_map,l7E,map_id]
def kfU{F:Type} [Field F](point:Parameter →+* F):
  Seed Parameter →+* kbN F:=
 (algebraMap (Seed F) (kbN F)).comp (MvPolynomial.map point)
theorem kfV{F:Type} [Field F](point:Parameter →+* F)
  {d:Seed Parameter}(hd:MvPolynomial.map point d≠0):kfU point d≠0:=
 fun hz=>hd ((IsFractionRing.injective (Seed F) (kbN F))
  (hz.trans (map_zero (algebraMap (Seed F) (kbN F))).symm))
private theorem l3k{F:Type*} [Field F]{a b:F}(ha:a≠0)
  (P:(Polynomial F)):C ((a*b)⁻¹)*(C a*P)=C (b⁻¹)*P:=by
 rw[←mul_assoc, ←map_mul]
 congr 2
 rw[mul_inv_rev,mul_assoc,inv_mul_cancel₀ ha,mul_one]
theorem l5r{F:Type} [Field F](point:Parameter →+* F)
  (N M:(Polynomial (Seed Parameter)))(d e:Seed Parameter)
  (hd:MvPolynomial.map point d≠0)(he:MvPolynomial.map point e≠0):
  liftAt point (C e*N+C d*M) (d*e) =
   liftAt point N d+liftAt point M e:=by
 simp only[liftAt,smul_eq_C_mul]
 change C ((kfU point (d*e))⁻¹)*(C e*N+C d*M).map (kfU point) =
  C ((kfU point d)⁻¹)*N.map (kfU point) +
  C ((kfU point e)⁻¹)*M.map (kfU point)
 rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
  Polynomial.map_C,Polynomial.map_C,map_mul (kfU point),mul_add]
 congr 1
 · rw[mul_comm (kfU point d) (kfU point e),l3k (kfV point he)]
 · exact l3k (kfV point hd) _
abbrev l4G{h:ℕ} (D:dZ0 h) (i:Fin 2):(Polynomial (Seed Parameter)):=
 (keQ D i).map MvPolynomial.C
abbrev l3Q:L →+* Seed Parameter:=MvPolynomial.C.comp (C (R:=L))
def l4F{h:ℕ}(D:dZ0 h)(i:Fin 2):(Polynomial (Seed Parameter)):=
 (D.constant i).map l3Q+C (MvPolynomial.X i)*(D.slope i).map l3Q
def l4H{h:ℕ}(D:dZ0 h)(i:Fin 2):(Polynomial (Seed Parameter)):=
 C (MvPolynomial.X i)*(D.offset i).map l3Q
private theorem l5F{h:ℕ}(D:dZ0 h)(i:Fin 2):
  (l4G D i).map kgo=(D.block i).map MvPolynomial.C:=by
 have hc:kgo.comp (MvPolynomial.C:Parameter →+* Seed Parameter) =
   (MvPolynomial.C:L →+* Seed L).comp kgn:=
  RingHom.ext fun x=>MvPolynomial.map_C kgn x
 rw[l4G,map_map,hc, ←map_map,keS]
private theorem l7D:
  kgo.comp l3Q=(MvPolynomial.C:L →+* Seed L):=by
 ext x
 simp[RingHom.comp_apply,kgn]
private def l8h:Seed L →+* L:=MvPolynomial.eval fun _=>0
private theorem l8i(f:(Polynomial L)):
  (f.map MvPolynomial.C).map l8h=f:=by
 have h:l8h.comp MvPolynomial.C=RingHom.id L:=
  RingHom.ext fun c=>MvPolynomial.eval_C _
 rw[map_map,h,map_id]
private def l61(i:Fin 2):(Polynomial L) →+* Seed L:=
 eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
private theorem l4U(i:Fin 2):
  (algebraMap (Seed L) (kbN L)).comp (l61 i)=(kfW i).toRingHom:=by
 apply Polynomial.ringHom_ext <;>
  simp[l61,kfW,aeval_def,RingHom.comp_apply,MvPolynomial.algebraMap_eq,
   IsScalarTower.algebraMap_apply L (Seed L) (kbN L)]
private theorem l8n(i:Fin 2):
  l8h.comp (l61 i)=evalRingHom 0:=by
 apply Polynomial.ringHom_ext<;>simp[l8h,l61,RingHom.comp_apply]
structure kbA{h:ℕ} (D:dZ0 h) (Crt:dZR D) (i:Fin 2) where
 den:Seed Parameter
 num:(Polynomial (Seed Parameter))
 kgl:kgo den≠0
 l50:l4G D (ke9 i)∣num
 congruence:l4G D i∣l4F D i*num+C den*l4H D i
 kgm:liftAt kgn num den =
  (kfW i (Crt.denominator i))⁻¹•(Crt.abE i).map (kfW i)
set_option maxHeartbeats 800000 in
def kb6{h:ℕ}(hh:0<h)(D:dZ0 h)(Crt:dZR D)(i:Fin 2):
  kbA D Crt i:=Classical.choice (by
 let b:=l4G D i
 let e:=l4G D (ke9 i)
 let a:=l4F D i*e
 let q:=l4H D i
 let z:=l8h.comp kgo
 let d₀:=l61 i (Crt.denominator i)
 let N₀:=(Crt.abE i).map (l61 i)
 have hconst:=(D.determinant i).of_mul_left_right
 have hd₀:d₀≠0:=by
  intro he
  have hz:l8h d₀=(Crt.denominator i).eval 0:=
   DFunLike.congr_fun (l8n i) _
  rw[he,map_zero] at hz
  exact Crt.regular i 0 (by simpa using hconst) hz.symm
 have hb:b.Monic:=(keR hh D i).monic.map _
 have hzb (j:Fin 2):(l4G D j).map z=D.block j:=by
  change (l4G D j).map (l8h.comp kgo)=_
  rw[←map_map,l5F,l8i]
 have hza:a.map z=D.constant i*D.block (ke9 i):=by
  have hc:z.comp l3Q=RingHom.id L:=by
   change (l8h.comp kgo).comp l3Q=RingHom.id L
   rw[RingHom.comp_assoc,l7D]
   exact RingHom.ext fun c=>MvPolynomial.eval_C _
  have hX:z (MvPolynomial.X i)=0:=by simp[z,l8h]
  simp only[a,e,l4F,Polynomial.map_mul,Polynomial.map_add,map_map,
   Polynomial.map_C,hc,map_id,hX,C_0,zero_mul,add_zero,hzb]
 have hc:IsCoprime (a.map z) (b.map z):=by
  change IsCoprime (a.map z) ((l4G D i).map z)
  rw[hza,hzb i]
  exact hconst.mul_left (l3X D i).symm
 obtain⟨d,u,hd,hu⟩:=l6F z hb hc
 have hds:kgo d≠0:=fun he=>hd (by simp[z,he])
 have hseedConst:(l61 i).comp C=(MvPolynomial.C:L →+* Seed L):=by
  ext c
  simp[l61]
 have hseedX:l61 i Polynomial.X=MvPolynomial.X i:=by simp[l61]
 obtain⟨t₀,ht₀⟩:e.map kgo∣N₀:=by
  change (l4G D (ke9 i)).map kgo∣N₀
  rw[l5F]
  simpa only[coe_mapRingHom,map_map,hseedConst,N₀] using
   map_dvd (mapRingHom (l61 i)) (Crt.l50 i)
 obtain⟨w₀,hw₀⟩:b.map kgo∣a.map kgo*t₀+C d₀*q.map kgo:=by
  have he:(l4F D i).map kgo =
    (D.constant i).map MvPolynomial.C +
     C (MvPolynomial.X i)*(D.slope i).map MvPolynomial.C:=by
   simp[l4F,Polynomial.map_add,Polynomial.map_mul,map_map,l7D]
  have hq:q.map kgo=C (MvPolynomial.X i)*(D.offset i).map MvPolynomial.C:=by
   simp[q,l4H,Polynomial.map_mul,map_map,l7D]
  dsimp only[a,b]
  rw[Polynomial.map_mul,mul_assoc, ←ht₀,he,hq,l5F,
   ←mul_assoc (C d₀), ←map_mul C]
  simpa only[coe_mapRingHom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
   map_map,hseedConst,map_mul (l61 i),hseedX,N₀,d₀] using
   map_dvd (mapRingHom (l61 i)) (Crt.congruence i)
 let r:=a*t₀.map lOR+C (lOR d₀)*q-b*w₀.map lOR
 let t:=C d*t₀.map lOR-u*r
 let N:=e*t
 let den:=d*lOR d₀
 have hseed (c:Seed L):kgo (lOR c)=c:=
  DFunLike.congr_fun l7E c
 have hden:kgo den=kgo d*d₀:=by
  dsimp only[den]
  rw[map_mul,hseed]
 have hr:r.map kgo=0:=by
  simp only[r,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
   l5G,hseed,hw₀,sub_self]
 have hN:N.map kgo=C (kgo d)*N₀:=by
  simp only[N,t,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,hr,mul_zero,
   sub_zero,l5G,ht₀]
  ring
 refine⟨⟨den,N,by rw[hden];exact mul_ne_zero hds hd₀,dvd_mul_right _ _, ?_, ?_⟩⟩
 · change b∣l4F D i*N+C den*q
   have he:l4F D i*N+C den*q =
     b*(C d*w₀.map lOR)-(a*u-C d)*r:=by
    simp only[N,den,t,r,a,map_mul]
    ring
   rw[he]
   exact dvd_sub (dvd_mul_right _ _) (hu.mul_right _)
 · have hfd:=kfV kgn hds
   rw[liftAt,smul_eq_C_mul, ←map_map]
   let f:=algebraMap (Seed L) (kbN L)
   change f (kgo d)≠0 at hfd
   change C ((f (kgo den))⁻¹)*(N.map kgo).map f=_
   rw[hden,hN,map_mul f,Polynomial.map_mul,Polynomial.map_C,l3k hfd]
   dsimp only[N₀,d₀]
   rw[map_map,smul_eq_C_mul]
   change C (((f.comp (l61 i)) (Crt.denominator i))⁻¹)*_=_
   rw[l4U]
   rfl)
end
end kbF
end
section
namespace l2L
noncomputable section
open K1 a6C dZW kbE Polynomial
open scoped BigOperators Polynomial
abbrev lTu{R S:Type} [CommSemiring R] [CommSemiring S] (f:R →+* S):
  l2z R →+* l2z S:=
 mapRingHom (mapRingHom (mapRingHom f))
abbrev a8K{F:Type} [Field F] (point:Parameter →+* F):
  Seed Parameter →+* kbN F:=
 (algebraMap (Seed F) (kbN F)).comp (MvPolynomial.map point)
abbrev l6M{R:Type} [CommSemiring R] (d:R):l2z R:=
 l5f (Polynomial.C d)
private abbrev ordinate{R:Type} [CommSemiring R]:l2z R:=
 Polynomial.C (Polynomial.X (R:=(Polynomial R)))
private def l5Z{R:Type} [CommSemiring R](H N:(Polynomial R)):l2z R:=
 l5f H*ordinate+l5f N
private def l8c{R:Type} [CommSemiring R](H N:(Polynomial R)):l2z R:=
 l5f H*Polynomial.X+l5f H.derivative*ordinate+l5f N.derivative
private def l3A{R:Type} [CommSemiring R](H N:(Polynomial R))(d:R):l2z R:=
 l6M d*(l5f H*ordinate)+l5f N
private def l3C{R:Type} [CommSemiring R](H N:(Polynomial R))(d:R):l2z R:=
 l6M d*(l5f H*Polynomial.X+l5f H.derivative*ordinate) +
  l5f N.derivative
def asp(s:Shape)(H:(Polynomial Parameter))(N:(Polynomial (Seed Parameter)))
  (d:Seed Parameter)(P:Source):l2Y Parameter:=
 let h:=H.map (MvPolynomial.C (σ:=Fin 2))
 let y:=l3A h N d
 let v:=l3C h N d
 ∑j∈P.support, ∑i∈(P.coeff j).support,
  l6M d^(s.B-(i+j)) *
   (l5f (((P.coeff j).coeff i).map (MvPolynomial.map (Polynomial.C (R:=L)))) *
    y^i*v^j)
private theorem l5l{R S:Type} [CommSemiring R][CommSemiring S]
  (f:R →+* S)(q:(Polynomial R)):
  lTu f (l5f q)=l5f (q.map f):=by
 simp only[lTu,l5f,RingHom.comp_apply,coe_mapRingHom,Polynomial.map_C]
private theorem l5m{R S:Type} [CommSemiring R][CommSemiring S]
  (f:R →+* S):
  lTu f (ordinate:l2z R)=(ordinate:l2z S):=by
 simp only[lTu,coe_mapRingHom,Polynomial.map_C,Polynomial.map_X]
private theorem l5n{R S:Type} [CommSemiring R][CommSemiring S]
  (f:R →+* S):
  lTu f (Polynomial.X:l2z R)=(Polynomial.X:l2z S):=
 Polynomial.map_X _
private theorem l4N{F:Type} [Field F](H:(Polynomial F))(N:(Polynomial (kbN F)))
  (q:(Polynomial (Seed F))):
  kbE.forward H N (l5f q) =
   l5f (q.map (algebraMap (Seed F) (kbN F))):=by
 change (C (C q)).eval₂ _ _=_
 rw[eval₂_C]
 change (C q).eval₂ _ _=_
 rw[eval₂_C]
 rfl
private theorem l4Q{F:Type} [Field F](H:(Polynomial F))(N:(Polynomial (kbN F))):
  kbE.forward H N ordinate =
   l5Z (H.map (algebraMap F (kbN F))) N:=by
 change (C (Polynomial.X (R:=(Polynomial (Seed F))))).eval₂ _ _=_
 rw[eval₂_C]
 change Polynomial.X.eval₂ _ _=_
 rw[eval₂_X]
 rfl
private theorem l4T{F:Type} [Field F](H:(Polynomial F))(N:(Polynomial (kbN F))):
  kbE.forward H N Polynomial.X =
   l8c (H.map (algebraMap F (kbN F))) N:=by
 change Polynomial.X.eval₂ _ _=_
 rw[eval₂_X]
 rfl
private theorem l4m{A T:Type} [CommSemiring A][CommSemiring T]
  (f:l2z A →+* T)(P:l2z A):
  f P= ∑j∈P.support, ∑i∈(P.coeff j).support,
   f (l5f ((P.coeff j).coeff i))*f ordinate^i*f Polynomial.X^j:=by
 conv_lhs=>rw[P.as_sum_support_C_mul_X_pow]
 simp only[map_sum,map_mul,map_pow]
 apply Finset.sum_congr rfl
 intro j _
 rw[←Finset.sum_mul]
 congr 1
 conv_lhs=>rw[(P.coeff j).as_sum_support_C_mul_X_pow]
 simp only[map_sum,map_mul,map_pow,l5f,RingHom.comp_apply,ordinate]
private theorem l35{s:Shape}{P:Source}(hP:l2W s P)
  {j i:ℕ}(hi:i∈(P.coeff j).support):i+j≤ s.B:=by
 let q:=(P.coeff j).coeff i
 have hn:q≠0:=Polynomial.mem_support_iff.mp hi
 by_contra hb
 apply hn
 apply Polynomial.ext
 intro a
 rw[Polynomial.coeff_zero]
 apply MvPolynomial.ext
 intro e
 change l7r P j i a e=(0:Seed L).coeff e
 simp only[AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
 by_contra he
 exact hb (hP j i a e he).1
private theorem l5t{F:Type} [Field F](point:Parameter →+* F)
  (N:(Polynomial (Seed Parameter)))(d:Seed Parameter)(hd:MvPolynomial.map point d≠0):
  Polynomial.C (a8K point d)*liftAt point N d=N.map (a8K point):=by
 have hz:a8K point d≠0:=
  fun h=>hd (IsFractionRing.injective (Seed F) (kbN F) (h.trans (map_zero _).symm))
 change C (a8K point d)*((a8K point d)⁻¹•N.map (a8K point)) =
  N.map (a8K point)
 rw[Polynomial.smul_eq_C_mul, ←mul_assoc, ←map_mul,mul_inv_cancel₀ hz,map_one,one_mul]
theorem l5D{F:Type} [Field F](point:Parameter →+* F)(H:(Polynomial Parameter)):
  (H.map (MvPolynomial.C (σ:=Fin 2))).map (a8K point) =
   (H.map point).map (algebraMap F (kbN F)):=by
 simp only[Polynomial.map_map]
 congr 1
 apply RingHom.ext
 intro a
 simp only[a8K,RingHom.comp_apply,MvPolynomial.map_C]
 exact(IsScalarTower.algebraMap_apply F (Seed F) (kbN F) (point a)).symm
private theorem l6P{R:Type} [CommSemiring R](d c y v:R)
  {B i j:ℕ}(hb:i+j≤B):
  d^(B-(i+j))*(c*(d*y)^i*(d*v)^j) =
   d^B*(c*y^i*v^j):=by
 have he:B-(i+j)+i+j=B:=by omega
 conv_rhs=>rw[←he,pow_add d (B-(i+j)+i),pow_add d (B-(i+j))]
 rw[mul_pow,mul_pow]
 ring
set_option maxHeartbeats 800000 in
theorem l3D{F:Type} [Field F](point:Parameter →+* F)
  (s:Shape)(H:(Polynomial Parameter))(N:(Polynomial (Seed Parameter)))
  (d:Seed Parameter)(hd:MvPolynomial.map point d≠0)(P:Source)(hP:l2W s P):
  lTu (a8K point) (asp s H N d P) =
   l6M (a8K point d)^s.B *
    kbE.forward (H.map point) (liftAt point N d)
     (l5C (point.comp (Polynomial.C (R:=L))) P):=by
 let f:=a8K point
 let A':=(H.map point).map (algebraMap F (kbN F))
 let N':=liftAt point N d
 let D:=l6M (f d)
 have hA:(H.map (MvPolynomial.C (σ:=Fin 2))).map f=A':=l5D point H
 have hN:l5f (N.map f)=D*l5f N':=by
  rw[←l5t point N d hd]
  exact map_mul l5f _ _
 have hdN:l5f (N.derivative.map f)=D*l5f N'.derivative:=by
  have he:=congrArg Polynomial.derivative (l5t point N d hd)
  rw[derivative_mul,derivative_C,zero_mul,zero_add,derivative_map] at he
  rw[←he]
  exact map_mul l5f _ _
 have hy:lTu f (l3A (H.map MvPolynomial.C) N d)=D*l5Z A' N':=by
  simp only[l3A,l5Z,map_add,map_mul,l6M,l5l,
   Polynomial.map_C,l5m,hA,hN,D,mul_add]
 have hv:lTu f (l3C (H.map MvPolynomial.C) N d)=D*l8c A' N':=by
  simp only[l3C,l8c,map_add,map_mul,l6M,l5l,
   Polynomial.map_C,l5m,l5n, ←derivative_map (H.map MvPolynomial.C) f,hA,hdN,
   D,mul_add,add_assoc]
 let g:=(kbE.forward (H.map point) N').toRingHom.comp
  (l5C (point.comp (Polynomial.C (R:=L))))
 have hgC (q:(Polynomial (Seed L))):
   g (l5f q) =
    l5f ((q.map (MvPolynomial.map (Polynomial.C (R:=L)))).map f):=by
  change (kbE.forward (H.map point) N')
   (lTu (MvPolynomial.map (point.comp (Polynomial.C (R:=L)))) (l5f q))=_
  rw[l5l,l4N]
  congr 1
  apply Polynomial.ext
  intro a
  simp only[Polynomial.coeff_map,f,RingHom.comp_apply,MvPolynomial.map_map]
 have hgy:g ordinate=l5Z A' N':=by
  change (kbE.forward (H.map point) N')
   (lTu (MvPolynomial.map (point.comp (Polynomial.C (R:=L)))) ordinate)=_
  rw[l5m,l4Q]
 have hgv:g Polynomial.X=l8c A' N':=by
  change (kbE.forward (H.map point) N')
   (lTu (MvPolynomial.map (point.comp (Polynomial.C (R:=L)))) Polynomial.X)=_
  rw[l5n,l4T]
 change lTu f (asp s H N d P)=D^s.B*g P
 rw[l4m g P]
 simp only[asp,map_sum,map_mul,map_pow,l6M,l5l,
  Polynomial.map_C,hy,hv,hgC,hgy,hgv,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro i hi
 exact l6P D _ _ _ (l35 hP hi)
end
end l2L
end
section
namespace l2I
noncomputable section
open a6C dZW kbE Polynomial
open scoped BigOperators Polynomial
@[simp] theorem l5e {F:Type} [Field F] (α:F) (j i t:ℕ)
  (P:l2Y F):
  l5d α j i t P=(l5c α P j i).coeff t:=rfl
end
end l2I
end
end
section
namespace l2D
noncomputable section
open K1 a6C dZW Polynomial
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
abbrev l2s:=(Polynomial SeedField)
def l27(P:(Polynomial L)):l2s:=
 P.map (algebraMap L SeedField)
def l6Q(i:Fin 2)(E:l2s):
  l2s →+* PowerSeries l2s:=
 (PowerSeries.rescale (E^2)).comp (l7f (kfY i))
theorem l6R(i:Fin 2)(E:l2s)(P:(Polynomial L)):
  l6Q i E (l27 P)=PowerSeries.C (l27 P):=by
 unfold l6Q l27
 rw[RingHom.comp_apply,l7k _ _ (l63 i),l6I]
theorem l6S(i:Fin 2)(E:l2s)(P:(Polynomial L)):
  l6Q i E (l27 P).derivative =
   PowerSeries.C (l27 P).derivative:=by
 change l6Q i E ((P.map _).derivative)=PowerSeries.C ((P.map _).derivative)
 rw[derivative_map]
 exact l6R i E P.derivative
private def l3Z{h:ℕ}{D:dZ0 h}(Crt:dZR D)(j:Fin 2):l2s:=
 C (kfW j (Crt.denominator j))⁻¹*(Crt.abE j).map (kfW j).toRingHom
private theorem l32{h:ℕ}{D:dZ0 h}(Crt:dZR D)(i:Fin 2):
  l3Y Crt=l3Z Crt i+l3Z Crt (ke9 i):=by
 have he (j:Fin 2):
   (kfW j (Crt.denominator j))⁻¹•(Crt.abE j).map (kfW j) =
    l3Z Crt j:=Polynomial.smul_eq_C_mul _
 simp only[l3Y,Fin.sum_univ_two,he]
 fin_cases i
 · rfl
 · exact add_comm _ _
private theorem l30{h:ℕ}{D:dZ0 h}(Crt:dZR D)(i:Fin 2):
  ∃W,l3Z Crt i=l27 (D.block (ke9 i))*W:=by
 obtain⟨N,hN⟩:=Crt.l50 i
 have hf:(kfW i).toRingHom.comp (C (R:=L))=algebraMap L SeedField:=by
  apply RingHom.ext
  intro a
  exact(kfW i).commutes a
 refine⟨C (kfW i (Crt.denominator i))⁻¹*N.map (kfW i).toRingHom, ?_⟩
 rw[l3Z,hN,Polynomial.map_mul,Polynomial.map_map,hf,l27]
 exact mul_left_comm _ _ _
private theorem l31{h:ℕ}{D:dZ0 h}(Crt:dZR D)(i j:Fin 2)
  (hji:j≠i)(E:l2s):
  l6Q i E (l3Z Crt j)=PowerSeries.C (l3Z Crt j) ∧
  l6Q i E (l3Z Crt j).derivative=PowerSeries.C (l3Z Crt j).derivative:=by
 have hd:kfY i (kfW j (Crt.denominator j))⁻¹ =
   PowerSeries.C (kfW j (Crt.denominator j))⁻¹:=
  l65 _ _ (l66 i j hji _)
 have hm (P:Polynomial (Polynomial L)):
   l6Q i E (C (kfW j (Crt.denominator j))⁻¹*P.map (kfW j).toRingHom) =
    PowerSeries.C (C (kfW j (Crt.denominator j))⁻¹*P.map (kfW j).toRingHom):=by
  have hmap:=l7k (kfY i) (kfW j).toRingHom
   (l66 i j hji) P
  simp only[l6Q,RingHom.comp_apply,map_mul,l7g,hd,
   PowerSeries.map_C,hmap,l6I]
 exact⟨hm _,by
  simp only[l3Z,derivative_mul,derivative_C,zero_mul,zero_add,derivative_map]
  exact hm _⟩
private theorem l6m{h:ℕ}(D:dZ0 h)(i:Fin 2):
  l6k D=l27 (D.block i)*l27 (D.block (ke9 i)):=by
 fin_cases i<;>simp[l6k,kfk,l27,ke9,Polynomial.map_mul,
  mul_comm]
theorem l33{h:ℕ}{D:dZ0 h}(Crt:dZR D)(i:Fin 2):
  let E:=l27 (D.block i)
  let H:=l6k D
  let ρ:=l6Q i E
  let C₀:=PowerSeries.C (R:=l2s)
  ∃B B₁:PowerSeries l2s,
   ρ (l3Y Crt)=C₀ (l3Y Crt)+C₀ H*C₀ E*B ∧
   ρ (l3Y Crt).derivative=C₀ (l3Y Crt).derivative +
    (C₀ H.derivative*C₀ E-C₀ H*C₀ E.derivative)*B+C₀ H*C₀ E*B₁:=by
 dsimp only
 let E:=l27 (D.block i)
 let G:=l27 (D.block (ke9 i))
 let ρ:=l6Q i E
 let C₀:=PowerSeries.C (R:=l2s)
 have hH:l6k D=E*G:=l6m D i
 obtain⟨W,hW⟩:=l30 Crt i
 have heq:l3Y Crt=G*W+l3Z Crt (ke9 i):=
  (l32 Crt i).trans (congrArg (· + l3Z Crt (ke9 i)) hW)
 have hne:ke9 i≠i:=by fin_cases i<;>decide
 obtain⟨hfixed,hfixed'⟩:=l31 Crt i (ke9 i) hne E
 have hG:ρ G=C₀ G:=l6R _ _ _
 have hG':ρ G.derivative=C₀ G.derivative:=l6S _ _ _
 have hc (P:l2s):∃U,ρ P=C₀ P+C₀ (E^2)*U:=
  l6J _ _ _
   (l7j _ (l64 i) P)
 obtain⟨B,hB⟩:=hc W
 obtain⟨B₁,hB₁⟩:=hc W.derivative
 change ρ _=_ at hfixed hfixed'
 change ∃U V,ρ _=C₀ _+C₀ _*C₀ _*U∧ρ _=_+_*U+_*V
 refine⟨B,B₁, ?_, ?_⟩
 · rw[heq,hH,map_add ρ,map_mul ρ,hG,hB,hfixed]
   simp only[map_add,map_mul,map_pow]
   ring
 · rw[heq,hH,derivative_add,derivative_mul,derivative_mul]
   simp only[map_add,map_mul,hG,hG',hB,hB₁,hfixed',map_pow]
   ring
end
end l2D
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace l2C
noncomputable section
open K1 a6C dZW kbD Polynomial
open scoped Polynomial
private abbrev sx:Source:=C (C (Polynomial.X (R:=ftJ)))
private abbrev sy:Source:=C (Polynomial.X (R:=(Polynomial ftJ)))
private abbrev sv:Source:=Polynomial.X
private abbrev l6T:ftJ →+* Source:=C.comp (C.comp C)
private theorem l6c(x y:L):l25 x y sx=sx+algebraMap L Source x:=by
 change Polynomial.eval₂ _ _ (C (C (Polynomial.X (R:=ftJ))))=_
 rw[eval₂_C]
 change Polynomial.eval₂ _ _ (C (Polynomial.X (R:=ftJ)))=_
 rw[eval₂_C]
 change (algebraMap (Polynomial ftJ) Source)
  (Polynomial.eval₂ _ _ (Polynomial.X (R:=ftJ)))=_
 rw[eval₂_X,map_add]
 rfl
private theorem l6d(x y:L):
  l25 x y sy=algebraMap L Source y+sx*sv+sy:=by
 change Polynomial.eval₂ _ _ (C (Polynomial.X (R:=(Polynomial ftJ))))=_
 rw[eval₂_C]
 change Polynomial.eval₂ _ _ (Polynomial.X (R:=(Polynomial ftJ)))=_
 rw[eval₂_X]
 rfl
private theorem l6b(x y:L):l25 x y sv=sv:=by
 change Polynomial.eval₂ _ _ (Polynomial.X:Source)=_
 rw[eval₂_X]
private theorem l59(x y:L)(p:ftJ):
  l25 x y (l6T p)=l6T p:=by
 change Polynomial.eval₂ _ _ (C (C (C p)))=_
 rw[eval₂_C]
 change Polynomial.eval₂ _ _ (C (C p))=_
 rw[eval₂_C]
 change (algebraMap (Polynomial ftJ) Source) (Polynomial.eval₂ _ _ (C p))=_
 rw[eval₂_C]
 rfl
private theorem l7z{T:Type*} [Semiring T]{f g:Source →+* T}
  (hSeed:∀p,f (l6T p)=g (l6T p))(hX:f sx=g sx)
  (hY:f sy=g sy)(hV:f sv=g sv):f=g:=by
 apply Polynomial.ringHom_ext'
 · apply Polynomial.ringHom_ext'
   · exact Polynomial.ringHom_ext hSeed hX
   · exact hY
 · exact hV
private def l4B{A S:Type*} [CommSemiring A][CommSemiring S]
  (f:A →+* (Polynomial S)):(Polynomial A) →+* Polynomial (Polynomial S):=
 eval₂RingHom ((mapRingHom (C:S →+* (Polynomial S))).comp f) (C (Polynomial.X:(Polynomial S)))
@[simp] private theorem l4C {A S:Type*} [CommSemiring A] [CommSemiring S]
  (f:A →+* (Polynomial S))(a:A):
  l4B f (C a)=(f a).map (C:S →+* (Polynomial S)):=by
 simp[l4B]
@[simp] private theorem l4D {A S:Type*} [CommSemiring A] [CommSemiring S]
  (f:A →+* (Polynomial S)):l4B f Polynomial.X=C (Polynomial.X:(Polynomial S)):=by
 simp[l4B]
private theorem l4E{A S:Type*} [CommSemiring A][CommSemiring S]
  [Module L A][Module L S]{f:A →+* (Polynomial S)}{g:A →ₗ[L] S}{r:ℕ}
  (hg:∀a,(f a).coeff r=g a)(P:(Polynomial A)):
  (l4B f P).coeff r=mapCoeffs g P:=by
 induction P using Polynomial.induction_on' with
 | add P Q hp hq=>rw[map_add,coeff_add,map_add,hp,hq]
 | monomial n a=>
  rw[mapCoeffs_monomial, ←C_mul_X_pow_eq_monomial,map_mul,map_pow,
   l4C,l4D,
   ←(C:(Polynomial S) →+* Polynomial (Polynomial S)).map_pow,coeff_mul_C,coeff_map,hg,
   C_mul_X_pow_eq_monomial]
private def l7W(i:Fin 2):Source →+* (Polynomial Source):=
 l4B (l4B (l4B (translation i).toRingHom))
private theorem l7X(i:Fin 2)(r:ℕ)(P:Source):
  (l7W i P).coeff r=l7u i r P:=by
 unfold l7W l7u
 apply l4E
 intro Q
 apply l4E
 intro q
 apply l4E
 intro a
 rfl
private theorem l7Z(i:Fin 2)(p:ftJ):
  l7W i (l6T p)=(translation i p).map l6T:=by
 simp only[l7W,l6T,RingHom.comp_apply,l4C,
  Polynomial.map_map]
 rfl
private theorem l7Y(i:Fin 2)(x:L):
  l7W i (algebraMap L Source x)=C (algebraMap L Source x):=by
 change l7W i (l6T (MvPolynomial.C x))=C (l6T (MvPolynomial.C x))
 rw[l7Z]
 have h:translation i (MvPolynomial.C x)=C (MvPolynomial.C x):=by
  simp[translation,MvPolynomial.algebraMap_eq]
 rw[h,Polynomial.map_C]
private theorem l71(i:Fin 2):l7W i sx=C sx:=by
 simp only[l7W,sx,l4C,l4D,map_C]
private theorem l72(i:Fin 2):l7W i sy=C sy:=by
 simp only[l7W,sy,l4C,l4D,map_C]
private theorem l70(i:Fin 2):l7W i sv=C sv:=
 l4D _
private theorem l57(x y:L)(i:Fin 2)(r:ℕ)(P:Source):
  l25 x y (l7u i r P)=l7u i r (l25 x y P):=by
 let f:=(mapRingHom (l25 x y).toRingHom).comp (l7W i)
 let g:=(l7W i).comp (l25 x y).toRingHom
 have hfg:f=g:=by
  apply l7z
  · intro p
    change (l7W i (l6T p)).map (l25 x y).toRingHom =
     l7W i (l25 x y (l6T p))
    rw[l59,l7Z,Polynomial.map_map]
    have hseed:(l25 x y).toRingHom.comp l6T=l6T:=
     RingHom.ext (l59 x y)
    rw[hseed]
  · change (l7W i sx).map (l25 x y).toRingHom =
     l7W i (l25 x y sx)
    rw[l71,Polynomial.map_C]
    change C (l25 x y sx)=_
    simp only[l6c,map_add,l71,l7Y]
  · change (l7W i sy).map (l25 x y).toRingHom =
     l7W i (l25 x y sy)
    rw[l72,Polynomial.map_C]
    change C (l25 x y sy)=_
    simp only[l6d,map_add,map_mul,l7Y,l71,
     l72,l70]
  · change (l7W i sv).map (l25 x y).toRingHom =
     l7W i (l25 x y sv)
    rw[l70,Polynomial.map_C]
    change C (l25 x y sv)=_
    rw[l6b,l70]
 have h:=congrArg (fun F:Source →+* (Polynomial Source)=>(F P).coeff r) hfg
 change ((l7W i P).map (l25 x y).toRingHom).coeff r =
  (l7W i (l25 x y P)).coeff r at h
 rw[coeff_map] at h
 change l25 x y ((l7W i P).coeff r) =
  (l7W i (l25 x y P)).coeff r at h
 simpa only[l7X] using h
private def l7n(x:L)(P:(Polynomial ftJ)):(Polynomial ftJ):=
 P.eval₂ C (Polynomial.X+C (MvPolynomial.C x))
private theorem l58(x y:L)(P:(Polynomial ftJ)):
  l25 x y (l5f P)=l5f (l7n x P):=by
 change Polynomial.eval₂ _ _ (C (C P))=_
 rw[eval₂_C]
 change Polynomial.eval₂ _ _ (C P)=_
 rw[eval₂_C]
 rfl
theorem proof:kbD.c1:=by
 classical
 intro h D word s Q hQ i r t a b j e hab
 rw[asp,map_mul,l58,l57]
 simp only[l3E,l5f,RingHom.comp_apply]
 rw[coeff_C_mul,coeff_C_mul,coeff_mul,MvPolynomial.coeff_sum]
 simp only[l7u,l5B]
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ huv
 have huv':u+v=a:=by simpa only[Finset.HasAntidiagonal.mem_antidiagonal] using huv
 have hv:(((l25 (d0b t) (word t) Q).coeff j).coeff b).coeff v=0:=by
  apply MvPolynomial.ext
  intro d
  exact hQ t v b j d (by omega)
 simp[hv]
end
end l2C
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxSynthPendingDepth 16
namespace l2I
noncomputable section
open a6C dZW kbE Polynomial
open scoped Polynomial
@[simp] theorem l7O {R A:Type*} [CommSemiring R] [CommSemiring A]
  (f:R →+* A)(y v:A)(p:R):substitute f y v (l5f p)=f p:=by
 simp[substitute,l5f]
@[simp] theorem l7R {R A:Type*} [CommSemiring R] [CommSemiring A]
  (f:R →+* A)(y v:A):
  substitute f y v (C (Polynomial.X (R:=R)))=y:=by
 simp[substitute]
@[simp] theorem l7S {R A:Type*} [CommSemiring R] [CommSemiring A]
  (f:R →+* A)(y v:A):
  substitute f y v (Polynomial.X (R:=(Polynomial R)))=v:=by
 simp[substitute]
theorem l5i{R A:Type*} [CommSemiring R][CommSemiring A]
  {f g:(Polynomial (Polynomial R)) →+* A}
  (hbase:∀p:R,f (l5f p)=g (l5f p))
  (hy:f (C Polynomial.X)=g (C Polynomial.X))(hv:f Polynomial.X=g Polynomial.X):
  f=g:=by
 apply Polynomial.ringHom_ext'
 · apply Polynomial.ringHom_ext
   · exact hbase
   · exact hy
 · exact hv
theorem l4L{F:Type} [Field F](H:(Polynomial F))(lift:(Polynomial (kbN F))):
  let h:=H.map (algebraMap F (kbN F))
  let c:(Polynomial (kbN F)) →+* l2z (kbN F):=l5f
  let y:l2z (kbN F):=C Polynomial.X
  (kbE.forward H lift).toRingHom=substitute
   (c.comp (Polynomial.mapRingHom (algebraMap (Seed F) (kbN F))))
   (c h*y+c lift) (c h*Polynomial.X+c h.derivative*y+c lift.derivative):=by
 rfl
theorem l7V{F:Type} [Field F](H:(Polynomial F))(lift:(Polynomial (kbN F)))
  (α:F)(z:kbN F)(N:ℕ)(P:l2Y F)
  (hH:H.eval α=0)(hz:lift.eval (algebraMap F (kbN F) α)=z)
  (hd:(l5f ((Polynomial.X-C (algebraMap F (kbN F) α))^N):
   l2z (kbN F))∣kbE.forward (Polynomial.X-C α) (C z) P):
  (l5f ((Polynomial.X-C (algebraMap F (kbN F) α))^N):
   l2z (kbN F))∣kbE.forward H lift P:=by
 let x:(Polynomial (kbN F)):=Polynomial.X-C (algebraMap F (kbN F) α)
 let h:=H.map (algebraMap F (kbN F))
 have hh:x∣h:=by
  apply Polynomial.dvd_iff_isRoot.mpr
  simp[h,Polynomial.IsRoot,hH]
 have hl:x∣lift-C z:=by
  apply Polynomial.dvd_iff_isRoot.mpr
  simp[Polynomial.IsRoot,hz]
 obtain⟨u,hu⟩:=hh
 obtain⟨δ,hδ⟩:=hl
 have hlift:lift=x*δ+C z:=by
  rw[←hδ,sub_add_cancel]
 let c:(Polynomial (kbN F)) →+* l2z (kbN F):=l5f
 let y:l2z (kbN F):=C Polynomial.X
 let v:l2z (kbN F):=Polynomial.X
 let E:=substitute c (c u*y+c δ) (c u*v+c u.derivative*y+c δ.derivative)
 have hx:x.derivative=1:=by simp[x]
 have hmap:(Polynomial.X-C α).map (algebraMap F (kbN F))=x:=by simp[x]
 have hnorm:=l4L (Polynomial.X-C α) (C z)
 dsimp only at hnorm
 rw[hmap,hx,Polynomial.derivative_C,map_one,map_zero,one_mul,add_zero] at hnorm
 have he:E.comp (kbE.forward (Polynomial.X-C α) (C z)).toRingHom =
   (kbE.forward H lift).toRingHom:=by
  rw[hnorm,l4L]
  apply l5i
  · intro g
    simp[E,c]
  · change E _=_
    simp only[l7R]
    change E (c x*y+c (C z))=c h*y+c lift
    rw[map_add,map_mul,hu,hlift]
    simp only[E,c,y,l7O,l7R,map_mul,map_add]
    ring
  · change E _=_
    simp only[l7S]
    change E (c x*v+y)=c h*v+c h.derivative*y+c lift.derivative
    rw[map_add,map_mul,hu,hlift,Polynomial.derivative_add,Polynomial.derivative_mul,
     Polynomial.derivative_mul,Polynomial.derivative_C,hx]
    simp only[E,c,y,v,l7O,l7R,l7S,
     map_mul,map_add,map_one,map_zero]
    ring
 have hp:=map_dvd E hd
 rw[show E (l5f (x^N))=l5f (x^N) from l7O ..] at hp
 exact(DFunLike.congr_fun he P) ▸ hp
private def l78{R:Type} [CommRing R](a:R):l2z R →+* l2z R:=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.taylorAlgHom (-a)).toRingHom)
private theorem l79{R:Type} [CommRing R](a:R)(g:(Polynomial R)):
  l78 a (l5f g)=l5f (Polynomial.taylor (-a) g):=by
 simp[l78,l5f]
private theorem l8a{R:Type} [CommRing R](a:R):
  l78 a (Polynomial.C (Polynomial.X (R:=(Polynomial R))))=Polynomial.C Polynomial.X:=by
 simp[l78]
private theorem l8b{R:Type} [CommRing R](a:R):
  l78 a (Polynomial.X (R:=(Polynomial (Polynomial R))))=Polynomial.X:=by
 simp[l78]
theorem l5u{F:Type} [Field F](α:F)(z:kbN F)(N:ℕ)
  (P:l2Y F)
  (hd:(l5f ((Polynomial.X (R:=kbN F))^N):
   l2z (kbN F))∣l8j (abZ α z P)):
  (l5f ((Polynomial.X-C (algebraMap F (kbN F) α))^N):
   l2z (kbN F))∣kbE.forward (Polynomial.X-C α) (C z) P:=by
 let a:=algebraMap F (kbN F) α
 let x:(Polynomial (kbN F)):=Polynomial.X-C a
 have hx:x.derivative=1:=by simp[x]
 have ht:Polynomial.taylor (-a) Polynomial.X=x:=by
  simp[x,sub_eq_add_neg]
 have hmap:(Polynomial.X-C α).map (algebraMap F (kbN F))=x:=by simp[x,a]
 have hnorm:=l4L (Polynomial.X-C α) (C z)
 dsimp only at hnorm
 rw[hmap,hx,Polynomial.derivative_C,map_one,map_zero,one_mul,add_zero] at hnorm
 have he:(l78 a).comp (l8j.comp (abZ α z)) =
   (kbE.forward (Polynomial.X-C α) (C z)).toRingHom:=by
  rw[hnorm]
  apply l5i
  · intro g
    simp only[RingHom.comp_apply,abZ,l8j,l7O,l79,
     coe_mapRingHom]
    change l5f (Polynomial.taylor (-a) (Polynomial.taylor a _))=l5f _
    rw[Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero]
  · simp only[RingHom.comp_apply,abZ,l8j,l7R,map_add,
     l7O,map_mul,l79,ht,l8a,Polynomial.taylor_C]
  · simp only[RingHom.comp_apply,abZ,l8j,l7S,map_add,
     map_mul,l79,ht,l8a,l8b]
 have hp:=map_dvd (l78 a) hd
 rw[l79,Polynomial.taylor_pow,ht] at hp
 exact(DFunLike.congr_fun he P) ▸ hp
end
end l2I
end
section
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
namespace l2M
noncomputable section
open K1 a6C dZW Polynomial
open scoped Polynomial BigOperators
private theorem l20{R S:Type*} [CommRing R][CommRing S]
  (f:R →+* S)(a b:S)(P:(Polynomial R)):
  (P.eval₂ (C.comp f) (C a*(Polynomial.X (R:=S))+C b)).coeff P.natDegree =
   f P.leadingCoeff*a^P.natDegree:=by
 let Q:(Polynomial S):=C a*(Polynomial.X (R:=S))+C b
 change (P.eval₂ (C.comp f) Q).coeff P.natDegree=_
 have hQ:Q.natDegree≤1:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp[Q,coeff_C_mul,coeff_X,coeff_C,show 1≠k by omega,show k≠0 by omega]
 rw[eval₂_eq_sum_range,Polynomial.finsetSum_coeff,Finset.sum_range_succ]
 have hz: ∑k∈Finset.range P.natDegree,
   (C (f (P.coeff k))*Q^k).coeff P.natDegree=0:=by
  apply Finset.sum_eq_zero
  intro k hk
  apply coeff_eq_zero_of_natDegree_lt
  refine natDegree_mul_le.trans_lt ?_
  simp only[natDegree_C,zero_add]
  exact natDegree_pow_le.trans_lt
   ((Nat.mul_le_mul_left k hQ).trans_lt (by simpa using Finset.mem_range.mp hk))
 simp only[RingHom.comp_apply] at ⊢
 rw[hz,zero_add,coeff_C_mul,coeff_natDegree]
 have hp:=coeff_pow_of_natDegree_le (m:=P.natDegree) hQ
 simpa[Q,coeff_C_mul,coeff_C] using congrArg (f P.leadingCoeff * ·) hp
theorem l5q{h}{D:dZ0 h}(Crt:dZR D)(P:Source):
  let j:=P.natDegree
  let i:=P.leadingCoeff.natDegree
  ((forward Crt P).coeff j).coeff i =
   l4Y P.leadingCoeff.leadingCoeff*l6k D^(i+j):=by
 let H:=l6k D
 let A:=l3Y Crt
 let x:=Polynomial.X (R:=(Polynomial SeedField))
 let y:(Polynomial ((Polynomial SeedField))):=C H*x+C A
 let v₀:(Polynomial ((Polynomial SeedField))):=C H.derivative*x+C A.derivative
 let f:(Polynomial ftJ) →+* (Polynomial ((Polynomial SeedField))):=C.comp l4Y.toRingHom
 let g:=eval₂RingHom f y
 let c:(Polynomial SeedField) →+* l2Q:=l5f
 let g':Polynomial ((Polynomial ftJ)) →+* l2Q:=
  eval₂RingHom (R:=(Polynomial ftJ)) (S:=l2Q)
   ((Polynomial.C (R:=(Polynomial ((Polynomial SeedField))))).comp f)
   (c H*C x+c A)
 change ((P.eval₂ g' (c H*Polynomial.X+c H.derivative*C x+c A.derivative)).coeff
  P.natDegree).coeff P.leadingCoeff.natDegree=_
 have hg:g'=C.comp g:=by
  apply Polynomial.ringHom_ext
  · intro a
    simp[g',g,eval₂_C]
  · simp only[g',g,RingHom.comp_apply,coe_eval₂RingHom,eval₂_X]
    simp[c,l5f,y,map_add,map_mul]
 have hv:c H*Polynomial.X+c H.derivative*C x+c A.derivative =
   C (C H)*Polynomial.X+C v₀:=by
  rw[add_assoc]
  simp[c,l5f,v₀,map_add,map_mul]
 rw[hg,hv,l20 g]
 change ((P.leadingCoeff.eval₂ f y)*C H^P.natDegree).coeff
  P.leadingCoeff.natDegree=_
 rw[←C_pow,coeff_mul_C]
 unfold f y x
 rw[l20 l4Y.toRingHom]
 simp[H,pow_add,mul_assoc]
end
end l2M
end
section
set_option maxSynthPendingDepth 16
section
namespace l2I
noncomputable section
open a6C dZW kbE Polynomial
open scoped BigOperators Polynomial
theorem l7U{F:Type} [Field F](s:Shape)(α:F)
  (P:l2Y F)(hP:l2W s P)(j i t:ℕ):
  ((l5c α P j i).coeff t).totalDegree≤ s.U:=by
 have hc (a:ℕ):(((P.coeff j).coeff i).coeff a).totalDegree≤ s.U:=by
  apply Finset.sup_le
  intro e he
  exact(hP j i a e (MvPolynomial.mem_support_iff.mp he)).2.2
 rw[l5c,taylor_coeff,eval_eq_sum_range]
 apply MvPolynomial.totalDegree_finsetSum_le
 intro k _
 rw[hasseDeriv_coeff]
 have he:
   ((k+t).choose t:Seed F)*((P.coeff j).coeff i).coeff (k+t) *
     (algebraMap F (Seed F) α)^k =
    MvPolynomial.C (((k+t).choose t:F)*α^k) *
     ((P.coeff j).coeff i).coeff (k+t):=by
  simp only[MvPolynomial.algebraMap_eq,map_mul,map_pow,map_natCast]
  ring
 rw[he]
 exact(MvPolynomial.totalDegree_mul _ _).trans
  (by simpa only[MvPolynomial.totalDegree_C,zero_add] using hc (k+t))
theorem l68(side:Fin 2)(e:Exponent):
  l67 e=e side+e (ke9 side):=by
 rw[l67,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
 fin_cases side<;>simp[ke9,Nat.add_comm]
theorem l8f{F ι:Type} [Field F][Fintype ι]
  {U d:ℕ}{side:Fin 2}(g:ι→ Seed F)(hg:∀i,l2V U d side (g i)):
  l2V U d side (∑i,g i):=by
 intro e he
 by_contra h
 apply he
 rw[MvPolynomial.coeff_sum]
 exact Finset.sum_eq_zero fun i _=>not_imp_comm.mp (hg i e) h
end
end l2I
end
section
namespace l2E
noncomputable section
open K1 a6C dZW Polynomial
open scoped Polynomial BigOperators
def Bounded{R:Type*} [Semiring R](u v N:ℕ)
  (P:Polynomial (Polynomial (Polynomial R))):Prop:=
 ∀j i a,(((P.coeff j).coeff i).coeff a)≠0→a+u*i+v*j≤N
theorem l3e{R:Type*} [Semiring R]{u v N M:ℕ}
  {P:Polynomial (Polynomial (Polynomial R))}(hp:Bounded u v N P)(hn:N≤M):
  Bounded u v M P:=
 fun j i a ha=>(hp j i a ha).trans hn
theorem l3c{R:Type*} [Semiring R]{u v N:ℕ}
  {P Q:Polynomial (Polynomial (Polynomial R))}(hp:Bounded u v N P)(hq:Bounded u v N Q):
  Bounded u v N (P+Q):=by
 intro j i a h
 by_contra hn
 simp only[coeff_add,not_imp_comm.mp (hp j i a) hn,not_imp_comm.mp (hq j i a) hn,
  add_zero] at h
 exact h rfl
theorem l3h{R ι:Type*} [Semiring R]{u v N:ℕ}
  (T:Finset ι)(P:ι→ Polynomial (Polynomial (Polynomial R)))
  (hp:∀t∈T,Bounded u v N (P t)):Bounded u v N (∑t∈T,P t):=by
 intro j i a hn
 by_contra hx
 apply hn
 simp only[finsetSum_coeff]
 exact Finset.sum_eq_zero fun t ht=>not_imp_comm.mp (hp t ht j i a) hx
theorem l3f{R:Type*} [Semiring R]{u v N M:ℕ}
  {P Q:Polynomial (Polynomial (Polynomial R))}
  (hp:Bounded u v N P)(hq:Bounded u v M Q):Bounded u v (N+M) (P*Q):=by
 intro j i a hn
 by_contra! hx
 apply hn
 rw[coeff_mul]
 simp only[finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro ij hj
 rw[coeff_mul,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro ii hi
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro ia ha
 by_contra hprod
 have h₁:=hp ij.1 ii.1 ia.1 (left_ne_zero_of_mul hprod)
 have h₂:=hq ij.2 ii.2 ia.2 (right_ne_zero_of_mul hprod)
 rw[Finset.HasAntidiagonal.mem_antidiagonal] at hj hi ha
 rw[←hj, ←hi, ←ha,Nat.mul_add,Nat.mul_add] at hx
 omega
theorem l3d{R:Type*} [CommSemiring R]{u v N:ℕ}
  {p:(Polynomial R)}(hp:p.natDegree≤N):Bounded u v N (l5f p):=by
 intro j i a ha
 have hj:j=0:=by by_contra hj;simp[l5f,coeff_C,hj] at ha
 have hi:i=0:=by subst j;by_contra hi;simp[l5f,coeff_C,hi] at ha
 subst j i
 simp only[l5f,RingHom.comp_apply,coeff_C_zero,mul_zero,add_zero] at *
 exact(le_natDegree_of_ne_zero ha).trans hp
abbrev ordinate{R:Type*} [Semiring R]:Polynomial (Polynomial R):=
 (@Polynomial.C (Polynomial R) _) (Polynomial.X (R:=R))
theorem dT8{R:Type*} [CommSemiring R](u v:ℕ):
  Bounded u v u (ordinate (R:=(Polynomial R))):=by
 intro j i a ha
 have hj:j=0:=by by_contra hj;simp[coeff_C,hj] at ha
 have hi:i=1:=by subst j;by_contra hi;simp[coeff_X,Ne.symm hi] at ha
 subst j i
 have ha₀:a=0:=by by_contra h;simp[coeff_X,coeff_one,h] at ha
 simp[ha₀]
theorem l3i{R:Type*} [CommSemiring R](u v:ℕ):
  Bounded u v v (Polynomial.X:Polynomial (Polynomial (Polynomial R))):=by
 intro j i a ha
 have hj:j=1:=by by_contra hj;simp[coeff_X,Ne.symm hj] at ha
 have hi:i=0:=by subst j;by_contra hi;simp[coeff_one,hi] at ha
 subst j i
 have ha₀:a=0:=by by_contra h;simp[coeff_one,h] at ha
 simp[ha₀]
theorem l3g{R:Type*} [CommSemiring R]{u v N:ℕ}
  {P:Polynomial (Polynomial (Polynomial R))}(hp:Bounded u v N P)(n:ℕ):
  Bounded u v (N*n) (P^n):=by
 induction n with
 | zero=>simpa using (l3d (u:=u) (v:=v) (N:=0)
   (p:=(1:(Polynomial R))) (by simp))
 | succ n ih=>simpa[pow_succ,Nat.mul_succ] using l3f ih hp
def substitute{A B:Type*} [CommSemiring A][CommSemiring B]
  (f:A →+* B)(y v:Polynomial (Polynomial B)):
  Polynomial (Polynomial A) →+* Polynomial (Polynomial B):=
 eval₂RingHom (eval₂RingHom ((l5f (R:=B)).comp f) y) v
@[simp] theorem l7L {A B:Type*} [CommSemiring A] [CommSemiring B]
  (f:A →+* B)(y v:Polynomial (Polynomial B))(g:(Polynomial A)):
  substitute f y v (C g)=eval₂RingHom ((l5f (R:=B)).comp f) y g:=by
 simp[substitute]
@[simp] theorem l7M {A B:Type*} [CommSemiring A] [CommSemiring B]
  (f:A →+* B)(y v:Polynomial (Polynomial B)):
  substitute f y v (Polynomial.X:Polynomial (Polynomial A))=v:=by
 simp[substitute]
def l6q{h}(D:dZ0 h)(Crt:dZR D):l2Q:=
 l5f (l6k D)*ordinate+l5f (l3Y Crt)
def l6x{h}(D:dZ0 h)(Crt:dZR D):l2Q:=
 l5f (l6k D)*Polynomial.X+l5f (l6k D).derivative*ordinate +
  l5f (l3Y Crt).derivative
theorem l4K{h}{D:dZ0 h}(Crt:dZR D)(P:Source):
  forward Crt P =
   substitute l4Y.toRingHom (l6q D Crt) (l6x D Crt) P:=
 rfl
theorem l6n{h}(D:dZ0 h):(l6k D).Monic:=
 ((D.monic 0).mul (D.monic 1)).map _
theorem l6l{h}(D:dZ0 h):(l6k D).natDegree=2*h:=by
 rw[l6k,kfk,((D.monic 0).mul (D.monic 1)).natDegree_map,
  (D.monic 0).natDegree_mul (D.monic 1),
  D.degree,D.degree,two_mul]
theorem l34{h}(D:dZ0 h)(Crt:dZR D):
  (l3Y Crt).natDegree≤2*h:=by
 apply natDegree_sum_le_of_forall_le
 intro i _
 refine(natDegree_smul_le _ _).trans (natDegree_map_le.trans ?_)
 exact natDegree_le_iff_degree_le.mpr (Crt.l5Y i).le
theorem l24{h s W P}(hp:P∈aB9 h s W){j i:ℕ}
  (hij:(P.coeff j).coeff i≠0):
  ((P.coeff j).coeff i).natDegree+(i+j)*(131071+h)≤W+(s.B+s.J)*(2*h)+j:=by
 have hc:=leadingCoeff_ne_zero.mpr hij
 obtain⟨e,he⟩:=Finset.nonempty_iff_ne_empty.mpr
  (show(((P.coeff j).coeff i).leadingCoeff).support≠ ∅ by simpa using hc)
 have hne:=MvPolynomial.mem_support_iff.mp he
 have hel:l75 h s W j i ((P.coeff j).coeff i).natDegree e:=by
  by_contra nh
  exact hne (hp j i _ e nh)
 exact hel.2.2.2
theorem l6j{h}{D:dZ0 h}(s:Shape)(W:ℕ){F Q:l2Q}
  (hF:Bounded (131071-h) (131071-h-1) (W+(s.B+s.J)*(2*h)) F)
  (he:F=l5f ((l6k D)^(s.B+s.J))*Q):
  ∀j i,W<(131071-h)*i+(131071-h-1)*j→(Q.coeff j).coeff i=0:=by
 intro j i hw
 by_contra hn
 let G:=(F.coeff j).coeff i
 have hc:G=(l6k D)^(s.B+s.J)*(Q.coeff j).coeff i:=by
  dsimp[G]
  rw[he]
  change ((C (C ((l6k D)^(s.B+s.J)))*Q).coeff j).coeff i=_
  rw[coeff_C_mul,coeff_C_mul]
 have hd:G.natDegree=(s.B+s.J)*(2*h)+((Q.coeff j).coeff i).natDegree:=by
  rw[hc,((l6n D).pow _).natDegree_mul' hn,natDegree_pow,l6l]
 have hne:G≠0:=by
  rw[hc]
  exact mul_ne_zero ((l6n D).pow _).ne_zero hn
 have hb:=hF j i G.natDegree (leadingCoeff_ne_zero.mpr hne)
 rw[hd] at hb
 omega
end
end l2E
end
end
end
section
namespace l2F
noncomputable section
open a6C dZW
open scoped BigOperators
def l76(h:ℕ)(s:Shape)(W q j:ℕ):ℕ:=
 W+(s.B+s.J)*(2*h)+j+1-q*(131071+h)
theorem l5A(h:ℕ)(s:Shape)(W q j a:ℕ):
  a<l76 h s W q j↔
   a+q*(131071+h)≤W+(s.B+s.J)*(2*h)+j:=by
 unfold l76
 omega
private abbrev l2U(U:ℕ):=Σ t:Fin (U+1),Fin (t.val+1)
private def l6X{U:ℕ}(b:l2U U):Fin 2 →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm ![b.1.val-b.2.val,b.2.val]
private theorem l60{U:ℕ}(b:l2U U):
  l6X b 0=b.1.val-b.2.val:=by
 simp[l6X]
private theorem l6Z{U:ℕ}(b:l2U U):
  l6X b 1=b.2.val:=by
 simp[l6X]
theorem l69(e:Fin 2 →₀ ℕ):l67 e=e 0+e 1:=by
 unfold l67
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]
private theorem l7a{U:ℕ}(b:l2U U):
  l67 (l6X b)=b.1.val:=by
 rw[l69,l60,l6Z]
 have:=b.2.isLt
 omega
private theorem l6Y(U:ℕ):
  Function.Injective (l6X (U:=U)):=by
 rintro ⟨t,b⟩ ⟨t',b'⟩ he
 have ht:=congrArg l67 he
 simp only[l7a] at ht
 have htotal:t=t':=Fin.ext ht
 subst t'
 have hb:=congrArg (fun e:Fin 2 →₀ ℕ=>e 1) he
 simp only[l6Z] at hb
 have hlast:b=b':=Fin.ext hb
 subst b'
 rfl
private theorem l4x{U:ℕ}(e:Fin 2 →₀ ℕ)(he:l67 e≤U):
  ∃b:l2U U,l6X b=e:=by
 let t:Fin (U+1):=⟨l67 e,by omega⟩
 have ht:t.val=e 0+e 1:=l69 e
 let b:Fin (t.val+1):=⟨e 1,by omega⟩
 refine⟨⟨t,b⟩,Finsupp.ext fun k=> ?_⟩
 fin_cases k
 · change l6X (⟨t,b⟩:l2U U) 0=e 0
   rw[l60]
   change t.val-e 1=e 0
   omega
 · exact l6Z ⟨t,b⟩
private theorem l3m(U:ℕ):Fintype.card (l2U U)=triangle U:=by
 simp only[l2U,Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun t:ℕ=>t+1)]
 have hsum:=Finset.sum_range_succ' (fun t:ℕ=>t) (U+1)
 simp only[add_zero] at hsum
 rw[←hsum]
 simp[Finset.sum_range_id,triangle,Nat.mul_comm]
private abbrev l2O(h:ℕ)(s:Shape)(W:ℕ):=
 Σ q:Fin (s.B+1),Σ j:Fin (min q.val s.J+1),
  Fin (l76 h s W q.val j.val)×l2U s.U
abbrev l2w:=ℕ×ℕ×ℕ×(Fin 2 →₀ ℕ)
private def l4y{h:ℕ}{s:Shape}{W:ℕ}(k:l2O h s W):l2w:=
 ⟨k.2.1.val,k.1.val-k.2.1.val,k.2.2.1.val,l6X k.2.2.2⟩
private theorem l4z{h:ℕ}{s:Shape}{W:ℕ}(k:l2O h s W):
  l75 h s W (l4y k).1 (l4y k).2.1 (l4y k).2.2.1
   (l4y k).2.2.2:=by
 rcases k with ⟨q,j,a,b⟩
 have hq:=q.isLt
 have hj:=j.isLt
 have hjq:=Nat.min_le_left q.val s.J
 have hjJ:=Nat.min_le_right q.val s.J
 have hgrade:q.val-j.val+j.val=q.val:=by omega
 have hb:=b.1.isLt
 simp only[l4y,l75,hgrade,l7a]
 exact⟨by omega,by omega,by omega,(l5A h s W _ _ _).mp a.isLt⟩
private theorem l4v{h:ℕ}{s:Shape}{W j i a:ℕ}{e:Fin 2 →₀ ℕ}
  (hel:l75 h s W j i a e):
  ∃k:l2O h s W,l4y k=(j,i,a,e):=by
 obtain⟨hq,hj,he,ha⟩:=hel
 obtain⟨b,hb⟩:=l4x e he
 let q:Fin (s.B+1):=⟨i+j,by omega⟩
 let v:Fin (min q.val s.J+1):=⟨j,by
  have h:j≤ min (i+j) s.J:=le_min (by omega) hj
  exact Nat.lt_succ_of_le h⟩
 let x:Fin (l76 h s W q.val v.val):=
  ⟨a,(l5A h s W _ _ _).mpr ha⟩
 refine⟨⟨q,v,x,b⟩, ?_⟩
 simp[l4y,q,v,x,hb]
private theorem l4A(h:ℕ)(s:Shape)(W:ℕ):
  Function.Injective (l4y (h:=h) (s:=s) (W:=W)):=by
 rintro ⟨q,j,a,b⟩ ⟨q',j',a',b'⟩ he
 have hj:=congrArg (fun p:l2w=>p.1) he
 have hi:=congrArg (fun p:l2w=>p.2.1) he
 change j.val=j'.val at hj
 change q.val-j.val=q'.val-j'.val at hi
 have hlt:=j.isLt
 have hlt':=j'.isLt
 have hmin:=Nat.min_le_left q.val s.J
 have hmin':=Nat.min_le_left q'.val s.J
 have hq:q=q':=Fin.ext (by omega)
 subst q'
 have hv:j=j':=Fin.ext hj
 subst j'
 have hx:a=a':=Fin.ext (congrArg (fun p:l2w=>p.2.2.1) he)
 subst a'
 have hb:b=b':=l6Y s.U (congrArg (fun p:l2w=>p.2.2.2) he)
 subst b'
 rfl
def l5P(k:l2w):Source:=
 Polynomial.monomial k.1 (Polynomial.monomial k.2.1
  (Polynomial.monomial k.2.2.1 (MvPolynomial.monomial k.2.2.2 1)))
theorem l3F(k d:l2w):
  l3E (l5P k) d.1 d.2.1 d.2.2.1 d.2.2.2=if k=d then 1 else 0:=by
 classical
 rcases k with ⟨j,i,a,e⟩
 rcases d with ⟨j',i',a',e'⟩
 by_cases hj:j=j'
 · subst j'
   by_cases hi:i=i'
   · subst i'
     by_cases ha:a=a'
     · subst a'
       simp[l3E,l5P]
     · simp[l3E,l5P,Polynomial.coeff_monomial,ha]
   · simp[l3E,l5P,Polynomial.coeff_monomial,hi]
 · simp[l3E,l5P,Polynomial.coeff_monomial,hj]
private def l22{h:ℕ}{s:Shape}{W:ℕ}(k:l2O h s W):
  aB9 h s W:=by
 refine⟨l5P (l4y k), ?_⟩
 intro j i a e hbad
 rw[l3F (l4y k) (j,i,a,e),ite_eq_right]
 intro he
 apply hbad
 simpa only[he] using l4z k
private def lN9(h:ℕ)(s:Shape)(W:ℕ):
  aB9 h s W →ₗ[L] (l2O h s W→ L) where
 toFun P k:=l3E P (l4y k).1 (l4y k).2.1 (l4y k).2.2.1 (l4y k).2.2.2
 map_add' P Q:=by
  funext k
  simp[l3E]
 map_smul' b P:=by
  funext k
  simp[l3E,Polynomial.coeff_smul]
private theorem l3V{h:ℕ}{s:Shape}{W:ℕ}(k d:l2O h s W):
  lN9 h s W (l22 k) d=if k=d then 1 else 0:=by
 classical
 change l3E (l5P (l4y k)) (l4y d).1 (l4y d).2.1
  (l4y d).2.2.1 (l4y d).2.2.2=_
 simp only[l3F,(l4A h s W).eq_iff]
private def l3U(h:ℕ)(s:Shape)(W:ℕ):
  aB9 h s W ≃ₗ[L] (l2O h s W→ L):=by
 classical
 refine LinearEquiv.ofBijective (lN9 h s W) ⟨?_, ?_⟩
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
   change l3E P j i a e=l3E Q j i a e
   by_cases he:l75 h s W j i a e
   · obtain⟨k,hk⟩:=l4v he
     have hcoeff:=congrFun hPQ k
     change l3E P (l4y k).1 (l4y k).2.1 (l4y k).2.2.1
       (l4y k).2.2.2 =
      l3E Q (l4y k).1 (l4y k).2.1 (l4y k).2.2.1
       (l4y k).2.2.2 at hcoeff
     simpa only[hk] using hcoeff
   · exact(P.property j i a e he).trans (Q.property j i a e he).symm
 · intro f
   refine⟨∑k,f k•l22 k, ?_⟩
   funext d
   rw[map_sum]
   simp[Finset.sum_apply,l3V,mul_ite]
theorem l4I(h:ℕ)(s:Shape)(W:ℕ):
  Module.finrank L (aB9 h s W)=triangle s.U*lGd s (l76 h s W):=by
 rw[(l3U h s W).finrank_eq,Module.finrank_pi]
 unfold l2O
 rw[Fintype.card_sigma]
 calc
  _= ∑q:Fin (s.B+1), ∑j:Fin (min q.val s.J+1),
    triangle s.U*l76 h s W q j:=by
   apply Finset.sum_congr rfl
   intro q _
   rw[Fintype.card_sigma]
   apply Finset.sum_congr rfl
   intro j _
   rw[Fintype.card_prod,Fintype.card_fin,l3m,Nat.mul_comm]
  _=_:=by
   unfold lGd
   simp only[Finset.mul_sum]
   rw[Fin.sum_univ_eq_sum_range (fun q=> ∑j:Fin (min q s.J+1),
    triangle s.U*l76 h s W q j)]
   apply Finset.sum_congr rfl
   intro q _
   exact Fin.sum_univ_eq_sum_range (fun j=>triangle s.U*l76 h s W q j)
    (min q s.J+1)
theorem l77{h:ℕ}{s:Shape}{W q j:ℕ}(hh:h≤131071)
  (hw:l6z h s W)(hq:q≤ s.B)(hj:j≤ min q s.J):
  l76 h s W q j=W+1+j-q*(131071-h)+2*h*(s.B+s.J-q):=by
 have hdegree:131071+h=(131071-h)+2*h:=by omega
 have hcredit:q*(2*h)+(s.B+s.J-q)*(2*h)=(s.B+s.J)*(2*h):=by
  rw[←Nat.add_mul]
  congr 1
  omega
 have hraw:=hw q hq j hj
 rw[l76,hdegree,Nat.mul_add,Nat.mul_comm (2*h) (s.B+s.J-q)]
 omega
end
end l2F
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1200000
namespace l2G
noncomputable section
open K1 a6C dZW Polynomial
open scoped BigOperators Polynomial
abbrev sx:Source:=Polynomial.C (Polynomial.C (Polynomial.X (R:=ftJ)))
abbrev sy:Source:=Polynomial.C (Polynomial.X (R:=(Polynomial ftJ)))
abbrev sv:Source:=Polynomial.X
abbrev l7o:Source:=sy+sx*sv
abbrev l6T:ftJ →+* Source:=C.comp (C.comp C)
theorem l6c(x r:L):l25 x r sx=sx+algebraMap L Source x:=by
 change Polynomial.eval₂ _ _ (Polynomial.C (Polynomial.C (Polynomial.X (R:=ftJ))))=_
 rw[eval₂_C]
 change Polynomial.eval₂ _ _ (Polynomial.C (Polynomial.X (R:=ftJ)))=_
 rw[eval₂_C]
 change (algebraMap (Polynomial ftJ) Source) (Polynomial.eval₂ _ _ (Polynomial.X (R:=ftJ)))=_
 rw[eval₂_X,map_add]
 rfl
theorem l6d(x r:L):
  l25 x r sy=l7o+algebraMap L Source r:=by
 change Polynomial.eval₂ _ _ (Polynomial.C (Polynomial.X (R:=(Polynomial ftJ))))=_
 rw[eval₂_C]
 change Polynomial.eval₂ _ _ (Polynomial.X (R:=(Polynomial ftJ)))=_
 rw[eval₂_X]
 change algebraMap L Source r+sx*sv+sy=l7o+algebraMap L Source r
 dsimp only[l7o]
 ac_rfl
theorem l6b(x r:L):l25 x r sv=sv:=by
 change Polynomial.eval₂ _ _ (Polynomial.X:Source)=_
 rw[eval₂_X]
theorem l59(x r:L)(p:ftJ):
  l25 x r (l6T p)=l6T p:=by
 change Polynomial.eval₂ _ _ (C (C (C p)))=_
 rw[eval₂_C]
 change Polynomial.eval₂ _ _ (C (C p))=_
 rw[eval₂_C]
 change (algebraMap (Polynomial ftJ) Source) (Polynomial.eval₂ _ _ (C p))=_
 rw[eval₂_C]
 rfl
theorem l6h(p:ftJ)(a b j:ℕ):
  l6T p*sx^a*sy^b*sv^j =
   monomial j (monomial b (monomial a p)):=by
 simp only[l6T,RingHom.comp_apply,sx,sy,sv, ←map_pow, ←map_mul,
  C_mul_X_pow_eq_monomial]
theorem l7e(e:Fin 2 →₀ ℕ)(c:L):
  l6T (MvPolynomial.monomial e c)=c•l6T (MvPolynomial.monomial e 1):=by
 rw[Algebra.smul_def]
 change _=l6T (MvPolynomial.C c)*_
 rw[←map_mul,MvPolynomial.C_mul_monomial,mul_one]
theorem l5N(M:Submodule L Source)(P:Source)
  (H:∀j b a e,l3E P j b a e≠0 →
   monomial j (monomial b (monomial a (MvPolynomial.monomial e
    (l3E P j b a e))))∈M):P∈M:=by
 rw[P.as_sum_support]
 apply M.sum_mem
 intro j _
 rw[show monomial j (P.coeff j) =
   monomial j (∑b∈(P.coeff j).support,monomial b ((P.coeff j).coeff b)) from
  congrArg _ (P.coeff j).as_sum_support,map_sum]
 apply M.sum_mem
 intro b _
 let p:=(P.coeff j).coeff b
 change monomial j (monomial b p)∈M
 rw[show p= ∑a∈p.support,monomial a (p.coeff a) from p.as_sum_support]
 simp only[map_sum]
 apply M.sum_mem
 intro a _
 rw[show monomial a (p.coeff a) =
   monomial a (∑e∈(p.coeff a).support,MvPolynomial.monomial e ((p.coeff a).coeff e)) from
  congrArg _ (p.coeff a).as_sum]
 simp only[map_sum]
 apply M.sum_mem
 intro e he
 exact H j b a e (MvPolynomial.mem_support_iff.mp he)
theorem l5W(M:Submodule L Source)(p u v:Source)
  (n:ℕ)(H:∀k≤n,p*u^k*v^(n-k)∈M):
  p*(u+v)^n∈M:=by
 rw[add_pow u v n,Finset.mul_sum]
 apply M.sum_mem
 intro k hk
 have h:=M.smul_mem (n.choose k:L) (H k (by simpa using hk))
 rw[Algebra.smul_def,map_natCast] at h
 simpa only[mul_assoc,mul_comm,mul_left_comm] using h
theorem l5X(M:Submodule L Source)(p u:Source)
  (r:L)(n:ℕ)(H:∀k≤n,p*u^k∈M):
  p*(u+algebraMap L Source r)^n∈M:=by
 apply l5W
 intro k hk
 rw[mul_comm (p*u^k), ←map_pow, ←Algebra.smul_def]
 exact M.smul_mem _ (H k hk)
structure Low(m:ℕ) where
 j:ℕ
 b:ℕ
 a:ℕ
 e:Fin 2 →₀ ℕ
 low:a+2*b< m
def cut(s:Shape):Source →ₗ[L] (Low s.m→ L) where
 toFun P z:=l3E P z.j z.b z.a z.e
 map_add' P Q:=by
  funext z
  simp[l3E]
 map_smul' c P:=by
  funext z
  simp[l3E,Polynomial.coeff_smul]
private abbrev l2T(U:ℕ):=Σ a:Fin (U+1),Fin (U+1-a.val)
private def l6W{U:ℕ}(i:l2T U):Fin 2 →₀ ℕ:=
 (finTwoArrowEquiv' ℕ).symm (i.1.val,i.2.val)
private theorem l4w{U:ℕ}{e:Fin 2 →₀ ℕ}(he:l67 e≤U):
  ∃i:l2T U,l6W i=e:=by
 let pair:=finTwoArrowEquiv' ℕ e
 have hw:pair.1+pair.2≤U:=by
  simpa only[pair,l67,Equiv.symm_apply_apply, ←finTwoArrowEquiv'_sum_eq (d:=pair)]
   using he
 refine⟨⟨⟨pair.1,by omega⟩,⟨pair.2, ?_⟩⟩, ?_⟩
 · change pair.2<U+1-pair.1
   omega
 · exact(finTwoArrowEquiv' ℕ).symm_apply_apply e
private theorem l7c(U:ℕ):Fintype.card (l2T U)=triangle U:=by
 simp only[l2T,Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_eq_sum_range]
 calc
  (∑a∈Finset.range (U+1),(U+1-a))=(∑a∈Finset.range (U+1),(a+1)):=by
   rw[←Finset.sum_range_reflect (fun a=>U+1-a) (U+1)]
   apply Finset.sum_congr rfl
   intro a ha
   simp only[Finset.mem_range] at ha
   omega
  _=(∑a∈Finset.range (U+2),a):=by
   simpa only[Nat.add_zero] using (Finset.sum_range_succ' (fun a:ℕ=>a) (U+1)).symm
  _=triangle U:=by
   rw[Finset.sum_range_id,triangle,show U+2-1=U+1 by omega,Nat.mul_comm]
private abbrev l2x(s:Shape):=
 (Σ q:Fin (s.B+1),Σ k:Fin (min q.val s.J+1),
  Fin (s.m+min q.val s.J-(q.val+2*k.val)))×l2T s.U
private theorem l4V(s:Shape):
  Fintype.card (l2x s) =
   lGd s (fun q k=>s.m+min q s.J-(q+2*k))*triangle s.U:=by
 unfold l2x
 rw[Fintype.card_prod,l7c,lGd]
 congr 1
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range
  (fun q:ℕ=> ∑k:Fin (min q s.J+1),(s.m+min q s.J-(q+2*k.val)))]
 refine Finset.sum_congr rfl ?_
 intro q _
 exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>s.m+min q s.J-(q+2*k)) (min q s.J+1)
def l5v(q d k a:ℕ)(e:Fin 2 →₀ ℕ):Source:=
 l6T (MvPolynomial.monomial e 1)*sx^a*sy^k*sv^(d-k)*l7o^(q-d)
def generators(s:Shape)(i:l2x s):Low s.m→ L:=
 cut s (l5v i.1.1.val (min i.1.1.val s.J) i.1.2.1.val i.1.2.2.val (l6W i.2))
def l5y(s:Shape):Submodule L (Low s.m→ L):=
 Submodule.span L (Set.range (generators s))
private abbrev preimage(s:Shape):Submodule L Source:=(l5y s).comap (cut s)
private theorem l45(s:Shape)(e:Fin 2 →₀ ℕ)(a b j:ℕ)
  (h:s.m≤a+2*b):
  l6T (MvPolynomial.monomial e 1)*sx^a*sy^b*sv^j∈LinearMap.ker (cut s):=by
 apply LinearMap.mem_ker.mpr
 funext z
 change l3E _ z.j z.b z.a z.e=0
 rw[l6h]
 have hz:=z.low
 by_cases hj:j=z.j
 · by_cases hb:b=z.b
   · by_cases ha:a=z.a
     · omega
     · simp[l3E,Polynomial.coeff_monomial,hj,hb,ha]
   · simp[l3E,Polynomial.coeff_monomial,hj,hb]
 · simp[l3E,Polynomial.coeff_monomial,hj]
private theorem l3J{R:Type*} [CommMonoid R](c x y v:R)
  (a k j t n:ℕ):
  (c*x^a*y^k*v^j)*y^t*(x*v)^n=c*x^(a+n)*y^(k+t)*v^(j+n):=by
 simp only[pow_add,mul_pow]
 ac_rfl
theorem l3I{R:Type*} [CommMonoid R](c x y v A:R)
  (a j k n:ℕ):
  (c*x^a*v^j*A)*y^k*(x*v)^n=c*x^(a+n)*y^k*v^(j+n)*A:=by
 simp only[pow_add,mul_pow]
 ac_rfl
theorem l5Q{R:Type*} [CommMonoid R](c v x y:R):
  c*v*x*y=c*x*y*v:=by ac_rfl
theorem l44(s:Shape)(q d k a:ℕ)(e:Fin 2 →₀ ℕ)
  (h:s.m≤a+(q-d)+2*k):l5v q d k a e∈LinearMap.ker (cut s):=by
 unfold l5v
 change _*(sy+sx*sv)^(q-d)∈_
 apply l5W
 intro t ht
 have ht':=l45 s e (a+(q-d-t)) (k+t) (d-k+(q-d-t)) (by omega)
 rw[l3J]
 exact ht'
private theorem l4W(s:Shape)(q k a:ℕ)(e:Fin 2 →₀ ℕ)
  (hq:q≤ s.B)(hk:k≤ min q s.J)(he:l67 e≤ s.U):
  l5v q (min q s.J) k a e∈preimage s:=by
 change cut s _∈l5y s
 have hd:min q s.J≤q:=min_le_left _ _
 by_cases ha:a<s.m+min q s.J-(q+2*k)
 · obtain⟨i,rfl⟩:=l4w he
   exact Submodule.subset_span
    ⟨(⟨⟨q,Nat.lt_succ_of_le hq⟩,⟨⟨k,Nat.lt_succ_of_le hk⟩,⟨a,ha⟩⟩⟩,i),rfl⟩
 · rw[LinearMap.mem_ker.mp (l44 s q (min q s.J) k a e (by omega))]
   exact(l5y s).zero_mem
private theorem l7p(s:Shape)(a b j:ℕ)(e:Fin 2 →₀ ℕ)
  (hq:b+j≤ s.B)(hj:j≤ s.J)(he:l67 e≤ s.U):
  l6T (MvPolynomial.monomial e 1)*sx^a*l7o^b*sv^j∈preimage s:=by
 let q:=b+j
 let d:=min q s.J
 have hd:d≤q:=min_le_left _ _
 have hjd:j≤d:=le_min (Nat.le_add_left _ _) hj
 let p:=l6T (MvPolynomial.monomial e 1)*sx^a*sv^j*l7o^(q-d)
 have hpow:l7o^b=l7o^(q-d)*l7o^(d-j):=by
  rw[←pow_add,show q-d+(d-j)=b by dsimp only[q] at *;omega]
 have hexpand:p*(sy+sx*sv)^(d-j)∈preimage s:=by
  apply l5W
  intro k hk
  have hV:d-k=j+(d-j-k):=by omega
  have hgen:=l4W s q k (a+(d-j-k)) e hq (by omega) he
  change l5v q d k (a+(d-j-k)) e∈_ at hgen
  rw[l5v,hV] at hgen
  dsimp only[p]
  rw[l3I]
  exact hgen
 dsimp only[p] at hexpand
 change (l6T (MvPolynomial.monomial e 1)*sx^a*sv^j*l7o^(q-d)) *
  l7o^(d-j)∈preimage s at hexpand
 rw[l5Q (l6T (MvPolynomial.monomial e 1)*sx^a),mul_assoc
  (l6T (MvPolynomial.monomial e 1)*sx^a), ←hpow] at hexpand
 exact hexpand
private theorem l73(s:Shape)(x r:L)(a b j:ℕ)(e:Fin 2 →₀ ℕ)
  (hq:b+j≤ s.B)(hj:j≤ s.J)(he:l67 e≤ s.U):
  l6T (MvPolynomial.monomial e 1)*(sx+algebraMap L Source x)^a *
   (l7o+algebraMap L Source r)^b*sv^j∈preimage s:=by
 let p:=l6T (MvPolynomial.monomial e 1)*sv^j
 have h:(p*(l7o+algebraMap L Source r)^b) *
   (sx+algebraMap L Source x)^a∈preimage s:=by
  apply l5X
  intro t _
  have h':(p*sx^t)*(l7o+algebraMap L Source r)^b∈preimage s:=by
   apply l5X
   intro k hk
   dsimp only[p]
   rw[l5Q]
   exact l7p s t k j e (by omega) hj he
  rw[mul_right_comm]
  exact h'
 rw[mul_right_comm p] at h
 dsimp only[p] at h
 rw[l5Q] at h
 exact h
private theorem l26(h:ℕ)(s:Shape)(W:ℕ)(x r:L)
  (P:aB9 h s W):cut s (l25 x r P.val)∈l5y s:=by
 change P.val∈(preimage s).comap (l25 x r).toLinearMap
 apply l5N
 intro j b a e hne
 have hel:l75 h s W j b a e:=by
  by_contra hn
  exact hne (P.property j b a e hn)
 obtain⟨hq,hj,he,_⟩:=hel
 change l25 x r _∈preimage s
 rw[←l6h,l7e,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,map_smul]
 apply(preimage s).smul_mem
 simp only[map_mul,map_pow,l6c,l6d,l6b,l59]
 exact l73 s x r a b j e hq hj he
def fC8(h:ℕ)(word:I→ L)(s:Shape)(W:ℕ)(i:I):
  aB9 h s W →ₗ[L] l5y s:=
 LinearMap.codRestrict (l5y s)
  (((cut s).comp (l25 (d0b i) (word i)).toLinearMap).domRestrict (aB9 h s W))
  (l26 h s W (d0b i) (word i))
theorem l5z(s:Shape):
  Module.finrank L (l5y s) ≤
   lGd s (fun q k=>s.m+min q s.J-(q+2*k))*triangle s.U:=by
 rw[←l4V]
 exact finrank_range_le_card (R:=L) (generators s)
end
end l2G
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxSynthPendingDepth 16
namespace l2I
noncomputable section
open a6C dZW kbE Polynomial
open scoped BigOperators Polynomial
def c1:Prop:=
 ∀(F:Type) [Field F] (s:Shape) (α:F) (z:kbN F) (P:l2Y F),
  l2W s P→abZ α z P=l52 s (l5x s α z P)
def c2:Prop:=
 ∀(F:Type) [Field F] (s:Shape)
  (f:(q:Grade s)→l2y s q.val→(Polynomial (kbN F))),
  (∀q k,(Polynomial.X (R:=kbN F))^(s.B+s.J)∣l8g s q.val (f q) k) →
  (l5f ((Polynomial.X (R:=kbN F))^(s.B+s.J)):l2z (kbN F)) ∣
   l8j (l52 s f)
end
end l2I
end
section
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
namespace l2M
noncomputable section
open K1 a6C dZW Polynomial
open scoped Polynomial BigOperators nonZeroDivisors
abbrev Position:=ℕ×ℕ×(Fin 2 →₀ ℕ)
private def l6N(e:Fin 2 →₀ ℕ)(g:(Polynomial ftJ)):(Polynomial L):=
 ⟨(AddMonoidAlgebra.coeff g).mapRange (fun p=>p.coeff e) (by simp)⟩
@[simp] private theorem l6O (e:Fin 2 →₀ ℕ) (g:(Polynomial ftJ)) (a:ℕ):
  (l6N e g).coeff a=(g.coeff a).coeff e:=rfl
def l7s(P:Source)(t:Position):(Polynomial L):=
 l6N t.2.2 ((P.coeff t.1).coeff t.2.1)
def lTg:Jet →ₗ[FX] (Position→FX):=
 LinearMap.pi fun t=>{
  toFun P:=((P.coeff t.1).coeff t.2.1).coeff t.2.2
  map_add' P Q:=by simp
  map_smul' r P:=by simp }
theorem l3W(P:Source)(t:Position):
  lTg (l3t P) t=algebraMap (Polynomial L) FX (l7s P t):=by
 let ξ:=algebraMap (Polynomial L) FX (Polynomial.X (R:=L))
 let g:=(P.coeff t.1).coeff t.2.1
 let e:=t.2.2
 change (((l3t P).coeff t.1).coeff t.2.1).coeff e=_
 simp only[l3t,Polynomial.coeff_mapAlgHom_apply]
 change (g.eval₂ (MvPolynomial.map (algebraMap L FX)) (MvPolynomial.C ξ)).coeff e =
  (IsScalarTower.toAlgHom L (Polynomial L) FX) (l6N e g)
 have hdeg:(l6N e g).natDegree≤g.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro a ha
  simp[coeff_eq_zero_of_natDegree_lt ha]
 rw[←Polynomial.eval₂_algebraMap_X (l6N e g) (IsScalarTower.toAlgHom L (Polynomial L) FX),
  Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hdeg),Polynomial.eval₂_eq_sum_range]
 simp only[MvPolynomial.coeff_sum,l6O]
 apply Finset.sum_congr rfl
 intro a _
 rw[←map_pow,mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,mul_comm]
 rfl
private def l3G(j i a:ℕ)(e:Fin 2 →₀ ℕ):Source →ₗ[L] L where
 toFun P:=l3E P j i a e
 map_add' P Q:=by simp[l3E]
 map_smul' r P:=by simp[l3E]
private theorem l7z{P Q:Source}
  (heq:∀j i a e,l3E P j i a e=l3E Q j i a e):P=Q:=
 Polynomial.ext fun j=>Polynomial.ext fun i=>Polynomial.ext fun a=>
  MvPolynomial.ext _ _ fun e=>heq j i a e
private theorem l7d(e:Fin 2 →₀ ℕ)(k:Fin 2):e k≤l67 e:=by
 rw[l67,Finsupp.sum_fintype _ _ (by simp)]
 exact Finset.single_le_sum (fun i _=>Nat.zero_le (e i)) (Finset.mem_univ k)
instance l3K {h} {D:dZ0 h} (Crt:dZR D) (word:I→ L)
  (s:Shape)(W:ℕ):Module.Finite L (complete Crt word s W):=by
 classical
 let A:=W+(s.B+s.J)*(2*h)+s.J
 let T:=Fin (s.J+1)×Fin (s.B+1)×Fin (A+1)×(Fin 2→Fin (s.U+1))
 let f:complete Crt word s W →ₗ[L] (T→ L):=
  LinearMap.pi fun t=>(l3G t.1 t.2.1 t.2.2.1
   (Finsupp.equivFunOnFinite.symm fun k=>(t.2.2.2 k:ℕ))).comp
   (complete Crt word s W).subtype
 apply Module.Finite.of_injective f
 intro P Q hPQ
 apply Subtype.ext
 apply l7z
 intro j i a e
 by_cases he:l75 h s W j i a e
 · obtain⟨hB,hJ,hU,hA⟩:=he
   let t:T:=⟨⟨j,by omega⟩,⟨i,by omega⟩,⟨a,by dsimp[A];omega⟩,
    fun k=>⟨e k,Nat.lt_succ_of_le ((l7d e k).trans hU)⟩⟩
   have ht:=congrFun hPQ t
   change l3E (P:Source) j i a (Finsupp.equivFunOnFinite.symm (e:Fin 2→ℕ)) =
    l3E (Q:Source) j i a (Finsupp.equivFunOnFinite.symm (e:Fin 2→ℕ)) at ht
   simpa only[Finsupp.equivFunOnFinite_symm_coe] using ht
 · exact(P.property.1.1 j i a e he).trans (Q.property.1.1 j i a e he).symm
private instance l4q {h}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (s:Shape)(W:ℕ):Module.Finite FX (l4p Crt word s W):=by
 change Module.Finite FX
  (Submodule.span FX ((complete Crt word s W).map l3t.toLinearMap:Set Jet))
 exact Module.Finite.of_fg ((Module.Finite.iff_fg.mp inferInstance).span (A:=FX))
def l29(h:ℕ)(s:Shape)(W:ℕ)(t:Position):ℕ:=
 W+(s.B+s.J)*(2*h)+t.1-(t.2.1+t.1)*(131071+h)
def l3a{h}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (s:Shape)(W:ℕ):complete Crt word s W →ₗ[L] (Position→ L):=
 LinearMap.pi fun t=>
  (l3G t.1 t.2.1 (l29 h s W t) t.2.2).comp (complete Crt word s W).subtype
theorem l7t{h}{D:dZ0 h}{Crt:dZR D}{word:I→ L}
  {s W}(P:complete Crt word s W)(t:Position):
  (l7s (P:Source) t).natDegree≤l29 h s W t:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro a ha
 change l3E (P:Source) t.1 t.2.1 a t.2.2=0
 apply P.property.1.1
 intro he
 have hw:=he.2.2.2
 unfold l29 at ha
 omega
theorem l48{ι σ:Type*} [Fintype ι]
  (v:ι→σ→(Polynomial L))(d:σ→ℕ)(hd:∀k t,(v k t).natDegree≤d t)
  (hli:LinearIndependent L (fun k t=>(v k t).coeff (d t))):
  LinearIndependent FX (fun k t=>algebraMap (Polynomial L) FX (v k t)):=by
 classical
 rw[Fintype.linearIndependent_iff] at hli ⊢
 intro c hc
 obtain⟨b,hb⟩:=IsLocalization.exist_integer_multiples_of_finite ((Polynomial L))⁰ c
 choose f hf using hb
 let n:=Finset.univ.sup fun k=>(f k).natDegree
 have hn (k:ι):(f k).natDegree≤n:=
  Finset.le_sup (f:=fun k=>(f k).natDegree) (Finset.mem_univ k)
 have hinj:=IsFractionRing.injective (Polynomial L) FX
 have hsum (t:σ): ∑k,f k*v k t=0:=by
  apply hinj
  rw[map_sum,map_zero]
  simp only[map_mul,hf,Algebra.smul_def,mul_assoc, ←Finset.mul_sum]
  have ht:=congrFun hc t
  simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ht
  rw[ht,mul_zero]
 have hlead: ∑k,(f k).coeff n•(fun t=>(v k t).coeff (d t))=0:=by
  funext t
  simpa only[Polynomial.finsetSum_coeff,coeff_mul_add_eq_of_natDegree_le (hn _) (hd _ _),
   coeff_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
   congrArg (fun Q:(Polynomial L)=>Q.coeff (n+d t)) (hsum t)
 have hzero:=hli _ hlead
 have hfn (k:ι):f k=0:=by
  by_contra hk
  have hlt:(f k).natDegree<n:=
   lt_of_le_of_ne (hn k) (fun he=>hk (leadingCoeff_eq_zero.mp (by
    rw[←coeff_natDegree,he,hzero])))
  have hn0:n≠0:=by omega
  have hprev:n≤n-1:=Finset.sup_le fun k' _=>by
   have hbd:=hn k'
   by_cases hq:f k'=0
   · simp[hq]
   · have hne:(f k').natDegree≠n:=fun he=>
      hq (leadingCoeff_eq_zero.mp (by rw[←coeff_natDegree,he,hzero]))
     omega
  omega
 intro k
 have hk:=hf k
 rw[hfn k,map_zero,Algebra.smul_def] at hk
 have hb0:algebraMap (Polynomial L) FX (b:(Polynomial L))≠0:=
  fun hz=>nonZeroDivisors.coe_ne_zero b (hinj (hz.trans (map_zero _).symm))
 exact(mul_eq_zero.mp hk.symm).resolve_left hb0
theorem l3b{h}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (s:Shape)(W:ℕ):
  Module.finrank L (l3a Crt word s W).range ≤
   Module.finrank FX (l4p Crt word s W):=by
 classical
 let F:=l3a Crt word s W
 let b:=Module.finBasis L F.range
 have hex (k:Fin (Module.finrank L F.range)):
   ∃P:complete Crt word s W,F P=(b k:Position→ L):=(b k).property
 choose P hP using hex
 have hli:LinearIndependent L (fun k t=>
   (l7s (P k:Source) t).coeff (l29 h s W t)):=by
  change LinearIndependent L (F ∘ P)
  have heq:F ∘ P=fun k=>((b k:F.range):Position→ L):=funext hP
  rw[heq]
  exact b.linearIndependent.map' F.range.subtype F.range.ker_subtype
 have heval:LinearIndependent FX (fun k=>l3t (P k:Source)):=by
  apply LinearIndependent.of_comp lTg
  have hf:lTg ∘ (fun k=>l3t (P k:Source)) =
    fun k t=>algebraMap (Polynomial L) FX (l7s (P k:Source) t):=
   funext fun k=>funext fun t=>l3W (P k:Source) t
  rw[hf]
  exact l48 (fun k=>l7s (P k:Source))
    (l29 h s W) (fun k=>l7t (P k)) hli
 let u (k:Fin (Module.finrank L F.range)):l4p Crt word s W:=
  ⟨l3t (P k:Source),Submodule.subset_span ⟨_,(P k).property,rfl⟩⟩
 have hu:LinearIndependent FX u:=
  LinearIndependent.of_comp (l4p Crt word s W).subtype heval
 simpa[F] using hu.fintype_card_le_finrank
theorem l7J{h}{D:dZ0 h}{Crt:dZR D}{word:I→ L} {s W}
  (P:(l3a Crt word s W).ker) {j i a e}(hn:l3E (P.1:Source) j i a e≠0):
  a+(i+j)*(131071+h)<W+(s.B+s.J)*(2*h)+j:=by
 have he:l75 h s W j i a e:=by
  by_contra hh
  exact hn (P.1.property.1.1 j i a e hh)
 have hw:=he.2.2.2
 by_contra hlt
 have ha:a=l29 h s W (j,i,e):=by
  unfold l29
  dsimp
  omega
 exact hn (by rw[ha];exact congrFun (LinearMap.mem_ker.mp P.property) (j,i,e))
theorem l5p{h}{D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (s:Shape)(W:ℕ):Module.finrank L (l3a Crt word s (W+1)).ker ≤
   Module.finrank L (complete Crt word s W):=by
 let F:=l3a Crt word s (W+1)
 have hm (P:F.ker):(P.1:Source)∈complete Crt word s W:=by
  refine⟨⟨?_,P.1.property.1.2⟩,P.1.property.2⟩
  intro j i a e hb
  by_contra hn
  have he:l75 h s (W+1) j i a e:=by
   by_contra hh
   exact hn (P.1.property.1.1 j i a e hh)
  have hl:=l7J P hn
  exact hb ⟨he.1,he.2.1,he.2.2.1,by omega⟩
 let f:=((complete Crt word s (W+1)).subtype.comp F.ker.subtype).codRestrict
  (complete Crt word s W) hm
 apply LinearMap.finrank_le_finrank_of_injective (f:=f)
 intro P Q he
 apply Subtype.ext
 apply Subtype.ext
 exact congrArg (fun x:complete Crt word s W=>(x:Source)) he
end
end l2M
end
end
section
namespace l2A
noncomputable section
open a6C dZW Module Polynomial
open scoped Polynomial
def l6i{R:Type*} [CommRing R]{b:(Polynomial R)}{n:ℕ}
  (hb:b.Monic)(hd:b.natDegree=n):Basis (Fin n) R (AdjoinRoot b):=
 (AdjoinRoot.powerBasisAux' hb).reindex (finCongr hd)
def l5S{R:Type*} [CommRing R]{b:(Polynomial R)}{n:ℕ}
  (hb:b.Monic)(hd:b.natDegree=n)(a:(Polynomial R)):Matrix (Fin n) (Fin n) R:=
 Algebra.leftMulMatrix (l6i hb hd) (AdjoinRoot.mk b a)
theorem l5U{R:Type*} [CommRing R]{b:(Polynomial R)}{n:ℕ}
  (hb:b.Monic)(hd:b.natDegree=n)(a:(Polynomial R))(i j:Fin n):
  l5S hb hd a i j=((a*Polynomial.X (R:=R)^(j:ℕ)) %ₘ b).coeff i:=by
 have hpow (k:Fin b.natDegree):
   (AdjoinRoot.powerBasisAux' hb) k=AdjoinRoot.root b^(k:ℕ):=
  (AdjoinRoot.powerBasis' hb).basis_eq_pow k
 unfold l5S
 rw[Algebra.leftMulMatrix_eq_repr_mul]
 unfold l6i
 rw[Basis.reindex_apply,hpow, ←AdjoinRoot.mk_X, ←map_pow, ←map_mul,
  Basis.repr_reindex_apply,AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
  AdjoinRoot.modByMonicHom_mk]
 rfl
theorem l5V{R S:Type*} [CommRing R][CommRing S]
  {b a:(Polynomial R)}{b' a':(Polynomial S)}{n:ℕ}(f:R →+* S)
  (hb:b.Monic)(hd:b.natDegree=n)(hb':b'.Monic)(hd':b'.natDegree=n)
  (hmapb:b.map f=b')(hmapa:a.map f=a'):
  f (l5S hb hd a).det=(l5S hb' hd' a').det:=by
 rw[f.map_det]
 congr 1
 ext i j
 change f (l5S hb hd a i j)=l5S hb' hd' a' i j
 rw[l5U,l5U, ←Polynomial.coeff_map,Polynomial.map_modByMonic f hb,
  Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,hmapa,hmapb]
theorem l5T{R:Type*} [CommRing R][Nontrivial R]
  {b a:(Polynomial R)}{n:ℕ}(hb:b.Monic)(hd:b.natDegree=n)
  (hcop:IsCoprime a b):(l5S hb hd a).det≠0:=by
 obtain⟨u,v,huv⟩:=hcop
 have hinv:AdjoinRoot.mk b u*AdjoinRoot.mk b a=1:=by
  have h:=congrArg (AdjoinRoot.mk b) huv
  simpa only[map_add,map_mul,AdjoinRoot.mk_self,mul_zero,add_zero,map_one] using h
 have hmat:l5S hb hd u*l5S hb hd a=1:=by
  unfold l5S
  rw[←map_mul,hinv,map_one]
 have amJ:=congrArg Matrix.det hmat
 rw[Matrix.det_mul,Matrix.det_one] at amJ
 intro hz
 rw[hz,mul_zero] at amJ
 exact zero_ne_one amJ
private theorem l3B{R:Type*} [CommRing R][Nontrivial R]
  {b:(Polynomial R)}{n:ℕ}(hb:b.Monic)(hd:b.natDegree=n)(a q:(Polynomial R)):
  ∃t:(Polynomial R),t.degree<b.degree∧b∣a*t+C (l5S hb hd a).det*q:=by
 let basis:=l6i hb hd
 let matrix:=l5S hb hd a
 let target:=AdjoinRoot.mk b (-q)
 let solution:=basis.equivFun.symm (matrix.cramer (basis.equivFun target))
 have hcoord:basis.equivFun solution=matrix.cramer (basis.equivFun target):=
  basis.equivFun.apply_symm_apply _
 have hsol:AdjoinRoot.mk b a*solution=matrix.det•target:=by
  apply basis.equivFun.injective
  have hvec:=Algebra.leftMulMatrix_mulVec_repr basis (AdjoinRoot.mk b a) solution
  change matrix.mulVec (basis.repr solution)= ⇑(basis.repr (AdjoinRoot.mk b a*solution)) at hvec
  rw[←Basis.equivFun_apply, ←Basis.equivFun_apply,hcoord,Matrix.mulVec_cramer] at hvec
  rw[map_smul]
  exact hvec.symm
 obtain⟨t,ht⟩:=AdjoinRoot.mk_surjective solution
 have hrep:AdjoinRoot.mk b (t %ₘ b)=solution:=by
  rw[←AdjoinRoot.modByMonicHom_mk hb,AdjoinRoot.mk_leftInverse hb,ht]
 refine⟨t %ₘ b,degree_modByMonic_lt _ hb,AdjoinRoot.mk_eq_zero.mp ?_⟩
 change AdjoinRoot.mk b (a*(t %ₘ b)+C matrix.det*q)=0
 rw[map_add,map_mul,map_mul,hrep,hsol,AdjoinRoot.mk_C]
 simp[target,Algebra.smul_def]
theorem l4n{F:Type*} [Field F](z:F)(g:(Polynomial F)):
  (g.map (C:F →+* (Polynomial F))).map (evalRingHom z)=g:=by
 have hc:(evalRingHom z).comp (C:F →+* (Polynomial F))=RingHom.id F:=
  RingHom.ext fun x=>eval_C
 rw[Polynomial.map_map,hc,Polynomial.map_id]
theorem l28{h:ℕ}(D:dZ0 h)(i:Fin 2):
  ∃(d:(Polynomial L)) (N:Polynomial (Polynomial L)),
   d≠0∧N.degree<(2*h:ℕ) ∧
   (D.block (ke9 i)).map C∣N ∧
   (D.block i).map C ∣
    ((D.constant i).map C+C (Polynomial.X (R:=L))*(D.slope i).map C)*N +
     C (d*Polynomial.X (R:=L))*(D.offset i).map C ∧
   ∀z,IsCoprime (D.constant i+C z*D.slope i) (D.block i)→d.eval z≠0:=by
 let b:=(D.block i).map (C:L →+* (Polynomial L))
 let e:=(D.block (ke9 i)).map (C:L →+* (Polynomial L))
 let lGt:=(D.constant i).map (C:L →+* (Polynomial L)) +
  C (Polynomial.X (R:=L))*(D.slope i).map (C:L →+* (Polynomial L))
 let a:=lGt*e
 let q:=C (Polynomial.X (R:=L))*(D.offset i).map (C:L →+* (Polynomial L))
 have hb:b.Monic:=(D.monic i).map _
 have he:e.Monic:=(D.monic (ke9 i)).map _
 have hbd:b.natDegree=h:=((D.monic i).natDegree_map _).trans (D.degree i)
 have hed:e.natDegree=h:=
  ((D.monic (ke9 i)).natDegree_map _).trans (D.degree (ke9 i))
 have hcop:IsCoprime (D.block (ke9 i)) (D.block i):=by
  fin_cases i
  · exact D.coprime.symm
  · exact D.coprime
 let d:=(l5S hb hbd a).det
 have hregular (z:L) (hz:IsCoprime (D.constant i+C z*D.slope i) (D.block i)):
   d.eval z≠0:=by
  have hmapa:a.map (evalRingHom z) =
    (D.constant i+C z*D.slope i)*D.block (ke9 i):=by
   simp only[a,lGt,e,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    l4n,coe_evalRingHom,eval_X]
  change (evalRingHom z) (l5S hb hbd a).det≠0
  rw[l5V (evalRingHom z) hb hbd (D.monic i) (D.degree i)
   (l4n z (D.block i)) hmapa]
  exact l5T _ _ (hz.mul_left hcop)
 have hd:d≠0:=by
  have hc:IsCoprime (D.constant i) (D.block i):=(D.determinant i).of_mul_left_right
  intro hd
  exact hregular 0 (by simpa using hc) (by simp[hd])
 obtain⟨t,ht,hdiv⟩:=l3B hb hbd a q
 refine⟨d,e*t,hd, ?_,dvd_mul_right _ _, ?_,hregular⟩
 · by_cases ht0:t=0
   · rw[ht0,mul_zero,degree_zero]
     exact WithBot.bot_lt_coe _
   have htn:t.natDegree<h:=by
    rw[degree_eq_natDegree ht0,degree_eq_natDegree hb.ne_zero,hbd,Nat.cast_lt] at ht
    exact ht
   apply(degree_mul_le e t).trans_lt
   rw[degree_eq_natDegree he.ne_zero,degree_eq_natDegree ht0,hed, ←Nat.cast_add,Nat.cast_lt]
   omega
 · change b∣lGt*(e*t)+C (d*Polynomial.X (R:=L))*(D.offset i).map C
   simpa only[a,q, ←mul_assoc, ←map_mul] using hdiv
end
end l2A
end
section
namespace l2D
noncomputable section
open K1 a6C dZW kbD Polynomial
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 24
set_option maxHeartbeats 1000000
private def l5g{A B:Type*} [CommSemiring A][CommSemiring B]
  (base:A →+* B)(y v:B):Polynomial (Polynomial A) →+* B:=
 eval₂RingHom (eval₂RingHom base y) v
@[simp] private theorem l5h {A B:Type*} [CommSemiring A] [CommSemiring B]
  (base:A →+* B)(y v:B)(a:A):
  l5g base y v (C (C a))=base a:=by
 simp[l5g]
@[simp] private theorem l5k {A B:Type*} [CommSemiring A] [CommSemiring B]
  (base:A →+* B)(y v:B):
  l5g base y v (C Polynomial.X)=y:=by
 simp[l5g]
@[simp] private theorem l5j {A B:Type*} [CommSemiring A] [CommSemiring B]
  (base:A →+* B)(y v:B):
  l5g base y v Polynomial.X=v:=by
 simp[l5g]
private abbrev l6A:l2Q:=C (Polynomial.X (R:=l2s))
private abbrev d0D:l2Q:=Polynomial.X
private abbrev l6o:l2s →+* l2Q:=l5f
private abbrev l6s:PowerSeries l2s →+* PowerSeries l2Q:=
 PowerSeries.map l6o
private theorem l4O{h:ℕ}{D:dZ0 h}(Crt:dZR D):
  (forward Crt).toRingHom=l5g (l6o.comp l4Y.toRingHom)
   (l6o (l6k D)*l6A+l6o (l3Y Crt))
   (l6o (l6k D)*d0D+l6o (l6k D).derivative*l6A +
    l6o (l3Y Crt).derivative):=
 rfl
private theorem l4M{h:ℕ}{D:dZ0 h}(Crt:dZR D)(P:(Polynomial ftJ)):
  forward Crt (C (C P))=l6o (l4Y P):=by
 change (forward Crt).toRingHom (C (C P))=_
 rw[l4O,l5h,RingHom.comp_apply]
 rfl
private theorem l4R{h:ℕ}{D:dZ0 h}(Crt:dZR D)(a:ftJ):
  (forward Crt).toRingHom (C (C (C a)))=l6o (C (algebraMap ftJ SeedField a)):=by
 change forward Crt _=_
 rw[l4M]
 change l6o ((C a).map (algebraMap ftJ SeedField))=_
 rw[Polynomial.map_C]
private def l6t(i:Fin 2)(E:l2s)(B B₁:PowerSeries l2s):
  l2Q →+* PowerSeries l2Q:=
 l5g (l6s.comp (l6Q i E))
  (PowerSeries.C l6A-l6s (PowerSeries.C E*B))
  (PowerSeries.C d0D+l6s (PowerSeries.C E.derivative*B-PowerSeries.C E*B₁))
private theorem l6w(i:Fin 2)(E:l2s)(B B₁:PowerSeries l2s):
  l6t i E B B₁ l6A=PowerSeries.C l6A-l6s (PowerSeries.C E*B):=
 l5k _ _ _
private theorem l6v(i:Fin 2)(E:l2s)(B B₁:PowerSeries l2s):
  l6t i E B B₁ d0D =
   PowerSeries.C d0D+l6s (PowerSeries.C E.derivative*B-PowerSeries.C E*B₁):=
 l5j _ _ _
private theorem l6u(i:Fin 2)(E:l2s)(B B₁:PowerSeries l2s)
  (P:l2s)(hP:l6Q i E P=PowerSeries.C P):
  l6t i E B B₁ (l6o P)=PowerSeries.C (l6o P):=by
 change l6t i E B B₁ (C (C P))=_
 simp[l6t,hP]
private theorem l3j{R:Type*} [CommRing R](H E T l B:R):
  H*(T-E*B)+(l+H*E*B)=H*T+l:=by ring
private theorem l3l{R:Type*} [CommRing R](H H' E E' T V l B B₁:R):
  H*(V+(E'*B-E*B₁))+H'*(T-E*B) +
   (l+(H'*E-H*E')*B+H*E*B₁)=H*V+H'*T+l:=by ring
private theorem l4S{h:ℕ}{D:dZ0 h}(Crt:dZR D)(i:Fin 2)
  (B B₁:PowerSeries l2s)
  (hY:l6Q i (l27 (D.block i)) (l3Y Crt) =
   PowerSeries.C (l3Y Crt)+PowerSeries.C (l6k D) *
    PowerSeries.C (l27 (D.block i))*B)
  (hV:l6Q i (l27 (D.block i)) (l3Y Crt).derivative =
   PowerSeries.C (l3Y Crt).derivative +
    (PowerSeries.C (l6k D).derivative*PowerSeries.C (l27 (D.block i)) -
     PowerSeries.C (l6k D)*PowerSeries.C (l27 (D.block i)).derivative)*B +
    PowerSeries.C (l6k D)*PowerSeries.C (l27 (D.block i))*B₁):
  let E:=l27 (D.block i)
  (l6t i E B B₁).comp (forward Crt).toRingHom =
   (PowerSeries.rescale (l6o (E^2))).comp
    ((PowerSeries.map (forward Crt).toRingHom).comp (l7w i)):=by
 let E:=l27 (D.block i)
 let F:=(forward Crt).toRingHom
 let Φ:=l6t i E B B₁
 let S:=PowerSeries.rescale (l6o (E^2))
 have hH:l6Q i E (l6k D)=PowerSeries.C (l6k D):=
  l6R i E (kfk D)
 have hH':l6Q i E (l6k D).derivative=PowerSeries.C (l6k D).derivative:=
  l6S i E (kfk D)
 have hbase (P:l2s) (hp:l6Q i E P=PowerSeries.C P):
   Φ (l6o P)=PowerSeries.C (l6o P):=l6u _ _ _ _ _ hp
 change Φ.comp F=S.comp ((PowerSeries.map F).comp (l7w i))
 apply Polynomial.ringHom_ext'
 · apply Polynomial.ringHom_ext'
   · apply Polynomial.ringHom_ext
     · intro a
       change Φ (F (C (C (C a))))=S (PowerSeries.map F (l7w i (C (C (C a)))))
       rw[show F (C (C (C a)))=_ from l4R Crt a]
       change l6t i E B B₁ (C (C (C (algebraMap ftJ SeedField a))))=_
       apply PowerSeries.ext
       intro n
       simp only[l6t,l5h,RingHom.comp_apply,l6Q,l7g,
        l62,l41,l7w,S,PowerSeries.coeff_rescale,
        PowerSeries.coeff_map,F,l4R,map_mul,map_pow]
     · change Φ (F (C (C Polynomial.X)))=S (PowerSeries.map F (l7w i (C (C Polynomial.X))))
       rw[show F (C (C Polynomial.X))=l6o Polynomial.X from
        (l4M Crt _).trans (congrArg l6o (Polynomial.map_X _))]
       simp only[l7w,l7g,l7h,PowerSeries.map_C]
       change Φ (l6o Polynomial.X)=S (PowerSeries.C (F (C (C Polynomial.X))))
       rw[show F (C (C Polynomial.X))=l6o Polynomial.X from
        (l4M Crt _).trans (congrArg l6o (Polynomial.map_X _)),l6I]
       exact hbase _ (by simp[l6Q,l6I])
   · change Φ (F (C Polynomial.X))=S (PowerSeries.map F (l7w i (C Polynomial.X)))
     simp only[l7w,l7g,l7h,PowerSeries.map_C,S,
      l6I]
     change Φ (F (C Polynomial.X))=PowerSeries.C (F (C Polynomial.X))
     simp only[F,l4O,l5k,map_add,map_mul,hbase _ hH]
     change l6Q i E _=_ at hY
     have he:Φ (l6o (l3Y Crt)) =
       l6s (l6Q i E (l3Y Crt)):=
      l5h _ _ _ _
     rw[he,hY,show Φ l6A=_ from l6w i E B B₁]
     simp only[map_add,map_mul,PowerSeries.map_C]
     exact l3j _ _ _ _ _
 · change Φ (F Polynomial.X)=S (PowerSeries.map F (l7w i Polynomial.X))
   simp only[l7w,l7h,PowerSeries.map_C,S,l6I]
   simp only[F,l4O,l5j,map_add,map_mul,hbase _ hH,hbase _ hH']
   change l6Q i E _=_ at hV
   have he:Φ (l6o (l3Y Crt).derivative) =
     l6s (l6Q i E (l3Y Crt).derivative):=
    l5h _ _ _ _
   rw[he,hV,show Φ d0D=_ from l6v i E B B₁,
    show Φ l6A=_ from l6w i E B B₁]
   simp only[map_add,map_mul,map_sub,PowerSeries.map_C]
   exact l3l _ _ _ _ _ _ _ _ _
private theorem l43(P:(Polynomial L)):
  l4Y (l7y P)=l27 P:=by
 change (P.map MvPolynomial.C).map (algebraMap ftJ SeedField) =
  P.map (algebraMap L SeedField)
 rw[Polynomial.map_map]
 have h:(algebraMap ftJ SeedField).comp (MvPolynomial.C:L →+* ftJ) =
   algebraMap L SeedField:=by
  apply RingHom.ext
  intro a
  rw[RingHom.comp_apply, ←MvPolynomial.algebraMap_eq, ←IsScalarTower.algebraMap_apply]
 rw[h]
theorem proof:kbD.c2:=by
 intro h D Crt s Q hQ i r
 let E:=l27 (D.block i)
 let H:=l6k D
 let m:=s.B+s.J
 obtain⟨B,B₁,hY,hV⟩:=l33 Crt i
 let Φ:=l6t i E B B₁
 have hcompat:=RingHom.congr_fun (l4S Crt i B B₁ hY hV) Q
 have hr:=congrArg (PowerSeries.coeff r) hcompat
 change PowerSeries.coeff r (Φ (forward Crt Q)) =
  PowerSeries.coeff r (PowerSeries.rescale (l6o (E^2))
   (PowerSeries.map (forward Crt).toRingHom (l7w i Q))) at hr
 rw[PowerSeries.coeff_rescale,PowerSeries.coeff_map,l7x] at hr
 have hrow:forward Crt (asp D i r Q) =
   (l6o (E^2))^r*forward Crt (l7u i r Q):=by
  rw[asp,map_mul]
  change forward Crt (C (C (l7y (D.block i^(2*r)))))*_=_
  rw[l4M,l43,l27,Polynomial.map_pow,pow_mul,map_pow]
  rfl
 change l6o (H^m)∣forward Crt Q at hQ
 obtain⟨W,hW⟩:=hQ
 have hfix:Φ (l6o (H^m))=PowerSeries.C (l6o (H^m)):=by
  apply l6u
  rw[map_pow,show l6Q i E H=PowerSeries.C H from
   l6R i E (kfk D),map_pow]
 rw[hW,map_mul,hfix,PowerSeries.coeff_C_mul] at hr
 change l6o (H^m)∣forward Crt (asp D i r Q)
 exact⟨PowerSeries.coeff r (Φ W),hrow.trans hr.symm⟩
end
end l2D
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
section
namespace l2J
noncomputable section
open a6C dZW kbE l2I Polynomial
open scoped BigOperators Polynomial
private theorem l7P{R S:Type} [CommSemiring R][CommSemiring S]
  (f:R →+* S)(y:(Polynomial S)):
  substitute (l5f.comp f) (C y) Polynomial.X =
   Polynomial.mapRingHom (Polynomial.eval₂RingHom (C.comp f) y):=by
 apply l5i
 · intro a
   rw[l7O]
   simp[l5f]
 · simp
 · simp
private theorem l3y{F:Type} [Field F](α:F)(z:kbN F)
  (P:l2Y F)(j:ℕ):
  let f:=(Polynomial.taylorAlgHom (algebraMap F (kbN F) α)).toRingHom.comp
   (Polynomial.mapRingHom (algebraMap (Seed F) (kbN F)))
  ((abZ α z P).coeff j) =
   Polynomial.eval₂RingHom (C.comp f) (Polynomial.X+C (C z)) (P.coeff j):=by
 dsimp only
 unfold abZ
 rw[show(C Polynomial.X+l5f (C z):l2z (kbN F)) =
  C (Polynomial.X+C (C z)) by simp[l5f],l7P,
  coe_mapRingHom,Polynomial.coeff_map]
private theorem l7A{F:Type} [Field F]{s:Shape}
  {P:l2Y F}(hP:l2W s P){i j:ℕ}
  (h:¬ (i+j≤ s.B∧j≤ s.J)):(P.coeff j).coeff i=0:=by
 apply Polynomial.ext
 intro a
 rw[Polynomial.coeff_zero]
 apply MvPolynomial.ext
 intro e
 change l7r P j i a e=0
 by_contra hn
 exact h ⟨(hP j i a e hn).1,(hP j i a e hn).2.1⟩
private theorem l3x{F:Type} [Field F](α:F)(z:kbN F)
  (P:l2Y F)(i j N:ℕ)(hN:(P.coeff j).natDegree<N):
  ((abZ α z P).coeff j).coeff i =
   ∑n∈Finset.range N,
    C ((n.choose i:kbN F)*z^(n-i)) *
     (l5c α P j n).map (algebraMap (Seed F) (kbN F)):=by
 rw[l3y]
 conv_lhs=>rw[(P.coeff j).as_sum_range_C_mul_X_pow' hN]
 simp only[coe_eval₂RingHom,eval₂_finsetSum,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,
  finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow,RingHom.comp_apply,coe_mapRingHom]
 refine Finset.sum_congr rfl fun n _=> ?_
 have hc:algebraMap (Seed F) (kbN F) (algebraMap F (Seed F) α) =
   algebraMap F (kbN F) α:=
  (IsScalarTower.algebraMap_apply F (Seed F) (kbN F) α).symm
 rw[l5c,map_taylor,hc, ←(C (R:=kbN F)).map_pow,
  ←map_natCast (C (R:=kbN F)), ←map_mul (C (R:=kbN F)),
  mul_comm (z^(n-i)),mul_comm]
 rfl
private theorem l54{R:Type} [CommSemiring R]{s:Shape}
  (f:(q:Grade s)→l2y s q.val→(Polynomial R))(q:Grade s)
  (k:l2y s q.val)(i j:ℕ):
  ((C (C (f q k)*Polynomial.X^(q.val-k.val))*Polynomial.X^k.val).coeff j).coeff i =
   if j=k.val∧i+j=q.val then f q k else 0:=by
 have hk:k.val≤q.val:=(Nat.lt_succ_iff.mp k.isLt).trans (min_le_left ..)
 by_cases hj:j=k.val
 · have hi:i=q.val-k.val↔i+j=q.val:=by omega
   simp only[coeff_C_mul_X_pow,hj,ite_true,true_and,hi]
 · simp only[coeff_C_mul_X_pow,hj,ite_false,false_and,Polynomial.coeff_zero]
private theorem aGt{R:Type} [CommSemiring R](s:Shape)
  (f:(q:Grade s)→l2y s q.val→(Polynomial R))(i j:ℕ)
  (hq:i+j≤ s.B)(hj:j≤ s.J):
  ((l52 s f).coeff j).coeff i =
   f ⟨i+j,Nat.lt_succ_of_le hq⟩
    ⟨j,Nat.lt_succ_of_le (le_min (show j≤ i+j by omega) hj)⟩:=by
 let q:Grade s:=⟨i+j,Nat.lt_succ_of_le hq⟩
 let k:l2y s q.val:=⟨j,Nat.lt_succ_of_le (le_min (by dsimp[q];omega) hj)⟩
 change _=f q k
 simp only[l52,finsetSum_coeff,l54]
 rw[Finset.sum_eq_single_of_mem q (Finset.mem_univ q)]
 · rw[Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
   · simp[q,k]
   · intro k' _ hne
     have hval:j≠k'.val:=fun he=>hne (Fin.ext he.symm)
     simp[hval]
 · intro q' _ hne
   have hval:i+j≠q'.val:=fun he=>hne (Fin.ext he.symm)
   simp[hval]
private theorem l53{R:Type} [CommSemiring R](s:Shape)
  (f:(q:Grade s)→l2y s q.val→(Polynomial R))(i j:ℕ)
  (h:¬ (i+j≤ s.B∧j≤ s.J)):
  ((l52 s f).coeff j).coeff i=0:=by
 simp only[l52,finsetSum_coeff,l54]
 refine Finset.sum_eq_zero fun q _=>Finset.sum_eq_zero fun k _=> ?_
 have hq:q.val≤ s.B:=Nat.lt_succ_iff.mp q.isLt
 have hk:k.val≤ s.J:=(Nat.lt_succ_iff.mp k.isLt).trans (min_le_right ..)
 have hn:¬ (j=k.val∧i+j=q.val):=by omega
 simp[hn]
theorem proof:l2I.c1:=by
 intro F _ s α z P hP
 apply Polynomial.ext
 intro j
 apply Polynomial.ext
 intro i
 have hN:(P.coeff j).natDegree<s.B-j+1:=by
  apply Nat.lt_succ_of_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  exact l7A hP (by omega)
 by_cases h:i+j≤ s.B∧j≤ s.J
 · rcases h with ⟨hq,hj⟩
   rw[aGt s _ i j hq hj]
   rw[l3x α z P i j (s.B-j+1) hN]
   let term (n:ℕ):=C ((n.choose i:kbN F)*z^(n-i)) *
    (l5c α P j n).map (algebraMap (Seed F) (kbN F))
   change (∑n∈Finset.range (s.B-j+1),term n)=_
   have hs:=Finset.sum_range_add term i (s.B-(i+j)+1)
   rw[show i+(s.B-(i+j)+1)=s.B-j+1 by omega] at hs
   have hzero:(∑n∈Finset.range i,term n)=0:=by
    refine Finset.sum_eq_zero fun n hn=> ?_
    simp[term,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn)]
   rw[hs,hzero,zero_add]
   rw[←Fin.sum_univ_eq_sum_range (fun n=>term (i+n)) (s.B-(i+j)+1)]
   unfold l5x
   refine Finset.sum_congr rfl fun n _=> ?_
   have hi:i+j-j=i:=by omega
   simp only[term,l5b,hi,Nat.add_sub_cancel_left]
 · rw[l53 s _ i j h]
   by_cases hj:j≤ s.B∧j≤ s.J
   · rw[l3x α z P i j (s.B-j+1) hN]
     refine Finset.sum_eq_zero fun n hn=> ?_
     have hn':=Finset.mem_range.mp hn
     simp[Nat.choose_eq_zero_of_lt (show n< i by omega)]
   · have hrow:P.coeff j=0:=by
      exact Polynomial.ext fun n=>(l7A hP (by omega)).trans
       (Polynomial.coeff_zero n).symm
     rw[l3y,hrow,map_zero,Polynomial.coeff_zero]
end
end l2J
end
section
namespace l2L
noncomputable section
open K1 a6C dZW kbE Polynomial
open scoped BigOperators Polynomial
private abbrev Row:=ℕ×ℕ×ℕ×Exponent
private def auL{R:Type} [CommRing R](Q:l2Y R)(G:(Polynomial (Seed R)))
  (r:Row):R:=
 ((((Q.coeff r.1).coeff r.2.1) %ₘ G).coeff r.2.2.1).coeff r.2.2.2
private def l6L(Q:l2Y Parameter)(G:(Polynomial (Seed Parameter))):
  Finset Row:=
 Q.support.biUnion fun j=>(Q.coeff j).support.biUnion fun i=>
  let p:=(Q.coeff j).coeff i %ₘ G
  p.support.biUnion fun a=>(p.coeff a).support.image fun e=>(j,i,a,e)
private theorem l5O(Q:l2Y Parameter)(G:(Polynomial (Seed Parameter)))
  (r:Row)(hr:auL Q G r≠0):r∈l6L Q G:=by
 obtain⟨j,i,a,e⟩:=r
 refine Finset.mem_biUnion.mpr ⟨j,Polynomial.mem_support_iff.mpr ?_, ?_⟩
 · intro h
   exact hr (by simp[auL,h])
 refine Finset.mem_biUnion.mpr ⟨i,Polynomial.mem_support_iff.mpr ?_, ?_⟩
 · intro h
   exact hr (by simp[auL,h])
 refine Finset.mem_biUnion.mpr ⟨a,Polynomial.mem_support_iff.mpr ?_, ?_⟩
 · intro h
   exact hr (by simp[auL,h])
 exact Finset.mem_image.mpr ⟨e,MvPolynomial.mem_support_iff.mpr hr,rfl⟩
private theorem l6D{F:Type} [Field F](point:Parameter →+* F)
  (Q:l2Y Parameter){G:(Polynomial (Seed Parameter))}(hG:G.Monic)(r:Row):
  auL (l5C point Q) (G.map (MvPolynomial.map point)) r =
   point (auL Q G r):=by
 simp only[auL,l5C,coe_mapRingHom,Polynomial.coeff_map,
  ←map_modByMonic (MvPolynomial.map point) hG,MvPolynomial.coeff_map]
private def l6C{F:Type} [Field F](G:(Polynomial (Seed F)))
  (r:Row):l2Y F →ₗ[F] F:=
 (MvPolynomial.lcoeff F r.2.2.2).comp <|
  ((Polynomial.lcoeff (Seed F) r.2.2.1).restrictScalars F).comp <|
  ((Polynomial.modByMonicHom G).restrictScalars F).comp <|
  ((Polynomial.lcoeff (Polynomial (Seed F)) r.2.1).restrictScalars F).comp <|
  (Polynomial.lcoeff (Polynomial ((Polynomial (Seed F)))) r.1).restrictScalars F
private theorem l6E{F ι:Type} [Field F][Fintype ι]
  (Q:ι→l2Y F)(v:ι→F)(G:(Polynomial (Seed F)))(r:Row):
  auL (∑k,v k•Q k) G r= ∑k,v k*auL (Q k) G r:=by
 change l6C G r (∑k,v k•Q k)= ∑k,v k•l6C G r (Q k)
 simp only[map_sum,map_smul]
private theorem l38{F:Type} [Field F](Q:l2Y F)
  {G:(Polynomial (Seed F))}(hG:G.Monic):
  (l5f (G.map (algebraMap (Seed F) (kbN F))):l2z (kbN F)) ∣
   lTu (algebraMap (Seed F) (kbN F)) Q↔
   ∀r,auL Q G r=0:=by
 let f:=algebraMap (Seed F) (kbN F)
 have h:(l5f (G.map f):l2z (kbN F))∣lTu f Q↔
   ∀j i,(Q.coeff j).coeff i %ₘ G=0:=by
  simp only[l5f,RingHom.comp_apply,C_dvd_iff_dvd_coeff,
   lTu,coe_mapRingHom,Polynomial.coeff_map]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro i
  rw[←modByMonic_eq_zero_iff_dvd (hG.map f), ←map_modByMonic f hG,
   Polynomial.map_eq_zero_iff (IsFractionRing.injective (Seed F) (kbN F))]
 rw[h]
 constructor
 · intro hz r
   simp[auL,hz]
 · intro hz j i
   apply Polynomial.ext
   intro a
   rw[Polynomial.coeff_zero]
   apply MvPolynomial.ext
   intro e
   simp only[AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
   exact hz (j,i,a,e)
private theorem l5M{ι:Type} [Fintype ι]
  (Q:ι→l2Y Parameter)(G:(Polynomial (Seed Parameter)))(hG:G.Monic):
  ∃n:ℕ, ∃M:Matrix (Fin n) ι Parameter,
   ∀(F:Type) [Field F] (point:Parameter →+* F) (v:ι→F),
    (M.map point).mulVec v=0↔
     (l5f (G.map (a8K point)):l2z (kbN F)) ∣
      ∑k,v k•lTu (a8K point) (Q k):=by
 classical
 let rows:=Finset.univ.biUnion fun k=>l6L (Q k) G
 let e:Fin rows.card ≃ ↥rows:=(Fintype.equivFinOfCardEq (Fintype.card_coe rows)).symm
 let M:Matrix (Fin rows.card) ι Parameter:=fun r k=>auL (Q k) G (e r).val
 refine⟨rows.card,M, ?_⟩
 intro F _ point v
 let inc:=algebraMap (Seed F) (kbN F)
 let incAlg:l2Y F →ₐ[F] l2z (kbN F):=
  mapAlgHom (mapAlgHom (mapAlgHom (IsScalarTower.toAlgHom F (Seed F) (kbN F))))
 let G':=G.map (MvPolynomial.map point)
 let Q':ι→l2Y F:=fun k=>l5C point (Q k)
 let q:= ∑k,v k•Q' k
 have hcomp (k:ι):incAlg (Q' k)=lTu (a8K point) (Q k):=by
  change lTu inc (lTu (MvPolynomial.map point) (Q k))=_
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro i
  apply Polynomial.ext
  intro a
  simp only[lTu,coe_mapRingHom,Polynomial.coeff_map,a8K,inc,RingHom.comp_apply]
 have hq:lTu inc q= ∑k,v k•lTu (a8K point) (Q k):=by
  change incAlg (∑k,v k•Q' k)=_
  simp only[map_sum,map_smul,hcomp]
 rw[←hq, ←Polynomial.map_map (MvPolynomial.map point) inc,l38 q (hG.map _)]
 have hread (r:Row):auL q G' r= ∑k,v k*point (auL (Q k) G r):=by
  rw[l6E]
  simp only[Q',G',l6D point _ hG]
 have heval (r:Fin rows.card):((M.map point).mulVec v) r=auL q G' (e r).val:=by
  rw[hread]
  change ∑k,point (auL (Q k) G (e r).val)*v k=_
  simp only[mul_comm]
 change (M.map point).mulVec v=0↔ ∀r,auL q G' r=0
 constructor
 · intro hv r
   by_cases hr:r∈rows
   · have he:=congrFun hv (e.symm ⟨r,hr⟩)
     rw[heval] at he
     simpa only[Equiv.apply_symm_apply,Pi.zero_apply] using he
   · rw[hread]
     apply Finset.sum_eq_zero
     intro k _
     have hz:auL (Q k) G r=0:=by
      by_contra hn
      exact hr (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,l5O _ _ _ hn⟩)
     rw[hz,map_zero,mul_zero]
 · intro hv
   funext r
   exact(heval r).trans (hv (e r).val)
theorem proof:kbE.c4:=by
 classical
 intro h D Crt E s ι _ P hP
 let G:=(E.H.map (MvPolynomial.C (σ:=Fin 2)))^(s.B+s.J)
 obtain⟨n,M,hM⟩:=l5M (fun k=>asp s E.H E.num E.den (P k)) G
  ((E.monic.map _).pow _)
 have fibre {F:Type} [Field F] (point:Parameter →+* F)
   (hd:MvPolynomial.map point E.den≠0)(v:ι→F):
   (M.map point).mulVec v=0↔
    l2P s (E.H.map point) (liftAt point E.num E.den)
     (Fintype.linearCombination F (fun k=>l5C (point.comp (Polynomial.C (R:=L))) (P k)) v):=by
  let f:=kbE.forward (E.H.map point) (liftAt point E.num E.den)
  let d:=l6M (a8K point E.den)
  have hu:IsUnit d:=by
   have hn:a8K point E.den≠0:=by
    intro hzero
    exact hd (IsFractionRing.injective (Seed F) (kbN F) (hzero.trans (map_zero _).symm))
   exact(isUnit_iff_ne_zero.mpr hn).map (l5f.comp Polynomial.C)
  rw[hM F point v]
  simp only[l3D point s E.H E.num E.den hd _ (hP _)]
  have hsum:(∑k,v k•(d^s.B*f (l5C (point.comp (Polynomial.C (R:=L))) (P k)))) =
    d^s.B*f (Fintype.linearCombination F
     (fun k=>l5C (point.comp (Polynomial.C (R:=L))) (P k)) v):=by
   simp only[Fintype.linearCombination_apply,map_sum,map_smul,Finset.mul_sum,
    mul_smul_comm]
  have hG:G.map (a8K point) =
    ((E.H.map point).map (algebraMap F (kbN F)))^(s.B+s.J):=by
   simp only[G,Polynomial.map_pow,l5D]
  rw[hsum,(hu.pow s.B).dvd_mul_left,hG]
  rfl
 refine⟨n,M, ?_,fibre genericPoint E.l4Z⟩
 intro v
 have hpoint:kgn.comp (Polynomial.C (R:=L))=RingHom.id L:=by
  ext a
  simp[kgn]
 have hmap (Q:Source):l5C (RingHom.id L) Q=Q:=by
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro i
  apply Polynomial.ext
  intro a
  simp only[l5C,coe_mapRingHom,Polynomial.coeff_map,MvPolynomial.map_id]
 simpa only[E.l7C,E.kgm,hpoint,hmap] using fibre kgn E.kgl v
end
end l2L
end
section
namespace l2K
noncomputable section
open a6C dZW kbE l2I Polynomial
open scoped BigOperators Polynomial
private def anp{R:Type} [CommSemiring R](a:(Polynomial R))(i k:ℕ):l2z R:=
 l5f a*(C (Polynomial.X (R:=(Polynomial R))))^i*Polynomial.X^k
private theorem l55{R:Type} [CommSemiring R](s:Shape)
  (f:(q:Grade s)→l2y s q.val→(Polynomial R)):
  l52 s f= ∑q:Grade s, ∑j:l2y s q.val,
   anp (f q j) (q.val-j.val) j.val:=by
 simp only[l52,anp,l5f,RingHom.comp_apply,map_mul,map_pow]
private theorem l8m{R:Type} [CommSemiring R](a:(Polynomial R))(i j:ℕ):
  l8j (anp a i j)= ∑k∈Finset.range (j+1),
   anp (a*C (j.choose k:R)*Polynomial.X^(i+k)) (i+(j-k)) k:=by
 simp only[anp,map_mul,map_pow,l8j,l7O,
  l7R,l7S]
 rw[add_pow,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro k _
 simp only[mul_pow,pow_add,map_natCast]
 ac_rfl
private theorem l7T{M:Type*} [AddCommMonoid M]{s:Shape}{q:ℕ}
  (j:l2y s q)(g:ℕ→M):
  (∑k∈Finset.range (j.val+1),g k) =
   ∑k:l2y s q,if k.val≤j.val then g k.val else 0:=by
 rw[Fin.sum_univ_eq_sum_range (fun k=>if k≤j.val then g k else 0)]
 calc
  _= ∑k∈Finset.range (j.val+1),(if k≤j.val then g k else 0):=by
   apply Finset.sum_congr rfl
   intro k hk
   rw[ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  _=_:=by
   refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt)) ?_
   intro k _ hk
   exact ite_eq_right (fun h=>hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
private theorem l8k{E:Type} [Field E](s:Shape)(q:ℕ)
  (f:l2y s q→(Polynomial E))(j:l2y s q):
  l8j (anp (f j) (q-j.val) j.val) =
   ∑k:l2y s q,if k.val≤j.val then
    anp (f j*C (j.val.choose k.val:E)*Polynomial.X^(q-j.val+k.val))
     (q-k.val) k.val else 0:=by
 rw[l8m,l7T j]
 apply Finset.sum_congr rfl
 intro k _
 by_cases h:k.val≤j.val
 · have hj:j.val≤q:=(Nat.le_of_lt_succ j.isLt).trans (min_le_left _ _)
   simp only[ite_eq_left h,show q-j.val+(j.val-k.val)=q-k.val by omega]
 · simp only[ite_eq_right h]
private theorem l8l{E:Type} [Field E](s:Shape)
  (f:(q:Grade s)→l2y s q.val→(Polynomial E)):
  l8j (l52 s f)=l52 s (fun q k=>l8g s q.val (f q) k):=by
 simp only[l55,map_sum]
 apply Finset.sum_congr rfl
 intro q _
 simp_rw [l8k s q.val (f q)]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro k _
 simp only[l8g,anp,map_sum,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro j _
 split_ifs<;>simp
theorem proof:l2I.c2:=by
 intro F _ s f h
 rw[l8l,l55]
 apply Finset.dvd_sum
 intro q _
 apply Finset.dvd_sum
 intro k _
 unfold anp
 have hc:(l5f (Polynomial.X^(s.B+s.J)):l2z (kbN F)) ∣
   l5f (l8g s q.val (f q) k):=
  _root_.map_dvd l5f (h q k)
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _
end
end l2K
end
section
namespace l2E
noncomputable section
open K1 a6C dZW Polynomial
open scoped Polynomial
private abbrev l2t:=FractionRing Seeds
private abbrev l2u:=Polynomial (Polynomial l2t)
def l37{A B:Type*} [Semiring A][Semiring B](f:A →+* B):
  Polynomial (Polynomial A) →+* Polynomial (Polynomial B):=
 mapRingHom (mapRingHom f)
theorem l5J{A B C':Type*} [CommSemiring A][CommSemiring B]
  [CommSemiring C'](f:A →+* B)(g:B →+* C')(y v:Polynomial (Polynomial B)):
  (l37 g).comp (substitute f y v) =
   substitute (g.comp f) (l37 g y) (l37 g v):=by
 apply Polynomial.ringHom_ext'
 · apply Polynomial.ringHom_ext
   · intro a
     simp[substitute,l37,l5f]
   · simp[substitute]
 · simp
theorem l7Q{A B C':Type*} [CommSemiring A][CommSemiring B]
  [CommSemiring C'](f:A →+* B)(g:B →+* C')(y v:Polynomial (Polynomial C')):
  (substitute g y v).comp (l37 f)=substitute (g.comp f) y v:=by
 apply Polynomial.ringHom_ext'
 · apply Polynomial.ringHom_ext
   · intro a
     simp[substitute,l37]
   · simp[substitute,l37]
 · simp[l37]
private def dYC:ftJ →+* Seeds:=
 MvPolynomial.map (algebraMap L FX)
private abbrev ξ:FX:=algebraMap (Polynomial L) FX (Polynomial.X:(Polynomial L))
def l3n:(Polynomial ftJ) →+* Seeds:=
 eval₂RingHom dYC (MvPolynomial.C ξ)
theorem l3u(P:Source):l3t P=l37 l3n P:=rfl
private def l5s:SeedField →+* l2t:=
 IsFractionRing.lift (g:=(algebraMap Seeds l2t).comp dYC)
  ((IsFractionRing.injective Seeds l2t).comp
   (MvPolynomial.map_injective (algebraMap L FX) (FaithfulSMul.algebraMap_injective L FX)))
def l39:(Polynomial SeedField) →+* FractionRing Seeds:=
 eval₂RingHom l5s (algebraMap FX l2t ξ)
theorem l4c:
  l39.comp l4Y.toRingHom=(algebraMap Seeds l2t).comp l3n:=by
 apply Polynomial.ringHom_ext
 · intro a
   change l39 ((C a).map (algebraMap ftJ SeedField)) =
    algebraMap Seeds l2t (l3n (C a))
   simp[l39,l3n,l5s]
 · change l39 ((Polynomial.X:(Polynomial ftJ)).map (algebraMap ftJ SeedField)) =
    algebraMap Seeds l2t (l3n Polynomial.X)
   simp only[Polynomial.map_X,l39,l3n,coe_eval₂RingHom,eval₂_X]
   rfl
theorem l4d:l39.comp (mapRingHom (algebraMap L SeedField)) =
  (algebraMap FX l2t).comp (algebraMap (Polynomial L) FX):=by
 apply Polynomial.ringHom_ext
 · intro a
   change l39 ((C a).map (algebraMap L SeedField)) =
    algebraMap FX l2t (algebraMap (Polynomial L) FX (C a))
   simp only[Polynomial.map_C,l39,coe_eval₂RingHom,eval₂_C]
   change l5s (algebraMap ftJ SeedField (MvPolynomial.C a))=_
   simp only[l5s,IsFractionRing.lift_algebraMap,RingHom.comp_apply,dYC,
    MvPolynomial.map_C]
   rfl
 · change l39 ((Polynomial.X:(Polynomial L)).map (algebraMap L SeedField)) =
    algebraMap FX l2t ξ
   simp[l39]
private theorem l4a{h}(D:dZ0 h):
  l39 (l6k D)=algebraMap FX l2t (algebraMap (Polynomial L) FX (kfk D)):=by
 exact RingHom.congr_fun l4d (kfk D)
theorem l4b{h}(D:dZ0 h):l39 (l6k D)≠0:=by
 rw[l4a]
 have hne:=((IsFractionRing.injective (Polynomial L) FX).ne ((D.monic 0).mul (D.monic 1)).ne_zero)
 exact(map_ne_zero (algebraMap FX l2t)).2 (by simpa only[kfk,map_zero] using hne)
def lDU{h}{D:dZ0 h}(Crt:dZR D):Jet →ₐ[FX] l2u where
 toRingHom:=substitute (algebraMap Seeds l2t)
  (l37 l39 (l6q D Crt)) (l37 l39 (l6x D Crt))
 commutes' x:=by
  change substitute _ _ _ (l5f (MvPolynomial.C x)) =
   l5f (algebraMap FX l2t x)
  simp[substitute,l5f]
  rfl
theorem l7G{h}{D:dZ0 h}(Crt:dZR D)(P:Source):
  lDU Crt (l3t P)=l37 l39 (forward Crt P):=by
 rw[l3u,l4K]
 change ((substitute _ _ _).comp (l37 l3n)) P =
   ((l37 l39).comp (substitute l4Y.toRingHom _ _)) P
 rw[l5J,l7Q,l4c]
private def l49{A B:Type*} [CommSemiring A][CommSemiring B]
  (f:A →+* B)(y:(Polynomial B)):(Polynomial A) →+* (Polynomial B):=
 eval₂RingHom (C.comp f) y
private theorem l5a{A B:Type*} [CommSemiring A][CommSemiring B]
  (f:A →+* B)(y:(Polynomial B))(p:(Polynomial A)):
  l49 f y p=(p.map f).comp y:=by
 change _=(p.map f).eval₂ C y
 rw[eval₂_map]
 rfl
private theorem l7N{A B:Type*} [CommSemiring A][CommSemiring B]
  (f:A →+* B)(y:(Polynomial B))(v:Polynomial (Polynomial B))(P:Polynomial (Polynomial A)):
  substitute f (C y) v P=(P.map (l49 f y)).comp v:=by
 change P.eval₂ (eval₂RingHom ((l5f (R:=B)).comp f) (C y)) v =
  (P.map (l49 f y)).eval₂ C v
 rw[eval₂_map]
 congr 1
 apply Polynomial.ringHom_ext<;>simp[l49,l5f]
theorem l21{A B:Type*} [CommRing A][CommRing B][IsDomain B]
  (f:A →+* B)(hf:Function.Injective f){a b:B}(ha:a≠0)
  (c:(Polynomial B)){P:Polynomial (Polynomial A)}(hP:P≠0):
  let Q:=substitute f (C (C a*Polynomial.X+C b)) (C (C a)*Polynomial.X+C c) P
  Q.natDegree=P.natDegree∧Q.leadingCoeff.natDegree=P.leadingCoeff.natDegree∧Q≠0:=by
 let y:(Polynomial B):=C a*Polynomial.X+C b
 let v:Polynomial (Polynomial B):=C (C a)*Polynomial.X+C c
 let ev:=l49 f y
 have ev_degree (p:(Polynomial A)):(ev p).natDegree=p.natDegree:=by
  rw[l5a,natDegree_comp,natDegree_linear ha,mul_one,natDegree_map_eq_of_injective hf]
 have ev_inj:Function.Injective ev:=by
  apply(injective_iff_map_eq_zero ev).mpr
  intro p hp
  by_contra hn
  have hel:(p.map f).leadingCoeff≠0:=by
   apply leadingCoeff_ne_zero.mpr
   intro hz
   apply hn
   exact map_injective f hf (by simpa only[Polynomial.map_zero] using hz)
  have he:=leadingCoeff_comp (p:=p.map f) (q:=y) (by rw[show y.natDegree=1 from natDegree_linear ha];decide)
  rw[show(p.map f).comp y=ev p from (l5a f y p).symm,hp,
   leadingCoeff_zero,leadingCoeff_linear ha] at he
  exact(mul_ne_zero hel (pow_ne_zero _ ha)) he.symm
 have ha':(C a:(Polynomial B))≠0:=C_ne_zero.mpr ha
 have hv:v.natDegree=1:=natDegree_linear ha'
 have hlead:((P.map ev).comp v).leadingCoeff=ev P.leadingCoeff*C (a^P.natDegree):=by
  rw[leadingCoeff_comp (by rw[hv];decide),leadingCoeff_linear ha',
   leadingCoeff_map_of_injective ev_inj,natDegree_map_eq_of_injective ev_inj,map_pow]
 change (substitute f (C y) v P).natDegree=_ ∧
  (substitute f (C y) v P).leadingCoeff.natDegree=_∧substitute f (C y) v P≠0
 rw[l7N,natDegree_comp,hv,mul_one,natDegree_map_eq_of_injective ev_inj,
  hlead,natDegree_mul_C (pow_ne_zero _ ha),ev_degree]
 refine⟨rfl,rfl,leadingCoeff_ne_zero.mp ?_⟩
 rw[hlead]
 apply mul_ne_zero _ (C_ne_zero.mpr (pow_ne_zero _ ha))
 simpa only[map_zero] using ev_inj.ne (leadingCoeff_ne_zero.mpr hP)
theorem l7H{h}{D:dZ0 h}(Crt:dZR D){P:Jet}
  (hP:P≠0):
  (lDU Crt P).natDegree=P.natDegree ∧
  (lDU Crt P).leadingCoeff.natDegree=P.leadingCoeff.natDegree∧lDU Crt P≠0:=by
 let a:=l39 (l6k D)
 let b:=l39 (l3Y Crt)
 let c:(Polynomial l2t):=C (l39 (l6k D).derivative)*Polynomial.X +
  C (l39 (l3Y Crt).derivative)
 have heY:l37 l39 (l6q D Crt)=C (C a*Polynomial.X+C b):=by
  simp[l6q,l5f,l37,a,b]
 have heV:l37 l39 (l6x D Crt)=C (C a)*Polynomial.X+C c:=by
  simp[l6x,l5f,l37,a,c,map_add,map_mul,add_assoc]
 change (substitute _ _ _ P).natDegree=_∧(substitute _ _ _ P).leadingCoeff.natDegree=_ ∧
  substitute _ _ _ P≠0
 rw[heY,heV]
 exact l21 _ (IsFractionRing.injective Seeds l2t) (l4b D) c hP
def l6r{h}{D:dZ0 h}(Crt:dZR D)(j i:ℕ):Jet →ₗ[FX] l2t where
 toFun P:=((lDU Crt P).coeff j).coeff i
 map_add' P Q:=by simp
 map_smul' b P:=by simp[Polynomial.coeff_smul]
end
end l2E
end
section
namespace l2H
open a6C kbE Polynomial
open scoped BigOperators Polynomial
theorem l3H{E:Type} [Field E](s:Shape)(q:ℕ)
  (f:l2y s q→(Polynomial E))(k:l2y s q)(l:ℕ):
  (l8g s q f k).coeff l =
   ∑j:l2y s q,
    if k.val≤j.val∧q-j.val+k.val≤l then
     (j.val.choose k.val:E)*(f j).coeff (l-(q-j.val+k.val))
    else 0:=by
 rw[l8g,finsetSum_coeff]
 apply Finset.sum_congr rfl
 intro j _
 by_cases hj:k.val≤j.val
 · rw[ite_eq_left hj,coeff_mul_X_pow',coeff_mul_C]
   by_cases hl:q-j.val+k.val≤l
   · simp only[hj,hl,and_self,ite_true,mul_comm]
   · simp[hj,hl]
 · simp[hj]
end l2H
end
section
namespace kbF
noncomputable section
open K1 a6C dZW kbE Polynomial
open scoped BigOperators Polynomial
private abbrev G:=kbC
private abbrev F:=kbN G
private abbrev g:Parameter →+* G:=kbE.genericPoint
private abbrev inc:G →+* F:=algebraMap G F
theorem kdz{d:Seed Parameter}(hd:kgo d≠0):
  MvPolynomial.map g d≠0:=
 fun hz=>hd (by
  rw[(MvPolynomial.map_injective g fyV)
   (hz.trans (map_zero (MvPolynomial.map g)).symm),map_zero])
theorem kdx{h:ℕ}{D:dZ0 h}{Crt:dZR D}
  (B:∀i,kbA D Crt i)(i:Fin 2)(α:G)
  (hr:(kdv D i).eval α=0)(hb:((D.constant i).map kcC).eval α≠0):
  (∑j,liftAt g (B j).num (B j).den).eval (inc α) =
   residue i (-((D.offset i).map kcC).eval α)
    (((D.constant i).map kcC).eval α) (((D.slope i).map kcC).eval α):=by
 let ev:=eval₂RingHom (kfU g) (inc α)
 let z:=algebraMap (Seed G) F (MvPolynomial.X i)
 let b:=((D.constant i).map kcC).eval α
 let c:=((D.slope i).map kcC).eval α
 let a:=((D.offset i).map kcC).eval α
 have hcomp:(kfU g).comp MvPolynomial.C=inc.comp g:=by
  apply RingHom.ext
  intro x
  simp only[RingHom.comp_apply,kfU,MvPolynomial.map_C]
  rw[IsScalarTower.algebraMap_apply G (Seed G) F,MvPolynomial.algebraMap_eq]
 have hparam (P:(Polynomial Parameter)):
   ev (P.map MvPolynomial.C)=inc ((P.map g).eval α):=by
  change (P.map MvPolynomial.C).eval₂ (kfU g) (inc α)=_
  rw[←eval_map,map_map,hcomp, ←map_map,eval_map_apply]
 have hL (P:(Polynomial L)):ev (P.map l3Q)=inc ((P.map kcC).eval α):=by
  rw[l3Q, ←map_map,hparam,map_map]
 have hC (x:Seed Parameter):ev (C x)=kfU g x:=eval₂_C _ _
 have hX:ev (C (MvPolynomial.X i))=z:=by rw[hC];simp[kfU,z]
 have hA:ev (l4F D i)=inc b+z*inc c:=by
  rw[l4F,map_add,map_mul,hL,hL]
  exact congrArg (fun x=>inc b+x*inc c) hX
 have hQ:ev (l4H D i)=z*inc a:=by
  rw[l4H,map_mul,hL]
  exact congrArg (fun x=>x*inc a) hX
 have hne:inc b+z*inc c≠0:=by
  have hf:(MvPolynomial.C b+MvPolynomial.X i*MvPolynomial.C c:Seed G)≠0:=by
   intro he
   have hv:=congrArg (MvPolynomial.eval (fun _:Fin 2=>(0:G))) he
   exact hb (by simpa[b] using hv)
  have he:algebraMap (Seed G) F (MvPolynomial.C b+MvPolynomial.X i*MvPolynomial.C c)≠0:=
   fun hz=>hf ((IsFractionRing.injective (Seed G) F)
    (hz.trans (map_zero (algebraMap (Seed G) F)).symm))
  have hinc (x:G):algebraMap (Seed G) F (MvPolynomial.C x)=inc x:=
   (IsScalarTower.algebraMap_apply G (Seed G) F x).symm
  simpa only[map_add,map_mul,z,hinc] using he
 have hzero:ev (l4G D i)=0:=by rw[l4G,hparam,hr,map_zero]
 have hnot:ev (B (ke9 i)).num=0:=by
  have he:=map_dvd ev (B (ke9 i)).l50
  rw[other_invol,hzero,zero_dvd_iff] at he
  exact he
 have hval (j:Fin 2):(liftAt g (B j).num (B j).den).eval (inc α) =
   (kfU g (B j).den)⁻¹*ev (B j).num:=by
  rw[liftAt,smul_eq_C_mul,eval_mul,eval_C,eval_map]
  rfl
 have he:=map_dvd ev (B i).congruence
 rw[hzero,zero_dvd_iff,map_add,map_mul,map_mul,hA,hQ,hC] at he
 have hd:=kfV g (kdz (B i).kgl)
 rw[kgz _ i,eval_add,hval,hval,hnot,mul_zero,add_zero]
 unfold residue
 change _=inc (-a)*z/(inc b+inc c*z)
 rw[mul_comm (inc c) z,map_neg]
 apply(eq_div_iff hne).mpr
 calc
  _=(kfU g (B i).den)⁻¹*((inc b+z*inc c)*ev (B i).num):=by ring
  _= -inc a*z:=by
   rw[eq_neg_of_add_eq_zero_left he,mul_neg, ←mul_assoc,inv_mul_cancel₀ hd,one_mul]
   ring
end
end kbF
end
end
end
