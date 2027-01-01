import ProximityPrize.SubmissionLower.Arc029
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000
noncomputable section
namespace Aster71.RegularMotion
open Polynomial
variable{K Φ:Type} [Field K][Field Φ][Algebra K Φ]
variable{z x y:Φ}{D:Derivation ℤ Φ Φ}
local notation "ι" => algebraMap K Φ
/-- Over a chart containing the invariant parameter, a reduced presentation of y
also has its inverse denominator on the chart. -/
theorem regular_at(B:Subring Φ)(hz:Transcendental K z)(hz':z∈B)(hd:D z=0)
  (hK:∀a:K,ι a∈B)(hdK:∀a:K,D (ι a)∈B)
  (hy:y∈IntermediateField.adjoin K {z})(hB:y∈B):D y∈B:=by
 have hp (f:K[X]):aeval z f∈B∧D (aeval z f)∈B:=by
  induction f using Polynomial.induction_on' with
  | add f g hf hg=>
   rw[map_add,map_add]
   exact⟨add_mem hf.1 hg.1,add_mem hf.2 hg.2⟩
  | monomial n a=>
   rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
   refine⟨mul_mem (hK a) (pow_mem hz' n),?_⟩
   rw[D.leibniz,D.leibniz_pow,hd,smul_zero,smul_zero,smul_zero,zero_add,smul_eq_mul]
   exact mul_mem (pow_mem hz' n) (hdK a)
 obtain⟨R,hR⟩:=Plane.transfer_rat hz
 obtain⟨r,s,he⟩:=(IntermediateField.mem_adjoin_simple_iff K y).mp hy
 let f:=aeval (RatFunc.X:RatFunc K) r/aeval (RatFunc.X:RatFunc K) s
 have hf:R f=y:=by
  rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have h₁:aeval z f.denom≠0:=
  (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr f.denom_ne_zero
 have h₂:y=aeval z f.num/aeval z f.denom:=by
  rw[←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
  simpa only[RatFunc.aeval_X_left_eq_algebraMap,RatFunc.num_div_denom] using hf.symm
 have h₃:(aeval z f.denom)⁻¹∈B:=by
  obtain⟨u,v,huv⟩:=f.isCoprime_num_denom
  have hc:=congrArg (aeval z (R:=K)) huv
  rw[map_add,map_mul,map_mul,map_one,←(eq_div_iff h₁).mp h₂,←mul_assoc,←add_mul] at hc
  rw[inv_eq_of_mul_eq_one_left hc]
  exact add_mem (mul_mem (hp u).1 hB) (hp v).1
 rw[h₂,div_eq_mul_inv,D.leibniz,D.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul]
 exact add_mem (mul_mem (hp _).1 (mul_mem (neg_mem (pow_mem h₃ 2)) (hp _).2))
  (mul_mem h₃ (hp _).2)
theorem regular_valuation(B:ValuationSubring Φ)(hz:Transcendental K z)(hd:D z=0)
  (hK:∀a:K,ι a∈B)(hdK:∀a:K,D (ι a)∈B)
  (hy:y∈IntermediateField.adjoin K {z})(hB:y∈B):D y∈B:=by
 rcases B.mem_or_inv_mem z with h|h
 · exact regular_at B.toSubring hz h hd hK hdK hy hB
 have ht:Transcendental K z⁻¹:=fun hx=>hz (IsAlgebraic.inv_iff.mp hx)
 have he:IntermediateField.adjoin K {z}≤IntermediateField.adjoin K {z⁻¹}:=by
  apply IntermediateField.adjoin_simple_le_iff.mpr
  simpa only[inv_inv] using (IntermediateField.adjoin K {z⁻¹}).inv_mem
   (IntermediateField.subset_adjoin K _ (Set.mem_singleton z⁻¹))
 exact regular_at B.toSubring ht h (by rw[D.leibniz_inv,hd,smul_zero]) hK hdK (he hy) hB
theorem integral_from_places{R:Type} [CommRing R][Algebra R Φ]{w:Φ}
  (h:∀B:ValuationSubring Φ,(∀a,algebraMap R Φ a∈B)→w∈B):
  IsIntegral R w:=by
 let S:=(integralClosure R Φ).toSubring
 haveI:IsIntegrallyClosedIn S Φ:=inferInstanceAs (IsIntegrallyClosedIn (integralClosure R Φ) Φ)
 change w∈S
 rw[Subring.eq_iInf_of_isIntegrallyClosedIn (R:=S),Subring.mem_iInf]
 intro B
 exact h B.1 (fun a=>B.2 (show algebraMap R Φ a∈S from isIntegral_algebraMap))
/-- The derivative of an element integral over the affine line stays integral when the
coefficient field moves polynomially on that line and the parameter is constant. -/
theorem derivative_integral{R:Type} [CommRing R][Algebra R Φ]
  (hz:Transcendental K z)(hd:D z=0)
  (hK:∀a:K,IsIntegral R (ι a))(hdK:∀a:K,IsIntegral R (D (ι a)))
  (hy:y∈IntermediateField.adjoin K {z})(hB:IsIntegral R y):
  IsIntegral R (D y):=by
 apply integral_from_places
 intro V hV
 have hmem {a:Φ} (ha:IsIntegral R a):a∈V:=by
  let j:R →+* V:=(algebraMap R Φ).codRestrict V hV
  letI:Algebra R V:=j.toAlgebra
  haveI:IsScalarTower R V Φ:=IsScalarTower.of_algebraMap_eq fun _=>rfl
  exact Subring.isIntegrallyClosedIn_iff.mp
   (inferInstance:IsIntegrallyClosedIn V Φ) (ha.tower_top (A:=V))
 exact regular_valuation V hz hd (fun a=>hmem (hK a)) (fun a=>hmem (hdK a)) hy (hmem hB)
theorem squared_divisibility(hz:Transcendental K z)(hd:D z=0)
  (hx:Transcendental K x)(hD:∀a:K,D (ι a)∈Algebra.adjoin K {x})
  (hy:y∈IntermediateField.adjoin K {z})(hny:y≠0)
  {A B C Δ:K[X]}(he:y^2=aeval x Δ)
  (hu:aeval x A=y*(aeval x B*D y+aeval x C)):
  Δ∣A^2:=by
 letI:Algebra K[X] Φ:=(aeval x (R:=K)).toRingHom.toAlgebra
 have int (p:K[X]):IsIntegral K[X] (aeval x p):=
  isIntegral_algebraMap (R:=K[X]) (A:=Φ) (x:=p)
 have hc:IsIntegral K[X] y:=IsIntegral.of_pow (n:=2) Dp (by rw[he];exact int Δ)
 have hw:IsIntegral K[X] (D y):=by
  refine derivative_integral hz hd (fun a=> ?_) (fun a=> ?_) hy hc
  · simpa only[aeval_C] using int (Polynomial.C a)
  have h:=hD a
  rw[Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain⟨p,hp⟩:=h
  exact hp ▸ int p
 let F:Φ:=(aeval x B*D y+aeval x C)^2
 have hf:IsIntegral K[X] F:=(((int B).mul hw).add (int C)).pow 2
 have heq:aeval x (A^2)=aeval x Δ*F:=by rw[map_pow,hu,mul_pow,he]
 obtain⟨j,hj⟩:=Plane.transfer_rat hx
 letI:Algebra (RatFunc K) Φ:=j.toRingHom.toAlgebra
 have hmap (p:K[X]):j (algebraMap K[X] (RatFunc K) p)=aeval x p:=by
  rw[←RatFunc.aeval_X_left_eq_algebraMap,←hj,aeval_algHom_apply]
 haveI:IsScalarTower K[X] (RatFunc K) Φ:=
  IsScalarTower.of_algebraMap_eq fun p=>(hmap p).symm
 let e:=algebraMap K[X] (RatFunc K) (A^2)/algebraMap K[X] (RatFunc K) Δ
 have he':j e=F:=by
  unfold e
  rw[map_div₀,hmap,hmap,heq,mul_div_cancel_left₀]
  exact he ▸ pow_ne_zero 2 hny
 have hi:IsIntegral K[X] e:=by
  apply IsIntegral.tower_bot (B:=Φ) (A:=RatFunc K) j.injective
  change IsIntegral K[X] (j e)
  rwa[he']
 obtain⟨q,hq⟩:=IsIntegrallyClosed.isIntegral_iff.mp hi
 refine⟨q,(transcendental_iff_injective.mp hx) ?_⟩
 rw[map_mul,heq,←he',←hq,hmap]
end Aster71.RegularMotion
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ B₁ C₁ Δ W:MvPolynomial Coord E}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem Flow.generated(hf:Flow φ d₀ D₀)(hφ:Fractions φ.toRingHom)
  (hz:D₀ z=0)(hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})(y:Φ):
  y∈IntermediateField.adjoin (base φ 2) {z}:=by
 let L:=IntermediateField.adjoin (base φ 2) ({z}:Set Φ)
 have hc:floorRing φ≤L.toSubalgebra:=Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs)
 have hr:D₀ (axis φ 2)∈L:=by
  refine IntermediateField.adjoin_induction (F:=base φ 2)
   (motive:=fun x _=>D₀ x∈L) ?_ (fun e=>hc (hf.polynomial e)) ?_ ?_ ?_ hs
  · rintro _ rfl;rw[hz];exact zero_mem _
  · intro a b _ _ ha hb;rw[map_add];exact add_mem ha hb
  · intro a ha hu;rw[D₀.leibniz_inv,smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem ha) _)) hu
  intro a b ha hb hu hv
  rw[D₀.leibniz,smul_eq_mul,smul_eq_mul]
  exact add_mem (mul_mem ha hv) (mul_mem hb hu)
 have ht (i:Coord):axis φ i∈L:=by
  by_cases h:i=3
  · subst i;rw[hf.next 2 Dp] at hr;exact hr
  exact hc (floor_axis φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈L:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact hc (floor_active φ (kept_iff.mp (WeightCap.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (ht i)
 obtain⟨P,Q,hq,he⟩:=hφ y
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
theorem low_injective(hp:Banner.principal φ H)(hH:φ (pderiv 3 H)≠0)
  (hP:active P 2)(hQ:active Q 2)(he:φ P=φ Q):P=Q:=by
 have hh:H∣P-Q:=(hp _).mp (by rw[map_sub,he,sub_self])
 have hd:H.degreeOf 3≠0:=degree_if_partial (fun h=>hH (by rw[h,map_zero]))
 obtain⟨F,hF⟩:=hh
 by_contra ht
 have hn:H*F≠0:=by rw[←hF];exact sub_ne_zero.mpr ht
 have h:=(degreeOf_sub_le 3 P Q)
 rw[Graph.last_free hP,Graph.last_free hQ,hF,
  degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
 omega
theorem Flow.clear_square(hf:Flow φ d₀ D₀)
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pderiv 3 H)≠0)
  (hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hg:φ G≠0)(hΔ:active Δ 2)(hu:active W 2)
  (hb:φ B₁∈floorRing φ)(hc:φ C₁∈floorRing φ)
  (he:φ G^2=φ Δ)
  (hw:φ W=φ G*(φ B₁*D₀ (φ G)+φ C₁)):
  ∃Q:MvPolynomial Coord E,active Q 1∧Q≠0∧Δ∣W^2*Q:=by
 have hx:Transcendental (base φ 2) (axis φ 2):=axis_trans (independent hp hH) 2
 have hq {x:Φ} (hu:x∈floorRing φ):
   ∃q:Polynomial (base φ 2),Polynomial.aeval (axis φ 2) q=x:=by
  rw[floorRing,Algebra.adjoin_singleton_eq_range_aeval] at hu
  exact hu
 obtain⟨q,hq₁⟩:=hq (floor_active φ hΔ)
 obtain⟨a,ha⟩:=hq (floor_active φ hu)
 obtain⟨b,hb⟩:=hq hb
 obtain⟨c,hc⟩:=hq hc
 obtain⟨e,he'⟩:=RegularMotion.squared_divisibility ht hz hx hf.polynomial
  (hf.generated hφ hz hs (φ G)) hg (he.trans hq₁.symm)
  (A:=a) (B:=b) (C:=c) (by rw[ha,hb,hc,hw])
 have hval:φ W^2=φ Δ*Polynomial.aeval (axis φ 2) e:=by
  rw[←ha,←hq₁,←map_pow,he',map_mul]
 have hfe:Polynomial.aeval (axis φ 2) e∈floorRing φ:=by
  rw[floorRing,Algebra.adjoin_singleton_eq_range_aeval];exact⟨_,rfl⟩
 obtain⟨P,Q,hp₀,hq₀,hn,hv⟩:=chart_floor hfe
 refine⟨Q,hq₀,fun h=>hn (by rw[h,map_zero]),P,?_⟩
 rw[sq]
 apply low_injective hp hH (mult_active (mult_active hu hu) (hq₀.weaken Dp))
  (mult_active hΔ hp₀)
 rw[map_mul,map_mul,map_mul,hv,←sq,hval,mul_assoc]
end Aster71.Plane
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem descended(ht:Transcendental K z)(hr:y∈IntermediateField.adjoin K {z})
  (a:K)(h:y^2=algebraMap K Φ a):∃c:K,y=algebraMap K Φ c:=by
 obtain⟨R,hR⟩:=transfer_rat ht
 obtain⟨r,s,he⟩:=(IntermediateField.mem_adjoin_simple_iff K y).mp hr
 let f:=Polynomial.aeval (RatFunc.X:RatFunc K) r/Polynomial.aeval (RatFunc.X:RatFunc K) s
 have hf:R f=y:=by
  rw[he,←hR,Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply,←map_div₀]
 have hsq:f^2=algebraMap K (RatFunc K) a:=by
  apply R.injective
  change R (f^2)=R _
  rw[map_pow,hf,h,R.commutes]
 have hc:∃c:K,f=RatFunc.C c:=by
  by_contra ht'
  apply RatFunc.transcendental_of_ne_C f ht'
  exact(IsIntegral.of_pow (n:=2) Dp
   (by rw[hsq];exact isIntegral_algebraMap)).isAlgebraic
 obtain⟨c,hc⟩:=hc
 exact⟨c,by rw[←hf,hc,←RatFunc.algebraMap_eq_C,R.commutes]⟩
theorem short_base(φ:MvPolynomial Coord E →ₐ[E] Φ)(hp:active P 1):φ P∈base φ 2:=by
 rw[as_sum P,map_sum]
 refine(base φ 2).sum_mem fun ν hν=> ?_
 rw[monomial_eq,Finsupp.prod,map_mul,map_prod]
 refine(base φ 2).mul_mem ((φ.commutes _).symm ▸ (base φ 2).algebraMap_mem _) ?_
 refine(base φ 2).prod_mem fun i hi=> ?_
 rw[map_pow]
 have hh:i≤1:=hp i ((mem_vars_iff_mem_support i).mpr ⟨ν,hν,hi⟩)
 exact pow_mem (base_axis (j:=i) φ ⟨by omega,by omega⟩) _
theorem low_shorten(hp:active P 2)(hd:P.degreeOf 2=0):active P 1:=by
 intro i hi
 have h:=hp i hi
 have hn:=mem_vars_iff_degreeOf_ne_zero.mp hi
 by_contra he
 have hh:i=2:=by omega
 exact hn (hh.symm ▸ hd)
theorem low_ne(hp:Banner.principal φ H)(hH:φ (pderiv 3 H)≠0)
  (hu:active P 2)(hn:P≠0):φ P≠0:=
 fun h=>hn (low_injective hp hH hu (kept_iff.mp WeightCap.zero) (by rw[h,map_zero]))
theorem quadratic_out(hp:Banner.principal φ H)(hd:H.degreeOf 3=2)
  (hg:G.degreeOf 3=1):φ G∉floorRing φ:=by
 intro hu
 obtain⟨P,Q,hp₀,hq₀,hn,hv⟩:=chart_floor hu
 have hq:Q≠0:=fun h=>hn (by rw[h,map_zero])
 have hg':G≠0:=by intro h;simp[h] at hg
 have hdg:(G*Q).degreeOf 3=1:=by
  rw[degreeOf_mul_eq hg' hq,hg,Graph.last_free (hq₀.weaken Dp)]
 have hgq:G*Q≠P:=by intro h;rw[h,Graph.last_free hp₀] at hdg;contradiction
 obtain⟨F,hF⟩:=(hp (G*Q-P)).mp (by rw[map_sub,map_mul,hv,sub_self])
 have hn':H*F≠0:=by rw[←hF];exact sub_ne_zero.mpr hgq
 have h:=degreeOf_sub_le 3 (G*Q) P
 rw[hdg,Graph.last_free hp₀,hF,degreeOf_mul_eq (left_ne_zero_of_mul hn')
  (right_ne_zero_of_mul hn'),hd] at h
 omega
theorem low_factor(hp:active (P*Q) 2)(hn:P*Q≠0):active P 2∧active Q 2:=by
 have hd:=Graph.last_free hp
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hd
 constructor<;>intro i hi <;>
  have h:=mem_vars_iff_degreeOf_ne_zero.mp hi <;>
  by_contra hb<;>have he:i=3:=by omega
 · rw[he] at h;omega
 · rw[he] at h;omega
theorem Flow.half(hf:Flow φ d₀ D₀)
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pderiv 3 H)≠0)
  (hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hg:φ G≠0)(hΔ:active (P*Q) 2)(hr:active W 1)(hw:W≠0)
  (he:φ G^2=φ (P*Q))(hc:φ G∉floorRing φ)
  (hd:P∣Q*W):P.degreeOf 2<Q.degreeOf 2:=by
 have hn:φ (P*Q)≠0:=he ▸ pow_ne_zero 2 hg
 have hn':P*Q≠0:=fun h=>hn (by rw[h,map_zero])
 obtain⟨hl,hr'⟩:=low_factor hΔ hn'
 have hnq:=right_ne_zero_of_mul hn'
 have hnp:=left_ne_zero_of_mul hn'
 have ha:=low_ne hp hH hl hnp
 have hb:=low_ne hp hH (hr.weaken Dp) hw
 obtain⟨F,hF⟩:=hd
 have hnf:P*F≠0:=by rw[←hF];exact mul_ne_zero hnq hw
 have hv:=mult_active hr' (hr.weaken (by decide:(1:Coord)≤2))
 rw[hF] at hv
 have hew:W.degreeOf 2=0:=by
  by_contra hn
  have:=hr 2 (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  contradiction
 have hu:=congrArg (degreeOf (2:Coord)) hF
 rw[degreeOf_mul_eq hnq hw,hew,degreeOf_mul_eq hnp (right_ne_zero_of_mul hnf)] at hu
 by_contra hle
 have hj:=low_shorten (low_factor hv hnf).2 (by omega)
 have hy:φ F/φ W∈base φ 2:=div_mem (short_base φ hj) (short_base φ hr)
 have h₀:(φ G/φ P)^2=φ F/φ W:=by
  rw[div_pow,he,map_mul,div_eq_div_iff (pow_ne_zero 2 ha) hb]
  have h₂:=congrArg φ hF
  rw[map_mul,map_mul] at h₂
  rw[mul_assoc,h₂];ring
 obtain⟨c,hc'⟩:=descended ht (hf.generated hφ hz hs (φ G/φ P)) ⟨_,hy⟩ h₀
 apply hc
 rw[(div_eq_iff ha).mp hc']
 exact mul_mem (floor_base c.property) (floor_active φ hl)
end Aster71.Plane
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem peel(P Q:MvPolynomial Coord E):
  ∃R S T,P=R*S∧Q=R*T∧IsRelPrime S T:=by
 letI:GCDMonoid (MvPolynomial Coord E):=UniqueFactorizationMonoid.toGCDMonoid _
 obtain⟨S,T,hp,hq,hg⟩:=extract_gcd P Q
 exact⟨_,S,T,hp,hq,fun d hd he=>isUnit_iff_dvd_one.mpr ((dvd_gcd hd he).trans hg.dvd)⟩
theorem divisible_velocity(ha:A₁≠0)(ha':A₁=A₀*A₂)(hb:B₁=A₀*B₂)
  (hrel:IsRelPrime A₂ B₂)(hΔ:P*(A₀*Q)=B₁^2-A₁*C₁)
  (hw:W₁*(A₀*Q)=A₁*L₁-B₁*F₁):
  Q∣L₁*B₁-F₁*C₁:=by
 rw[ha'] at ha
 have hn:=left_ne_zero_of_mul ha
 have hn':=right_ne_zero_of_mul ha
 have h:B₂*(W₁*B₁+F₁*P)=A₂*(L₁*P+W₁*C₁):=by
  apply mul_left_cancel₀ hn
  rw[←mul_assoc,←mul_assoc,←hb,←ha']
  linear_combination W₁*hΔ.symm+P*hw
 have hs:A₂∣W₁*B₁+F₁*P:=hrel.dvd_of_dvd_mul_left ⟨_,h⟩
 obtain⟨U,hU⟩:=hs
 refine⟨U,?_⟩
 rw[←ha'] at ha
 apply mul_left_cancel₀ ha
 calc
  _=(A₀*Q)*(W₁*B₁+F₁*P):=by linear_combination B₁*hw.symm-F₁*hΔ
  _=_:=by rw[hU,ha'];ring
theorem common_sheet(ha:A₁≠0)(hΔ:B₁^2-A₁*C₁≠0)
  (hc:B₁^2-A₁*C₁∣(A₁*L₁-B₁*F₁)^2*W):
  ∃R P Q U V:MvPolynomial Coord E,R∣A₁∧IsRelPrime P U ∧
   P*(R*Q)=B₁^2-A₁*C₁∧P∣R*Q*W ∧
   U*(R*Q)=A₁*L₁-B₁*F₁∧Q*V=L₁*B₁-F₁*C₁:=by
 obtain⟨R,J,K,hJ,hK,hrel⟩:=peel A₁ B₁
 obtain⟨X₀,hX⟩:R∣B₁^2-A₁*C₁:=
  dvd_sub (dvd_pow ⟨_,hK⟩ Dp) (dvd_mul_of_dvd_left ⟨_,hJ⟩ _)
 obtain⟨Y₀,hY⟩:R∣A₁*L₁-B₁*F₁:=
  dvd_sub (dvd_mul_of_dvd_left ⟨_,hJ⟩ _) (dvd_mul_of_dvd_left ⟨_,hK⟩ _)
 obtain⟨Q,P,U,hP,hU,hpu⟩:=peel X₀ Y₀
 have h₁:P*(R*Q)=B₁^2-A₁*C₁:=by rw[hX,hP];ring
 have h₂:U*(R*Q)=A₁*L₁-B₁*F₁:=by rw[hY,hU];ring
 obtain⟨V,hV⟩:=divisible_velocity ha hJ hK hrel h₁ h₂
 refine⟨R,P,Q,U,V,⟨_,hJ⟩,hpu,h₁,?_,h₂,hV.symm⟩
 rw[←h₁] at hΔ hc
 rw[←h₂,mul_comm P,mul_pow,show U^2*(R*Q)^2*W=(R*Q)*((R*Q*W)*U^2) by ring] at hc
 exact hpu.pow_right.dvd_of_dvd_mul_right
  ((mul_dvd_mul_iff_left (right_ne_zero_of_mul hΔ)).mp hc)
theorem val_bound(P:MvPolynomial Coord E):
  2*P.degreeOf 2≤P.weightedTotalDegree Fin.val:=by
 rw[degreeOf_eq_sup]
 rw[mul_comm,←Nat.le_div_iff_mul_le (by decide:0<2)]
 refine Finset.sup_le fun ν hν=>Nat.le_div_iff_mul_le (by decide:0<2) |>.mpr ?_
 have hi:=split_weight (by decide:(2:Coord)≠3) Fin.val ν
 exact le_trans (Nat.le_add_right _ (ν 3*(3:Coord).val)) <| le_trans hi <|
  Finset.le_sup (f:=Finsupp.weight Fin.val) hν
theorem affine_small(hn:P*Q≠0)(hd:P.degreeOf 2<Q.degreeOf 2)
  (hi:2≤(P*Q).degreeOf 2)(hw:(P*Q).weightedTotalDegree Fin.val≤6):
  P.weightedTotalDegree Fin.val≤2∧2≤Q.degreeOf 2:=by
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hi
 rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hw
 have hh:=val_bound Q
 omega
end Aster71.Plane
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem radical_velocity(hp:P≠0)(hq:Q≠0)
  (hu:IsRelPrime P W₁)(hw:W₁*Q=D (P*Q)):
  Squarefree P:=by
 apply(squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hp).mpr
 intro F hF hd
 obtain⟨G,hG⟩:=hd
 obtain⟨V,hV,hv⟩:=(FiniteMultiplicity.of_prime_left hF.prime hq).exists_eq_pow_mul_and_not_dvd
 let n:=multiplicity F Q
 have he:P*Q=F^(n+2)*(G*V):=by rw[hG,hV,pow_add];unfold n;ring
 have hi:F^(n+1)∣D (P*Q):=by
  rw[he,D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,
   show n+2-1=n+1 by omega,smul_eq_mul,nsmul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow F (by omega)) _)
   (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left dvd_rfl _) _) _)
 rw[←hw,hV,pow_succ,mul_left_comm W₁] at hi
 have hh:F∣W₁*V:=(mul_dvd_mul_iff_left (pow_ne_zero n hF.ne_zero)).mp hi
 exact hF.not_isUnit (hu ⟨F*G,by rw[hG,mul_assoc]⟩ ((hF.prime.dvd_or_dvd hh).resolve_right hv))
theorem iterated_pole(hp:Squarefree P)(h:P∣Q*D P)(j:ℕ):
  P∣Q*(D^[j] P):=by
 have hi:P∣Q^j*(D^[j] P):=by
  induction j with
  | zero=>simp
  | succ n ih=>
   obtain⟨V,hV⟩:=ih
   have he:=congrArg D hV
   rw[D.leibniz,D.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
   have hy:P∣Q*D (Q^n)*(D^[n] P):=by
    have h₀:Q*D (Q^n)=n*Q^n*D Q:=by
     cases n with
     | zero=>simp
     | succ t=>
      rw[D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,pow_succ]
      ring
    rw[h₀,show(n: MvPolynomial Coord E)*Q^n*D Q*(D^[n] P) =
     n*D Q*(Q^n*D^[n] P) by ring,hV]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
   rw[Function.iterate_succ_apply',pow_succ]
   have h₀:P∣Q*(Q^n*D (D^[n] P)+(D^[n] P)*D (Q^n)):=by
    rw[he,mul_add,mul_left_comm Q P,mul_left_comm Q V]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right h _)
   rw[mul_add,mul_left_comm Q (D^[n] P),mul_comm (D^[n] P)] at h₀
   rw[mul_comm (Q^n),mul_assoc]
   exact(dvd_add_left hy).mp h₀
 apply(hp.dvd_pow_iff_dvd (by omega:j+1≠0)).mp
 rw[mul_pow]
 exact dvd_trans hi (mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_pow dvd_rfl (by omega)))
theorem partial_drop[CharP E 2130706433](hc:P.degreeOf ι<2130706433)
  (hi:P.degreeOf ι≠0):pderiv ι P≠0:=by
 obtain⟨m,hm,hi⟩:=(mem_vars_iff_mem_support ι).mp (mem_vars_iff_degreeOf_ne_zero.mpr hi)
 have he:Finsupp.single ι 1≤ m:=Finsupp.single_le_iff.mpr
  (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
 obtain⟨ν,rfl⟩:=exists_add_of_le he
 rw[add_comm] at hm
 have hn:=degreeOf_le_iff.mp (le_refl (P.degreeOf ι)) _ hm
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hn
 have hn':(ν ι:E)+1≠0:=by
  rw[←Nat.cast_add_one,Ne,CharP.cast_eq_zero_iff E 2130706433]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
 intro h
 have hh:=congrArg (fun F:MvPolynomial Coord E=>F.coeff ν) h
 change (pderiv ι P).coeff ν=_ at hh
 rw[coeff_pderiv] at hh
 exact mul_ne_zero (mem_support_iff.mp hm) hn' (by simpa using hh)
theorem final_term[CharP E 2130706433]{P:MvPolynomial Coord E}(hp:P≠0)(hn:P.degreeOf ι<2130706433):
  ∃j:ℕ,(pderiv ι)^[j] P≠0∧((pderiv ι)^[j] P).degreeOf ι=0:=by
 by_cases h:P.degreeOf ι=0
 · exact⟨0,hp,h⟩
 have ht:=degreeOf_pderiv_le_sub_one ι P
 obtain⟨j,hj,he⟩:=final_term (partial_drop hn h) (by omega)
 exact⟨j+1,by rw[Function.iterate_succ_apply];exact hj,by rw[Function.iterate_succ_apply];exact he⟩
termination_by P.degreeOf ι
decreasing_by omega
theorem short_factor[CharP E 2130706433](hP:Squarefree P)
  (hn:P*Q≠0)(hu:(P*Q).degreeOf 1≤4)
  (hd:P*Q∣(pderiv 1 (P*Q))^10):P.degreeOf 1≤2:=by
 have hp:=left_ne_zero_of_mul hn
 have hq:=right_ne_zero_of_mul hn
 have hh:P∣pderiv 1 (P*Q):=
  (hP.dvd_pow_iff_dvd (by decide:10≠0)).mp ((dvd_mul_right ..).trans hd)
 rw[pderiv_mul] at hh
 have h:P∣Q*pderiv 1 P:=by
  simpa[mul_comm] using ((dvd_add_left (dvd_mul_right P (pderiv 1 Q))).mp
   (show P∣Q*pderiv 1 P+P*pderiv 1 Q by simpa[add_comm,mul_comm] using hh))
 rw[degreeOf_mul_eq hp hq] at hu
 obtain⟨j,hj,hj'⟩:=final_term hp (ι:=1) (by omega)
 let d:=(pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ
 have he:P∣Q*(pderiv 1)^[j] P:=iterated_pole (D:=d) hP h j
 obtain⟨U,hU⟩:=he
 have hv:P*U≠0:=hU ▸ mul_ne_zero hq hj
 have hm:=congrArg (degreeOf (1:Coord)) hU
 rw[degreeOf_mul_eq hq hj,hj',degreeOf_mul_eq hp (right_ne_zero_of_mul hv)] at hm
 omega
end Aster71.Plane
end
end
section
/-! A moving coordinate Y with translation-invariant rational generator
has derivative integral over K[Y]. Clearing this equation will control the
leading coefficient of the equation of the derivative. The second chart
uses the same arithmetic with numerator weight bounded by denominator degree. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom Finset
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H P Q:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ D:Derivation ℤ Φ Φ}
 {x y z:Φ}{c n m:ℕ}{b:Bool}
namespace Slope18
def scale(c:ℕ)(i:Coord):ℕ:=if i=2 then 1 else if i=3 then c else 0
def cost(c:ℕ)(P:MvPolynomial Coord E):ℕ:=weightedTotalDegree (scale c) P
theorem scale_eq(c:ℕ)(ν:Coord →₀ ℕ):
  Finsupp.weight (scale c) ν=ν 2+c*ν 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,scale,smul_eq_mul,mul_comm]
theorem cost_upper(h:∀ν∈P.support,ν 2+c*ν 3≤n):cost c P≤n:=by
 exact cap_equiv.mpr (fun ν hν=>(scale_eq c ν).trans_le (h ν hν))
theorem cost_lower(c:ℕ){ν:Coord →₀ ℕ}(hν:ν∈P.support):
  ν 2+c*ν 3≤cost c P:=
 (scale_eq c ν).symm.trans_le (highest (scale c) P ν hν)
theorem cost_low(c:ℕ)(h:active P 2):cost c P=P.degreeOf 2:=by
 refine le_antisymm (cost_upper ?_) (degreeOf_le_iff.mpr ?_)
 · intro ν hν
   have hh:=le_degreeOf_of_mem_support 3 hν
   rw[Graph.last_free h] at hh
   rw[Nat.eq_zero_of_le_zero hh,mul_zero,add_zero]
   exact le_degreeOf_of_mem_support _ hν
 exact fun ν hν=>(Nat.le_add_right _ _).trans (cost_lower c hν)
theorem cost_d3(c:ℕ)(P:MvPolynomial Coord E):c*P.degreeOf 3≤cost c P:=by
 by_cases h:P=0
 · simp[h]
 obtain⟨ν,hν,he⟩:=P.support.exists_mem_eq_sup (support_nonempty.mpr h) (fun μ=>μ 3)
 rw[degreeOf_eq_sup,he]
 exact(Nat.le_add_left _ _).trans (cost_lower c hν)
theorem cost_mul(c:ℕ)(hP:P≠0)(hQ:Q≠0):
  cost c (P*Q)=cost c P+cost c Q:=weight_mul _ hP hQ
theorem mul_cost(hp:cost c P≤ m)(hq:cost c Q≤n):cost c (P*Q)≤ m+n:=
 cap_equiv.mpr ((cap_equiv.mp hp).mul (cap_equiv.mp hq))
theorem add_cost(hp:cost c P≤n)(hq:cost c Q≤n):cost c (P+Q)≤n:=
 cap_equiv.mpr ((cap_equiv.mp hp).add (cap_equiv.mp hq))
theorem cost_y_pow(E:Type)[Field E](c n:ℕ):
  cost c ((MvPolynomial.X 3:MvPolynomial Coord E)^n)=c*n:=by
 have hx:WeightCap (scale c) c (MvPolynomial.X 3:MvPolynomial Coord E):=WeightCap.var _
 refine le_antisymm ((cap_equiv.mpr (hx.pow n)).trans_eq (Nat.mul_comm n c)) ?_
 simpa only[degreeOf_X_self_pow] using
  cost_d3 c ((MvPolynomial.X 3:MvPolynomial Coord E)^n)
theorem base_degree(hp:active P 1):P.degreeOf 2=0:=by
 by_contra h
 exact absurd (hp 2 (mem_vars_iff_degreeOf_ne_zero.mpr h)) (by decide)
/-- On the affine chart (b=false), denominators use only X₀,X₁.
At infinity (b=true), the numerator has (1,3)-weight at most the degree of
the denominator in X₂. The numerator has degree at most n in X₃. -/
def Lifted(φ:MvPolynomial Coord E →ₐ[E] Φ)(b:Bool)(n:ℕ)(x:Φ):Prop:=
 ∃P Q,active Q 2∧φ Q≠0∧φ P=x*φ Q∧P.degreeOf 3≤n ∧
  (b=false→Q.degreeOf 2=0)∧(b=true→cost 3 P≤Q.degreeOf 2)
theorem Lifted.mono(h:Lifted φ b m x)(hm:m≤n):Lifted φ b n x:=by
 obtain⟨P,Q,hq,hn,he,hp,hf,hi⟩:=h
 exact⟨P,Q,hq,hn,he,hp.trans hm,hf,hi⟩
theorem Lifted.base(hx:x∈Plane.base φ 2):Lifted φ b 0 x:=by
 obtain⟨P,Q,hp,hq,hn,he⟩:=chart_base hx
 have hP:=hp.weaken (by decide:(1:Coord)≤2)
 refine⟨P,Q,hq.weaken (by decide),hn,he,(Graph.last_free hP).le,
  fun _=>base_degree hq,fun _=> ?_⟩
 rw[cost_low _ hP,base_degree hp]
 exact Nat.zero_le _
theorem Lifted.mul(hx:Lifted φ b m x)(hy:Lifted φ b n y):
  Lifted φ b (m+n) (x*y):=by
 obtain⟨P,Q,hq,hn,he,hp,hf,hi⟩:=hx
 obtain⟨A,B,hb,hu,hv,ha,hg,hj⟩:=hy
 have hQ:Q≠0:=fun h=>hn (by rw[h,map_zero])
 have hB:B≠0:=fun h=>hu (by rw[h,map_zero])
 refine⟨P*A,Q*B,mult_active hq hb,by rw[map_mul];exact mul_ne_zero hn hu,
  by rw[map_mul,map_mul,he,hv];ring,(degreeOf_mul_le ..).trans (Nat.add_le_add hp ha),?_,?_⟩
 · intro e
   rw[degreeOf_mul_eq hQ hB,hf e,hg e]
 intro e
 rw[degreeOf_mul_eq hQ hB]
 exact mul_cost (hi e) (hj e)
theorem Lifted.add(hx:Lifted φ b n x)(hy:Lifted φ b n y):
  Lifted φ b n (x+y):=by
 obtain⟨P,Q,hq,hn,he,hp,hf,hi⟩:=hx
 obtain⟨A,B,hb,hu,hv,ha,hg,hj⟩:=hy
 have hQ:Q≠0:=fun h=>hn (by rw[h,map_zero])
 have hB:B≠0:=fun h=>hu (by rw[h,map_zero])
 refine⟨P*B+A*Q,Q*B,mult_active hq hb,by rw[map_mul];exact mul_ne_zero hn hu,
  by rw[map_add,map_mul,map_mul,map_mul,he,hv];ring,?_,?_,?_⟩
 · exact(degreeOf_add_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans (by rw[Graph.last_free hb,add_zero];exact hp))
    ((degreeOf_mul_le ..).trans (by rw[Graph.last_free hq,add_zero];exact ha)))
 · intro e
   rw[degreeOf_mul_eq hQ hB,hf e,hg e]
 intro e
 rw[degreeOf_mul_eq hQ hB]
 apply add_cost (mul_cost (hi e) (cost_low _ hb).le)
 rw[add_comm]
 exact mul_cost (hj e) (cost_low _ hq).le
theorem Lifted.pow(hx:Lifted φ b 1 x)(i:ℕ):Lifted φ b i (x^i):=by
 induction i with
 | zero=>rw[pow_zero];exact Lifted.base (one_mem _)
 | succ i ih=>rw[pow_succ];exact ih.mul hx
theorem Lifted.sum{s:Finset ℕ}{f:ℕ→Φ}(h:∀i∈s,Lifted φ b n (f i)):
  Lifted φ b n (∑i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>
  rw[sum_empty]
  exact(Lifted.base (zero_mem _)).mono (Nat.zero_le _)
 | @insert i s hi ih=>
  rw[sum_insert hi]
  exact(h i (mem_insert_self ..)).add (ih fun j hj=>h j (mem_insert_of_mem hj))
theorem Lifted.integral{R:Type} [CommRing R][Algebra R Φ](hx:IsIntegral R x)
  (h₀:∀a:R,Lifted φ b 0 (algebraMap R Φ a))(h₁:Lifted φ b 1 x):
  ∃n:ℕ,0<n∧Lifted φ b (n-1) (-(x^n)):=by
 obtain⟨p,hp,he⟩:=hx
 have hn:0<p.natDegree:=hp.natDegree_pos.mpr (by
  intro e
  rw[e,Polynomial.eval₂_one] at he
  exact one_ne_zero he)
 refine⟨p.natDegree,hn,?_⟩
 rw[Polynomial.eval₂_eq_sum_range,sum_range_succ,hp.coeff_natDegree,map_one,one_mul,
  add_eq_zero_iff_eq_neg] at he
 rw[←he]
 apply Lifted.sum
 intro i hi
 have:=mem_range.mp hi
 exact((h₀ _).mul (h₁.pow i)).mono (by omega)
theorem fixed_generator(hm:¬ Multiplicity φ δ 2):
  ∃z,δ z=0∧Transcendental (base φ 2) z ∧
   axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
 by_contra! h
 exact hm (double h)
theorem integral_mem{K:Type} [Field K][Algebra K Φ]
  (R:Subalgebra K Φ)(hx:x∈R):IsIntegral R x:=
 isIntegral_algebraMap (R:=R) (A:=Φ) (x:=⟨x,hx⟩)
/-- The monic equation on the affine chart. -/
theorem affine_integral(hf:Flow φ d₀ D)
  (ht:Transcendental (base φ 2) z)(hz:D z=0)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z}):
  IsIntegral (floorRing φ) (axis φ 3):=by
 have hh:=RegularMotion.derivative_integral ht hz
  (fun a=>integral_mem (floorRing φ) ((floorRing φ).algebraMap_mem a))
  (fun a=>integral_mem (floorRing φ) (hf.polynomial a)) hs
  (integral_mem (floorRing φ) (floor_axis φ (j:=2) le_rfl))
 rw[hf.next 2 (by decide)] at hh
 exact hh
theorem affine_tail(h:IsIntegral (floorRing φ) (axis φ 3)):
  ∃n:ℕ,0<n∧Lifted φ false (n-1) (-(axis φ 3^n)):=by
 apply Lifted.integral h
 · intro a
   obtain⟨P,Q,hp,hq,hn,he⟩:=chart_floor a.property
   exact⟨P,Q,hq.weaken (by decide),hn,he,(Graph.last_free hp).le,
    fun _=>base_degree hq,by simp⟩
 exact⟨MvPolynomial.X 3,1,kept_iff.mp WeightCap.one,by simp,by simp[axis],
  by rw[degreeOf_X_self],by simp,by simp⟩
theorem degree_head(hq:active Q 2)(hQ:Q≠0)(n:ℕ):
  (Q*MvPolynomial.X 3^n).degreeOf 3=n:=by
 rw[degreeOf_mul_eq hQ (pow_ne_zero _ (X_ne_zero _)),Graph.last_free hq,
  degreeOf_X_self_pow,zero_add]
theorem degree_relation(hq:active Q 2)(hQ:Q≠0)(hp:P.degreeOf 3<n):
  (Q*MvPolynomial.X 3^n+P).degreeOf 3=n:=by
 have hh:=degree_head hq hQ n
 rw[degreeOf_add_eq_of_degreeOf_lt (hp.trans_eq hh.symm),hh]
theorem cost_head(hq:active Q 2)(hQ:Q≠0)(c n:ℕ):
  cost c (Q*MvPolynomial.X 3^n)=Q.degreeOf 2+c*n:=by
 rw[cost_mul c hQ (pow_ne_zero _ (X_ne_zero _)),cost_low _ hq,cost_y_pow]
theorem factor_cost(hn:P≠0)(hd:H∣P)
  (h:cost c P≤c*P.degreeOf 3):cost c H≤c*H.degreeOf 3:=by
 obtain⟨R,rfl⟩:=hd
 have ha:=left_ne_zero_of_mul hn
 have hb:=right_ne_zero_of_mul hn
 rw[cost_mul c ha hb,degreeOf_mul_eq ha hb,mul_add] at h
 have:=cost_d3 c R
 omega
/-- A sufficiently steep positive weight isolates the leading X₃-coefficient.
The extra 3 allows the same weight to be used on the inverse chart. -/
theorem affine_cost(hp:Banner.principal φ H)(hi:IsIntegral (floorRing φ) (axis φ 3)):
  ∃c:ℕ,0<c∧cost (c+3) H≤(c+3)*H.degreeOf 3:=by
 obtain⟨n,hn,P,Q,hq,hQ,he,hp',hf,_⟩:=affine_tail hi
 let c:=P.degreeOf 2+1
 let F:=Q*MvPolynomial.X 3^n+P
 have hQ':Q≠0:=fun e=>hQ (by rw[e,map_zero])
 have hd:F.degreeOf 3=n:=degree_relation hq hQ' (by omega)
 have hF:F≠0:=by intro e;rw[e,degreeOf_zero] at hd;omega
 have hdiv:H∣F:=(hp F).mp (by
  unfold F
  rw[map_add,map_mul,map_pow,he,axis]
  ring)
 refine⟨c,Nat.succ_pos _,factor_cost hF hdiv ?_⟩
 rw[hd]
 apply add_cost
 · rw[cost_head hq hQ',hf rfl,zero_add]
 apply cost_upper
 intro ν hν
 have h₂:=le_degreeOf_of_mem_support 2 hν
 have h₃:=le_degreeOf_of_mem_support 3 hν
 calc
  ν 2+(c+3)*ν 3≤(c+3)+(c+3)*ν 3:=
   Nat.add_le_add_right (by unfold c;omega) _
  _=(c+3)*(ν 3+1):=by ring
  _≤_:=Nat.mul_le_mul_left _ (by omega)
end Slope18
open Slope18
/-- The leading coefficient in the last coordinate is independent of X₂. -/
theorem leading_of_not_multiplicity(hp:Banner.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hm:¬ Multiplicity φ δ 2):
  ∀ν∈H.support,ν 3=H.degreeOf 3→ν 2=0:=by
 obtain⟨D,hD,hf⟩:=has_flow hd hn
 obtain⟨z,hz,ht,hs⟩:=fixed_generator hm
 obtain⟨c,_,hc⟩:=affine_cost hp (affine_integral hD ht (hf _ hz) hs)
 intro ν hν he
 have hh:=(cost_lower (c+3) hν).trans hc
 rw[he] at hh
 omega
end Aster71.Plane
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
def bracketD(δ L:Derivation ℤ Φ Φ):Derivation ℤ Φ Φ where
 toLinearMap:=δ.toLinearMap.comp L.toLinearMap-L.toLinearMap.comp δ.toLinearMap
 map_one_eq_zero':=by change δ (L 1)-L (δ 1)=0;simp
 leibniz' x y:=by
  change δ (L (x*y))-L (δ (x*y))=x*(δ (L y)-L (δ y))+y*(δ (L x)-L (δ x))
  simp only[Derivation.leibniz,smul_eq_mul,map_add]
  ring
theorem bracketD_apply(δ L:Derivation ℤ Φ Φ)(x:Φ):
  bracketD δ L x=δ (L x)-L (δ x):=rfl
def Drops(δ:Derivation ℤ Φ Φ)(n:ℕ)(x:Φ):=δ^[n+1] x=0
theorem Drops.zero(δ:Derivation ℤ Φ Φ)(n:ℕ):Drops δ n 0:=by
 induction n with
 | zero=>exact map_zero δ
 | succ n ih=>unfold Drops at *;rw[Function.iterate_succ_apply',ih,map_zero]
theorem Drops.up(h:Drops δ n x)(h':n≤ m):Drops δ m x:=by
 induction m,h' using Nat.le_induction with
 | base=>exact h
 | succ m h ih=>unfold Drops at *;rw[Function.iterate_succ_apply',ih,map_zero]
theorem Drops.step:Drops δ (n+1) x↔Drops δ n (δ x):=
 by unfold Drops;rw[Function.iterate_succ_apply]
theorem Drops.add(h:Drops δ n x)(h':Drops δ n y):Drops δ n (x+y):=by
 induction n generalizing x y with
 | zero=>exact(map_add δ x y).trans (by rw[show δ x=0 from h,show δ y=0 from h',zero_add])
 | succ n ih=>
  rw[step,map_add]
  exact ih (step.mp h) (step.mp h')
theorem Drops.sub(h:Drops δ n x)(h':Drops δ n y):Drops δ n (x-y):=by
 induction n generalizing x y with
 | zero=>exact(map_sub δ x y).trans (by rw[show δ x=0 from h,show δ y=0 from h',sub_zero])
 | succ n ih=>
  rw[step,map_sub]
  exact ih (step.mp h) (step.mp h')
namespace Drops
theorem mul{n m:ℕ}{x y:Φ}(h:Drops δ n x)(h':Drops δ m y):Drops δ (n+m) (x*y):=by
 cases n with
 | zero=>
  rw[zero_add]
  have hx:δ x=0:=h
  induction m generalizing y with
  | zero=>
   change δ (x*y)=0
   rw[δ.leibniz,hx,show δ y=0 from h',smul_zero,smul_zero,add_zero]
  | succ m ih=>
   rw[step,δ.leibniz,hx,smul_zero,add_zero,smul_eq_mul]
   exact ih (step.mp h')
 | succ n=>
  rw[Nat.succ_add,step,δ.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
  refine Drops.add ?_ (mul (step.mp h) h')
  cases m with
  | zero=>rw[show δ y=0 from h',mul_zero];exact Drops.zero ..
  | succ m=>
   rw[show n+(m+1)=n+1+m by omega]
   exact mul h (step.mp h')
termination_by n+m
decreasing_by all_goals omega
end Drops
theorem Drops.left(h:Drops δ 0 y)(h':Drops δ n x):Drops δ n (y*x):=by
 simpa only[zero_add] using h.mul h'
namespace Drops
theorem bracket{n:ℕ}{x:Φ}(h:Drops δ n x)
  (hc:∀i:ℕ,bracketD δ (bracketD δ L) (δ^[i] x)=0):
  Drops δ (n+1) (L x):=by
 have hh:Drops δ n (bracketD δ L x):=by
  have hu (j:ℕ):δ^[j] (bracketD δ L x)=bracketD δ L (δ^[j] x):=by
   induction j with
   | zero=>rfl
   | succ j ih=>
    rw[Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact sub_eq_zero.mp (hc j)
  unfold Drops at *
  rw[hu,h,map_zero]
 rw[step,show δ (L x)=bracketD δ L x+L (δ x) by rw[bracketD_apply,sub_add_cancel]]
 apply hh.add
 cases n with
 | zero=>rw[show δ x=0 from h,map_zero];exact Drops.zero ..
 | succ n=>
  apply bracket (step.mp h)
  intro i
  rw[←Function.iterate_succ_apply]
  exact hc _
termination_by n
decreasing_by omega
end Drops
set_option backward.isDefEq.respectTransparency false
def firstNormal(H:MvPolynomial Coord E):
  Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E):=
 pderiv 3 H•(pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ-pderiv 1 H•(pderiv (R:=E) (σ:=Coord) 3).restrictScalars ℤ
theorem firstNormal_apply(H P:MvPolynomial Coord E):
  firstNormal H P=pderiv 3 H*pderiv 1 P-pderiv 1 H*pderiv 3 P:=rfl
theorem first_partial(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0):∃δ,Partial φ 1 δ ∧
   ∀P,active P 2→δ (φ P)=φ (pderiv 1 P):=by
 have ht:Tangent (firstNormal H) (RingHom.ker φ.toRingHom):=by
  rw[ker_span hp]
  apply Tangent.principal
  rw[firstNormal_apply,mul_comm,sub_self]
  exact Ideal.zero_mem _
 obtain⟨D,hD⟩:=hφ.extend ht
 let z:=φ (pderiv 3 H)
 have he (P:MvPolynomial Coord E):
   (z⁻¹•D) (φ P)=z⁻¹*φ (firstNormal H P):=congrArg (z⁻¹ * ·) (hD P)
 refine⟨z⁻¹•D,⟨?_,?_,?_⟩,?_⟩
 · intro c
   rw[←φ.commutes,he,firstNormal_apply]
   change z⁻¹*φ (pderiv 3 H*pderiv 1 (C c)-pderiv 1 H*pderiv 3 (C c))=0
   simp
 · rw[axis,he,firstNormal_apply]
   simpa[pderiv_X,z] using inv_mul_cancel₀ hn
 · intro i hi
   obtain⟨hi,hj⟩:=hi
   rw[axis,he,firstNormal_apply]
   simp[pderiv_X,hi,hj]
 intro P hu
 rw[he,firstNormal_apply,hu.silent (show(2:Coord)<3 by decide),mul_zero,sub_zero,map_mul,←mul_assoc,
  inv_mul_cancel₀ hn,one_mul]
def removeAxis(φ:MvPolynomial Coord E →ₐ[E] Φ)(D₀ δ:Derivation ℤ Φ Φ):=
 D₀-axis φ 2•δ
theorem remove_apply(φ:MvPolynomial Coord E →ₐ[E] Φ)(D₀ δ:Derivation ℤ Φ Φ)(x:Φ):
  removeAxis φ D₀ δ x=D₀ x-axis φ 2*δ x:=rfl
theorem stablePlanar(D₁:Derivation ℤ Φ Φ)
  (h₀:∀a:E,D₁ (algebraMap E Φ a)∈Plane.base φ 2)
  (h₁:D₁ (axis φ 0)∈Plane.base φ 2)(h₂:D₁ (axis φ 1)∈Plane.base φ 2)
  (hx:x∈Plane.base φ 2):D₁ x∈Plane.base φ 2:=by
 refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _=>D₁ x∈Plane.base φ 2)
  ?_ h₀ ?_ ?_ ?_ hx
 · rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
   rcases (show i=0∨i=1 by omega) with rfl|rfl<;>assumption
 · intro a b _ _ ha hb;rw[map_add];exact add_mem ha hb
 · intro a ha hu;rw[D₁.leibniz_inv,smul_eq_mul]
   exact mul_mem (neg_mem (pow_mem (inv_mem ha) _)) hu
 intro a b ha hb hu hv
 rw[D₁.leibniz,smul_eq_mul,smul_eq_mul]
 exact add_mem (mul_mem ha hv) (mul_mem hb hu)
theorem Partial.keeps(h:Partial φ 1 δ)(hx:x∈Plane.base φ 2):δ x∈Plane.base φ 2:=
 stablePlanar δ (fun a=>by rw[h.quiet a];exact zero_mem _)
  (by rw[h.rest 0 ⟨by decide,by decide⟩];exact zero_mem _) (by rw[h.own];exact one_mem _) hx
theorem Flow.removed (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ) (hx : x ∈ Plane.base φ 2) :
    removeAxis φ D₀ δ x ∈ Plane.base φ 2 :=
  stablePlanar _ (fun a => by rw [remove_apply,hf.start,h.quiet a,mul_zero,sub_zero]
                              exact (Plane.base φ 2).algebraMap_mem _)
    (by rw [remove_apply,h.rest 0 ⟨by decide,by decide⟩,hf.next 0 Dp,mul_zero,sub_zero]
        exact base_axis φ (j:=1) ⟨by decide,by decide⟩)
    (by rw [remove_apply,h.own,hf.next 1 Dp,mul_one];change axis φ 2 - axis φ 2 ∈ Plane.base φ 2; rw [sub_self];exact zero_mem _) hx
theorem Flow.planar(hf:Flow φ d₀ D₀)(h:Partial φ 1 δ):
  Quiet (Plane.base φ 2) (bracketD δ (bracketD δ (removeAxis φ D₀ δ))):=by
 have hh:Quiet E (bracketD δ (bracketD δ (removeAxis φ D₀ δ))):=by
  intro a
  have hv:∀a:E,δ (algebraMap E Φ a)=0:=h.quiet
  simp only[bracketD_apply,remove_apply,hv,hf.start,map_zero,mul_zero,sub_zero]
 apply hh.adjoin
 rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
 have h₀:D₀ (axis φ 0)=axis φ 1:=hf.next _ Dp
 have h₁:D₀ (axis φ 1)=axis φ 2:=hf.next _ Dp
 rcases (show i=0∨i=1 by omega) with rfl|rfl <;>
  simp only[bracketD_apply,remove_apply,h.rest 0 ⟨by decide,by decide⟩,h.own,h₀,h₁,Derivation.map_one_eq_zero,map_zero,mul_one,mul_zero,sub_zero,sub_self]
theorem Flow.bound_remove(hf:Flow φ d₀ D₀)(h:Partial φ 1 δ)(hx:x∈Plane.base φ 2)
  (hd:Drops δ n x):Drops δ (n+1) (removeAxis φ D₀ δ x):=by
 apply Drops.bracket hd
 intro i
 have hi:δ^[i] x∈Plane.base φ 2:=by
  induction i with
  | zero=>exact hx
  | succ i ih=>rw[Function.iterate_succ_apply'];exact h.keeps ih
 exact hf.planar h ⟨_,hi⟩
end Aster71.Plane
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem normal_chart(ht:Transcendental (base φ 2) z)
  (hx:x∉floorRing φ)(hz:D₀ z=0)
  (hs:x∈IntermediateField.adjoin (base φ 2) {z})
  (hg:z∈IntermediateField.adjoin (base φ 2) {x}):
  ∃Z₁ u v:Φ,Z₁∈base φ 2∧u∈base φ 2∧v∈base φ 2∧u≠0 ∧
   D₀ Z₁*(x+u*v)^2+D₀ u*x-u*D₀ x-u^2*D₀ v=0:=by
 let K:=base φ 2
 obtain⟨a,b,c,d,he,hn⟩:=mobius ht hs hg
 have hnz:z≠0:=by
  intro h
  exact ht (by rw[h];exact isAlgebraic_zero)
 have gen:∃w A B C' D':Φ,D₀ w=0∧w∉K∧A∈K∧B∈K∧C'∈K∧D'∈K∧C'≠0 ∧
   x*(C'*w+D')=A*w+B:=by
  have hz':z∉K:=fun h=>
   ht (show IsAlgebraic K (algebraMap K Φ ⟨z,h⟩) from isIntegral_algebraMap.isAlgebraic)
  change x*((c:Φ)*z+(d:Φ))=(a:Φ)*z+(b:Φ) at he
  change (c:Φ)*z+(d:Φ)≠0 at hn
  by_cases hc:(c:Φ)=0
  · have hd:(d:Φ)≠0:=by simpa[hc] using hn
    refine⟨z⁻¹,b,a,d,c,by rw[D₀.leibniz_inv,hz,smul_zero],?_,
     b.property,a.property,d.property,c.property,hd,?_⟩
    · intro hv;exact hz' (by simpa only[inv_inv] using inv_mem hv)
    apply mul_right_cancel₀ hnz
    simp only[mul_assoc,add_mul,inv_mul_cancel₀ hnz,mul_one]
    linear_combination he
  exact⟨z,a,b,c,d,hz,hz',a.property,b.property,c.property,d.property,hc,he⟩
 obtain⟨w,A,B,C',D',h₁,h₂,ha,hb,hc,hd,hn,h⟩:=gen
 let Z₁:= -D'/C'
 let Y₁:= -A/C'
 let u:=B/C'+Y₁*D'/C'
 have hs:Z₁∈K:=div_mem (neg_mem hd) hc
 have ht:Y₁∈K:=div_mem (neg_mem ha) hc
 have hi:u∈K:=by
  unfold u
  exact add_mem (div_mem hb hc) (div_mem (mul_mem ht hd) hc)
 have hm:(w-Z₁)*(x+Y₁)=u:=by
  unfold Z₁ u Y₁
  field_simp
  linear_combination C'*h
 have hj:u≠0:=by
  rw[←hm];refine mul_ne_zero (sub_ne_zero.mpr (fun he=>h₂ (he.symm ▸ hs))) ?_
  intro h
  exact hx (floor_base (show x∈K by rw[eq_neg_of_add_eq_zero_left h];exact neg_mem ht))
 refine⟨Z₁,u,Y₁/u,hs,hi,div_mem ht hi,hj,?_⟩
 have hs':u*(Y₁/u)=Y₁:=by field_simp
 have hv:=congrArg D₀ hm
 rw[←hs'] at hm hv
 rw[D₀.leibniz,map_sub,h₁,zero_sub,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
  smul_eq_mul,smul_eq_mul] at hv
 linear_combination -(x+u*(Y₁/u))*hv+(D₀ x+D₀ u*(Y₁/u)+u*D₀ (Y₁/u))*hm
theorem disjoint_pair(hp:Banner.principal φ H)(hd:H.degreeOf 3=2)
  (hg:G.degreeOf 3=1)(hx:x∈floorRing φ)(hy:y∈floorRing φ)
  (he:x*φ G+y=0):x=0∧y=0:=by
 suffices hh:x=0 by rw[hh,zero_mul,zero_add] at he;exact⟨hh,he⟩
 by_contra hn
 obtain⟨P,Q,hp₀,hq₀,hq,hv⟩:=chart_floor hx
 obtain⟨U,V,hu₀,hv₀,hv',hy'⟩:=chart_floor hy
 have hp':P≠0:=fun h=>(mul_ne_zero hn hq) (by rw[←hv,h,map_zero])
 have hvn:V≠0:=fun h=>hv' (by rw[h,map_zero])
 have hh:H∣(P*V)*G+U*Q:=by
  refine(hp _).mp ?_
  simp only[map_add,map_mul,hv,hy']
  linear_combination φ V*φ Q*he
 have h₁:=Graph.last_free (mult_active hp₀ (hv₀.weaken Dp))
 have h₂:=Graph.last_free (mult_active hu₀ (hq₀.weaken Dp))
 have hg':G≠0:=by intro h;simp[h] at hg
 have h₃:(P*V*G).degreeOf 3=1:=by rw[degreeOf_mul_eq (mul_ne_zero hp' hvn) hg',h₁,hg]
 obtain⟨R,hR⟩:=hh
 have hr:H*R≠0:=by
  intro hz
  rw[hz] at hR
  have hu:=eq_neg_of_add_eq_zero_left hR
  rw[hu,degreeOf_neg,h₂] at h₃
  contradiction
 have h₄:=degreeOf_add_le 3 (P*V*G) (U*Q)
 rw[hR,degreeOf_mul_eq (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr),h₃,h₂,hd] at h₄
 omega
theorem poly_three(ht:Transcendental (base φ 2) (axis φ 2))
  (hx:x∈base φ 2)(hy:y∈base φ 2)(hz:z∈base φ 2)
  (he:x*axis φ 2^2+y*axis φ 2+z=0):x=0∧y=0∧z=0:=by
 let a:base φ 2:=⟨x,hx⟩
 let b:base φ 2:=⟨y,hy⟩
 let c:base φ 2:=⟨z,hz⟩
 let f:=Polynomial.C a*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c
 have h:f=0:=by
  apply transcendental_iff_injective.mp ht
  simp only[f,map_zero,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
  exact he
 have h₂:a=0:=by simpa[f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p:Polynomial (base φ 2)=>p.coeff 2) h
 have h₁:b=0:=by simpa[f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p:Polynomial (base φ 2)=>p.coeff 1) h
 have h₀:c=0:=by simpa[f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p:Polynomial (base φ 2)=>p.coeff 0) h
 exact⟨congrArg Subtype.val h₂,congrArg Subtype.val h₁,congrArg Subtype.val h₀⟩
theorem compare_axes[CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hd:H.degreeOf 3=2)
  (hg:G.degreeOf 3=1)(ht:Transcendental (base φ 2) (axis φ 2))
  (hf:Flow φ d₀ D₀)(h:Partial φ 1 δ)
  (ha:α₀∈base φ 2)(hb:β₀∈base φ 2)(hc:γ₀∈base φ 2)
  (hh:G₁∈base φ 2)(hh':G₂∈base φ 2)
  (hZ:Z₀∈base φ 2)(hu:u₀∈base φ 2)(hv:v₀∈base φ 2)
  (hn:u₀≠0)(ha':α₀≠0)(hd':G₁≠0)
  (h₁:(φ G)^2=G₂+axis φ 2*G₁)
  (h₂:φ G=α₀*D₀ (axis φ 2)+(β₀+axis φ 2*γ₀))
  (h₃:D₀ Z₀*(φ G+u₀*v₀)^2+D₀ u₀*φ G-u₀*D₀ (φ G)-u₀^2*D₀ v₀=0):
  let M:=removeAxis φ D₀ δ
  δ Z₀=0∧2*G₁*δ u₀=u₀*δ G₁∧u₀^2*δ v₀=M Z₀*G₁ ∧
  2*α₀*(M Z₀*(G₂+u₀^2*v₀^2)-u₀^2*M v₀)=u₀*G₁:=by
 let M:=removeAxis φ D₀ δ
 let s:=axis φ 2
 let x:=φ G
 let p₂:=2*α₀*(δ Z₀*G₁)
 let p₁:=2*α₀*(M Z₀*G₁+δ Z₀*(G₂+u₀^2*v₀^2)-u₀^2*δ v₀)
 let p₀:=2*α₀*(M Z₀*(G₂+u₀^2*v₀^2)-u₀^2*M v₀)-u₀*G₁
 let t₁:=2*u₀*v₀*δ Z₀+δ u₀
 let t₀:=2*u₀*v₀*M Z₀+M u₀
 let q₂:=2*α₀*G₁*t₁-u₀*α₀*δ G₁
 let q₁:=2*α₀*(G₁*t₀+G₂*t₁)-u₀*α₀*(M G₁+δ G₂)+u₀*G₁*γ₀
 let q₀:=2*α₀*G₂*t₀-u₀*α₀*M G₂+u₀*G₁*β₀
 have hP:(p₂* s^2+p₁*s+p₀)*x+(q₂*s^2+q₁*s+q₀)=0:=by
  have hh₁:=congrArg D₀ h₁
  rw[sq,D₀.leibniz,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh₁
  dsimp only[p₂,p₁,p₀,q₂,q₁,q₀,t₁,t₀,x,M,remove_apply,s]
  linear_combination 2*α₀*(φ G)*h₃+u₀*α₀*hh₁-u₀*G₁*h₂ -
   2*α₀*(D₀ Z₀*(φ G+2*u₀*v₀)+D₀ u₀)*h₁
 have hs:s∈floorRing φ:=floor_axis φ Dp
 have he:(2:Φ)∈base φ 2:=by simpa using (base φ 2).natCast_mem 2
 have hu':∀a∈base φ 2,M a∈base φ 2:=fun _ h'=>hf.removed h h'
 have hv':∀a∈base φ 2,δ a∈base φ 2:=fun _ h'=>h.keeps h'
 have h₀:p₂∈base φ 2∧p₁∈base φ 2∧p₀∈base φ 2∧q₂∈base φ 2 ∧
   q₁∈base φ 2∧q₀∈base φ 2:=by
  dsimp only[p₂,p₁,p₀,q₂,q₁,q₀,t₀,t₁]
  repeat' first | assumption | apply hu' | apply hv' | apply And.intro | apply add_mem | apply sub_mem | apply mul_mem |
   apply pow_mem
 obtain⟨hp₂,hp₁,hp₀,hq₂,hq₁,hq₀⟩:=h₀
 have hi {a b c:Φ} (a':a∈base φ 2) (b':b∈base φ 2) (c':c∈base φ 2):
   a*s^2+b*s+c∈floorRing φ:=
  add_mem (add_mem (mul_mem (floor_base a') (pow_mem hs 2)) (mul_mem (floor_base b') hs))
   (floor_base c')
 obtain⟨hP,hQ⟩:=disjoint_pair hp hd hg (hi hp₂ hp₁ hp₀) (hi hq₂ hq₁ hq₀) hP
 obtain⟨hA,hB,hC⟩:=poly_three ht hp₂ hp₁ hp₀ hP
 have hD:=(poly_three ht hq₂ hq₁ hq₀ hQ).1
 have htwo:(2:Φ)≠0:=by
  simpa only[Nat.cast_ofNat] using (show(↑(2:ℕ):Φ)≠0 by
   rw[Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide)
 have hZ':=(mul_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left (mul_ne_zero htwo ha'))).resolve_right hd'
 refine⟨hZ',?_,?_,sub_eq_zero.mp hC⟩
 · apply mul_left_cancel₀ ha'
   dsimp only[q₂,t₁] at hD
   rw[hZ'] at hD
   linear_combination hD
 dsimp only[p₁] at hB
 rw[hZ',zero_mul,add_zero] at hB
 exact(sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left (mul_ne_zero htwo ha'))).symm
end Aster71.Plane
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem short_root(hf:Flow φ d₀ D₀)(h:Partial φ 1 δ)
  (hZ:Z₀∈base φ 2)(hv:v₀∈base φ 2)
  (hn:u₀≠0)(hd':G₁≠0)
  (ha:δ α₀=0)(hg₁:Drops δ 4 G₁)(hg₂:Drops δ 6 G₂)
  (h₁:δ Z₀=0)(h₂:2*G₁*δ u₀=u₀*δ G₁)
  (h₃:u₀^2*δ v₀=removeAxis φ D₀ δ Z₀*G₁)
  (h₄:2*α₀*(removeAxis φ D₀ δ Z₀*(G₂+u₀^2*v₀^2)-u₀^2*removeAxis φ D₀ δ v₀)=u₀*G₁):
  Drops δ 9 (u₀*G₁):=by
 let M:=removeAxis φ D₀ δ
 have he:δ (u₀^2/G₁)=0:=by
  rw[δ.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,sq u₀,δ.leibniz,smul_eq_mul]
  suffices h:G₁*(u₀*δ u₀+u₀*δ u₀)-u₀*u₀*δ G₁=0 by rw[h,mul_zero]
  linear_combination u₀*h₂
 have hi:Drops δ 4 (u₀^2):=by
  have hh:=Drops.left (show Drops δ 0 (u₀^2/G₁) from he) hg₁
  rwa[div_mul_cancel₀ _ hd'] at hh
 have hz:Drops δ 1 (M Z₀):=hf.bound_remove h hZ (n:=0) h₁
 have ht:Drops δ 2 v₀:=by
  rw[Drops.step]
  have hb:Drops δ 0 (u₀^2/G₁)⁻¹:=by
   change δ ((u₀^2/G₁)⁻¹)=0
   rw[δ.leibniz_inv,he,smul_zero]
  have he':(u₀^2/G₁)⁻¹*M Z₀=δ v₀:=by
   rw[inv_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 hn),mul_comm G₁,←h₃,mul_comm]
  rw[←he'];exact hb.left hz
 have hu:Drops δ 3 (M v₀):=hf.bound_remove h hv ht
 have hr:Drops δ 0 (2*α₀):=by
  change δ (2*α₀)=0
  rw[δ.leibniz,ha,smul_zero,show(2:Φ)=1+1 by norm_num,map_add];simp
 rw[←h₄]
 have hx:Drops δ 8 (G₂+u₀^2*v₀^2):=(hg₂.up Dp).add (hi.mul (show Drops δ 4 (v₀^2) by rw[sq];exact ht.mul ht))
 exact hr.left ((hz.mul hx).sub ((hi.mul hu).up Dp))
def Evaluates(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ):=
 ∀R,active R 2→δ (φ R)=φ (pderiv 1 R)
theorem low_partial(hp:active P 2)(ι:Coord):active (pderiv ι P) 2:=by
 intro i hi
 apply hp i
 exact mem_vars_iff_degreeOf_ne_zero.mpr fun he=>
  (mem_vars_iff_degreeOf_ne_zero.mp hi)
   (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ι i P).trans_eq he))
theorem vanish_rate(h:Evaluates φ δ)(hp:active P 2)(hd:P.degreeOf 1≤n):
  Drops δ n (φ P):=by
 induction n generalizing P with
 | zero=>
  change δ (φ P)=0
  rw[h _ hp,pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero hd),map_zero]
 | succ n ih=>
  rw[Drops.step,h _ hp]
  exact ih (low_partial hp 1) ((degreeOf_pderiv_le_sub_one ..).trans (by omega))
def oddSteps:ℕ→ℤ
 | 0=>1
 | n+1=>(3-2*n)*oddSteps n
theorem square_rate(h:Evaluates φ δ)(hp:active P 2)
  (hy:2*φ P *δ y=3*δ (φ P)*y)(n:ℕ):
  ∃R:MvPolynomial Coord E,active R 2 ∧
   (2*φ P)^n*δ^[n] y=φ R*y ∧
   P∣R-C (oddSteps n:E)*(pderiv 1 P)^n:=by
 induction n with
 | zero=>exact⟨1,kept_iff.mp WeightCap.one,by simp,by simp[oddSteps]⟩
 | succ n ih=>
  obtain⟨R,hr,he,hdiv⟩:=ih
  let B:=C (3-2*(n:E))*pderiv 1 P
  refine⟨B*R+C 2*P*pderiv 1 R,?_,?_,?_⟩
  · have hB:active B 2:=mult_active (kept_iff.mp (WeightCap.const _)) (low_partial hp 1)
    exact kept_iff.mp ((kept_iff.mpr (mult_active hB hr)).add (kept_iff.mpr
     (mult_active (mult_active (kept_iff.mp (WeightCap.const _)) hp) (low_partial hr 1))))
  · have h₀:(2*φ P)*δ ((2*φ P)^n)=n*(2*φ P)^n*(2*δ (φ P)):=by
     cases n with
     | zero=>simp
     | succ k=>
      rw[δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,δ.leibniz,smul_eq_mul,smul_eq_mul]
      simp only[show δ 2=0 by rw[show(2:Φ)=1+1 by norm_num,map_add];simp,mul_zero,add_zero]
      rw[pow_succ];ring
    have hh:=congrArg δ he
    rw[δ.leibniz,δ.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,h _ hr] at hh
    rw[Function.iterate_succ_apply',pow_succ,map_add,map_mul φ B R,
     show φ B=(3-2*(n:Φ))*δ (φ P) by
      unfold B
      rw[map_mul,h _ hp,←algebraMap_eq,φ.commutes];simp[map_ofNat]]
    rw[map_mul φ (C 2*P),map_mul φ (C 2),show φ (C 2)=2 by rw[←algebraMap_eq,φ.commutes];simp[map_ofNat]]
    linear_combination 2*φ P*hh-δ^[n] y*h₀-n*(2*δ (φ P))*he+φ R*hy
  · have he':B*R+C 2*P*pderiv 1 R-C (oddSteps (n+1):E)*(pderiv 1 P)^(n+1) =
      B*(R-C (oddSteps n:E)*(pderiv 1 P)^n)+C 2*P*pderiv 1 R:=by
     unfold B
     rw[oddSteps,Int.cast_mul,map_mul,pow_succ]
     push_cast
     ring
    rw[he']
    exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
theorem power_constraint[CharP E 2130706433]
  (hp:Banner.principal φ H)(hH:φ (pderiv 3 H)≠0)(h:Evaluates φ δ)
  (hu:active P 2)(hy:2*φ P *δ y=3*δ (φ P)*y)(hn:y≠0)(hd:Drops δ 9 y):
  P∣(pderiv 1 P)^10:=by
 obtain⟨R,hr,he,hdiv⟩:=square_rate h hu hy 10
 have hh:φ R=0:=by
  have hz:δ^[10] y=0:=hd
  rw[hz,mul_zero] at he
  exact(mul_eq_zero.mp he.symm).resolve_right hn
 have hc:(oddSteps 10:E)≠0:=by
  rw[show oddSteps 10=(6081075:ℕ) by decide,Int.cast_natCast,Ne,CharP.cast_eq_zero_iff E 2130706433]
  decide
 have hi:IsUnit (C (oddSteps 10:E):MvPolynomial Coord E):=(isUnit_iff_ne_zero.mpr hc).map C
 have he':R=0:=by by_contra hf;exact low_ne hp hH hr hf hh
 rw[he',zero_sub,dvd_neg] at hdiv
 exact hi.dvd_mul_left.mp hdiv
theorem Flow.linear_restriction[CharP Φ 2130706433][CharP E 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pderiv 3 H)≠0)
  (hd:H.degreeOf 3=2)(hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀)(hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hall:z∈IntermediateField.adjoin (base φ 2) {φ G})
  (ha:active A₀ 0)(hb:β₀∈base φ 2)(hc:γ₀∈base φ 2)
  (hh:active P 1)(hh':active Q 1)
  (ha':φ A₀≠0)(hd':φ P≠0)
  (hl:P.degreeOf 1≤4)(hq:Q.degreeOf 1≤6)
  (h₁:(φ G)^2=φ Q+axis φ 2*φ P)
  (h₂:φ G=φ A₀*D₀ (axis φ 2)+(β₀+axis φ 2*γ₀)):
  P∣(pderiv 1 P)^10:=by
 obtain⟨δ,h,hδ⟩:=first_partial hp hφ hH
 obtain⟨Z₀,u₀,v₀,hZ,hu,hv,hn,he⟩:=normal_chart ht (quadratic_out hp hd hg) hz
  (hf.generated hφ hz hs (φ G)) hall
 have hx:Transcendental (base φ 2) (axis φ 2):=axis_trans (independent hp hH) 2
 obtain⟨h₀,h₁',h₂',h₃'⟩:=compare_axes hp hd hg hx hf h (short_base φ (ha.weaken Dp))
  hb hc (short_base φ hh) (short_base φ hh') hZ hu hv hn ha' hd' h₁ h₂ he
 have hA:δ (φ A₀)=0:=by
  rw[hδ _ (ha.weaken Dp),ha.silent Dp,map_zero]
 have h₄:=short_root hf h hZ hv hn hd' hA
  (vanish_rate hδ (hh.weaken Dp) hl) (vanish_rate hδ (hh'.weaken Dp) hq)
  h₀ h₁' h₂' h₃'
 apply power_constraint hp hH hδ (hh.weaken Dp) _ (mul_ne_zero hn hd') h₄
 rw[δ.leibniz,smul_eq_mul,smul_eq_mul]
 linear_combination φ P*h₁'
end Aster71.Plane
end
end
