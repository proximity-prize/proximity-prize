import ProximityPrize.SubmissionLower.Arc029
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import ProximityPrize.SubmissionLower.BevelSpan
import ProximityPrize.SubmissionLower.DoubleRowThree
set_option linter.all false

set_option Elab.async false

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
namespace Gate18
theorem low_ratio{r:Φ}(hr:r∈roofField φ):
  ∃P Q:MvPolynomial Coord E,P.degreeOf 3=0∧Q.degreeOf 3=0∧φ Q≠0∧φ P=r*φ Q:=by
 obtain⟨a,b,hab⟩:=(IntermediateField.mem_adjoin_simple_iff (base φ 2) r).mp hr
 have h (f:Polynomial (base φ 2)):Polynomial.aeval (axis φ 2) f∈floorRing φ:=by
  rw[floorRing,Algebra.adjoin_singleton_eq_range_aeval];exact⟨_,rfl⟩
 by_cases hb:Polynomial.aeval (axis φ 2) b=0
 · exact⟨0,1,by simp,by simp,by simp,by simp[hab,hb]⟩
 obtain⟨P,Q,hp,hq,hQ,hu⟩:=chart_floor (h a)
 obtain⟨R,S,hR,hS,hS',hv⟩:=chart_floor (h b)
 have hR':φ R≠0:=hv.trans_ne (mul_ne_zero hb hS')
 refine⟨P*S,R*Q,Graph.last_free (mult_active hp (hS.weaken (by decide))),
  Graph.last_free (mult_active hR (hq.weaken (by decide))),by rw[map_mul];exact mul_ne_zero hR' hQ,?_⟩
 rw[map_mul,map_mul,hu,hv,hab]
 field_simp
theorem no_quad(hp:Banner.principal φ H)(hh:3≤H.degreeOf 3)
  {r s:Φ}(hr:r∈roofField φ)(hs:s∈roofField φ):
  (axis φ 3)^2≠r*axis φ 3+s:=by
 intro h
 obtain⟨P,Q,hp₀,hq₀,hQ,hP⟩:=low_ratio hr
 obtain⟨R,S,hr₀,hs₀,hS,hR⟩:=low_ratio hs
 let Z₃:MvPolynomial Coord E:=MvPolynomial.X 3
 let L:=Z₃^2*(Q*S)
 let U:=(P*S)*Z₃+R*Q
 have hqc:Q≠0:=fun he=>hQ (by rw[he,map_zero])
 have hsc:S≠0:=fun he=>hS (by rw[he,map_zero])
 have hl:L.degreeOf 3=2:=by
  have hZ₃:Z₃≠0:=MvPolynomial.X_ne_zero _
  unfold L
  rw[degreeOf_mul_eq (pow_ne_zero 2 hZ₃) (mul_ne_zero hqc hsc),degreeOf_mul_eq hqc hsc,
   hq₀,hs₀,degreeOf_X_self_pow]
 have hu:U.degreeOf 3≤1:=by
  refine(degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · have hv:=degreeOf_mul_le 3 P S
    have hv':=degreeOf_mul_le 3 (P*S) Z₃
    rw[show Z₃.degreeOf 3=1 from degreeOf_X_self _] at hv'
    omega
  · have:=degreeOf_mul_le 3 R Q
    omega
 have hn:L-U≠0:=by
  intro h'
  rw[sub_eq_zero.mp h'] at hl
  omega
 have he:φ (L-U)=0:=by
  simp only[L,U,Z₃,map_sub,map_add,map_mul,map_pow,hP,hR]
  unfold axis at h
  rw[h]
  ring
 obtain⟨A,hA⟩:=(hp _).mp he
 have:=degreeOf_sub_le 3 L U
 rw[hA] at hn this
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at this
 omega
section
variable{K:Type} [Field K][Algebra K Φ](L:IntermediateField K Φ)
 {r s a b:Φ}
def pencil(z x:Φ):= ∃a b:Φ,a∈L∧b∈L∧x=a*z+b
theorem pencil.inv(hz:z∉L)(hr:r∈L)(hs:s∈L)(h:z^2=r*z+s)
  (hx:pencil L z x):pencil L z x⁻¹:=by
 obtain⟨a,b,ha,hb,rfl⟩:=hx
 by_cases ha':a=0
 · subst a;exact⟨0,b⁻¹,zero_mem _,inv_mem hb,by simp⟩
 have hu:a*z+b≠0:=fun he=>
  hz (show z∈L by rw[show z= -b/a from (eq_div_iff ha').mpr
   (by linear_combination he)];exact div_mem (neg_mem hb) ha)
 let B:=a*r+b
 have hB:B∈L:=add_mem (mul_mem ha hr) hb
 have hv:B-a*z≠0:=fun he=>
  hz (show z∈L by rw[show z=B/a from (eq_div_iff ha').mpr
   (by linear_combination -he)];exact div_mem hB ha)
 let C:=b*B-a^2*s
 have hC:C∈L:=sub_mem (mul_mem hb hB) (mul_mem (pow_mem ha _) hs)
 have he:(a*z+b)*(B-a*z)=C:=by
  unfold C B
  linear_combination -a^2*h
 have hC':C≠0:=he.symm.trans_ne (mul_ne_zero hu hv)
 refine⟨-a/C,B/C,div_mem (neg_mem ha) hC,div_mem hB hC,?_⟩
 field_simp
 linear_combination -he
theorem small_tower(hr:r∈L)(hs:s∈L)(h:z^2=r*z+s)
  (hy:y∈IntermediateField.adjoin K {z}):
  ∃u v:Φ,u∈L∧v∈L∧y^2=u*y+v:=by
 by_cases hz:z∈L
 · have hy':=(IntermediateField.adjoin_simple_le_iff.mpr hz) hy
   exact⟨0,y^2,zero_mem _,pow_mem hy' 2,by simp⟩
 have hh:pencil L z y:=by
  refine IntermediateField.adjoin_induction (F:=K)
   (motive:=fun a _=>pencil L z a) ?_ ?_ ?_ ?_ ?_ hy
  · rintro a rfl;exact⟨1,0,one_mem _,zero_mem _,by simp⟩
  · intro a;exact⟨0,_,zero_mem _,L.algebraMap_mem a,by simp⟩
  · rintro _ _ _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
    exact⟨a+c,b+d,add_mem ha hc,add_mem hb hd,by ring⟩
  · exact fun _ _=>pencil.inv L hz hr hs h
  · rintro _ _ _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
    exact⟨a*c*r+a*d+b*c,a*c*s+b*d,add_mem (add_mem (mul_mem (mul_mem ha hc) hr)
     (mul_mem ha hd)) (mul_mem hb hc),add_mem (mul_mem (mul_mem ha hc) hs) (mul_mem hb hd),
     by linear_combination a*c*h⟩
 obtain⟨a,b,ha,hb,rfl⟩:=hh
 exact⟨a*r+b+b,a^2*s-b*(a*r+b),add_mem (add_mem (mul_mem ha hr) hb) hb,
  sub_mem (mul_mem (pow_mem ha 2) hs) (mul_mem hb (add_mem (mul_mem ha hr) hb)),
  by linear_combination a^2*h⟩
end
section
local notation "K₂" => base φ 2
local notation "ι" => algebraMap K₂ Φ
theorem axis_large(hp:Banner.principal φ H)(hn:φ (pderiv 3 H)≠0)
  (hh:3≤H.degreeOf 3)(hy:axis φ 3∈IntermediateField.adjoin K₂ {z}):
  ∀P Q:Polynomial K₂,P.natDegree≤2→Q.natDegree≤2 →
   Polynomial.aeval z Q≠0→axis φ 2*Polynomial.aeval z Q≠Polynomial.aeval z P:=by
 intro P Q hP hQ hd he
 have hx:Transcendental K₂ (axis φ 2):=axis_trans (independent hp hn) 2
 have ha (R:Polynomial K₂) (hh:R.natDegree≤2):
   Polynomial.aeval z R=ι (R.coeff 0)+ι (R.coeff 1)*z+ι (R.coeff 2)*z^2:=by
  rw[Polynomial.aeval_eq_sum_range' (show R.natDegree<3 by omega)]
  simp[sum_range_succ,Algebra.smul_def]
 let T (i:ℕ):=axis φ 2*ι (Q.coeff i)-ι (P.coeff i)
 have hv (i:ℕ):T i∈roofField φ:=
  sub_mem (mul_mem (floor_le (floor_axis φ (by decide))) ((roofField φ).algebraMap_mem _))
   ((roofField φ).algebraMap_mem _)
 have hw (i:ℕ) (hT:T i=0):ι (Q.coeff i)=0:=by
  by_contra hf
  have h:axis φ 2=ι (P.coeff i/Q.coeff i):=by
   rw[map_div₀]
   exact(eq_div_iff hf).mpr (sub_eq_zero.mp hT)
  exact hx (h.symm ▸ isAlgebraic_algebraMap (x:=P.coeff i/Q.coeff i))
 rw[ha P hP,ha Q hQ] at he
 have hj:T 0+T 1*z+T 2*z^2=0:=by unfold T;linear_combination he
 by_cases hs:T 2=0
 · by_cases ht:T 1=0
   · have h₀:T 0=0:=by simpa[hs,ht] using hj
     apply hd
     rw[ha Q hQ,hw 0 h₀,hw 1 ht,hw 2 hs]
     simp
   have hz:z∈roofField φ:=by
    rw[show z= -T 0/T 1 from (eq_div_iff ht).mpr
     (by rw[hs] at hj;linear_combination hj)]
    exact div_mem (neg_mem (hv 0)) (hv 1)
   have hu:axis φ 3∈roofField φ:=(IntermediateField.adjoin_simple_le_iff.mpr hz) hy
   exact no_quad hp hh (zero_mem _) (pow_mem hu 2) (by simp)
 have hz:z^2=(-T 1/T 2)*z+(-T 0/T 2):=by
  field_simp
  linear_combination hj
 obtain⟨r,s,hr,hs,h⟩:=small_tower (roofField φ) (div_mem (neg_mem (hv 1)) (hv 2))
  (div_mem (neg_mem (hv 0)) (hv 2)) hz hy
 exact no_quad hp hh hr hs h
end
end Gate18
end Aster71.Plane
end
end
section
/-! The reciprocal chart bounds every exponent of a relation, without a
restriction on the degree of the last coordinate or the characteristic. -/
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
 {x y z:Φ}{c n m:ℕ}
namespace Slope18
def reciprocal(φ:MvPolynomial Coord E →ₐ[E] Φ):=
 Algebra.adjoin (base φ 2) ({(axis φ 2)⁻¹}:Set Φ)
theorem inv_axis(φ:MvPolynomial Coord E →ₐ[E] Φ):(axis φ 2)⁻¹∈reciprocal φ:=
 Algebra.subset_adjoin (Set.mem_singleton _)
theorem inv_base(hx:x∈base φ 2):x∈reciprocal φ:=
 (reciprocal φ).algebraMap_mem ⟨x,hx⟩
/-- With D' = X₂⁻¹D the base field moves polynomially in X₂⁻¹. -/
theorem inv_motion(hf:Flow φ d₀ D)(hx:axis φ 2≠0)(e:base φ 2):
  ((axis φ 2)⁻¹•D) (algebraMap (base φ 2) Φ e)∈reciprocal φ:=by
 let U:=(axis φ 2)⁻¹•D
 have hu (a:Φ):U a=(axis φ 2)⁻¹*D a:=rfl
 change U e.val∈reciprocal φ
 refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _=>U x∈reciprocal φ)
  ?_ ?_ ?_ ?_ ?_ e.property
 · rintro _ ⟨i,hi,rfl⟩
   obtain⟨hi,hj⟩:=hi
   rcases (show i=0∨i=1 by omega) with rfl|rfl
   · rw[hu,hf.next 0 (by decide)]
     exact mul_mem (inv_axis φ) (inv_base (base_axis φ (j:=1) ⟨by decide,by decide⟩))
   rw[hu,hf.next 1 (by decide)]
   change (axis φ 2)⁻¹*axis φ 2∈reciprocal φ
   rw[inv_mul_cancel₀ hx]
   exact one_mem _
 · intro a
   rw[hu,hf.start]
   exact mul_mem (inv_axis φ) (inv_base ((base φ 2).algebraMap_mem _))
 · intro x y _ _ ha hb
   rw[map_add]
   exact add_mem ha hb
 · intro x ha h
   rw[U.leibniz_inv,smul_eq_mul]
   exact mul_mem (neg_mem (pow_mem (inv_base (inv_mem ha)) _)) h
 intro x y ha hb h k
 rw[U.leibniz,smul_eq_mul,smul_eq_mul]
 exact add_mem (mul_mem (inv_base ha) k) (mul_mem (inv_base hb) h)
theorem inverse_integral(hf:Flow φ d₀ D)(hx:axis φ 2≠0)
  (ht:Transcendental (base φ 2) z)(hz:D z=0)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z}):
  IsIntegral (reciprocal φ) (axis φ 3/(axis φ 2)^3):=by
 let U:=(axis φ 2)⁻¹•D
 have hu:U z=0:=by change (axis φ 2)⁻¹*D z=0;rw[hz,mul_zero]
 have hh:=RegularMotion.derivative_integral ht hu
  (fun a=>integral_mem (reciprocal φ) ((reciprocal φ).algebraMap_mem a))
  (fun a=>integral_mem (reciprocal φ) (inv_motion hf hx a))
  (inv_mem hs) (integral_mem (reciprocal φ) (inv_axis φ))
 have he: -U (axis φ 2)⁻¹=axis φ 3/(axis φ 2)^3:=by
  change -((axis φ 2)⁻¹*D (axis φ 2)⁻¹)=_
  rw[D.leibniz_inv,smul_eq_mul,hf.next 2 (by decide),div_eq_mul_inv,←inv_pow]
  change -((axis φ 2)⁻¹*(-(axis φ 2)⁻¹^2*axis φ 3))=_
  ring
 rw[←he]
 exact hh.neg
theorem reciprocal_lift(hx:axis φ 2≠0)(ha:x∈reciprocal φ):
  Lifted φ true 0 x:=by
 refine Algebra.adjoin_induction (p:=fun x _=>Lifted φ true 0 x)
  ?_ (fun e=>Lifted.base e.property) (fun _ _ _ _=>Lifted.add)
  (fun _ _ _ _=>Lifted.mul) ha
 rintro _ rfl
 refine⟨1,MvPolynomial.X 2,kept_iff.mp (WeightCap.var 2),hx,?_,by simp,by simp,?_⟩
 · rw[map_one]
   exact(inv_mul_cancel₀ hx).symm
 intro _
 rw[cost_low _ (kept_iff.mp WeightCap.one),degreeOf_one]
 exact Nat.zero_le _
theorem inverse_tail(hx:axis φ 2≠0)
  (h:IsIntegral (reciprocal φ) (axis φ 3/(axis φ 2)^3)):
  ∃n:ℕ,0<n∧Lifted φ true (n-1) (-((axis φ 3/(axis φ 2)^3)^n)):=by
 apply Lifted.integral h
 · intro a
   exact reciprocal_lift hx a.property
 have h₂:active (MvPolynomial.X 2:MvPolynomial Coord E) 2:=kept_iff.mp (WeightCap.var 2)
 have h₂':active ((MvPolynomial.X 2:MvPolynomial Coord E)^3) 2:=
  kept_iff.mp ((kept_iff.mpr h₂).pow 3)
 refine⟨MvPolynomial.X 3,MvPolynomial.X 2^3,h₂',?_,?_,by rw[degreeOf_X_self],by simp,?_⟩
 · rw[map_pow]
   exact pow_ne_zero _ hx
 · rw[map_pow]
   exact(div_mul_cancel₀ _ (pow_ne_zero 3 hx)).symm
 intro _
 rw[degreeOf_X_self_pow]
 exact cap_equiv.mpr (WeightCap.var 3)
/-- Raising the last weight by c can add at most c times the last degree. -/
theorem shift_cost(P:MvPolynomial Coord E)(c:ℕ):
  cost (c+3) P≤cost 3 P+c*P.degreeOf 3:=by
 apply cost_upper
 intro ν hν
 rw[add_mul,add_comm (c*ν 3),←add_assoc]
 exact Nat.add_le_add (cost_lower 3 hν) (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hν))
theorem strict_cost(h:cost c Q<cost c P):cost c P≤cost c (P+Q):=by
 have hu:cost c (P+Q-Q)≤ max (cost c (P+Q)) (cost c Q):=
  cap_equiv.mpr ((cap_equiv.mp (le_max_left _ _)).sub (cap_equiv.mp (le_max_right _ _)))
 rw[add_sub_cancel_right] at hu
 exact(le_max_iff.mp hu).resolve_right h.not_ge
/-- Saturation of the shift bound passes to every nonzero factor. -/
theorem shift_factor(hn:P≠0)(hd:H∣P)
  (h:cost 3 P+c*P.degreeOf 3≤cost (c+3) P):
  cost 3 H+c*H.degreeOf 3≤cost (c+3) H:=by
 obtain⟨R,rfl⟩:=hd
 have ha:=left_ne_zero_of_mul hn
 have hb:=right_ne_zero_of_mul hn
 rw[cost_mul _ ha hb,degreeOf_mul_eq ha hb,mul_add,cost_mul _ ha hb] at h
 have:=shift_cost R c
 omega
theorem inverse_shift(hp:Banner.principal φ H)(hx:axis φ 2≠0)
  (hi:IsIntegral (reciprocal φ) (axis φ 3/(axis φ 2)^3))(hc:0<c):
  cost 3 H+c*H.degreeOf 3≤cost (c+3) H:=by
 obtain⟨n,hn,P,Q,hq,hQ,he,hp',_,hw⟩:=inverse_tail hx hi
 let T:=P*MvPolynomial.X 2^(3*n)
 let F:=Q*MvPolynomial.X 3^n+T
 have hQ':Q≠0:=fun e=>hQ (by rw[e,map_zero])
 have ht:T.degreeOf 3<n:=by
  refine(degreeOf_mul_le ..).trans_lt ?_
  rw[degreeOf_X_pow_of_ne _ (by decide)]
  omega
 have hd:F.degreeOf 3=n:=degree_relation hq hQ' ht
 have hF:F≠0:=by intro e;rw[e,degreeOf_zero] at hd;omega
 have hdiv:H∣F:=(hp F).mp (by
  unfold F T
  rw[map_add,map_mul,map_mul,map_pow,map_pow,he,div_pow,pow_mul]
  change φ Q*axis φ 3^n+(-(axis φ 3^n/((axis φ 2)^3)^n)*φ Q) *
   ((axis φ 2)^3)^n=0
  rw[neg_mul,neg_mul,mul_right_comm (_/_),div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hx))]
  ring)
 have ht₃:cost 3 T≤Q.degreeOf 2+3*n:=by
  have h₂:WeightCap (scale 3) 1 (MvPolynomial.X 2:MvPolynomial Coord E):=WeightCap.var _
  apply mul_cost (hw rfl)
  exact cap_equiv.mpr ((h₂.pow _).mono (by rw[mul_one]))
 have hu:cost 3 F≤Q.degreeOf 2+3*n:=add_cost (cost_head hq hQ' 3 n).le ht₃
 have hl:Q.degreeOf 2+(c+3)*n≤cost (c+3) F:=by
  rw[←cost_head hq hQ' (c+3) n]
  apply strict_cost
  rw[cost_head hq hQ',add_mul]
  have hs:=shift_cost T c
  have hc':=Nat.mul_lt_mul_of_pos_left ht hc
  omega
 apply shift_factor hF hdiv
 rw[hd]
 rw[add_mul] at hl
 omega
end Slope18
open Slope18
/-- At every monomial the degree in X₂ is at most three times the
distance from the top degree in X₃. -/
theorem support_of_not_multiplicity(hp:Banner.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hm:¬ Multiplicity φ δ 2):
  ∀ν∈H.support,ν 2+3*ν 3≤3*H.degreeOf 3:=by
 obtain⟨D,hD,hf⟩:=has_flow hd hn
 obtain⟨z,hz,ht,hs⟩:=fixed_generator hm
 have hx:Transcendental (base φ 2) (axis φ 2):=axis_trans (independent hp hn) 2
 have hi:=inverse_integral hD hx.ne_zero ht (hf _ hz) hs
 obtain⟨c,hc,ha⟩:=affine_cost hp (affine_integral hD ht (hf _ hz) hs)
 have hh:=(inverse_shift hp hx.ne_zero hi hc).trans ha
 rw[add_mul] at hh
 intro ν hν
 exact(cost_lower 3 hν).trans (by omega)
theorem width_of_not_multiplicity(hp:Banner.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)
  (hm:¬ Multiplicity φ δ 2):Banner.width H≤6*H.degreeOf 3:=by
 apply cap_equiv.mpr
 intro ν hν
 change Banner.tail ν≤_
 rw[Banner.tail_eq]
 have:=support_of_not_multiplicity hp hn hd hm ν hν
 omega
theorem degree_multiplicity(hp:Banner.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ):
  Multiplicity φ δ 2∨Banner.width H≤6*H.degreeOf 3:=
 or_iff_not_imp_left.mpr (width_of_not_multiplicity hp hn hd)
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
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
def pathD(d:Derivation ℤ E E):=dr d 1 (after (E:=E) 2)
theorem Flow.chain(hf:Flow φ d₀ D₀)(P:MvPolynomial Coord E):
  D₀ (φ P)=φ (pathD d₀ P)+φ TT*φ (pd 2 P)+D₀ (φ TT)*φ (pd 3 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>
  rw[show φ (C c)=algebraMap E Φ c from φ.commutes c]
  simp only[pathD,dr_C,hf.start,pderiv_C,one_mul,map_zero,mul_zero,add_zero]
  exact(φ.commutes _).symm
 | add p q hp hq=>
  simp only[map_add,hp,hq]
  ring
 | mul_X p i hp=>
  have hv:D₀ (φ (MvPolynomial.X i))=φ (pathD d₀ (MvPolynomial.X i)) +
    φ TT*φ (pd 2 (MvPolynomial.X i))+D₀ (φ TT)*φ (pd 3 (MvPolynomial.X i)):=by
   fin_cases i<;>simp[pathD,dr_X,pderiv_X,after]
   · exact hf.next 0 Dp
   · exact hf.next 1 Dp
   · exact hf.next 2 Dp
  rw[map_mul,D₀.leibniz,smul_eq_mul,smul_eq_mul,hp,hv,(pathD d₀).leibniz,
   smul_eq_mul,smul_eq_mul,pderiv_mul,pderiv_mul]
  simp only[map_add,map_mul]
  ring
theorem Flow.short_chain(hf:Flow φ d₀ D₀)(hp:active P 2):
  D₀ (φ P)=φ (pathD d₀ P)+φ TT*φ (pd 2 P):=by
 rw[hf.chain,hp.silent (show(2:Coord)<3 by decide),map_zero,mul_zero,add_zero]
def middle(H:MvPolynomial Coord E):=pd 3 H-pd 3 (pd 3 H)*TT
def rootPart(H:MvPolynomial Coord E):=
 (H+H)-pd 3 (pd 3 H)*TT*TT-(middle H*TT+middle H*TT)
theorem quad_ranges(hh:WeightCap w₁ n H)(hw:2*w₁ 3≤n):
  WeightCap w₁ (n-2*w₁ 3) (pd 3 (pd 3 H))∧WeightCap w₁ (n-w₁ 3) (middle H) ∧
  WeightCap w₁ n (rootPart H):=by
 have ha:=((hh.pd 3).pd 3).mono (show n-w₁ 3-w₁ 3≤n-2*w₁ 3 by omega)
 have ht:WeightCap w₁ (w₁ 3) TT:=WeightCap.var 3
 have hb:WeightCap w₁ (n-w₁ 3) (middle H):=(hh.pd 3).sub ((ha.mul ht).mono (by omega))
 have hl:=(hb.mul ht).mono (show n-w₁ 3+w₁ 3≤n by omega)
 exact⟨ha,hb,((hh.add hh).sub (((ha.mul ht).mul ht).mono (by omega))).sub (hl.add hl)⟩
theorem derivative_axis[CharP E 2130706433](hc:H.degreeOf 3<2130706433)
  (hd:pd 3 H=0):active H 2:=by
 intro i hi
 by_contra ht
 have he:i=3:=by omega
 subst i
 exact partial_drop hc (mem_vars_iff_degreeOf_ne_zero.mp hi) hd
theorem quad_active[CharP E 2130706433](hw:WeightCap Fin.val 6 H)(hb:H.totalDegree≤39):
  active (pd 3 (pd 3 H)) 0∧active (middle H) 2∧active (rootPart H) 2:=by
 obtain⟨h₁,h₂,h₃⟩:=quad_ranges hw Dp
 obtain⟨h₄,h₅,h₆⟩:=quad_ranges (WeightCap.of_total hb) Dp
 have ha:active (pd 3 (pd 3 H)) 0:=active_of_cap h₁
 have hb':active (middle H) 2:=by
  apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₅)) Dp)
  rw[middle,map_sub,pderiv_mul,ha.silent (show(0:Coord)<3 by decide)]
  simp
 refine⟨ha,hb',derivative_axis (lt_of_le_of_lt
  ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₆)) Dp) ?_⟩
 simp only[rootPart,map_sub,map_add,pderiv_mul,hb'.silent (show(2:Coord)<3 by decide),
  ha.silent (show(0:Coord)<3 by decide),pderiv_X_self]
 unfold middle
 ring
theorem val_axis(P:MvPolynomial Coord E)(i:Coord):
  i.val*P.degreeOf i≤P.weightedTotalDegree Fin.val:=by
 by_cases hn:P=0
 · simp[hn]
 obtain⟨ν,hν,hv⟩:=P.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun u=>u i)
 have he:=congrArg (Finsupp.weight (@Fin.val 4)) (Finsupp.single_add_erase i ν)
 rw[map_add,Finsupp.weight_single,smul_eq_mul] at he
 rw[degreeOf_eq_sup,hv,mul_comm]
 exact le_trans (Nat.le_add_right ..) <| he.le.trans <| Finset.le_sup (f:=Finsupp.weight Fin.val) hν
theorem affine_weight(hp:active P 1):
  P.weightedTotalDegree Fin.val≤P.degreeOf 1:=by
 refine Finset.sup_le fun ν hν=> ?_
 have he:ν 2=0:=by
  by_contra hn
  have:=hp 2 ((mem_vars_iff_mem_support _).mpr ⟨ν,hν,Finsupp.mem_support_iff.mpr hn⟩)
  contradiction
 have he':ν 3=0:=by
  by_contra hn
  have:=hp 3 ((mem_vars_iff_mem_support _).mpr ⟨ν,hν,Finsupp.mem_support_iff.mpr hn⟩)
  contradiction
 have hh:Finsupp.weight Fin.val ν=ν 1:=by
  rw[Finsupp.weight_eq_sum]
  simp[Fin.sum_univ_succ,he,he']
 rw[hh]
 exact degreeOf_le_iff.mp le_rfl _ hν
theorem univariate_degree(h:active P 0):P.weightedTotalDegree Fin.val=0:=by
 have hw:=affine_weight (h.weaken Dp)
 by_contra hn
 have:=h 1 (mem_vars_iff_degreeOf_ne_zero.mpr (by omega))
 contradiction
theorem short_decompose[CharP E 2130706433]
  (hp:active P 2)(hd:P.degreeOf 2≤1):
  active (pd 2 P) 1∧active (P-SS*pd 2 P) 1∧P=P-SS*pd 2 P+SS*pd 2 P:=by
 have he:(pd 2 P).degreeOf 2=0:=Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one ..).trans (by omega))
 have hs:active (pd 2 P) 1:=low_shorten (active_pd hp) he
 have hx:active SS 2:=by intro i hi;exact le_of_eq (by simpa using hi)
 refine⟨hs,low_shorten (kept_iff.mp ((kept_iff.mpr hp).sub ((kept_iff.mpr hx).mul
  (kept_iff.mpr (active_pd hp))))) ?_,by ring⟩
 have hc:=degreeOf_sub_le 2 P (SS*pd 2 P)
 have hr:=degreeOf_mul_le 2 SS (pd 2 P)
 rw[degreeOf_X_self,he] at hr
 by_contra hn
 apply partial_drop (by omega:(P-SS*pd 2 P).degreeOf 2<2130706433) hn
 rw[map_sub,pderiv_mul,hs.silent (show(1:Coord)<2 by decide),pderiv_X_self]
 ring
theorem full_field(hφ:Fractions φ.toRingHom)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {x})
  (ht:axis φ 3∈IntermediateField.adjoin (base φ 2) {x})(y:Φ):
  y∈IntermediateField.adjoin (base φ 2) {x}:=by
 let L:=IntermediateField.adjoin (base φ 2) ({x}:Set Φ)
 have hc:floorRing φ≤L.toSubalgebra:=Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs)
 have hu (i:Coord):axis φ i∈L:=by
  by_cases h:i=3
  · subst i;exact ht
  exact hc (floor_axis φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈L:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact hc (floor_active φ (kept_iff.mp (WeightCap.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hu i)
 obtain⟨P,Q,hq,he⟩:=hφ y
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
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
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
theorem Flow.linear_case [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (ha':φ A₀≠0)
  (hb:active B₁ 2) (hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (hdeg:Δ.degreeOf 2=1):
  pd 2 Δ∣(pd 1 (pd 2 Δ))^10:=by
 obtain⟨hl,hm,he⟩:=short_decompose hΔ hdeg.le
 let F:=pd 2 Δ
 let U:=Δ-SS*F
 have hn:φ F≠0:=low_ne hp hH (hl.weaken Dp) (partial_drop (by omega) (by omega))
 have hs₀:(φ G)^2=φ U+axis φ 2*φ F:=by
  rw[h₁];exact(congrArg φ he).trans (by rw[map_add,map_mul];rfl)
 let L:=IntermediateField.adjoin (base φ 2) ({φ G}:Set Φ)
 have hg₀:φ G∈L:=IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
 have hs':axis φ 2∈L:=by
  have hh:axis φ 2=((φ G)^2-φ U)/φ F:=(eq_div_iff hn).mpr (by rw[hs₀];ring)
  have hh₁:φ U∈L:=L.algebraMap_mem ⟨_,short_base φ hm⟩
  have hh₂:φ F∈L:=L.algebraMap_mem ⟨_,short_base φ hl⟩
  rw[hh]
  exact div_mem (sub_mem (pow_mem hg₀ 2) hh₁) hh₂
 have hv:floorRing φ≤L.toSubalgebra:=Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs')
 have ht':axis φ 3∈L:=by
  have he:axis φ 3=(φ G-φ B₁)/φ A₀:=by
   rw[eq_div_iff ha',h₂,map_add,map_mul,add_sub_cancel_right,mul_comm];rfl
  rw[he];exact div_mem (sub_mem hg₀ (hv (floor_active φ hb)))
   (hv (floor_active φ (ha.weaken Dp)))
 have hB:=val_bound B₁
 obtain⟨h₃,h₄,h₅⟩:=short_decompose hb (by omega)
 have hv':φ G=φ A₀*D₀ (axis φ 2)+(φ (B₁-SS*pd 2 B₁)+axis φ 2*φ (pd 2 B₁)):=by
  rw[show D₀ (axis φ 2)=φ TT from hf.next 2 Dp,h₂,map_add,map_mul,map_sub,map_mul];unfold axis;ring
 have hx:WeightCap Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
 have hx₀:WeightCap Fin.val 4 F:=hx.pd 2
 have hx₁:WeightCap Fin.val 6 U:=hx.sub ((WeightCap.var 2).mul hx₀)
 have ht₀:F.degreeOf 1≤4:=by simpa using (val_axis F 1).trans (show F.weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hx₀)
 have ht₁:U.degreeOf 1≤6:=by simpa using (val_axis U 1).trans (show U.weightedTotalDegree Fin.val≤6 from Finset.sup_le_iff.mpr hx₁)
 exact hf.linear_restriction hp hφ hH hd hg hz ht hs (full_field hφ hs' ht' z) ha
  (short_base φ h₄) (short_base φ h₃) hl hm ha' hn ht₀ ht₁ hs₀ hv'
theorem low_two (h:active P 1):P.degreeOf 2=0:=by
 by_contra hn
 have hh:=h 2 (mem_vars_iff_degreeOf_ne_zero.mpr hn)
 contradiction
theorem Flow.slope_price [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (ha':φ A₀≠0)
  (hb:active B₁ 2) (hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (hΔ':Δ=P*Q) (hn:Δ≠0)
  (hh:P.degreeOf 2<Q.degreeOf 2) (hsq:Squarefree P):
  P.weightedTotalDegree Fin.val≤2:=by
 have hdg:Δ.degreeOf 2=P.degreeOf 2+Q.degreeOf 2:=by
  rw[hΔ'] at hn ⊢
  exact degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
 by_cases hu:2≤Δ.degreeOf 2
 · rw[hΔ'] at hn hu hw
   exact(affine_small hn hh hu hw).1
 have he:Δ.degreeOf 2=1:=by omega
 have hD:=hf.linear_case hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he
 have h₀:active P 1:=low_shorten
  (low_factor (by rwa[←hΔ']) (by rwa[←hΔ']:P*Q≠0)).1 (by omega)
 have he':pd 2 Δ=P*pd 2 Q:=by
  rw[hΔ',pderiv_mul,h₀.silent (show(1:Coord)<2 by decide),zero_mul,zero_add]
 have hx:pd 2 Δ≠0:=partial_drop (by omega) (by omega)
 have hy:(pd 2 Δ).degreeOf 1≤4:=by
  have hh₀:WeightCap Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
  have hh₁:WeightCap Fin.val 4 (pd 2 Δ):=hh₀.pd 2
  simpa using (val_axis (pd 2 Δ) 1).trans
   (show(pd 2 Δ).weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hh₁)
 rw[he'] at hD hx hy
 exact(affine_weight h₀).trans (short_factor hsq hx hy hD)
def transportD (d:Derivation ℤ E E) (A B:MvPolynomial Coord E):
  Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E):=
 A•pathD d-B•(pd 2).restrictScalars ℤ
theorem transportD_apply (d:Derivation ℤ E E) (A B F:MvPolynomial Coord E):
  transportD d A B F=A*pathD d F-B*pd 2 F:=rfl
theorem Flow.clear_transport (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0) (hf:Flow φ d₀ D₀) (hz:D₀ z=0)
  (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (hb:active B₁ 2) (hΔ:active Δ 2)
  (hg:φ G≠0) (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁):
  ∃Q:MvPolynomial Coord E,active Q 1∧Q≠0∧Δ∣(A₀*pathD d₀ Δ-B₁*pd 2 Δ)^2*Q:=by
 have hw:active (A₀*pathD d₀ Δ-B₁*pd 2 Δ) 2:=kept_iff.mp
  ((kept_iff.mpr (mult_active (ha.weaken Dp) hΔ.shifted)).sub
   (kept_iff.mpr (mult_active hb (active_pd hΔ))))
 have hb':active (A₀+A₀) 2:=
  kept_iff.mp ((kept_iff.mpr (ha.weaken Dp)).add (kept_iff.mpr (ha.weaken Dp)))
 have hc':active (-(pd 2 Δ)) 2:=
  kept_iff.mp ((kept_iff.mpr (active_pd hΔ)).neg)
 apply hf.clear_square hp hφ hH hz ht hs hg hΔ hw (floor_active φ hb') (floor_active φ hc') h₁
 have hv:=congrArg D₀ h₁
 rw[sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at hv
 rw[map_sub,map_mul,map_mul,map_add,map_neg]
 have hg':=congrArg φ h₂
 rw[map_add,map_mul] at hg'
 linear_combination -φ A₀*hv+φ (pd 2 Δ)*hg'
theorem Flow.quotients [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1) (hg':φ G≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (ha':φ A₀≠0)
  (hb:active B₁ 2) (hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (h₃:Δ=B₁^2-A₀*C₁):
  ∃R P Q U V:MvPolynomial Coord E,R∣A₀∧Δ=P*(R*Q) ∧
   0<Q.degreeOf 2∧P.weightedTotalDegree Fin.val≤2 ∧
   U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ∧Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁:=by
 obtain⟨W,hW,hnW,hsq⟩:=hf.clear_transport hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
 have h₀:A₀≠0:=fun h=>ha' (by rw[h,map_zero])
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hg' (h₁.trans (by rw[h,map_zero]))
 obtain⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩:=
  common_sheet (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=pathD d₀ Δ) h₀
   (by rwa[←h₃]) (by rwa[←h₃])
 rw[←h₃] at he
 have htop:P.degreeOf 2<(R*Q).degreeOf 2:=hf.half hp hφ hH hz ht hs hg'
  (by rwa[he]) hW hnW (h₁.trans (congrArg φ he.symm)) (quadratic_out hp hd hg) hdiv
 have hn':P*(R*Q)≠0:=he.symm ▸ hn
 have hrq:=right_ne_zero_of_mul hn'
 have hu':U*(R*Q)=transportD d₀ A₀ B₁ (P*(R*Q)):=by rw[he,transportD_apply,hu]
 have hs':=radical_velocity (left_ne_zero_of_mul hn') hrq hrel hu'
 have hw':=hf.slope_price hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he.symm hn htop hs'
 refine⟨R,P,Q,U,V,hr,he.symm,?_,hw',hu,hv⟩
 have hz':R.degreeOf 2=0:=by
  obtain⟨T,hT⟩:=hr
  have hh:=low_two (ha.weaken Dp)
  rw[hT] at hh h₀
  rw[degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
  omega
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop
 omega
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
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂ J₂:MvPolynomial Coord E}
def headRise (d:Derivation ℤ E E) (A B:MvPolynomial Coord E):=
 pathD d A*TT+(pathD d B+TT*pd 2 B)
def numerator (d:Derivation ℤ E E) (A B R P U V:MvPolynomial Coord E):=
 R*U*TT+V-2*(P*R)*headRise d A B
theorem numerator_formula (he:Δ=P*(R*Q))
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁):
  Q*numerator d₀ A₀ B₁ R P U₂ V₂ =
   pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁:=by
 unfold numerator
 linear_combination TT*hu+hv+2*headRise d₀ A₀ B₁*he
theorem Flow.velocity (hf:Flow φ d₀ D₀)
  (ha:active A₀ 0) (hA:φ A₀≠0) (hb:active B₁ 2) (hΔ:active Δ 2)
  (h₁:φ G^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (hg:φ G≠0) (h₃:Δ=B₁^2-A₀*C₁)
  (he:Δ=P*(R*Q))
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁):
  φ (numerator d₀ A₀ B₁ R P U₂ V₂)=φ (2*A₀*(P*R))*D₀ (φ TT):=by
 have hn:φ Δ≠0:=h₁ ▸ pow_ne_zero 2 hg
 have hnQ:φ Q≠0:=fun h=>hn (by rw[he,map_mul,map_mul,h,mul_zero,mul_zero])
 have hr:φ (headRise d₀ A₀ B₁)=D₀ (φ G)-φ A₀*D₀ (φ TT):=by
  rw[h₂,map_add,map_mul,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
   hf.short_chain (ha.weaken Dp),hf.short_chain hb,ha.silent (show(0:Coord)<2 by decide)]
  simp only[headRise,map_add,map_mul,map_zero]
  ring
 have h₅:=congrArg D₀ h₁
 rw[sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at h₅
 apply mul_left_cancel₀ hnQ
 rw[←map_mul,numerator_formula he hu hv,←h₂,map_sub,map_sub,map_mul,map_mul,
  map_mul,map_mul,hr]
 have h₆:Q*(2*A₀*(P*R))=2*A₀*Δ:=by rw[he];ring
 rw[←mul_assoc (φ Q),←map_mul φ Q,h₆,map_mul,map_mul]
 have h₂':=congrArg φ h₂
 rw[map_add,map_mul] at h₂'
 have h₃':=congrArg φ h₃
 rw[map_sub,map_pow,map_mul] at h₃'
 have h₇:φ (B₁*TT+C₁)= -φ G*φ TT:=by
  apply mul_left_cancel₀ hA
  rw[map_add,map_mul]
  linear_combination h₁+h₃'-(φ G+φ B₁)*h₂'
 rw[h₇,show φ 2=2 by rw[map_ofNat]]
 linear_combination -φ G*h₅+2*D₀ (φ G)*h₁
def swift (d:Derivation ℤ E E) (R S:MvPolynomial Coord E):Motion E Coord where
 D:=R
 R:=dr d 1 (after 3) R
 v:=fun i=>if i=3 then S else R*after 3 i
 value:=0
theorem swift_small (d:Derivation ℤ E E) (hD:WeightCap w₁ a R)
  (hV:WeightCap w₁ (w₁ 3+s) V₂) (h:a+t≤ s)
  (hc:w₁ 0≤ s)
  (hw:∀i,WeightCap w₁ (w₁ i+t) (after 3 i:MvPolynomial Coord E)):
  (swift d R V₂).Small w₁ s:=by
 refine⟨hD.mono (by omega),(dr_cap d 1 (after 3)
  (WeightCap.one.mono (Nat.zero_le _)) hw hD).mono h,?_,hc⟩
 intro i
 simp only[swift]
 split
 · subst i;exact hV
 exact(hD.mul (hw i)).mono (by omega)
theorem weight_cancel (hq:Q≠0) (hh:WeightCap w₁ (Q.weightedTotalDegree w₁+n) (Q*P)):
  WeightCap w₁ n P:=by
 by_cases hp:P=0
 · rw[hp];exact WeightCap.zero
 have he:(Q*P).weightedTotalDegree w₁≤Q.weightedTotalDegree w₁+n:=
  Finset.sup_le_iff.mpr hh
 rw[weightedTotalDegree_mul _ _ _ hq hp] at he
 exact Finset.sup_le_iff.mp (Nat.le_of_add_le_add_left he:P.weightedTotalDegree w₁≤n)
theorem fast_size
  (he:Δ=P*(R*Q)) (hn:Δ≠0)
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
  (ha:WeightCap w₁ (b-2*w₁ 3) A₀) (hb:WeightCap w₁ (b-w₁ 3) B₁)
  (hc:WeightCap w₁ b C₁)
  (hpr:WeightCap w₁ a (P*R)) (h₀:2*w₁ 3≤b) (h₁:w₁ 2+t=w₁ 3)
  (h₂:a+(b-2*w₁ 3)+t≤ s) (h₃:w₁ 0≤ s)
  (h₄:w₁ 2≤Δ.weightedTotalDegree w₁)
  (hw:∀i,WeightCap w₁ (w₁ i+t) (after 3 i:MvPolynomial Coord E)):
  (swift d₀ (2*A₀*(P*R)) (numerator d₀ A₀ B₁ R P U₂ V₂)).Small w₁ s:=by
 let k:=Δ.weightedTotalDegree w₁
 have hD:WeightCap w₁ k Δ:=Finset.sup_le_iff.mp le_rfl
 have next (i:Coord):WeightCap w₁ (w₁ i+t) (after 2 i:MvPolynomial Coord E):=by
  by_cases h:i<2
  · simpa only[after,dite_eq_left h,dite_eq_left (show i<3 by omega)] using hw i
  simp only[after,dite_eq_right h];exact WeightCap.zero
 have hS {n} {F:MvPolynomial Coord E} (h:WeightCap w₁ n F):
   WeightCap w₁ (n+t) (pathD d₀ F):=dr_cap d₀ _ _ (WeightCap.one.mono (Nat.zero_le _)) next h
 have htwo:WeightCap w₁ 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=w₁) (2:E)
 have he':Δ=P*R*Q:=by rw[he,mul_assoc]
 have hm:P*R*Q≠0:=he' ▸ hn
 have hq:=right_ne_zero_of_mul hm
 have hk:k≤Q.weightedTotalDegree w₁+a:=by
  unfold k
  rw[he',weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hm) hq,add_comm]
  exact Nat.add_le_add_left (show(P*R).weightedTotalDegree w₁≤a from Finset.sup_le_iff.mpr hpr) _
 have hx:WeightCap w₁ (w₁ 3) TT:=WeightCap.var 3
 have hkg:w₁ 2≤k:=h₄
 have hr:WeightCap w₁ (b-w₁ 2) (headRise d₀ A₀ B₁):=
  (((hS ha).mul hx).mono (by omega)).add (((hS hb).mono (by omega)).add
   ((hx.mul (hb.pd 2)).mono (by omega)))
 refine swift_small d₀ (((htwo.mul ha).mul hpr).mono (show 0+(b-2*w₁ 3)+a≤a+(b-2*w₁ 3) by omega))
  (weight_cancel hq ?_) h₂ h₃ hw
 rw[numerator_formula he hu hv]
 exact((((hS hD).mul (((ha.mul hx).mono (by omega)).add hb)).mono (by clear * - h₀ h₁ h₂ hk; omega)).sub
  (((hD.pd 2).mul (((hb.mul hx).mono (by omega)).add hc)).mono (by omega))).sub
   (((htwo.mul hD).mul hr).mono (by clear * - h₀ h₁ h₂ hk; omega))
structure Rapid (d:Derivation ℤ E E) (H:MvPolynomial Coord E) (b:ℕ)
  (R V:MvPolynomial Coord E):Prop where
 lower:active R 2
 first:(swift d R V).Small (fun _=>1) (3*b-5)
 second:(swift d R V).Small Fin.val 3
 regular:∀x:Coord→E,eval x H=0→eval x (pd 3 H)≠0→eval x (pd 3 (pd 3 H))≠0→eval x R≠0
 contact:H∣pd 3 H*V+R*dr d 1 (after 3) H
theorem end_formula (d:Derivation ℤ E E) (P:MvPolynomial Coord E):
  dr d 1 (after 3) P=pathD d P+TT*pd 2 P:=by
 simp only[pathD,dr_apply,next_after (i:=2) (a:=3) Dp]
 simp[add_mul,Finset.sum_add_distrib,ite_mul]
<;>ring
theorem rapid_contact (hp:Banner.principal φ H) (hH:φ (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hv:φ V₂=φ R*D₀ (φ TT)):
  H∣pd 3 H*V₂+R*dr d₀ 1 (after 3) H:=by
 apply(hp _).mp
 have he:φ H=0:=(hp _).mpr dvd_rfl
 have hh:=hf.chain H
 rw[he,map_zero] at hh
 rw[map_add,map_mul,map_mul,hv,end_formula,map_add,map_mul]
 linear_combination -φ R*hh
theorem rapid_nonzero [CharP E 2130706433]
  (he:Δ=P*(R*Q)) (h:Δ=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H))
  (x:Coord→E) (h₁:eval x H=0) (h₂:eval x (pd 3 H)≠0)
  (h₃:eval x (pd 3 (pd 3 H))≠0):
  eval x (2*pd 3 (pd 3 H)*(P*R))≠0:=by
 have hv:=congrArg (eval x) (h.symm.trans he)
 rw[map_sub,map_pow,map_mul,map_add,h₁,add_zero,mul_zero,sub_zero,
  ←mul_assoc P,map_mul] at hv
 have hn:=left_ne_zero_of_mul (show eval x (P*R)*eval x Q≠0 from hv ▸ pow_ne_zero 2 h₂)
 have htwo:(2:E)≠0:=by
  simpa only[Nat.cast_ofNat] using (show(↑(2:ℕ):E)≠0 by
   rw[Ne,CharP.cast_eq_zero_iff E 2130706433];decide)
 rw[map_mul,map_mul,map_ofNat];exact mul_ne_zero (mul_ne_zero htwo h₃) hn
theorem weighed_singleton (P:MvPolynomial Coord E):
  P.weightedTotalDegree (fun _=>1)=P.totalDegree:=by
 apply le_antisymm
 · exact Finset.sup_le_iff.mpr (WeightCap.of_total le_rfl)
 exact total_of_cap (Finset.sup_le_iff.mp le_rfl)
theorem Flow.rapid [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤39):
  ∃R V,Rapid d₀ H b R V:=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hu,hv⟩:=hf.quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 refine⟨L,F,hL,?_,?_,rapid_nonzero hf₁ he,rapid_contact hp hH hf hV⟩
 · obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
   have h₀:Δ.totalDegree≤2*b-2:=by
    apply total_of_cap
    rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
     ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
   have hpr:(P*R).totalDegree≤2*b-3:=by
    rw[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
    have hh:=degreeOf_le_totalDegree Q 2
    omega
   exact fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total hpr)
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change 2*b-3+(b-2*1)+0≤_;clear * - hbl hbh; omega) (by change 1≤_;omega)
    (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 exact fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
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
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable{R:MvPolynomial Coord E}
variable{U₂ V₂ J₂:MvPolynomial Coord E}
namespace ClearRate
variable{F G₀ X₀ Y₀:MvPolynomial Coord E}
theorem square_cut(hf:Prime F)(h:F^i∣P^2):F^((i+1)/2)∣P:=by
 by_cases hp:P=0
 · rw[hp];exact dvd_zero _
 have hu:=(FiniteMultiplicity.of_prime_left hf (pow_ne_zero 2 hp)).pow_dvd_iff_le_multiplicity.mp h
 rw[multiplicity_pow hf] at hu
 exact pow_dvd_of_le_multiplicity (by omega)
theorem product(h:F^i∣P)(h':F^j∣Q)(hl:k≤ i+j):F^k∣P*Q:=by
 apply dvd_trans (pow_dvd_pow F hl)
 rw[pow_add]
 exact mul_dvd_mul h h'
theorem drop(h:F^i∣P)(D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)):
  F^(i-1)∣D P:=by
 obtain⟨Q,rfl⟩:=h
 rw[D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
 exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _)
theorem keep(h:F^i∣P)(he:pd 2 F=0):F^i∣pd 2 P:=by
 obtain⟨Q,rfl⟩:=h
 rw[pderiv_mul,Derivation.leibniz_pow,he]
 simp
theorem clear(ha:A₀≠0)(ha':active A₀ 0)(hΔ:Δ≠0)
  (he:Δ=B₁^2-A₀*C₁)(hs:A₀∣(pd 2 B₁)^2)
  (hrel:Δ*Y₀=pd 2 Δ*X₀)
  (hc:X₀=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁):
  A₀∣Y₀:=by
 by_cases hy:Y₀=0
 · rw[hy];exact dvd_zero _
 apply(UniqueFactorizationMonoid.dvd_iff_multiplicity_le ha hy).mpr
 intro F hf
 let a:=multiplicity F A₀
 let m:=multiplicity F Δ
 have ha₀:F^a∣A₀:=pow_dvd_of_le_multiplicity le_rfl
 have hm₀:F^m∣Δ:=pow_dvd_of_le_multiplicity le_rfl
 by_cases hz:0<a
 case neg=>change a≤_;omega
 have hfa:F∣A₀:=(dvd_pow_self _ (by omega:a≠0)).trans ha₀
 have hf₂:pd 2 F=0:=by
  obtain⟨V,hV⟩:=hfa
  have hh:=low_two (ha'.weaken (by decide))
  rw[hV,degreeOf_mul_eq hf.ne_zero (right_ne_zero_of_mul (by rwa[←hV]:F*V≠0))] at hh
  exact pderiv_eq_zero_of_degreeOf_eq_zero (by omega)
 have heA:=ha'.silent (show(0:Coord)<2 by decide)
 have he':pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,map_sub,pderiv_mul,Derivation.leibniz_pow,heA]
  simp[smul_eq_mul,mul_assoc]
 have hp:=square_cut hf (ha₀.trans hs)
 have hB:F^((min m a+1)/2)∣B₁:=by
  apply square_cut hf
  rw[show B₁^2=Δ+A₀*C₁ by rw[he];ring]
  exact dvd_add ((pow_dvd_pow _ (min_le_left ..)).trans hm₀)
   (dvd_mul_of_dvd_left ((pow_dvd_pow _ (min_le_right ..)).trans ha₀) _)
 have hv:F^(m+a)∣pd 2 Δ*X₀:=by
  by_cases h:a≤m
  · have h₀:F^a∣Δ:=(pow_dvd_pow _ h).trans hm₀
    have h₁:F^1∣A₀*TT+B₁:=
     dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ hz).trans ha₀) _)
      ((pow_dvd_pow _ (by omega)).trans hB)
    have hd:F^a∣X₀:=by
     rw[hc]
     exact dvd_sub (dvd_sub (product (drop h₀ _) h₁ (by omega))
      (dvd_mul_of_dvd_left (keep h₀ hf₂) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₀ _) _)
    exact product (keep hm₀ hf₂) hd le_rfl
  have hd:F^((m+a+1)/2)∣pd 2 Δ:=by
   rw[he']
   exact dvd_sub (product (dvd_mul_of_dvd_right hB _) hp (by clear * - h; omega))
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans ha₀) _)
  have hX:X₀=A₀*(2*pathD d₀ B₁*(B₁*TT+C₁)-pathD d₀ C₁*(A₀*TT+B₁)
    + pd 2 C₁*(B₁*TT+C₁)+(pathD d₀ A₀+2*pd 2 B₁)*(C₁*TT)) -
    (pathD d₀ A₀+2*pd 2 B₁)*B₁*(C₁+2*B₁*TT):=by
   rw[hc,he',he,map_sub,Derivation.leibniz_pow,Derivation.leibniz]
   simp only[smul_eq_mul,nsmul_eq_mul,headRise]
   ring
  have hl:F^((m+a)/2)∣X₀:=by
   rw[hX]
   have hL:F^(a/2)∣pathD d₀ A₀+2*pd 2 B₁:=
    dvd_add ((pow_dvd_pow _ (by omega)).trans (drop ha₀ _))
     (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans hp) _)
   refine dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans ha₀) _)
    (dvd_mul_of_dvd_left (product hL hB ?_) _)
   omega
  exact product hd hl (by omega)
 rw[←hrel] at hv
 have hm:=FiniteMultiplicity.of_prime_left hf (mul_ne_zero hΔ hy)
 have heq:=hm.pow_dvd_iff_le_multiplicity.mp hv
 rw[multiplicity_mul hf hm] at heq
 change multiplicity F Δ+a≤ multiplicity F Δ+_ at heq
 exact Nat.le_of_add_le_add_left heq
end ClearRate
namespace ClearRate
variable[CharP E 2130706433]
theorem low_dvd(ha:active A₀ 0)(hn:A₀≠0)(hr:R∣A₀)(i:Coord)(hi:0< i):
  R.degreeOf i=0:=by
 obtain⟨V,hV⟩:=hr
 have hc:A₀.degreeOf i=0:=by
  by_contra he
  exact ha i (mem_vars_iff_degreeOf_ne_zero.mpr he) |>.not_gt hi
 rw[hV] at hn hc
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hc
 omega
theorem lead_square(ha:active A₀ 0)(hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁)(hl:Δ.degreeOf 2=1):
  A₀∣(pd 2 B₁)^2:=by
 have hA:=ha.silent (show(0:Coord)<2 by decide)
 have hc:pd 2 (pd 2 Δ)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 2 Δ;omega)
 have hb:pd 2 (pd 2 B₁)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by
   have:=degreeOf_pderiv_le_sub_one 2 B₁;have:=val_bound B₁;omega)
 have h:(2:E)≠0:=by
  rw[show(2:E)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433];decide
 have hi:IsUnit (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr h).map (C (σ:=Coord))
 apply hi.dvd_mul_left.mp
 rw[he,sq,map_sub,pderiv_mul,pderiv_mul,hA,zero_mul,zero_add,map_sub,
  map_add,pderiv_mul,pderiv_mul,pderiv_mul,hA,hb] at hc
 exact⟨pd 2 (pd 2 C₁),by linear_combination hc⟩
theorem large_companion[CharP E 2130706433](hP:Squarefree P)
  (hn:P*Q≠0)(hu:(P*Q).degreeOf 1≤4)
  (hd:P*Q∣(pderiv 1 (P*Q))^10):P.degreeOf 1≤Q.degreeOf 1:=by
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
theorem shorten(ha:active A₀ 0)(hn:A₀≠0)
  (hB:B₁.weightedTotalDegree Fin.val≤3)(he:Δ=B₁^2-A₀*C₁)
  (hr:R∣A₀)(hrel:Δ=P*(R*Q))(hΔ:Δ≠0)(hact:active Δ 2)(hw:Δ.weightedTotalDegree Fin.val≤6)
  (hP:Squarefree P)(hQ:0<Q.degreeOf 2)
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
  (hl:Δ.degreeOf 2=1)(hh:pd 2 Δ∣(pd 1 (pd 2 Δ))^10)
  (hL:2≤P.weightedTotalDegree Fin.val):
  ∃J K U:MvPolynomial Coord E,A₀=K*J ∧
   numerator d₀ A₀ B₁ R P U₂ V₂=K*U∧J.totalDegree+3≤Q.totalDegree ∧
   J.totalDegree+2≤(pd 2 Q).totalDegree∧pd 2 Δ=P*(R*pd 2 Q):=by
 have hPQ:P*(R*Q)≠0:=by rwa[←hrel]
 have hRQ:=right_ne_zero_of_mul hPQ
 have hR:=left_ne_zero_of_mul hRQ
 have h₂:R.degreeOf 2=0:=low_dvd ha hn hr _ (by decide)
 have h₂':P.degreeOf 2=0:=by
  rw[hrel,degreeOf_mul_eq (left_ne_zero_of_mul hPQ) hRQ,
   degreeOf_mul_eq hR (right_ne_zero_of_mul hRQ)] at hl
  omega
 have hp:=low_shorten (low_factor (by rwa[←hrel]:active (P*(R*Q)) 2) hPQ).1 h₂'
 have hlead:pd 2 Δ=P*(R*pd 2 Q):=by
  rw[hrel,pderiv_mul,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h₂',
   pderiv_eq_zero_of_degreeOf_eq_zero h₂,zero_mul,zero_add,zero_mul,zero_add]
 have hsize:(pd 2 Δ).degreeOf 1≤4:=by
  have hh₀:WeightCap Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
  have hh₁:WeightCap Fin.val 4 (pd 2 Δ):=hh₀.pd 2
  simpa using (val_axis (pd 2 Δ) 1).trans
   (show(pd 2 Δ).weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hh₁)
 have hne:pd 2 Δ≠0:=partial_drop (by omega) (by omega)
 let N:=numerator d₀ A₀ B₁ R P U₂ V₂
 have hadd:A₀∣pd 2 Q*N:=by
  apply clear hn ha hΔ he (lead_square ha hB he hl) _ (numerator_formula hrel hu hv)
  rw[hlead,hrel];unfold N;ring
 obtain⟨J,K,V,hA,hJ,hco⟩:=peel A₀ (pd 2 Q)
 have hk:K∣N:=by
  rw[hA,hJ,mul_assoc] at hadd
  rw[hA] at hn
  exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp hadd)
 obtain⟨U,hU⟩:=hk
 refine⟨J,K,U,(hA.trans (mul_comm ..)),hU,?_⟩
 rw[hlead] at hne hsize hh
 have hlarge:=large_companion hP hne hsize hh
 have hlead':=right_ne_zero_of_mul hne
 have hnot:=right_ne_zero_of_mul hlead'
 have hnot':J*V≠0:=by rwa[←hJ]
 have hsmall:J.degreeOf 1=0:=low_dvd ha hn ⟨K,hA⟩ _ (by decide)
 have hsmall':R.degreeOf 1=0:=low_dvd ha hn hr _ (by decide)
 have hval:=affine_weight hp
 rw[degreeOf_mul_eq hR hnot,hsmall',hJ,degreeOf_mul_eq (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot'),hsmall] at hlarge
 have hV:=degreeOf_le_totalDegree V 1
 have hstep:(pd 2 Q).totalDegree+1≤Q.totalDegree:=by
  obtain⟨x,hx,he⟩:=(pd 2 Q).support.exists_mem_eq_sup (support_nonempty.mpr hnot) Finsupp.degree
  have hy:=mem_support_iff.mp hx
  rw[coeff_pderiv] at hy
  have hz:=le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
  change Finsupp.degree (x+Finsupp.single (2:Coord) 1)≤Q.totalDegree at hz
  rw[map_add Finsupp.degree,Finsupp.degree_single] at hz
  exact(Nat.add_le_add_right he.le 1).trans hz
 have hQ':0<Q.totalDegree:=hQ.trans_le (degreeOf_le_totalDegree Q 2)
 rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')] at hstep
 refine⟨by omega,?_,hlead⟩
 rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')];omega
end ClearRate
theorem Flow.priced_quotients[CharP Φ 2130706433][CharP E 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2)(hg:G.degreeOf 3=1)(hg':φ G≠0)
  (hf:Flow φ d₀ D₀)(hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0)(ha':φ A₀≠0)
  (hb:active B₁ 2)(hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2)(hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ)(h₂:G=A₀*TT+B₁)
  (h₃:Δ=B₁^2-A₀*C₁):
  ∃R P Q U V:MvPolynomial Coord E,R∣A₀∧Δ=P*(R*Q) ∧
   0<Q.degreeOf 2∧P.weightedTotalDegree Fin.val≤2∧Squarefree P ∧
   P.degreeOf 2<(R*Q).degreeOf 2 ∧
   U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ∧Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁:=by
 obtain⟨W,hW,hnW,hsq⟩:=hf.clear_transport hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
 have h₀:A₀≠0:=fun h=>ha' (by rw[h,map_zero])
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hg' (h₁.trans (by rw[h,map_zero]))
 obtain⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩:=
  common_sheet (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=pathD d₀ Δ) h₀
   (by rwa[←h₃]) (by rwa[←h₃])
 rw[←h₃] at he
 have htop:P.degreeOf 2<(R*Q).degreeOf 2:=hf.half hp hφ hH hz ht hs hg'
  (by rwa[he]) hW hnW (h₁.trans (congrArg φ he.symm)) (quadratic_out hp hd hg) hdiv
 have hn':P*(R*Q)≠0:=he.symm ▸ hn
 have hrq:=right_ne_zero_of_mul hn'
 have hu':U*(R*Q)=transportD d₀ A₀ B₁ (P*(R*Q)):=by rw[he,transportD_apply,hu]
 have hs':=radical_velocity (left_ne_zero_of_mul hn') hrq hrel hu'
 have hw':=hf.slope_price hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he.symm hn htop hs'
 refine⟨R,P,Q,U,V,hr,he.symm,?_,hw',hs',htop,hu,hv⟩
 have hz':R.degreeOf 2=0:=by
  obtain⟨T,hT⟩:=hr
  have hh:=low_two (ha.weaken (by decide))
  rw[hT] at hh h₀
  rw[degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
  omega
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop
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
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable{R:MvPolynomial Coord E}
variable{U₂ V₂ J₂:MvPolynomial Coord E}
namespace Conic
def oddSteps(j:ℕ):ℕ→ℤ
 | 0=>1
 | n+1=>(2*j+1-2*n)*oddSteps j n
theorem square_rate(h:Evaluates φ δ)(hp:active P 2)
  (hy:2*φ P *δ y= (2*j+1)*δ (φ P)*y)(n:ℕ):
  ∃R:MvPolynomial Coord E,active R 2 ∧
   (2*φ P)^n*δ^[n] y=φ R*y ∧
   P∣R-C (oddSteps j n:E)*(pderiv 1 P)^n:=by
 induction n with
 | zero=>exact⟨1,kept_iff.mp WeightCap.one,by simp,by simp[oddSteps]⟩
 | succ n ih=>
  obtain⟨R,hr,he,hdiv⟩:=ih
  let B:=C (2*j+1-2*(n:E))*pderiv 1 P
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
     show φ B=(2*j+1-2*(n:Φ))*δ (φ P) by
      unfold B
      rw[map_mul,h _ hp,←algebraMap_eq,φ.commutes];simp[map_ofNat]]
    rw[map_mul φ (C 2*P),map_mul φ (C 2),show φ (C 2)=2 by rw[←algebraMap_eq,φ.commutes];simp[map_ofNat]]
    linear_combination 2*φ P*hh-δ^[n] y*h₀-n*(2*δ (φ P))*he+φ R*hy
  · have he':B*R+C 2*P*pderiv 1 R-C (oddSteps j (n+1):E)*(pderiv 1 P)^(n+1) =
      B*(R-C (oddSteps j n:E)*(pderiv 1 P)^n)+C 2*P*pderiv 1 R:=by
     unfold B
     rw[oddSteps,Int.cast_mul,map_mul,pow_succ]
     push_cast
     ring
    rw[he']
    exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
theorem power_constraint(hj:j≤11)[CharP E 2130706433]
  (hp:Banner.principal φ H)(hH:φ (pderiv 3 H)≠0)(h:Evaluates φ δ)
  (hu:active P 2)(hy:2*φ P *δ y= (2*j+1)*δ (φ P)*y)(hn:y≠0)(hd:Drops δ 23 y):
  P∣(pderiv 1 P)^24:=by
 obtain⟨R,hr,he,hdiv⟩:=square_rate h hu hy 24
 have hh:φ R=0:=by
  have hz:δ^[24] y=0:=hd
  rw[hz,mul_zero] at he
  exact(mul_eq_zero.mp he.symm).resolve_right hn
 have hc:(oddSteps j 24:E)≠0:=by
  rw[Ne,CharP.intCast_eq_zero_iff E 2130706433]
  interval_cases j<;>decide
 have hi:IsUnit (C (oddSteps j 24:E):MvPolynomial Coord E):=(isUnit_iff_ne_zero.mpr hc).map C
 have he':R=0:=by by_contra hf;exact low_ne hp hH hr hf hh
 rw[he',zero_sub,dvd_neg] at hdiv
 exact hi.dvd_mul_left.mp hdiv
variable{r₁:Φ}
def shift(δ:Derivation ℤ Φ Φ)(c:Φ):Φ →+ Φ where
 toFun:=fun x=>δ x-c*x
 map_zero':=by simp
 map_add' x y:=by rw[map_add];ring
theorem shift_apply(δ:Derivation ℤ Φ Φ)(c x:Φ):shift δ c x=δ x-c*x:=rfl
def Dies(δ:Derivation ℤ Φ Φ)(c:Φ)(n:ℕ)(x:Φ):=(shift δ c)^[n+1] x=0
namespace Dies
theorem zero(δ:Derivation ℤ Φ Φ)(c:Φ)(n:ℕ):Dies δ c n 0:=by
 induction n with
 | zero=>exact map_zero (shift δ c)
 | succ n ih=>unfold Dies at *;rw[Function.iterate_succ_apply',ih,map_zero]
theorem step:Dies δ r₁ (n+1) x↔Dies δ r₁ n (shift δ r₁ x):=
 by unfold Dies;rw[Function.iterate_succ_apply]
theorem add(h:Dies δ r₁ n x)(h':Dies δ r₁ n y):Dies δ r₁ n (x+y):=by
 induction n generalizing x y with
 | zero=>exact(map_add (shift δ r₁) x y).trans (by rw[show shift δ r₁ x=0 from h,show shift δ r₁ y=0 from h',zero_add])
 | succ n ih=>
  rw[step,map_add]
  exact ih (step.mp h) (step.mp h')
theorem sub(h:Dies δ r₁ n x)(h':Dies δ r₁ n y):Dies δ r₁ n (x-y):=by
 induction n generalizing x y with
 | zero=>exact(map_sub (shift δ r₁) x y).trans (by rw[show shift δ r₁ x=0 from h,show shift δ r₁ y=0 from h',sub_zero])
 | succ n ih=>
  rw[step,map_sub]
  exact ih (step.mp h) (step.mp h')
theorem mul{n m:ℕ}{x y:Φ}(h:Dies δ r₁ n x)(h':Drops δ m y):Dies δ r₁ (n+m) (x*y):=by
 have he (x y:Φ):shift δ r₁ (x*y)=x*δ y+y*shift δ r₁ x:=by
  rw[shift_apply,shift_apply,δ.leibniz,smul_eq_mul,smul_eq_mul];ring
 cases n with
 | zero=>
  rw[zero_add]
  have hx:shift δ r₁ x=0:=h
  induction m generalizing y with
  | zero=>
   change shift δ r₁ (x*y)=0
   rw[he,hx,show δ y=0 from h',mul_zero,mul_zero,add_zero]
  | succ m ih=>
   rw[step,he,hx,mul_zero,add_zero]
   exact ih (Drops.step.mp h')
 | succ n=>
  rw[Nat.succ_add,step,he,mul_comm y]
  refine add ?_ (mul (step.mp h) h')
  cases m with
  | zero=>rw[show δ y=0 from h',mul_zero];exact zero ..
  | succ m=>
   rw[show n+(m+1)=n+1+m by omega]
   exact mul h (Drops.step.mp h')
termination_by n+m
decreasing_by all_goals omega
end Dies
theorem force[CharP E 2130706433]
  (hp:Banner.principal φ H)(hH:φ (pd 3 H)≠0)(h:Evaluates φ δ)
  (hu:active P 2)(ha:Drops δ 2 (φ P))
  (he:(2*φ P)*r₁=δ (φ P))(hy:y≠0)
  (hd:Drops δ 12 y)(ht:Dies δ r₁ 11 y):
  P∣(pd 1 P)^24:=by
 let f:=shift δ r₁
 let F (i:ℕ):=(2*φ P)^i*f^[i] y
 have hr (i:ℕ):F (i+1)=2*φ P*δ (F i)-(2*i+1)*δ (φ P)*F i:=by
  have h₀:(2*φ P)*δ ((2*φ P)^i)=i*(2*φ P)^i*(2*δ (φ P)):=by
   cases i with
   | zero=>simp
   | succ k=>
    rw[δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,δ.leibniz,smul_eq_mul,smul_eq_mul]
    simp only[show δ 2=0 by rw[show(2:Φ)=1+1 by norm_num,map_add];simp,mul_zero,add_zero]
    rw[pow_succ];ring
  unfold F
  rw[Function.iterate_succ_apply',show f (f^[i] y)=δ (f^[i] y)-r₁*f^[i] y from rfl,
   δ.leibniz,smul_eq_mul,smul_eq_mul,pow_succ]
  linear_combination -(2*φ P)^i*f^[i] y*he-f^[i] y*h₀
 have hfd (i:ℕ):Drops δ (12+i) (F i):=by
  induction i with
  | zero=>simpa[F] using hd
  | succ i ih=>
   rw[hr]
   have h₂:Drops δ 0 (2:Φ):=by change δ 2=0;rw[show(2:Φ)=1+1 by norm_num,map_add];simp
   have hi:Drops δ 0 (2*i+1:Φ):=by
    change δ (2*(i:Φ)+1)=0
    rw[show(2*(i:Φ)+1)=((2*i+1:ℕ):Φ) by push_cast;rfl];simp[show δ 2=0 from h₂]
   have hj:Drops δ (11+i) (δ (F i)):=
    Drops.step.mp (by simpa only[show 11+i+1=12+i by omega] using ih)
   rw[show 12+i.succ=2+(11+i) by omega]
   refine Drops.sub ((h₂.left ha).mul hj) ?_
   rw[show 2+(11+i)=1+(12+i) by omega]
   exact(hi.left (Drops.step.mp ha)).mul ih
 have hall (i:ℕ) (hi:i≤12):F i≠0∨P∣(pd 1 P)^24:=by
  induction i with
  | zero=>left;simpa[F] using hy
  | succ i ih=>
   rcases ih (by omega) with hn|hn
   · by_cases hf:F (i+1)=0
     · rw[hr,sub_eq_zero] at hf
       exact Or.inr (power_constraint (j:=i) (by omega) hp hH h hu hf hn ((hfd i).up (by omega)))
     exact Or.inl hf
   exact Or.inr hn
 have hf:F 12=0:=by unfold F;rw[show f^[12] y=0 from ht,mul_zero]
 exact(hall 12 le_rfl).resolve_left (not_not.mpr hf)
namespace Dies
theorem twisted{n m:ℕ}{x y:Φ}(h:Dies δ r₁ n x)(h':Dies δ r₁ m y):
  Dies δ (r₁+r₁) (n+m) (x*y):=by
 have he (x y:Φ):shift δ (r₁+r₁) (x*y)=x*shift δ r₁ y+y*shift δ r₁ x:=by
  rw[shift_apply,shift_apply,shift_apply,δ.leibniz,smul_eq_mul,smul_eq_mul];ring
 cases n with
 | zero=>
  rw[zero_add]
  have hx:shift δ r₁ x=0:=h
  induction m generalizing y with
  | zero=>
   change shift δ (r₁+r₁) (x*y)=0
   rw[he,hx,show shift δ r₁ y=0 from h',mul_zero,mul_zero,add_zero]
  | succ m ih=>
   rw[step,he,hx,mul_zero,add_zero]
   exact ih (step.mp h')
 | succ n=>
  rw[Nat.succ_add,step,he,mul_comm y]
  refine add ?_ (twisted (step.mp h) h')
  cases m with
  | zero=>rw[show shift δ r₁ y=0 from h',mul_zero];exact zero ..
  | succ m=>
   rw[show n+(m+1)=n+1+m by omega]
   exact twisted h (step.mp h')
termination_by n+m
decreasing_by all_goals omega
theorem plain{A:Φ}(h:Dies δ r₁ n x)(ha:A≠0)(hd:δ A=r₁*A):
  Drops δ n (x/A):=by
 have he (x:Φ):δ (x/A)=shift δ r₁ x/A:=by
  rw[δ.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,hd,shift_apply]
  field_simp
 induction n generalizing x with
 | zero=>
  change δ (x/A)=0
  rw[he,show shift δ r₁ x=0 from h,zero_div]
 | succ n ih=>
  rw[Drops.step,he]
  exact ih (step.mp h)
theorem pair{A:Φ}(h:Dies δ r₁ n x)(h':Dies δ r₁ n y)
  (ha:A≠0)(hd:2*A*r₁=δ A)(hl:Drops δ 2 A):
  Drops δ (n+n+2) (x*y):=by
 have hh:=((h.twisted h').plain ha (by rw[←hd];ring)).mul hl
 rwa[div_mul_cancel₀ _ ha] at hh
end Dies
theorem sum_drops{I:Type}(s:Finset I)(f:I→Φ)
  (h:∀i,Drops δ n (f i)):Drops δ n (∑i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>rw[Finset.sum_empty];exact Drops.zero ..
 | insert i s hi ih=>rw[Finset.sum_insert hi];exact(h i).add ih
end Conic
end Aster71.Plane
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.Conic
set_option backward.isDefEq.respectTransparency false
open Polynomial
open scoped Classical
variable{K Φ:Type} [Field K][Field Φ][Algebra K Φ]
variable{z x y:Φ}{D:Derivation ℤ Φ Φ}
variable{P Q F G U V:Polynomial K}
variable{a b c d k r:K}{e M:Derivation ℤ K K}
variable{n:ℕ}
local notation "ι" => algebraMap K Φ
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem degree_coeffDer(e:Derivation ℤ K K)(P:Polynomial K):
  (coeffDer e P).natDegree≤P.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[coeffDer_coeff,coeff_eq_zero_of_natDegree_lt hi,map_zero]
theorem commute(he:coeffDer e Q=0)(h:Q∣P):Q∣coeffDer e P:=by
 obtain⟨U,rfl⟩:=h
 rw[Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul]
 exact dvd_mul_right ..
theorem constant_coprime(Q:Polynomial K)(ha:a≠0):IsCoprime Q (C a):=
 ⟨0,C a⁻¹,by rw[zero_mul,zero_add,←map_mul,inv_mul_cancel₀ ha,map_one]⟩
def vary(e:Derivation ℤ K K)(r:K)(P:Polynomial K):=
 coeffDer e P-C r*P
theorem vary_coeff(e:Derivation ℤ K K)(r:K)(P:Polynomial K)(i:ℕ):
  (vary e r P).coeff i=shift e r (P.coeff i):=by
 rw[vary,coeff_sub,coeffDer_coeff,coeff_C_mul];rfl
theorem vary_bound(e:Derivation ℤ K K)(r:K)(P:Polynomial K):
  (vary e r P).natDegree≤P.natDegree:=
 (natDegree_sub_le ..).trans (max_le (degree_coeffDer e P) (natDegree_C_mul_le r P))
theorem tangent(he:coeffDer e Q=0)(hc:IsCoprime Q P)
  (ha:a≠0)(h₂:(2:K)≠0)(hr:2*a*r=e a)
  (hs:Q∣G^2-C a*P^2):
  Q∣P*vary e r G-G*coeffDer e P:=by
 have hc':IsCoprime Q (G^2):=by
  obtain⟨f,hf⟩:=hs
  rw[sub_eq_iff_eq_add.mp hf,add_comm,mul_comm Q]
  exact((constant_coprime Q ha).mul_right hc.pow_right).add_mul_right_right f
 have hd:=commute he hs
 rw[sq,sq,map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,coeffDer_C,←hr] at hd
 simp only[smul_eq_mul,map_mul,map_ofNat] at hd
 apply((constant_coprime Q h₂).mul_right ((IsCoprime.pow_right_iff (by decide:0<2)).mp hc')).dvd_of_dvd_mul_left
 rw[map_ofNat]
 convert dvd_sub (dvd_mul_of_dvd_right hd P)
  (dvd_mul_of_dvd_right hs (2*(coeffDer e P+C r*P))) using 1
 unfold vary
 ring
theorem next(he:coeffDer e Q=0)(hc:IsCoprime Q P)
  (ht:Q∣P*vary e r G-G*coeffDer e P)
  (h:Q∣P*U-G*V):Q∣P*vary e r U-G*coeffDer e V:=by
 have hd:=commute he h
 rw[map_sub,Derivation.leibniz,Derivation.leibniz] at hd
 simp only[smul_eq_mul] at hd
 apply hc.dvd_of_dvd_mul_left
 convert dvd_add (dvd_sub (dvd_mul_of_dvd_right hd P)
  (dvd_mul_of_dvd_right h (coeffDer e P+C r*P))) (dvd_mul_of_dvd_left ht V) using 1
 unfold vary
 ring
theorem vanish(he:coeffDer e Q=0)(hc:IsCoprime Q P)
  (ht:Q∣P*vary e r G-G*coeffDer e P)
  (h:Q∣P*U-G*V)(hu:U.natDegree<Q.natDegree)
  (hv:∀i,Drops e n (V.coeff i)):∀i,Dies e r n (U.coeff i):=by
 induction n generalizing U V with
 | zero=>
  have hz:coeffDer e V=0:=by
   ext i
   exact hv i
  have hh:=next he hc ht h
  rw[hz,mul_zero,sub_zero] at hh
  have hn:=eq_zero_of_dvd_of_natDegree_lt (hc.dvd_of_dvd_mul_left hh)
   ((vary_bound ..).trans_lt hu)
  intro i
  change shift e r _=0
  rw[←vary_coeff,hn,coeff_zero]
 | succ n ih=>
  intro i
  rw[Dies.step,←vary_coeff]
  exact ih (next he hc ht h) ((vary_bound ..).trans_lt hu)
   (fun i=>Drops.step.mp (hv i)) i
theorem fraction(ht:Transcendental K z)(hx:x∈IntermediateField.adjoin K {z}):
  ∃P Q:Polynomial K,IsCoprime Q P∧Q.Monic∧aeval z P=x*aeval z Q:=by
 obtain⟨R,hR⟩:=transfer_rat ht
 obtain⟨u,v,hx⟩:=(IntermediateField.mem_adjoin_simple_iff K x).mp hx
 let f:=aeval (RatFunc.X:RatFunc K) u/aeval (RatFunc.X:RatFunc K) v
 have hf:R f=x:=by
  rw[hx,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have h₁:aeval z f.denom≠0:=
  (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr f.denom_ne_zero
 have h₂:x=aeval z f.num/aeval z f.denom:=by
  rw[←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
  simpa only[RatFunc.aeval_X_left_eq_algebraMap,RatFunc.num_div_denom] using hf.symm
 exact⟨_,_,f.isCoprime_num_denom.symm,f.monic_denom,((eq_div_iff h₁).mp h₂).symm⟩
theorem integral(ht:Transcendental K z)(hx:x∈IntermediateField.adjoin K {z})
  (h:x^2=aeval z F):∃G:Polynomial K,aeval z G=x∧G^2=F:=by
 obtain⟨P,Q,hc,hm,he⟩:=fraction ht hx
 have hf:P^2=F*Q^2:=by
  apply transcendental_iff_injective.mp ht
  rw[map_mul,map_pow,map_pow,he,mul_pow,h]
 have hd:Q∣P^2:=by rw[hf];exact dvd_mul_of_dvd_right (dvd_pow_self Q (by decide)) _
 have hu:Q∣1:=hc.pow_right.dvd_of_dvd_mul_left (by rw[mul_one];exact hd)
 obtain⟨W,hw⟩:=hu
 have hval:aeval z (P*W)=x:=by rw[map_mul,he,mul_assoc,←map_mul,←hw,map_one,mul_one]
 refine⟨P*W,hval,transcendental_iff_injective.mp ht ?_⟩
 rw[map_pow,hval,h]
theorem root_pair(ht:Transcendental K z)(hx:x∈IntermediateField.adjoin K {z})
  (hy:y∈IntermediateField.adjoin K {z})
  (hs:y^2=ι a*x^2+ι b*x+ι c):
  ∃P Q G:Polynomial K,IsCoprime Q P∧Q.Monic∧aeval z P=x*aeval z Q ∧
   aeval z G=y*aeval z Q∧G^2=C a*P^2+C b*P*Q+C c*Q^2:=by
 obtain⟨P,Q,hc,hm,he⟩:=fraction ht hx
 have hq:aeval z Q∈IntermediateField.adjoin K {z}:=
  (IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨Q,1,by rw[map_one,div_one]⟩
 have hv:(y*aeval z Q)^2=aeval z (C a*P^2+C b*P*Q+C c*Q^2):=by
  simp only[map_add,map_mul,map_pow,aeval_C,he]
  rw[mul_pow,hs]
  ring
 obtain⟨G,hg,hg'⟩:=integral ht (mul_mem hy hq) hv
 exact⟨P,Q,G,hc,hm,he,hg,hg'⟩
theorem root_size(h:∀t:K,t^2≠a)
  (hs:G^2=C a*P^2+C b*P*Q+C c*Q^2):
  P.natDegree≤Q.natDegree:=by
 by_contra! hdeg
 have hn:P≠0:=by intro hf;rw[hf,natDegree_zero] at hdeg;omega
 have ha:a≠0:=by simpa using Ne.symm (h 0)
 have he:(C a*P^2).natDegree=2*P.natDegree:=by
  rw[natDegree_C_mul ha,natDegree_pow]
 have h₀:(C b*P*Q+C c*Q^2).natDegree<(C a*P^2).natDegree:=by
  apply(natDegree_add_le ..).trans_lt
  have hu:=natDegree_mul_le (p:=C b*P) (q:=Q)
  have h₁:=natDegree_C_mul_le b P
  have h₂:=natDegree_C_mul_le c (Q^2)
  rw[natDegree_pow] at h₂
  clear * - hdeg he hu h₁ h₂; omega
 have hv:(C b*P*Q+C c*Q^2).degree<(C a*P^2).degree:=by
  by_cases hz:C b*P*Q+C c*Q^2=0
  · rw[hz,degree_zero]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hn)))
  exact(natDegree_lt_natDegree_iff hz).mp h₀
 have hh:=congrArg leadingCoeff hs
 rw[add_assoc,leadingCoeff_add_of_degree_lt' hv,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,leadingCoeff_pow] at hh
 exact h (G.leadingCoeff/P.leadingCoeff) (by rw[div_pow,hh,mul_div_cancel_right₀ _ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hn))])
theorem centered(hm:Q.Monic)(hd:P.natDegree≤Q.natDegree)
  (hp:0<Q.natDegree):
  ∃U:Polynomial K, ∃t:K,P=U+C t*Q∧U.natDegree<Q.natDegree:=by
 let t:=P.coeff Q.natDegree
 refine⟨P-C t*Q,t,by ring,?_⟩
 have hh:=(natDegree_sub_le P (C t*Q)).trans (max_le hd (natDegree_C_mul_le _ _))
 by_contra! he
 have hv:(P-C t*Q).coeff Q.natDegree=0:=by
  rw[coeff_sub,coeff_C_mul,hm.coeff_natDegree,mul_one];exact sub_self _
 rw[←Nat.le_antisymm hh he,coeff_natDegree,leadingCoeff_eq_zero] at hv
 rw[hv,natDegree_zero] at he
 omega
theorem monic_short(hm:Q.Monic)(hq:0<Q.natDegree):
  (coeffDer M Q).natDegree<Q.natDegree:=by
 have hl:=degree_coeffDer M Q
 by_contra! h
 have hh:(coeffDer M Q).coeff Q.natDegree=0:=by
  rw[coeffDer_coeff,hm.coeff_natDegree,Derivation.map_one_eq_zero]
 rw[←Nat.le_antisymm hl h,coeff_natDegree,leadingCoeff_eq_zero] at hh
 rw[hh,natDegree_zero] at h
 omega
theorem eval_coeffs(hz:D z=0)(hd:∀t:K,D (ι t)=ι (M t)+x*ι (e t))(P:Polynomial K):
  D (aeval z P)=aeval z (coeffDer M P)+x*aeval z (coeffDer e P):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,hp,hq];ring
 | monomial n t=>
  have hw (d:Derivation ℤ K K):coeffDer d ((Polynomial.X:Polynomial K)^n)=0:=by
   ext i
   rw[coeffDer_coeff,coeff_X_pow,coeff_zero]
   split<;>simp
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,D.leibniz,hd,
   D.leibniz_pow,hz,smul_zero,nsmul_zero,smul_zero,zero_add,smul_eq_mul]
  rw[Derivation.leibniz,Derivation.leibniz,hw,hw,smul_zero,zero_add,
   zero_add,smul_eq_mul,smul_eq_mul,coeffDer_C,coeffDer_C,map_mul,map_mul,
   map_pow,aeval_X,aeval_C,aeval_C]
  ring
theorem velocity(ht:Transcendental K z)(hz:D z=0)
  (hd:∀t:K,D (ι t)=ι (M t)+x*ι (e t))
  (hv:y=ι d*D x+ι k*x+ι r)
  (hp:aeval z P=x*aeval z Q)(hg:aeval z G=y*aeval z Q):
  G*Q^2=C d*((coeffDer M P*Q-P*coeffDer M Q)*Q+(coeffDer e P*Q-P*coeffDer e Q)*P)+
   (C k*P+C r*Q)*Q^2:=by
 have hh:=congrArg D hp
 rw[eval_coeffs hz hd,D.leibniz,smul_eq_mul,smul_eq_mul,eval_coeffs hz hd] at hh
 apply transcendental_iff_injective.mp ht
 simp only[map_add,map_sub,map_mul,map_pow,aeval_C,hp,hg,hv]
 linear_combination -ι d*(aeval z Q)^2*hh
theorem fixed_denominator(hm:Q.Monic)(hc:IsCoprime Q P)
  (hq:0<Q.natDegree)(hd:d≠0)
  (hv:G*Q^2=C d*((coeffDer M P*Q-P*coeffDer M Q)*Q+(coeffDer e P*Q-P*coeffDer e Q)*P)+
   (C k*P+C r*Q)*Q^2):
  coeffDer e Q=0:=by
 have hdv:Q∣C d*P^2*coeffDer e Q:=by
  refine⟨C d*((coeffDer M P*Q-P*coeffDer M Q)+coeffDer e P*P)+(C k*P+C r*Q-G)*Q,?_⟩
  linear_combination hv
 have hh:=((constant_coprime Q hd).mul_right hc.pow_right).dvd_of_dvd_mul_left hdv
 exact eq_zero_of_dvd_of_natDegree_lt hh (monic_short hm hq)
theorem transverse{t:K}(hm:Q.Monic)(hc:IsCoprime Q P)
  (hd:d≠0)(hp:P=U+C t*Q)(hu:U.natDegree<Q.natDegree)
  (hv:G*Q^2=C d*((coeffDer M P*Q-P*coeffDer M Q)*Q+(coeffDer e P*Q-P*coeffDer e Q)*P)+
   (C k*P+C r*Q)*Q^2):
  coeffDer e Q=0∧coeffDer e U=coeffDer M Q ∧
   G=C d*(coeffDer M U+C t*coeffDer e U)+C (k+d*e t)*U+C (d*M t+(k+d*e t)*t+r)*Q:=by
 have hq:0<Q.natDegree:=by omega
 have he:=fixed_denominator hm hc hq hd hv
 have h₁:G*Q=C d*(coeffDer M P*Q+P*(coeffDer e U-coeffDer M Q)+P*C (e t)*Q)+
   (C k*P+C r*Q)*Q:=by
  apply mul_right_cancel₀ hm.ne_zero
  have h₀:coeffDer e P=coeffDer e U+Q*C (e t):=by
   rw[hp,map_add,Derivation.leibniz,he,smul_zero,zero_add,smul_eq_mul,coeffDer_C]
  rw[he,h₀] at hv
  linear_combination hv
 have hv':Q∣C d*P*(coeffDer e U-coeffDer M Q):=by
  refine⟨G-C d*(coeffDer M P+P*C (e t))-(C k*P+C r*Q),?_⟩
  linear_combination -h₁
 have hdiv:=((constant_coprime Q hd).mul_right hc).dvd_of_dvd_mul_left hv'
 have ht:=sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hdiv
  ((natDegree_sub_le ..).trans_lt (max_lt ((degree_coeffDer _ _).trans_lt hu) (monic_short hm hq))))
 refine⟨he,ht,mul_right_cancel₀ hm.ne_zero ?_⟩
 rw[hp,ht,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,coeffDer_C] at h₁
 rw[ht]
 simp only[map_add,map_mul]
 linear_combination h₁
theorem factor_drops(he:coeffDer e Q=0)(hn:Q≠0)
  (h:∀i,Drops e n ((Q*F).coeff i)):∀i,Drops e n (F.coeff i):=by
 induction n generalizing F with
 | zero=>
  have hv:coeffDer e (Q*F)=0:=by ext i;exact h i
  rw[Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul] at hv
  have hh:=(mul_eq_zero.mp hv).resolve_left hn
  intro i
  change e _=0
  rw[←coeffDer_coeff,hh,coeff_zero]
 | succ n ih=>
  have hh:coeffDer e (Q*F)=Q*coeffDer e F:=by
   rw[Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul]
  intro i
  rw[Drops.step,←coeffDer_coeff]
  exact ih (by intro j;rw[←hh];exact Drops.step.mp (h j)) i
theorem remainder_drops(he:coeffDer e Q=0)(hn:Q≠0)(ha:a≠0)
  (hr:2*a*r=e a)(ha':Drops e 2 a)
  (hg:∀i,Dies e r 2 (V.coeff i))(hp:∀i,Drops e 2 (U.coeff i))
  (hf:Q*F=V^2-C a*U^2):∀i,Drops e 6 (F.coeff i):=by
 apply factor_drops he hn
 intro i
 rw[hf,sq,sq,coeff_sub,coeff_C_mul,coeff_mul,coeff_mul]
 refine Drops.sub (sum_drops _ _ ?_) (Drops.mul (n:=2) (m:=4) ha' (sum_drops _ _ ?_))
 · intro j;exact(hg _).pair (hg _) ha hr ha'
 · intro j;exact(hp _).mul (hp _)
theorem minor_exists(hc:IsCoprime Q U)(hq:0<Q.natDegree)
  (hn:∀l:K,V≠C l*U):
  ∃i j,V.coeff i*U.coeff j-V.coeff j*U.coeff i≠0:=by
 by_contra! h
 have hpn:U≠0:=by
  intro hx
  rw[hx] at hc
  have hd:Q∣1:=by
   obtain⟨A,B,hb⟩:=hc
   rw[mul_zero,add_zero] at hb
   exact⟨A,by rw[←hb,mul_comm]⟩
  have:=natDegree_le_of_dvd hd one_ne_zero
  rw[natDegree_one] at this
  omega
 let j:=U.natDegree
 have hj:U.coeff j≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hpn
 apply hn (V.coeff j/U.coeff j)
 ext i
 rw[coeff_C_mul,div_mul_eq_mul_div,eq_div_iff hj]
 exact sub_eq_zero.mp (h i j)
theorem mixed(hm:Q.Monic)(he:coeffDer e Q=0)
  (hu:U.natDegree<Q.natDegree)(hv:V.natDegree<Q.natDegree)
  (hf:F=C a*U-C b*V+C c*Q)
  (hd:∀i,Drops e 6 (F.coeff i)):
  ∀i,Drops e 6 (a*U.coeff i-b*V.coeff i):=by
 have hc:Drops e 6 c:=by
  have hh:=hd Q.natDegree
  rw[hf,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   coeff_eq_zero_of_natDegree_lt hu,coeff_eq_zero_of_natDegree_lt hv,
   hm.coeff_natDegree,mul_zero,mul_zero,sub_zero,zero_add,mul_one] at hh
  exact hh
 intro i
 have hq:Drops e 0 (Q.coeff i):=by
  change e _=0
  rw[←coeffDer_coeff,he,coeff_zero]
 have hh:=(hd i).sub (hc.mul hq)
 rw[hf,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,add_sub_cancel_right] at hh
 exact hh
theorem eliminate{u v X₁ X₂ Y₁ Y₂ L t s:K}
  (h₂:(2:K)≠0)(ha:a≠0)(ha':Drops e 2 a)(hr:2*a*r=e a)
  (hb:Drops e 4 b)(hd:Drops e 0 d)
  (h₁:Dies e r 2 X₁)(h₂':Dies e r 2 X₂)
  (hu:Drops e 2 u)(hv:Drops e 2 v)
  (hy₁:Drops e 3 Y₁)(hy₂:Drops e 3 Y₂)
  (he:X₁=d*(Y₁+t*e u)+L*u)(hf:X₂=d*(Y₂+t*e v)+L*v)
  (hm₁:Drops e 6 ((2*a*t+b)*u-2*s*X₁))
  (hm₂:Drops e 6 ((2*a*t+b)*v-2*s*X₂))
  (hn:X₁*v-X₂*u≠0):
  ∃w,w≠0∧Dies e r 11 w∧Drops e 12 w:=by
 let W:=X₁*v-X₂*u
 have hw:Dies e r 4 W:=(h₁.mul hv).sub (h₂'.mul hu)
 have hc:Drops e 0 (2:K):=by change e 2=0;rw[show(2:K)=1+1 by norm_num,map_add];simp
 have hA:=hc.left ha'
 refine⟨W*W*(2*a),mul_ne_zero (mul_ne_zero hn hn) (mul_ne_zero h₂ ha),?_,
  (hw.pair hw ha hr ha').mul hA⟩
 have hW:W=d*(Y₁*v-Y₂*u)+t*(d*(e u*v-e v*u)):=by
  unfold W;rw[he,hf];ring
 have hJ:X₁*((2*a*t+b)*v-2*s*X₂)-X₂*((2*a*t+b)*u-2*s*X₁)=(2*a*t+b)*W:=by
  unfold W;ring
 have hj:Dies e r 8 ((2*a*t+b)*W):=by
  rw[←hJ];exact(h₁.mul hm₂).sub (h₂'.mul hm₁)
 have hi:Drops e 3 (d*(e u*v-e v*u)):=hd.left
  (((Drops.step.mp hu).mul hv).sub ((Drops.step.mp hv).mul hu))
 have hl:Drops e 5 (d*(Y₁*v-Y₂*u)):=hd.left ((hy₁.mul hv).sub (hy₂.mul hu))
 convert (hw.mul ((hA.mul hl).sub (hb.mul hi))).add (hj.mul hi) using 1
 linear_combination W*(2*a)*hW
theorem conic_minor(ht:Transcendental K z)(hz:D z=0)
  (hd:∀t:K,D (ι t)=ι (M t)+x*ι (e t))
  (hM:∀t n,Drops e n t→Drops e (n+1) (M t))
  (hx:x∈IntermediateField.adjoin K {z})(hy:y∈IntermediateField.adjoin K {z})
  (hx':∀t:K,x≠ι t)(hy':∀u v:K,y≠ι u*x+ι v)
  (h₂:(2:K)≠0)(hn:∀t:K,t^2≠a)
  (hb:Drops e 4 b)(ha':Drops e 2 a)
  (hs:y^2=ι a*x^2+ι b*x+ι c)
  (hv:y=ι d*D x+ι k*x+ι r)
  (hd₀:d≠0)(he₀:e d=0):
  ∃v,v≠0∧Dies e (e a/(2*a)) 11 v∧Drops e 12 v:=by
 obtain⟨P,Q,G,hc,hm,hp,hg,hs'⟩:=root_pair ht hx hy hs
 have he:=velocity ht hz hd hv hp hg
 have hdeg:=root_size hn hs'
 have ha:a≠0:=by simpa using Ne.symm (hn 0)
 have hnq:aeval z Q≠0:=(map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hm.ne_zero
 have hq:0<Q.natDegree:=by
  by_contra! h
  have h₀:P=C (P.coeff 0):=eq_C_of_natDegree_eq_zero (by omega)
  have h₁:Q=C (Q.coeff 0):=eq_C_of_natDegree_eq_zero (by omega)
  rw[h₁,aeval_C] at hnq
  rw[h₀,h₁,aeval_C,aeval_C] at hp
  exact hx' (P.coeff 0/Q.coeff 0) (by rw[map_div₀,hp,mul_div_cancel_right₀ _ hnq])
 obtain⟨U,t,hu,hl⟩:=centered hm hdeg hq
 obtain⟨hq₀,h₁,h₂'⟩:=transverse hm hc hd₀ hu hl he
 let L:=k+d*e t
 let J:=d*M t+L*t+r
 let V:=C d*(coeffDer M U+C t*coeffDer e U)+C L*U
 have hg':G=V+C J*Q:=h₂'
 have hc':IsCoprime Q U:=by
  rw[hu] at hc
  simpa[add_assoc] using hc.add_mul_right_right (-C t)
 let E₁:=C (2*a*t+b)*U-C (2*J)*V+C (a*t^2+b*t+c-J^2)*Q
 have he₁:Q*E₁=V^2-C a*U^2:=by
  rw[hu,hg'] at hs'
  unfold E₁
  simp only[map_add,map_sub,map_mul,map_pow,map_ofNat]
  linear_combination -hs'
 have hs₀:Q∣V^2-C a*U^2:=⟨E₁,he₁.symm⟩
 have hdu (i:ℕ):Drops e 2 (U.coeff i):=by
  have hh:=congrArg (fun f:Polynomial K=>f.coeff i) h₁
  change e (U.coeff i)=M (Q.coeff i) at hh
  rw[Drops.step,hh]
  have hq':e (Q.coeff i)=0:=by rw[←coeffDer_coeff,hq₀,coeff_zero]
  exact hM _ 0 hq'
 have hdegV:V.natDegree<Q.natDegree:=by
  refine(natDegree_add_le ..).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt ?_)
   ((natDegree_C_mul_le _ _).trans_lt hl))
  exact(natDegree_add_le ..).trans_lt (max_lt ((degree_coeffDer _ _).trans_lt hl)
   ((natDegree_C_mul_le _ _).trans_lt ((degree_coeffDer _ _).trans_lt hl)))
 have hLambda:2*a*(e a/(2*a))=e a:=by rw[mul_div_cancel₀ _ (mul_ne_zero h₂ ha)]
 have hgv:=vanish hq₀ hc' (tangent hq₀ hc' ha h₂ hLambda hs₀)
  (U:=V) (V:=U) (by rw[mul_comm U,sub_self];exact dvd_zero _) hdegV hdu
 have hmix:=mixed hm hq₀ hl hdegV (show E₁=C (2*a*t+b)*U-C (2*J)*V+C (a*t^2+b*t+c-J^2)*Q from rfl)
  (remainder_drops hq₀ hm.ne_zero ha hLambda ha' hgv hdu he₁)
 have hlv:∀l:K,V≠C l*U:=by
  intro l hv'
  apply hy' l (J-l*t)
  apply mul_right_cancel₀ hnq
  rw[←hg,hg',hv',map_add,map_mul,map_mul,aeval_C,aeval_C,map_sub,map_mul]
  rw[hu,map_add,map_mul,aeval_C] at hp
  linear_combination ι l*hp
 obtain⟨i,j,hij⟩:=minor_exists hc' hq hlv
 have hi (i:ℕ):V.coeff i=d*(M (U.coeff i)+t*e (U.coeff i))+L*U.coeff i:=by
  simp only[V,coeff_add,coeff_C_mul,coeffDer_coeff]
 exact eliminate h₂ ha ha' hLambda hb he₀ (hgv i) (hgv j) (hdu i) (hdu j)
  (hM _ 2 (hdu i)) (hM _ 2 (hdu j)) (hi i) (hi j) (hmix i) (hmix j) hij
end Aster71.Plane.Conic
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
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable{R:MvPolynomial Coord E}
variable{U₂ V₂ J₂:MvPolynomial Coord E}
namespace Conic
def within(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)
  (h:∀{x:Φ},x∈base φ 2→δ x∈base φ 2):
  Derivation ℤ (base φ 2) (base φ 2) where
 toLinearMap:={
  toFun:=fun x=>⟨δ x,h x.property⟩
  map_add':=fun x y=>Subtype.ext (map_add δ (x:Φ) y)
  map_smul':=fun k x=>Subtype.ext (map_smul δ.toLinearMap k (x:Φ))
 }
 map_one_eq_zero':=Subtype.ext (Derivation.map_one_eq_zero δ)
 leibniz':=fun x y=>Subtype.ext (δ.leibniz (x:Φ) y)
theorem descend(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)
  (h:∀{x:Φ},x∈base φ 2→δ x∈base φ 2)
  (n:ℕ)(u:base φ 2):
  Drops (within φ δ h) n u↔Drops δ n (u:Φ):=by
 induction n generalizing u with
 | zero=>
  change within φ δ h u=0↔δ (u:Φ)=0
  exact⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
 | succ n ih=>
  rw[Drops.step,Drops.step,ih];rfl
theorem descend_shift(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)
  (h:∀{x:Φ},x∈base φ 2→δ x∈base φ 2)
  (n:ℕ)(c u:base φ 2):
  Dies (within φ δ h) c n u→Dies δ (c:Φ) n (u:Φ):=by
 induction n generalizing u with
 | zero=>
  change shift _ _ u=0→shift δ (c:Φ) (u:Φ)=0
  exact fun h=>congrArg Subtype.val h
 | succ n ih=>
  rw[Dies.step,Dies.step]
  exact ih _
theorem nonsquare(hp:Banner.principal φ H)(hH:φ (pd 3 H)≠0)
  (hact:active (P*Q) 2)
  (hP:Squarefree P)(hn:P*Q≠0)
  (hu:Q.degreeOf 1<P.degreeOf 1)(x:base φ 2):(x:Φ)^2≠φ (P*Q):=by
 intro he
 obtain⟨L,M,hl,hm,hnm,h⟩:=chart_base x.property
 have hm':M≠0:=fun h=>hnm (by rw[h,map_zero])
 have hx:L*L=P*Q*(M*M):=by
  apply low_injective hp hH
   (mult_active (hl.weaken Dp) (hl.weaken Dp))
   (mult_active hact (mult_active (hm.weaken Dp) (hm.weaken Dp)))
  rw[map_mul,map_mul,map_mul φ M,h,←he];ring
 obtain⟨R,S,T,h₀,h₁,hc⟩:=peel L M
 rw[h₁] at hm'
 have hv:S^2=P*Q*T^2:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul hm'))
  rw[h₀,h₁] at hx
  linear_combination hx
 have hs:P∣S:=(hP.dvd_pow_iff_dvd (by decide:2≠0)).mp (by
  rw[hv];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
 have hh:P∣Q:=by
  apply(hc.of_dvd_left hs).pow_right.dvd_of_dvd_mul_right (z:=T^2)
  obtain⟨U,hU⟩:=hs
  refine⟨U^2,mul_left_cancel₀ (left_ne_zero_of_mul hn) ?_⟩
  rw[hU] at hv
  linear_combination -hv
 obtain⟨U,hU⟩:=hh
 have hn':=right_ne_zero_of_mul hn
 rw[hU] at hn' hu
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')] at hu
 omega
set_option maxHeartbeats 4800000 in
theorem conic_rate[CharP Φ 2130706433][CharP E 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2)(hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀)(hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0)(ha':φ A₀≠0)
  (hb:active B₁ 2)(hb':B₁.weightedTotalDegree Fin.val≤3)
  (h₂:G=A₀*TT+B₁)(hα:active P 1)(hβ:active Q 1)
  (hγ:active R 1)(hP:P.degreeOf 1≤2)(hQ:Q.degreeOf 1≤4)
  (hns:∀t:base φ 2,(t:Φ)^2≠φ P)
  (hsq:(2*φ G)^2=φ P*axis φ 2^2+φ Q*axis φ 2+φ R):
  P∣(pd 1 P)^24:=by
 obtain⟨δ,h,hδ⟩:=first_partial hp hφ hH
 let K:=base φ 2
 let e:=within φ δ (fun {x} hx=>h.keeps hx)
 let M:=within φ (removeAxis φ D₀ δ) (fun {x} hx=>hf.removed h hx)
 have he (n:ℕ) (u:K):Drops e n u↔Drops δ n (u:Φ):=descend φ δ _ n u
 have hm (t:K) (n:ℕ) (ht:Drops e n t):Drops e (n+1) (M t):=by
  exact(he _ _).mpr (hf.bound_remove h t.property ((he _ _).mp ht))
 have hd₀ (t:K):D₀ (algebraMap K Φ t)=algebraMap K Φ (M t)+axis φ 2*algebraMap K Φ (e t):=
  (sub_add_cancel (D₀ (t:Φ)) (axis φ 2*δ t)).symm
 have hB:=val_bound B₁
 obtain⟨h₃,h₄,h₅⟩:=short_decompose hb (by omega)
 let a:K:=⟨φ P,short_base φ hα⟩
 let b:K:=⟨φ Q,short_base φ hβ⟩
 let c:K:=⟨φ R,short_base φ hγ⟩
 let d:K:=⟨2*φ A₀,mul_mem (by norm_num) (short_base φ (ha.weaken Dp))⟩
 let k:K:=⟨2*φ (pd 2 B₁),mul_mem (by norm_num) (short_base φ h₃)⟩
 let r:K:=⟨2*φ (B₁-SS*pd 2 B₁),mul_mem (by norm_num) (short_base φ h₄)⟩
 have hn₂:(2:Φ)≠0:=by
  rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
 have hnx:∀t:K,axis φ 2≠algebraMap K Φ t:=by
  intro t he
  have hu:Transcendental K (axis φ 2):=axis_trans (independent hp hH) 2
  exact hu (by rw[he];exact isIntegral_algebraMap.isAlgebraic)
 have hny:∀u v:K,2*φ G≠algebraMap K Φ u*axis φ 2+algebraMap K Φ v:=by
  intro u v he
  have hv:2*φ G∈floorRing φ:=by
   rw[he]
   exact add_mem (mul_mem (floor_base u.property) (floor_active φ
    (show active SS 2 from by intro i hi;exact le_of_eq (by simpa using hi)))) (floor_base v.property)
  have h₀:(2:Φ)⁻¹∈floorRing φ:=floor_base (inv_mem (by norm_num))
  have hu:=mul_mem h₀ hv
  rw[inv_mul_cancel_left₀ hn₂] at hu
  exact quadratic_out hp hd hg hu
 have hv:2*φ G=algebraMap K Φ d*D₀ (axis φ 2)+algebraMap K Φ k*axis φ 2+algebraMap K Φ r:=by
  change 2*φ G=2*φ A₀*D₀ (axis φ 2)+2*φ (pd 2 B₁)*axis φ 2+2*φ (B₁-SS*pd 2 B₁)
  rw[show D₀ (axis φ 2)=φ TT from hf.next 2 Dp,h₂,map_add,map_mul,map_sub,map_mul]
  unfold axis;ring
 have hd':d≠0:=fun h=>mul_ne_zero hn₂ ha' (congrArg Subtype.val h)
 have hed:e d=0:=by
  apply Subtype.ext
  change δ (2*φ A₀)=0
  rw[δ.leibniz,smul_eq_mul,smul_eq_mul,hδ _ (ha.weaken Dp),ha.silent Dp,map_zero,
   show δ 2=0 by rw[show(2:Φ)=1+1 by norm_num,map_add];simp]
  ring
 have hna:∀t:K,t^2≠a:=by
  intro t h
  exact hns t ((map_pow (algebraMap K Φ) t 2).symm.trans (congrArg (algebraMap K Φ) h))
 have hnk:(2:K)≠0:=by
  intro hh;apply hn₂
  simpa only[map_ofNat,map_zero] using congrArg (algebraMap K Φ) hh
 have hb₀:Drops e 4 b:=(he _ _).mpr (vanish_rate hδ (hβ.weaken Dp) hQ)
 have ha₀:Drops δ 2 (φ P):=vanish_rate hδ (hα.weaken Dp) hP
 obtain⟨v,hv₀,hw,hm'⟩:=conic_minor ht hz hd₀ hm hs
  (hf.generated hφ hz hs (2*φ G)) hnx hny hnk hna hb₀ ((he _ a).mpr ha₀) (c:=c) hsq hv hd' hed
 have hp₀:φ P≠0:=by simpa using Ne.symm (hns 0)
 have hw':Dies δ (δ (φ P)/(2*φ P)) 11 (v:Φ):=descend_shift φ δ (fun {x} hx=>h.keeps hx) 11 (e a/(2*a)) v hw
 exact force (r₁:=δ (φ P)/(2*φ P)) (y:=(v:Φ)) hp hH hδ (hα.weaken Dp) ha₀ (by rw[mul_div_cancel₀ _ (mul_ne_zero hn₂ hp₀)])
  (fun h=>hv₀ (Subtype.ext h)) ((he _ _).mp hm') hw'
theorem first_only[CharP E 2130706433]
  (hd:P.degreeOf 2≤4)(h:pd 2 (pd 2 P)=0):P.degreeOf 2≤1:=by
 have hh:=degreeOf_pderiv_le_sub_one 2 P
 have hj:(pd 2 P).degreeOf 2=0:=by
  by_contra he
  exact partial_drop (by omega) he h
 have hl:=degreeOf_mul_le 2 SS (pd 2 P)
 rw[degreeOf_X_self,hj] at hl
 have hv:=degreeOf_sub_le 2 P (SS*pd 2 P)
 have he:(P-SS*pd 2 P).degreeOf 2=0:=by
  by_contra he
  apply partial_drop (by omega) he
  rw[map_sub,pderiv_mul,pderiv_X_self,h];ring
 have hu:=degreeOf_add_le 2 (P-SS*pd 2 P) (SS*pd 2 P)
 rw[sub_add_cancel] at hu
 omega
theorem shape[CharP E 2130706433](hΔ:active Δ 2)(hw:WeightCap Fin.val 6 Δ)
  (hd:Δ.degreeOf 2=2)(hP:P=pd 2 (pd 2 Δ)+pd 2 (pd 2 Δ)):
  active P 1∧P≠0∧P.degreeOf 1≤2 ∧
  ∃Q R:MvPolynomial Coord E,active Q 1∧active R 1∧Q.degreeOf 1≤4 ∧
   Δ+Δ+(Δ+Δ)=P*SS^2+Q*SS+R:=by
 have hd':=degreeOf_pderiv_le_sub_one 2 Δ
 have hd'':=degreeOf_pderiv_le_sub_one 2 (pd 2 Δ)
 have hh:active (pd 2 (pd 2 Δ)) 1:=low_shorten (active_pd (j:=2) (active_pd (j:=2) hΔ)) (by omega)
 have hp:active P 1:=by
  rw[hP]
  exact kept_iff.mp ((kept_iff.mpr hh).add (kept_iff.mpr hh))
 have hs:active SS 2:=by intro i hi;exact le_of_eq (by simpa using hi)
 have hc:WeightCap Fin.val 2 P:=by
  rw[hP]
  exact((hw.pd 2).pd 2).add ((hw.pd 2).pd 2)
 have ht:=val_axis P 1
 have hvc:P.weightedTotalDegree Fin.val≤2:=Finset.sup_le_iff.mpr hc
 change 1*P.degreeOf 1≤_ at ht
 refine⟨hp,?_,by omega,?_⟩
 · have hn:pd 2 (pd 2 Δ)≠0:=by
    intro h;have:=first_only (by omega) h;omega
   have h₂:(2:E)≠0:=by
    rw[show(2:E)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433];decide
   rw[hP,←two_mul]
   exact mul_ne_zero (show(2:MvPolynomial Coord E)≠0 from by
    simpa only[map_ofNat] using (map_ne_zero_iff (C (σ:=Coord)) (C_injective _ _)).mpr h₂) hn
 let F:=Δ+Δ+(Δ+Δ)-SS*(SS*P)
 have hcap:WeightCap Fin.val 6 F:=
  ((hw.add hw).add (hw.add hw)).sub ((WeightCap.var 2).mul ((WeightCap.var 2).mul hc))
 have hact:active F 2:=
  kept_iff.mp (((kept_iff.mpr hΔ).add (kept_iff.mpr hΔ)).add
   ((kept_iff.mpr hΔ).add (kept_iff.mpr hΔ)) |>.sub
    (kept_iff.mpr (mult_active hs (mult_active hs (hp.weaken Dp)))))
 have hdeg:F.degreeOf 2≤1:=by
  have hl:F.weightedTotalDegree Fin.val≤6:=Finset.sup_le_iff.mpr hcap
  apply first_only (by have:=val_bound F;omega)
  unfold F
  simp only[map_sub,map_add,pderiv_mul,pderiv_X_self,hp.silent (show(1:Coord)<2 by decide),
   mul_zero,add_zero,one_mul]
  linear_combination -2*hP
 obtain⟨h₁,h₂,h₃⟩:=short_decompose hact hdeg
 refine⟨_,_,h₁,h₂,?_,?_⟩
 · have hv:WeightCap Fin.val 4 (pd 2 F):=hcap.pd 2
   simpa using (val_axis (pd 2 F) 1).trans
    (show(pd 2 F).weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hv)
 unfold F;ring
theorem degree_companion[CharP E 2130706433](hP:Squarefree P)
  (hn:P*Q≠0)(hu:(P*Q).degreeOf 1≤4)
  (hd:P*Q∣(pderiv 1 (P*Q))^24):P.degreeOf 1≤Q.degreeOf 1:=by
 have hp:=left_ne_zero_of_mul hn
 have hq:=right_ne_zero_of_mul hn
 have hh:P∣pderiv 1 (P*Q):=
  (hP.dvd_pow_iff_dvd (by decide:24≠0)).mp ((dvd_mul_right ..).trans hd)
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
theorem quadratic_price[CharP Φ 2130706433][CharP E 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2)(hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀)(hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0)(ha':φ A₀≠0)
  (hb:active B₁ 2)(hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2)(hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ)(h₂:G=A₀*TT+B₁)
  (hΔ':Δ=P*Q)(hn:Δ≠0)
  (hh:P.degreeOf 2<Q.degreeOf 2)(hsq:Squarefree P)(hdeg:Δ.degreeOf 2=2):
  P.weightedTotalDegree Fin.val≤1:=by
 have hn':P*Q≠0:=by rwa[←hΔ']
 have hu:P.degreeOf 2=0:=by
  rw[hΔ',degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')] at hdeg
  omega
 have hp₁:=low_shorten (low_factor (by rwa[←hΔ']) hn').1 hu
 let L:=pd 2 (pd 2 Q)+pd 2 (pd 2 Q)
 have he:P*L=pd 2 (pd 2 Δ)+pd 2 (pd 2 Δ):=by
  rw[hΔ',pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero hu,zero_mul,zero_add,pderiv_mul,
   pderiv_eq_zero_of_degreeOf_eq_zero hu,zero_mul,zero_add]
  unfold L;ring
 obtain⟨hl,hnl,hsize,R,F,hr,hf',hv,hshape⟩:=
  shape hΔ (Finset.sup_le_iff.mp hw) hdeg he
 by_contra! h
 have ht₀:=affine_weight hp₁
 have hd':=hsize
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hnl) (right_ne_zero_of_mul hnl)] at hd'
 have hu':L.degreeOf 1<P.degreeOf 1:=by omega
 have hv':(2*φ G)^2=φ (P*L)*axis φ 2^2+φ R*axis φ 2+φ F:=by
  have hh:=congrArg φ hshape
  simp only[map_add,map_mul,map_pow] at hh
  rw[map_mul φ P L]
  unfold axis
  linear_combination hh+4*h₁
 have hx:=conic_rate hp hφ hH hd hg hf hz ht hs ha ha' hb hb' h₂ hl hr hf' hsize hv
  (nonsquare hp hH (hl.weaken Dp) hsq hnl hu') hv'
 exact hu'.not_ge (degree_companion hsq hnl (by omega) hx)
end Conic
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
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂ J₂:MvPolynomial Coord E}
namespace ClearRate
variable {F K₁ N₁ J:MvPolynomial Coord E}
local notation "cap" => WeightCap (fun _ : Coord => 1)
theorem two [CharP E 2130706433]:(2:MvPolynomial Coord E)≠0:=by
 have h:(2:E)≠0:=by
  rw[show(2:E)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433];decide
 simpa only[map_ofNat] using (map_ne_zero_iff (C (σ:=Coord)) (C_injective _ _)).mpr h
theorem two_cap:cap 0 (2:MvPolynomial Coord E):=by
 simpa only[map_ofNat] using WeightCap.const (w:=fun _:Coord=>1) (2:E)
theorem path {n} (d:Derivation ℤ E E) (h:cap n F):cap n (pathD d F):=
 dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) (after_one 2) h
theorem first_bounds [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hC:cap b C₁) (hb:8≤b):
  2*(pd 2 B₁).totalDegree≤A₀.totalDegree+b-2 ∧
  (pd 2 Δ).totalDegree≤ max (B₁.totalDegree+(pd 2 B₁).totalDegree) (A₀.totalDegree+b-1) ∧
  2*B₁.totalDegree≤ max Δ.totalDegree (A₀.totalDegree+b):=by
 have h₀:=ha.silent (show(0:Coord)<2 by decide)
 have hc:pd 2 (pd 2 Δ)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 2 Δ;omega)
 have hb':pd 2 (pd 2 B₁)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by
   have:=degreeOf_pderiv_le_sub_one 2 B₁;have:=val_bound B₁;omega)
 have hh:pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀];ring
 have ha₁:=WeightCap.of_total (le_rfl:A₀.totalDegree≤_)
 have hb₁:=WeightCap.of_total (le_rfl:B₁.totalDegree≤_)
 refine⟨?_,?_,?_⟩
 · have eq:2*(pd 2 B₁*pd 2 B₁)=A₀*pd 2 (pd 2 C₁):=by
    rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀,zero_mul,zero_add,map_sub,
     map_add,pderiv_mul,pderiv_mul,pderiv_mul,h₀,hb'] at hc
    linear_combination hc
   by_cases hz:pd 2 B₁=0
   · simp[hz]
   have hv:cap (A₀.totalDegree+b-2) (2*(pd 2 B₁*pd 2 B₁)):=by
    rw[eq]
    exact(ha₁.mul ((hC.pd 2).pd 2)).mono (by change _+(b-1-1)≤_;omega)
   have hdeg:=total_of_cap hv
   rw[totalDegree_mul_of_isDomain two (mul_ne_zero hz hz),totalDegree_mul_of_isDomain hz hz] at hdeg
   omega
 · apply total_of_cap
   rw[hh]
   have ht:=WeightCap.of_total (le_rfl:(pd 2 B₁).totalDegree≤_)
   exact(((two_cap.mul hb₁).mul ht).mono (by omega)).sub
    ((ha₁.mul (hC.pd 2)).mono (by change A₀.totalDegree+(b-1)≤_;omega))
 by_cases hn:B₁=0
 · simp[hn]
 have hv:cap (max Δ.totalDegree (A₀.totalDegree+b)) (B₁*B₁):=by
  rw[←sq,sub_eq_iff_eq_add'.mp he.symm]
  exact((ha₁.mul hC).mono (le_max_right ..)).add
   ((WeightCap.of_total (le_rfl:Δ.totalDegree≤_)).mono (le_max_left ..))
 have hd:=total_of_cap hv
 rw[totalDegree_mul_of_isDomain hn hn] at hd
 omega
theorem lower_rate [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hA:A₀.totalDegree≤b-2) (hb₁:B₁.totalDegree≤b-1)
  (hC:cap b C₁) (hb:8≤b)
  (hn:K₁≠0) (hq:Q≠0)
  (h₁:A₀.totalDegree+3≤Q.totalDegree+K₁.totalDegree)
  (h₂:A₀.totalDegree+Δ.totalDegree+2≤Q.totalDegree+K₁.totalDegree+(pd 2 Δ).totalDegree)
  (hc:Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁):
  cap (1+(2*b-5)) N₁:=by
 obtain⟨hl₁,hl₂,hl₃⟩:=first_bounds ha hB he hl hC hb
 let k:=max A₀.totalDegree (pd 2 B₁).totalDegree
 have hk:k≤b-2:=by unfold k;clear * - hA hb hl₁ hl₃; omega
 have hs:k+B₁.totalDegree+b≤Q.totalDegree+K₁.totalDegree+(1+(2*b-5)):=by
  unfold k
  clear * - hb₁ hb h₁ h₂ hl₁ hl₂ hl₃; omega
 have hv:pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,sq,map_sub,pderiv_mul,pderiv_mul,ha.silent (show(0:Coord)<2 by decide)];ring
 have hX:Q*(K₁*N₁)=A₀*(2*pathD d₀ B₁*(B₁*TT+C₁)-pathD d₀ C₁*(A₀*TT+B₁)
   + pd 2 C₁*(B₁*TT+C₁)+(pathD d₀ A₀+2*pd 2 B₁)*(C₁*TT)) -
   (pathD d₀ A₀+2*pd 2 B₁)*B₁*(C₁+2*B₁*TT):=by
  rw[hc,hv,he,map_sub,Derivation.leibniz_pow,Derivation.leibniz]
  simp only[smul_eq_mul,nsmul_eq_mul,headRise]
  ring
 have ha₁:=WeightCap.of_total (le_rfl:A₀.totalDegree≤_)
 have ht:=WeightCap.of_total (le_rfl:B₁.totalDegree≤_)
 have htk:cap k (pathD d₀ A₀+2*pd 2 B₁):=
  ((path d₀ ha₁).mono (le_max_left ..)).add
   ((two_cap.mul (WeightCap.of_total (le_rfl:(pd 2 B₁).totalDegree≤_))).mono
    (by rw[zero_add];exact le_max_right ..))
 have htc:cap 1 TT:=WeightCap.var 3
 have hbt:cap b (B₁*TT+C₁):=((ht.mul htc).mono (by clear * - hb₁ hb hl₁ hl₃; omega)).add hC
 have hat:cap (b-1) (A₀*TT+B₁):=((ha₁.mul htc).mono (by clear * - hb₁ hb hl₁ hl₃ hk; omega)).add (ht.mono hb₁)
 apply weight_cancel hn
 apply weight_cancel hq
 rw[hX,weighed_singleton,weighed_singleton]
 let m:=b+(b-1)
 have hi:cap m (2*pathD d₀ B₁*(B₁*TT+C₁)-pathD d₀ C₁*(A₀*TT+B₁)
    + pd 2 C₁*(B₁*TT+C₁)+(pathD d₀ A₀+2*pd 2 B₁)*(C₁*TT)):=by
  unfold m
  exact(((((two_cap.mul (path d₀ ht)).mul hbt).mono (by omega)).sub
   ((path d₀ hC).mul hat)).add (((hC.pd 2).mul hbt).mono
    (by change b-1+b≤_;omega))).add ((htk.mul (hC.mul htc)).mono (by clear * - hb₁ hb hl₁ hl₃ hk; omega))
 exact((ha₁.mul hi).mono (by unfold m;clear * - hb h₁ h₂ hl₁ hl₂ hl₃; omega)).sub (((htk.mul ht).mul
  (hC.add (((two_cap.mul ht).mul htc).mono (by clear * - hb₁ hb hl₁ hl₃; omega)))).mono (by omega))
theorem cut_small [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hA:A₀.totalDegree≤b-2) (hb₁:B₁.totalDegree≤b-1)
  (hC:cap b C₁) (hb:8≤b) (hn:A₀≠0) (hΔ:Δ≠0)
  (h₀:A₀=K₁*J) (h₁:J.totalDegree+3≤Q.totalDegree)
  (h₂:J.totalDegree+2≤(pd 2 Q).totalDegree)
  (h₃:Δ=P*(R*Q)) (h₄:pd 2 Δ=P*(R*pd 2 Q))
  (hc:Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁)
  (ha₀:WeightCap Fin.val 0 A₀) (hpr:WeightCap Fin.val 2 (P*R))
  (hf:(swift d₀ (2*A₀*(P*R)) (K₁*N₁)).Small Fin.val 3):
  (swift d₀ (2*J*(P*R)) N₁).Small (fun _=>1) (2*b-5) ∧
  (swift d₀ (2*J*(P*R)) N₁).Small Fin.val 3:=by
 have hn':K₁*J≠0:=by rwa[←h₀]
 have hk:=left_ne_zero_of_mul hn'
 have hj:=right_ne_zero_of_mul hn'
 have h₅:A₀.totalDegree=K₁.totalDegree+J.totalDegree:=by rw[h₀,totalDegree_mul_of_isDomain hk hj]
 rw[←mul_assoc] at h₃ h₄
 have hh:P*R*Q≠0:=by rwa[←h₃]
 have hq:=right_ne_zero_of_mul hh
 have hp:=left_ne_zero_of_mul hh
 have hh':P*R*pd 2 Q≠0:=by
  rw[←h₄];exact partial_drop (by omega) (by omega)
 have he₁:Δ.totalDegree=(P*R).totalDegree+Q.totalDegree:=by
  rw[h₃,totalDegree_mul_of_isDomain hp hq]
 have he₂:(pd 2 Δ).totalDegree=(P*R).totalDegree+(pd 2 Q).totalDegree:=by
  rw[h₄,totalDegree_mul_of_isDomain hp (right_ne_zero_of_mul hh')]
 have hval:Δ.totalDegree≤2*b-2:=by
  apply total_of_cap
  rw[he,sq]
  exact(((WeightCap.of_total hb₁).mul (WeightCap.of_total hb₁)).mono (by omega)).sub
   (((WeightCap.of_total hA).mul hC).mono (by omega))
 constructor
 · have hJ:=WeightCap.of_total (le_rfl:J.totalDegree≤_)
   have hP:=WeightCap.of_total (le_rfl:(P*R).totalDegree≤_)
   exact swift_small d₀ ((two_cap.mul hJ).mul hP)
    (lower_rate ha hB he hl hA hb₁ hC hb hk hq (by omega) (by omega) hc)
    (by clear * - hb h₁ he₁ hval; omega) (by change 1≤_;omega) (after_one 3)
 have hJ:WeightCap Fin.val 0 J:=by
  rw[h₀] at ha₀
  exact weight_cancel hk (ha₀.mono (Nat.zero_le _))
 have hV:WeightCap Fin.val (Fin.val (3:Coord)+3) (K₁*N₁):=by
  simpa only[swift,ite_true] using hf.velocity 3
 have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
 exact swift_small d₀ ((htwo.mul hJ).mul hpr)
  (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
end ClearRate
structure Quick (d:Derivation ℤ E E) (H:MvPolynomial Coord E)
  (R V:MvPolynomial Coord E) (s t:ℕ):Prop where
 lower:active R 2
 first:(swift d R V).Small (fun _=>1) s
 second:(swift d R V).Small Fin.val t
 regular:∀x:Coord→E,eval x H=0→eval x (pd 3 H)≠0→eval x (pd 3 (pd 3 H))≠0→eval x R≠0
 contact:H∣pd 3 H*V+R*dr d 1 (after 3) H
set_option maxHeartbeats 3200000 in
theorem Flow.quick [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤39)
  (hsmall:(middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2≤2):
  ∃R V s t,Quick d₀ H R V s t∧((s=3*b-5∧t=2)∨(s=2*b-5∧t=3)):=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hu,hv⟩:=hf.priced_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 by_cases hw₁:P.weightedTotalDegree Fin.val≤1
 · have hpr:WeightCap Fin.val 1 (P*R):=
    (show WeightCap Fin.val 1 P from Finset.sup_le_iff.mp hw₁).mul
     (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
   refine⟨L,F,3*b-5,2,⟨hL,?_,?_,rapid_nonzero hf₁ he,rapid_contact hp hH hf hV⟩,Or.inl ⟨rfl,rfl⟩⟩
   · have h₀:Δ.totalDegree≤2*b-2:=by
      apply total_of_cap
      rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
      exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
       ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
     have hpr:(P*R).totalDegree≤2*b-3:=by
      rw[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
      have hh:=degreeOf_le_totalDegree Q 2
      omega
     exact fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total hpr)
      (by change 2*1≤b;omega) (by decide:1+0=1)
      (by change 2*b-3+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
      (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
   exact fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
    Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 have hd₁:Δ.degreeOf 2=1:=by
  change Δ.degreeOf 2≤2 at hsmall
  by_contra he₂
  exact hw₁ (Conic.quadratic_price hp hφ hH hd hg hf hz ht hs hA hAn hB
   (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hf₁ hn htop hsq (by omega))
 have hpd:=hf.linear_case hp hφ hH hd hg hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hd₁
 obtain⟨J,K,N,hK,hN,hj,hj',hl'⟩:=
  ClearRate.shorten hA (show A≠0 from ha₀) (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
  hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hsq hdq hu hv hd₁ hpd (by omega)
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 have hfast:(swift d₀ L F).Small Fin.val 3:=
  fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 let L':=2*J*(P*R)
 change A=K*J at hK
 have heL:L=K*L':=by unfold L L';rw[hK];ring
 have hnL:φ L≠0:=by
  have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
  have htwo:(2:Φ)≠0:=by
   rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
  unfold L;rw[map_mul,map_mul,map_ofNat]
  exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
 rw[heL,map_mul] at hnL
 have hv':φ N=φ L'*D₀ (φ TT):=by
  apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
  change F=K*N at hN
  rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
  exact hV
 have hhL:active L' 2:=(low_factor (by rwa[←heL])
  (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
 have hx:=numerator_formula hf₁ hu hv
 rw[hN] at hx
 unfold F at hfast
 rw[hN] at hfast
 obtain⟨h₁,h₂⟩:=ClearRate.cut_small hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl) hd₁
  (total_of_cap ha₁) (total_of_cap hb₁) hc₁ hbl ha₀ hn hK hj hj' hf₁ hl' hx ha hpr hfast
 refine⟨L',N,2*b-5,3,⟨hhL,h₁,h₂,?_,rapid_contact hp hH hf hv'⟩,Or.inr ⟨rfl,rfl⟩⟩
 intro x hx₁ hx₂ hx₃
 have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
 rw[heL,map_mul] at h
 exact right_ne_zero_of_mul h
end Aster71.Plane
end
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂ J₂:MvPolynomial Coord E}
theorem Flow.factored_quotients [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1) (hg':φ G≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (ha':φ A₀≠0)
  (hb:active B₁ 2) (hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (h₃:Δ=B₁^2-A₀*C₁):
  ∃R P Q U V:MvPolynomial Coord E,R∣A₀∧Δ=P*(R*Q) ∧
   0<Q.degreeOf 2∧P.weightedTotalDegree Fin.val≤2∧Squarefree P ∧
   P.degreeOf 2<(R*Q).degreeOf 2 ∧
   (∃W:MvPolynomial Coord E,active W 1∧W≠0∧P∣R*Q*W) ∧
   U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ∧Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁:=by
 obtain⟨W,hW,hnW,hsq⟩:=hf.clear_transport hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
 have h₀:A₀≠0:=fun h=>ha' (by rw[h,map_zero])
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hg' (h₁.trans (by rw[h,map_zero]))
 obtain⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩:=
  common_sheet (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=pathD d₀ Δ) h₀
   (by rwa[←h₃]) (by rwa[←h₃])
 rw[←h₃] at he
 have htop:P.degreeOf 2<(R*Q).degreeOf 2:=hf.half hp hφ hH hz ht hs hg'
  (by rwa[he]) hW hnW (h₁.trans (congrArg φ he.symm)) (quadratic_out hp hd hg) hdiv
 have hn':P*(R*Q)≠0:=he.symm ▸ hn
 have hrq:=right_ne_zero_of_mul hn'
 have hu':U*(R*Q)=transportD d₀ A₀ B₁ (P*(R*Q)):=by rw[he,transportD_apply,hu]
 have hs':=radical_velocity (left_ne_zero_of_mul hn') hrq hrel hu'
 have hw':=hf.slope_price hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he.symm hn htop hs'
 refine⟨R,P,Q,U,V,hr,he.symm,?_,hw',hs',htop,⟨W,hW,hnW,hdiv⟩,hu,hv⟩
 have hz':R.degreeOf 2=0:=by
  obtain⟨T,hT⟩:=hr
  have hh:=low_two (ha.weaken Dp)
  rw[hT] at hh h₀
  rw[degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
  omega
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop
 omega
namespace ClearRate
variable {F J K₁ N₁ L₂ C₀ Y₀ Z₀:MvPolynomial Coord E}
local notation "cap" => WeightCap (fun _ : Coord => 1)
local notation "dd" => MvPolynomial.pderiv (2 : Coord)
theorem short_square (ha:active A₀ 0)
  (he:Δ=B₁^2-A₀*C₁)
  (hs:A₀∣Δ*L₂^2)
  (hc:Q*N₁=pathD d₀ Δ*(A₀*TT+B₁)-dd Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁):
  A₀∣(Q*N₁*L₂)^2:=by
 have hs':A₀∣(B₁*L₂)^2:=by
  rw[mul_pow,show B₁^2=Δ+A₀*C₁ by rw[he];ring,add_mul]
  exact dvd_add hs (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
 have hd':dd Δ=2*B₁*dd B₁-A₀*dd C₁:=by
  rw[he,map_sub,pderiv_mul,Derivation.leibniz_pow,ha.silent (show(0:Coord)<2 by decide)]
  simp[smul_eq_mul,mul_assoc]
 let x:=pathD d₀ Δ-2*dd B₁*(B₁*TT+C₁)-2*B₁*headRise d₀ A₀ B₁
 let y:=pathD d₀ Δ*TT+dd C₁*(B₁*TT+C₁)+2*C₁*headRise d₀ A₀ B₁
 have hf:Q*N₁=B₁*x+A₀*y:=by
  rw[hc,hd']
  unfold x y
  generalize pathD d₀ Δ=T
  rw[he]
  ring
 rw[hf,show(B₁*x+A₀*y)*L₂=B₁*L₂*x+A₀*(y*L₂) by ring,add_sq,mul_pow (B₁*L₂)]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_left hs' _)
  (dvd_mul_of_dvd_right (dvd_mul_right ..) _)) (dvd_pow (dvd_mul_right ..) Dp)
theorem clear_square (ha:A₀≠0)
  (hA:A₀=U₂*J) (hQ:Q=U₂*Q₀) (hg:IsRelPrime J Q₀)
  (hs:A₀∣(Q*N₁*L₂)^2):
  A₀∣(N₁*(U₂*L₂))^2:=by
 have hu:=left_ne_zero_of_mul (hA ▸ ha:U₂*J≠0)
 rw[hA,hQ,show(U₂*Q₀*N₁*L₂)^2=U₂*(Q₀*(Q₀*(U₂*(N₁*L₂)^2))) by ring] at hs
 have hh:=hg.dvd_of_dvd_mul_left (hg.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hu).mp hs))
 rw[hA,show(N₁*(U₂*L₂))^2=U₂*(U₂*(N₁*L₂)^2) by ring]
 exact mul_dvd_mul_left _ hh
theorem extract_square (ha:A₀≠0) (hl:L₂≠0)
  (hs:A₀∣(N₁*L₂)^2):
  ∃K J V,A₀=K*J∧N₁=K*V∧A₀.totalDegree≤2*K.totalDegree+2*L₂.totalDegree:=by
 obtain⟨K,J,V,hK,hV,hr⟩:=peel A₀ N₁
 rw[hK,hV,show(K*V*L₂)^2=K*(V*(V*(K*(L₂*L₂)))) by ring] at hs
 rw[hK] at ha
 have hk:=left_ne_zero_of_mul ha
 have hh:=hr.dvd_of_dvd_mul_left (hr.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hk).mp hs))
 have hh':J.totalDegree≤(K*(L₂*L₂)).totalDegree:=by
  obtain⟨T,hT⟩:=hh
  have hn:J*T≠0:=by rw[←hT];exact mul_ne_zero hk (mul_ne_zero hl hl)
  rw[hT,totalDegree_mul_of_isDomain (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hn)]
  omega
 rw[totalDegree_mul_of_isDomain hk (mul_ne_zero hl hl),totalDegree_mul_of_isDomain hl hl] at hh'
 exact⟨K,J,V,hK,hV,by rw[hK,totalDegree_mul_of_isDomain hk (right_ne_zero_of_mul ha)];omega⟩
theorem axis_drop [CharP E 2130706433] (hn:F≠0) (ht:0<F.degreeOf 2)
  (hc:F.degreeOf 2<2130706433):(dd F).degreeOf 2+1=F.degreeOf 2:=by
 have hu:=degreeOf_pderiv_le_sub_one 2 F
 obtain⟨m,hm,he⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun x=>x 2)
 have hi:F.degreeOf 2=m 2:=(degreeOf_eq_sup ..).trans he
 have hj:Finsupp.single 2 1≤ m:=Finsupp.single_le_iff.mpr (by omega)
 obtain⟨ν,rfl⟩:=exists_add_of_le hj
 rw[add_comm] at hm
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hi
 have hν:ν∈(dd F).support:=by
  rw[MvPolynomial.mem_support_iff,coeff_pderiv]
  refine mul_ne_zero (mem_support_iff.mp hm) ?_
  rw[←Nat.cast_add_one,Ne,CharP.cast_eq_zero_iff E 2130706433]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
 have h₁:=le_degreeOf_of_mem_support 2 hν
 omega
theorem pair_cubic [CharP E 2130706433] (hp:DoubleCut.topPair H=3)
  (hw:WeightCap Fin.val 6 H) (ha:pd 3 (pd 3 H)≠0):
  dd (dd (dd (rootPart H)))≠0:=by
 have hd:H.degreeOf 2=3:=by
  have hn:H≠0:=fun h=>ha (by rw[h,map_zero,map_zero])
  obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
   (fun y=>Finsupp.weight DoubleCut.tag y)
  have hm:Finsupp.weight DoubleCut.tag x=3:=he.symm.trans hp
  rw[DoubleCut.tag_eq] at hm
  have hq:=hw x hx
  change Contact.ord x≤6 at hq
  rw[Contact.ord_eq] at hq
  have:=le_degreeOf_of_mem_support 2 hx
  have h₁:=(val_bound H).trans (Finset.sup_le_iff.mpr hw)
  clear * - hm hq this h₁; omega
 have hn:H≠0:=fun h=>ha (by rw[h,map_zero,map_zero])
 have h₁:=axis_drop hn (by omega) (by omega)
 have hn₁:dd H≠0:=partial_drop (by omega) (by omega)
 have h₂:=axis_drop hn₁ (by omega) (by omega)
 have hn₂:dd (dd H)≠0:=partial_drop (by omega) (by omega)
 have hn₃:dd (dd (dd H))≠0:=partial_drop (by omega) (by omega)
 obtain⟨hA,hB,_⟩:=quad_ranges hw Dp
 have hz:dd (pd 3 (pd 3 H))=0:=pderiv_eq_zero_of_degreeOf_eq_zero
  (by have hv:2*(pd 3 (pd 3 H)).degreeOf 2≤0:=(val_bound _).trans (Finset.sup_le_iff.mpr hA);omega)
 have hm:dd (dd (middle H))=0:=by
  have hv:2*(middle H).degreeOf 2≤3:=(val_bound _).trans (Finset.sup_le_iff.mpr hB)
  exact pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 2 (middle H);omega)
 have ht:dd TT=0:=by simp
 simp only[rootPart,map_sub,map_add,pderiv_mul,hz,hm,ht,map_zero,mul_zero,zero_mul,
  zero_add,add_zero,sub_zero]
 rw[←two_mul]
 exact mul_ne_zero two hn₃
theorem tip_product (hu:dd U₂=0) (h₁:dd (dd Y₀)=0) (h₂:dd (dd Z₀)=0):
  dd (dd (dd (U₂*(Y₀*Y₀*Z₀))))=6*U₂*dd Y₀*dd Y₀*dd Z₀:=by
 simp only[pderiv_mul,map_add,hu,h₁,h₂,map_zero,zero_mul,mul_zero,zero_add,add_zero]
 ring
theorem tip_silent (hu:dd U₂=0):
  dd (dd (dd (U₂*F)))=U₂*dd (dd (dd F)):=by
 simp only[pderiv_mul,map_add,hu,map_zero,zero_mul,zero_add]
theorem third_disc (ha:active A₀ 0) (hb:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁):
  dd (dd (dd Δ))= -(A₀*dd (dd (dd C₁))):=by
 have hB:dd (dd B₁)=0:=pderiv_eq_zero_of_degreeOf_eq_zero
  (by have:=val_bound B₁;have:=degreeOf_pderiv_le_sub_one 2 B₁;omega)
 have hA:=ha.silent (show(0:Coord)<2 by decide)
 rw[he,sq,map_sub,map_sub,map_sub,tip_silent hA]
 simp only[pderiv_mul,map_add,hB,map_zero,zero_mul,mul_zero,zero_add,add_zero,zero_sub]
theorem step_down (hn:dd F≠0):(dd F).totalDegree+1≤F.totalDegree:=by
 obtain⟨x,hx,he⟩:=(dd F).support.exists_mem_eq_sup (support_nonempty.mpr hn) Finsupp.degree
 have hy:=mem_support_iff.mp hx
 rw[coeff_pderiv] at hy
 have hz:=le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
 change Finsupp.degree (x+Finsupp.single (2:Coord) 1)≤F.totalDegree at hz
 rw[map_add Finsupp.degree,Finsupp.degree_single] at hz
 exact(Nat.add_le_add_right he.le 1).trans hz
theorem third_pack [CharP E 2130706433] (ha:A₀≠0) (ha':active A₀ 0)
  (hu:U₂∣A₀) (hr:R∣A₀) (he:Δ=P*(R*Q)) (hn:Δ≠0)
  (hQ:Q=U₂*Q₀) (hP:P.degreeOf 2<(R*Q).degreeOf 2)
  (hδ:Δ.degreeOf 2≤3) (ht:dd (dd (dd Δ))≠0)
  (hv:A₀∣dd (dd (dd Δ))) (hw:active W 1) (hw':W≠0) (hd:P∣R*Q*W):
  ∃L₂,L₂≠0∧A₀∣Δ*L₂^2∧(U₂*L₂).totalDegree+2≤Q.totalDegree ∧
   (P*R).totalDegree+(U₂*L₂).totalDegree+1≤(dd (dd (dd Δ))).totalDegree+Q.totalDegree:=by
 have hh:P*(R*Q)≠0:=by rwa[←he]
 have hp:=left_ne_zero_of_mul hh
 have hrq:=right_ne_zero_of_mul hh
 have hr':=left_ne_zero_of_mul hrq
 have hq:=right_ne_zero_of_mul hrq
 have hq':U₂*Q₀≠0:=by rwa[←hQ]
 have hu':=left_ne_zero_of_mul hq'
 have hq₀:=right_ne_zero_of_mul hq'
 have h₀:R.degreeOf 2=0:=low_dvd ha' ha hr _ Dp
 have h₁:U₂.degreeOf 2=0:=low_dvd ha' ha hu _ Dp
 rw[he,degreeOf_mul_eq hp hrq,degreeOf_mul_eq hr' hq,h₀] at hδ
 rw[degreeOf_mul_eq hr' hq,h₀] at hP
 have hU:=pderiv_eq_zero_of_degreeOf_eq_zero h₁
 have hR:=pderiv_eq_zero_of_degreeOf_eq_zero h₀
 have hqt:Q.totalDegree=U₂.totalDegree+Q₀.totalDegree:=by
  rw[hQ,totalDegree_mul_of_isDomain hu' hq₀]
 by_cases h:P.degreeOf 2=0
 · have hx:=pderiv_eq_zero_of_degreeOf_eq_zero h
   have hs:dd (dd (dd Δ))=P*R*(U₂*dd (dd (dd Q₀))):=by
    rw[he,hQ,tip_silent hx,tip_silent hR,tip_silent hU,mul_assoc]
   rw[hs] at ht
   have hq₃:=right_ne_zero_of_mul ht
   have h₃:=right_ne_zero_of_mul hq₃
   have h₂:dd (dd Q₀)≠0:=fun hz=>h₃ (by rw[hz,map_zero])
   have h₁':dd Q₀≠0:=fun hz=>h₂ (by rw[hz,map_zero])
   refine⟨dd (dd (dd Q₀)),h₃,hv.trans ⟨Q₀*dd (dd (dd Q₀)),?_⟩,?_,?_⟩
   · rw[hs,he,hQ];ring
   · rw[totalDegree_mul_of_isDomain hu' h₃]
     have:=step_down h₃
     have:=step_down h₂
     have:=step_down h₁'
     omega
   rw[hs,totalDegree_mul_of_isDomain (left_ne_zero_of_mul ht) hq₃]
   have:=degreeOf_le_totalDegree Q 2
   omega
 obtain⟨Y₀,C₀,Z₀,hy,hz,hco⟩:=peel P Q₀
 have hpy:Y₀*C₀≠0:=by rwa[←hy]
 have hqz:Y₀*Z₀≠0:=by rwa[←hz]
 have hy':=left_ne_zero_of_mul hpy
 have hc':=right_ne_zero_of_mul hpy
 have hz':=right_ne_zero_of_mul hqz
 have hdiv:C₀∣R*U₂*W:=by
  rw[hy,hQ,hz,show R*(U₂*(Y₀*Z₀))*W=Y₀*(Z₀*(R*U₂*W)) by ring] at hd
  exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hy').mp hd)
 have hc:C₀.degreeOf 2=0:=by
  obtain⟨T,hT⟩:=hdiv
  have hmul:=mul_ne_zero (mul_ne_zero hr' hu') hw'
  rw[hT] at hmul
  have hs:(R*U₂*W).degreeOf 2=0:=by
   rw[degreeOf_mul_eq (mul_ne_zero hr' hu') hw',degreeOf_mul_eq hr' hu',h₀,h₁,low_two hw]
  rw[hT,degreeOf_mul_eq hc' (right_ne_zero_of_mul hmul)] at hs
  omega
 have hyp:P.degreeOf 2=Y₀.degreeOf 2:=by rw[hy,degreeOf_mul_eq hy' hc',hc,add_zero]
 have hzq:Q.degreeOf 2=Y₀.degreeOf 2+Z₀.degreeOf 2:=by
  rw[hQ,degreeOf_mul_eq hu' hq₀,h₁,zero_add,hz,degreeOf_mul_eq hy' hz']
 have hY:dd (dd Y₀)=0:=pderiv_eq_zero_of_degreeOf_eq_zero
  (by have:=degreeOf_pderiv_le_sub_one 2 Y₀;omega)
 have hZ:dd (dd Z₀)=0:=pderiv_eq_zero_of_degreeOf_eq_zero
  (by have:=degreeOf_pderiv_le_sub_one 2 Z₀;omega)
 have hx:dd (C₀*R*U₂)=0:=by
  rw[pderiv_mul,pderiv_mul,hR,hU,pderiv_eq_zero_of_degreeOf_eq_zero hc]
  ring
 have hs:dd (dd (dd Δ))=6*(C₀*R*U₂)*dd Y₀*dd Y₀*dd Z₀:=by
  rw[show Δ=C₀*R*U₂*(Y₀*Y₀*Z₀) by rw[he,hy,hQ,hz];ring,tip_product hx hY hZ]
 let L₂:=6*dd Y₀*dd Z₀
 have hmul:(P*R)*(U₂*L₂)*dd Y₀=dd (dd (dd Δ))*Y₀:=by
  rw[hy,hs];unfold L₂;ring
 have hne:(P*R)*(U₂*L₂)*dd Y₀≠0:=by rw[hmul];exact mul_ne_zero ht hy'
 have hl:=right_ne_zero_of_mul (left_ne_zero_of_mul hne)
 have hnL:=right_ne_zero_of_mul hl
 refine⟨L₂,hnL,hv.trans ⟨6*Y₀*Y₀*Z₀*dd Z₀,?_⟩,?_,?_⟩
 · rw[hs,he,hQ,hy,hz];unfold L₂;ring
 · have hsix:(6:MvPolynomial Coord E).totalDegree≤0:=
    total_of_cap (by simpa only[map_ofNat] using WeightCap.const (w:=fun _:Coord=>1) (6:E))
   have hL:=totalDegree_mul (6*dd Y₀) (dd Z₀)
   have hL':=totalDegree_mul (6:MvPolynomial Coord E) (dd Y₀)
   have:=step_down (right_ne_zero_of_mul hne)
   have:=step_down (right_ne_zero_of_mul (show 6*dd Y₀*dd Z₀≠0 from hnL))
   rw[totalDegree_mul_of_isDomain hu' hnL,hqt,hz,totalDegree_mul_of_isDomain hy' hz']
   unfold L₂
   omega
 have hdeg:=congrArg MvPolynomial.totalDegree hmul
 rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
  totalDegree_mul_of_isDomain (mul_ne_zero hp hr') hl,totalDegree_mul_of_isDomain ht hy'] at hdeg
 rw[hz,totalDegree_mul_of_isDomain hy' hz'] at hqt
 have:=degreeOf_le_totalDegree Z₀ 2
 clear * - hP hδ hqt hyp hzq hdeg this; omega
end ClearRate
set_option maxHeartbeats 4400000 in
theorem Flow.cubic [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤39)
  (h12:12≤b) (hpair:DoubleCut.topPair H=3):
  ∃R V,Quick d₀ H R V (3*b-10) 3:=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hwitness,hu,hv⟩:=hf.factored_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 have hfast:(swift d₀ L F).Small Fin.val 3:=
  fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 have hnA:A≠0:=ha₀
 have hx:=numerator_formula hf₁ hu hv
 have hd₀:Δ.totalDegree≤2*b-2:=by
  apply total_of_cap
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
   ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
 have hd₁:A.totalDegree≤b-2:=total_of_cap ha₁
 have ht:=ClearRate.third_disc hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
 have htip:pd 2 (pd 2 (pd 2 C₀))≠0:=ClearRate.pair_cubic hpair hw ha₀
 have ht':pd 2 (pd 2 (pd 2 Δ))≠0:=by rw[ht];exact neg_ne_zero.mpr (mul_ne_zero hnA htip)
 have hv':A∣pd 2 (pd 2 (pd 2 Δ)):=by rw[ht];exact dvd_neg.mpr (dvd_mul_right ..)
 have htd:(pd 2 (pd 2 (pd 2 Δ))).totalDegree≤A.totalDegree+(b-3):=by
  rw[ht,totalDegree_neg,totalDegree_mul_of_isDomain hnA htip]
  have hx:(pd 2 (pd 2 (pd 2 C₀))).totalDegree≤b-3:=
   total_of_cap (by simpa only[Nat.sub_sub] using (((hc₁.pd 2).pd 2).pd 2))
  omega
 obtain⟨U₀,A',Q',hx₀,hq₀,hrel⟩:=peel A Q
 obtain⟨W,hw₀,hw₁,hw₂⟩:=hwitness
 obtain⟨L₂,hL₂,hdiv,hdeg₂,hbound⟩:=ClearRate.third_pack hnA hA ⟨A',hx₀⟩ hr hf₁ hn
  hq₀ htop (by have:=(val_bound Δ).trans (show Δ.weightedTotalDegree Fin.val≤6 from Finset.sup_le_iff.mpr hc');omega)
  ht' hv' hw₀ hw₁ hw₂
 have hs₀:=ClearRate.short_square hA (show Δ=B^2-A*C₀ from rfl) hdiv hx
 have hs₁:=ClearRate.clear_square hnA hx₀ hq₀ hrel hs₀
 obtain⟨K,J,N,hK,hN,hcut⟩:=ClearRate.extract_square hnA
  (mul_ne_zero (left_ne_zero_of_mul (show U₀*A'≠0 by rwa[←hx₀])) hL₂) hs₁
 have hnK:K*J≠0:=by rwa[←hK]
 have hk:=left_ne_zero_of_mul hnK
 have hj:=right_ne_zero_of_mul hnK
 have htotal:A.totalDegree=K.totalDegree+J.totalDegree:=by rw[hK,totalDegree_mul_of_isDomain hk hj]
 have hal:(P*R).totalDegree+Q.totalDegree≤2*b-2:=by
  rwa[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
 have htarget:(P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-10):=by clear * - hbl hbh h12 htd hdeg₂ hbound hcut htotal hal; omega
 have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+(3*b-10)):=
  fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
   (by change 2*1≤b;omega) (by decide:1+0=1)
   (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;clear * - hbl hbh h12 htarget; omega)
   (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
 let L':=2*J*(P*R)
 change A=K*J at hK
 have heL:L=K*L':=by unfold L L';rw[hK];ring
 have hnL:φ L≠0:=by
  have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
  have htwo:(2:Φ)≠0:=by
   rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
  unfold L;rw[map_mul,map_mul,map_ofNat]
  exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
 rw[heL,map_mul] at hnL
 have hvel:φ N=φ L'*D₀ (φ TT):=by
  apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
  change F=K*N at hN
  rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
  exact hV
 have hhL:active L' 2:=(low_factor (by rwa[←heL])
  (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
 change F=K*N at hN
 rw[hN] at hspeed hfast
 refine⟨L',N,hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩
 · have hh:WeightCap (fun _:Coord=>1) (1+(K.totalDegree+(3*b-10))) (K*N):=by
    simpa only[swift,ite_true] using hspeed.velocity 3
   apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
    (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
   · apply weight_cancel hk
     rw[weighed_singleton]
     exact hh.mono (by change 1+(K.totalDegree+(3*b-10))≤K.totalDegree+(1+(3*b-10));omega)
   · clear * - hd₁ htotal htarget; omega
   change 1≤_
   clear * - hbl hbh h12; omega
 · have hJ:WeightCap Fin.val 0 J:=by
    change WeightCap Fin.val 0 A at ha
    rw[hK] at ha
    exact weight_cancel hk (ha.mono (Nat.zero_le _))
   have hV:WeightCap Fin.val (Fin.val (3:Coord)+3) (K*N):=by
    simpa only[swift,ite_true] using hfast.velocity 3
   have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
    simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
   exact swift_small d₀ ((htwo.mul hJ).mul hpr)
    (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
 intro x hx₁ hx₂ hx₃
 have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
 rw[heL,map_mul] at h
 exact right_ne_zero_of_mul h
theorem Flow.cubicLow [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤39)
  (h12:9≤b) (hpair:DoubleCut.topPair H=3):
  ∃R V,Quick d₀ H R V (3*b-9) 3:=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hwitness,hu,hv⟩:=hf.factored_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 have hfast:(swift d₀ L F).Small Fin.val 3:=
  fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 have hnA:A≠0:=ha₀
 have hx:=numerator_formula hf₁ hu hv
 have hd₀:Δ.totalDegree≤2*b-2:=by
  apply total_of_cap
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
   ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
 have hd₁:A.totalDegree≤b-2:=total_of_cap ha₁
 have ht:=ClearRate.third_disc hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
 have htip:pd 2 (pd 2 (pd 2 C₀))≠0:=ClearRate.pair_cubic hpair hw ha₀
 have ht':pd 2 (pd 2 (pd 2 Δ))≠0:=by rw[ht];exact neg_ne_zero.mpr (mul_ne_zero hnA htip)
 have hv':A∣pd 2 (pd 2 (pd 2 Δ)):=by rw[ht];exact dvd_neg.mpr (dvd_mul_right ..)
 have htd:(pd 2 (pd 2 (pd 2 Δ))).totalDegree≤A.totalDegree+(b-3):=by
  rw[ht,totalDegree_neg,totalDegree_mul_of_isDomain hnA htip]
  have hx:(pd 2 (pd 2 (pd 2 C₀))).totalDegree≤b-3:=
   total_of_cap (by simpa only[Nat.sub_sub] using (((hc₁.pd 2).pd 2).pd 2))
  omega
 obtain⟨U₀,A',Q',hx₀,hq₀,hrel⟩:=peel A Q
 obtain⟨W,hw₀,hw₁,hw₂⟩:=hwitness
 obtain⟨L₂,hL₂,hdiv,hdeg₂,hbound⟩:=ClearRate.third_pack hnA hA ⟨A',hx₀⟩ hr hf₁ hn
  hq₀ htop (by have:=(val_bound Δ).trans (show Δ.weightedTotalDegree Fin.val≤6 from Finset.sup_le_iff.mpr hc');omega)
  ht' hv' hw₀ hw₁ hw₂
 have hs₀:=ClearRate.short_square hA (show Δ=B^2-A*C₀ from rfl) hdiv hx
 have hs₁:=ClearRate.clear_square hnA hx₀ hq₀ hrel hs₀
 obtain⟨K,J,N,hK,hN,hcut⟩:=ClearRate.extract_square hnA
  (mul_ne_zero (left_ne_zero_of_mul (show U₀*A'≠0 by rwa[←hx₀])) hL₂) hs₁
 have hnK:K*J≠0:=by rwa[←hK]
 have hk:=left_ne_zero_of_mul hnK
 have hj:=right_ne_zero_of_mul hnK
 have htotal:A.totalDegree=K.totalDegree+J.totalDegree:=by rw[hK,totalDegree_mul_of_isDomain hk hj]
 have hal:(P*R).totalDegree+Q.totalDegree≤2*b-2:=by
  rwa[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
 have htarget:(P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-9):=by clear * - hbl hbh h12 htd hdeg₂ hbound hcut htotal hal; omega
 have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+(3*b-9)):=
  fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
   (by change 2*1≤b;omega) (by decide:1+0=1)
   (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;clear * - hbl hbh h12 htarget; omega)
   (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
 let L':=2*J*(P*R)
 change A=K*J at hK
 have heL:L=K*L':=by unfold L L';rw[hK];ring
 have hnL:φ L≠0:=by
  have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
  have htwo:(2:Φ)≠0:=by
   rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
  unfold L;rw[map_mul,map_mul,map_ofNat]
  exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
 rw[heL,map_mul] at hnL
 have hvel:φ N=φ L'*D₀ (φ TT):=by
  apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
  change F=K*N at hN
  rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
  exact hV
 have hhL:active L' 2:=(low_factor (by rwa[←heL])
  (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
 change F=K*N at hN
 rw[hN] at hspeed hfast
 refine⟨L',N,hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩
 · have hh:WeightCap (fun _:Coord=>1) (1+(K.totalDegree+(3*b-9))) (K*N):=by
    simpa only[swift,ite_true] using hspeed.velocity 3
   apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
    (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
   · apply weight_cancel hk
     rw[weighed_singleton]
     exact hh.mono (by change 1+(K.totalDegree+(3*b-9))≤K.totalDegree+(1+(3*b-9));omega)
   · clear * - hd₁ htotal htarget; omega
   change 1≤_
   clear * - hbl hbh h12; omega
 · have hJ:WeightCap Fin.val 0 J:=by
    change WeightCap Fin.val 0 A at ha
    rw[hK] at ha
    exact weight_cancel hk (ha.mono (Nat.zero_le _))
   have hV:WeightCap Fin.val (Fin.val (3:Coord)+3) (K*N):=by
    simpa only[swift,ite_true] using hfast.velocity 3
   have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
    simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
   exact swift_small d₀ ((htwo.mul hJ).mul hpr)
    (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
 intro x hx₁ hx₂ hx₃
 have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
 rw[heL,map_mul] at h
 exact right_ne_zero_of_mul h
end Aster71.Plane
end
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂ J₂:MvPolynomial Coord E}
namespace ClearRate
variable {F K₁ N₁ J:MvPolynomial Coord E}
local notation "cap" => WeightCap (fun _ : Coord => 1)
local notation "sl" => Bevel.slope
local notation "cost" => weightedTotalDegree Bevel.slope
theorem tilt_bounds (F:MvPolynomial Coord E):
  F.totalDegree≤cost F∧cost F≤F.totalDegree+F.weightedTotalDegree Fin.val:=by
 constructor
 · refine Finset.sup_le fun ν hν=> ?_
   apply le_trans _ (Finset.le_sup (f:=Finsupp.weight sl) hν)
   rw[Bevel.slope_eq]
   exact Nat.le_add_right ..
 refine Finset.sup_le fun ν hν=> ?_
 have hh:ν.degree≤F.totalDegree:=le_totalDegree hν
 have hv:Finsupp.weight Fin.val ν≤F.weightedTotalDegree Fin.val:=
  Finset.le_sup (f:=Finsupp.weight Fin.val) hν
 rw[Bevel.slope_eq]
 rw[Finsupp.weight_eq_sum] at hv
 simp[Fin.sum_univ_succ,smul_eq_mul] at hv
 omega
theorem tilt_zero (hf:F.weightedTotalDegree Fin.val=0):cost F=F.totalDegree:=by
 obtain⟨h,h'⟩:=tilt_bounds F
 omega
theorem tilt_quad (hn:F≠0) (hf:2≤F.degreeOf 1):4≤cost F:=by
 obtain⟨ν,hν,hv⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun u=>u (1:Coord))
 rw[degreeOf_eq_sup,hv] at hf
 apply le_trans _ (Finset.le_sup (f:=Finsupp.weight sl) hν)
 rw[Bevel.slope_eq,Contact.deg_eq]
 omega
theorem tilt_product (hp:P≠0) (hq:Q≠0) (h:P.weightedTotalDegree Fin.val=0)
  (hh:Q.totalDegree+2≤cost Q):
  (P*Q).totalDegree+2≤cost (P*Q):=by
 rw[weightedTotalDegree_mul _ _ _ hp hq,totalDegree_mul_of_isDomain hp hq,tilt_zero h]
 omega
theorem tilt_chain (hp:active P 1) (i:ℕ):active ((pd 1)^[i] P) 1:=by
 induction i with
 | zero=>exact hp
 | succ i ih=>
  rw[Function.iterate_succ_apply']
  intro a ha
  apply ih a
  exact mem_vars_iff_degreeOf_ne_zero.mpr fun he=>
   (mem_vars_iff_degreeOf_ne_zero.mp ha)
    (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 1 a _).trans_eq he))
theorem tilt_full [CharP E 2130706433] (hP:Squarefree P)
  (hn:P*Q≠0) (hu:(P*Q).degreeOf 1≤4)
  (hd:P*Q∣(pderiv 1 (P*Q))^10) (hh₀:active P 1)
  (hw:(P*Q).weightedTotalDegree Fin.val≤4) (hw₀:2≤P.weightedTotalDegree Fin.val)
  (ht:Q.totalDegree+2≤cost Q):(P*Q).totalDegree+4≤cost (P*Q):=by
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
 have hnU:=right_ne_zero_of_mul hv
 have hz:=affine_weight (tilt_chain hh₀ j)
 rw[hj'] at hz
 rw[weightedTotalDegree_mul _ _ _ hp hq] at hw
 have hd:=congrArg (weightedTotalDegree Fin.val) hU
 rw[weightedTotalDegree_mul _ _ _ hq hj,weightedTotalDegree_mul _ _ _ hp hnU] at hd
 have hu₀:=tilt_zero (show U.weightedTotalDegree Fin.val=0 by omega)
 have he:=congrArg (weightedTotalDegree sl) hU
 rw[weightedTotalDegree_mul _ _ _ hq hj,weightedTotalDegree_mul _ _ _ hp hnU,hu₀] at he
 have h₁:=congrArg totalDegree hU
 rw[totalDegree_mul_of_isDomain hq hj,totalDegree_mul_of_isDomain hp hnU] at h₁
 have h₂:=(tilt_bounds ((pd 1)^[j] P)).1
 rw[weightedTotalDegree_mul _ _ _ hp hq,totalDegree_mul_of_isDomain hp hq]
 omega
theorem shorten_edge [CharP E 2130706433] (ha:active A₀ 0) (hn:A₀≠0)
  (hB:B₁.weightedTotalDegree Fin.val≤3) (he:Δ=B₁^2-A₀*C₁)
  (hr:R∣A₀) (hrel:Δ=P*(R*Q)) (hΔ:Δ≠0) (hact:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (hP:Squarefree P) (hQ:0<Q.degreeOf 2)
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
  (hl:Δ.degreeOf 2=1) (hh:pd 2 Δ∣(pd 1 (pd 2 Δ))^10)
  (hL:2≤P.weightedTotalDegree Fin.val):
  ∃J K U:MvPolynomial Coord E,A₀=K*J ∧
   numerator d₀ A₀ B₁ R P U₂ V₂=K*U∧J.totalDegree+3≤Q.totalDegree ∧
   J.totalDegree+2≤(pd 2 Q).totalDegree∧pd 2 Δ=P*(R*pd 2 Q) ∧
   ((J.totalDegree+3≤(pd 2 Q).totalDegree∧J.totalDegree+4≤Q.totalDegree) ∨
    (pd 2 Δ).totalDegree+4≤cost (pd 2 Δ)):=by
 have hPQ:P*(R*Q)≠0:=by rwa[←hrel]
 have hRQ:=right_ne_zero_of_mul hPQ
 have hR:=left_ne_zero_of_mul hRQ
 have h₂:R.degreeOf 2=0:=low_dvd ha hn hr _ Dp
 have h₂':P.degreeOf 2=0:=by
  rw[hrel,degreeOf_mul_eq (left_ne_zero_of_mul hPQ) hRQ,
   degreeOf_mul_eq hR (right_ne_zero_of_mul hRQ)] at hl
  omega
 have hp:=low_shorten (low_factor (by rwa[←hrel]:active (P*(R*Q)) 2) hPQ).1 h₂'
 have hlead:pd 2 Δ=P*(R*pd 2 Q):=by
  rw[hrel,pderiv_mul,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h₂',
   pderiv_eq_zero_of_degreeOf_eq_zero h₂,zero_mul,zero_add,zero_mul,zero_add]
 have hsize:(pd 2 Δ).degreeOf 1≤4:=by
  have hh₀:WeightCap Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
  have hh₁:WeightCap Fin.val 4 (pd 2 Δ):=hh₀.pd 2
  simpa using (val_axis (pd 2 Δ) 1).trans
   (show(pd 2 Δ).weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hh₁)
 have hne:pd 2 Δ≠0:=partial_drop (by omega) (by omega)
 let N:=numerator d₀ A₀ B₁ R P U₂ V₂
 have hadd:A₀∣pd 2 Q*N:=by
  apply clear hn ha hΔ he (lead_square ha hB he hl) _ (numerator_formula hrel hu hv)
  rw[hlead,hrel];unfold N;ring
 obtain⟨J,K,V,hA,hJ,hco⟩:=peel A₀ (pd 2 Q)
 have hk:K∣N:=by
  rw[hA,hJ,mul_assoc] at hadd
  rw[hA] at hn
  exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp hadd)
 obtain⟨U,hU⟩:=hk
 refine⟨J,K,U,(hA.trans (mul_comm ..)),hU,?_⟩
 rw[hlead] at hne hsize hh
 have hlarge:=large_companion hP hne hsize hh
 have hlead':=right_ne_zero_of_mul hne
 have hnot:=right_ne_zero_of_mul hlead'
 have hnot':J*V≠0:=by rwa[←hJ]
 have hsmall:J.degreeOf 1=0:=low_dvd ha hn ⟨K,hA⟩ _ Dp
 have hsmall':R.degreeOf 1=0:=low_dvd ha hn hr _ Dp
 have hval:=affine_weight hp
 rw[degreeOf_mul_eq hR hnot,hsmall',hJ,degreeOf_mul_eq (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot'),hsmall] at hlarge
 have hV:=degreeOf_le_totalDegree V 1
 have hstep:(pd 2 Q).totalDegree+1≤Q.totalDegree:=by
  obtain⟨x,hx,he⟩:=(pd 2 Q).support.exists_mem_eq_sup (support_nonempty.mpr hnot) Finsupp.degree
  have hy:=mem_support_iff.mp hx
  rw[coeff_pderiv] at hy
  have hz:=le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
  change Finsupp.degree (x+Finsupp.single (2:Coord) 1)≤Q.totalDegree at hz
  rw[map_add Finsupp.degree,Finsupp.degree_single] at hz
  exact(Nat.add_le_add_right he.le 1).trans hz
 have hQ':0<Q.totalDegree:=hQ.trans_le (degreeOf_le_totalDegree Q 2)
 rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')] at hstep
 refine⟨by omega,?_,hlead,?_⟩
 · rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')];omega
 by_cases hvv:3≤V.totalDegree
 · left
   rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')]
   constructor<;>omega
 right
 have hw₀:WeightCap Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
 have hw₁:WeightCap Fin.val 4 (pd 2 Δ):=hw₀.pd 2
 rw[hlead] at hw₁ ⊢
 apply tilt_full hP hne hsize hh hp (Finset.sup_le_iff.mpr hw₁) hL
 have hwA:=univariate_degree ha
 have hwJ:J.weightedTotalDegree Fin.val=0:=by
  have hneA:J*K≠0:=by rwa[←hA]
  rw[hA,weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hneA) (right_ne_zero_of_mul hneA)] at hwA
  omega
 have hwR:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨W,hW⟩:=hr
  rw[hW] at hn hwA
  rw[weightedTotalDegree_mul _ _ _ hR (right_ne_zero_of_mul hn)] at hwA
  omega
 apply tilt_product hR hnot hwR
 rw[hJ]
 apply tilt_product (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot') hwJ
 have hcost:=tilt_quad (right_ne_zero_of_mul hnot') (by omega)
 omega
theorem tilt_top [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hC:WeightCap sl 15 C₁):
  2*cost (pd 2 B₁)≤A₀.totalDegree+11 ∧
  cost (pd 2 Δ)≤ max (cost B₁+cost (pd 2 B₁)) (A₀.totalDegree+13):=by
 have h₀:=ha.silent (show(0:Coord)<2 by decide)
 have hc:pd 2 (pd 2 Δ)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 2 Δ;omega)
 have hb':pd 2 (pd 2 B₁)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by
   have:=degreeOf_pderiv_le_sub_one 2 B₁;have:=val_bound B₁;omega)
 have hh:pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀];ring
 have ha₁:WeightCap sl A₀.totalDegree A₀:=Finset.sup_le_iff.mp (tilt_zero (univariate_degree ha)).le
 have ht:WeightCap sl 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=sl) (2:E)
 have hb₁:WeightCap sl (cost B₁) B₁:=Finset.sup_le_iff.mp le_rfl
 constructor
 · have eq:2*(pd 2 B₁*pd 2 B₁)=A₀*pd 2 (pd 2 C₁):=by
    rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀,zero_mul,zero_add,map_sub,
     map_add,pderiv_mul,pderiv_mul,pderiv_mul,h₀,hb'] at hc
    linear_combination hc
   by_cases hz:pd 2 B₁=0
   · simp[hz,weightedTotalDegree]
   have hv:WeightCap sl (A₀.totalDegree+11) (2*(pd 2 B₁*pd 2 B₁)):=by
    rw[eq]
    exact(ha₁.mul ((hC.pd 2).pd 2)).mono (by change _+(15-2-2)≤_;omega)
   have hdeg:cost (2*(pd 2 B₁*pd 2 B₁))≤_:=Finset.sup_le_iff.mpr hv
   rw[weightedTotalDegree_mul _ _ _ two (mul_ne_zero hz hz),weightedTotalDegree_mul _ _ _ hz hz] at hdeg
   omega
 · apply Finset.sup_le_iff.mpr
   rw[hh]
   have hv:WeightCap sl (cost (pd 2 B₁)) (pd 2 B₁):=Finset.sup_le_iff.mp le_rfl
   exact(((ht.mul hb₁).mul hv).mono (by omega)).sub
    ((ha₁.mul (hC.pd 2)).mono (by change A₀.totalDegree+(15-2)≤_;omega))
theorem lower_edge [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hA:A₀.totalDegree≤b-2) (hb₁:B₁.totalDegree≤b-1)
  (hC:cap b C₁) (hb:8≤b)
  (hn:K₁≠0) (hq:Q≠0)
  (h₁:A₀.totalDegree+4≤Q.totalDegree+K₁.totalDegree)
  (h₂:max A₀.totalDegree (pd 2 B₁).totalDegree+B₁.totalDegree+b≤Q.totalDegree+K₁.totalDegree+(1+(2*b-6)))
  (hc:Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁):
  cap (1+(2*b-6)) N₁:=by
 obtain⟨hl₁,hl₂,hl₃⟩:=first_bounds ha hB he hl hC hb
 let k:=max A₀.totalDegree (pd 2 B₁).totalDegree
 have hk:k≤b-2:=by unfold k;clear * - hA hb₁ hb hl₁ hl₃; omega
 have hs:k+B₁.totalDegree+b≤Q.totalDegree+K₁.totalDegree+(1+(2*b-6)):=by
  exact h₂
 have hv:pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,sq,map_sub,pderiv_mul,pderiv_mul,ha.silent (show(0:Coord)<2 by decide)];ring
 have hX:Q*(K₁*N₁)=A₀*(2*pathD d₀ B₁*(B₁*TT+C₁)-pathD d₀ C₁*(A₀*TT+B₁)
   + pd 2 C₁*(B₁*TT+C₁)+(pathD d₀ A₀+2*pd 2 B₁)*(C₁*TT)) -
   (pathD d₀ A₀+2*pd 2 B₁)*B₁*(C₁+2*B₁*TT):=by
  rw[hc,hv,he,map_sub,Derivation.leibniz_pow,Derivation.leibniz]
  simp only[smul_eq_mul,nsmul_eq_mul,headRise]
  ring
 have ha₁:=WeightCap.of_total (le_rfl:A₀.totalDegree≤_)
 have ht:=WeightCap.of_total (le_rfl:B₁.totalDegree≤_)
 have htk:cap k (pathD d₀ A₀+2*pd 2 B₁):=
  ((path d₀ ha₁).mono (le_max_left ..)).add
   ((two_cap.mul (WeightCap.of_total (le_rfl:(pd 2 B₁).totalDegree≤_))).mono
    (by rw[zero_add];exact le_max_right ..))
 have htc:cap 1 TT:=WeightCap.var 3
 have hbt:cap b (B₁*TT+C₁):=((ht.mul htc).mono (by clear * - hb₁ hb hl₁ hl₃; omega)).add hC
 have hat:cap (b-1) (A₀*TT+B₁):=((ha₁.mul htc).mono (by clear * - hb₁ hb hl₁ hl₃ hk; omega)).add (ht.mono hb₁)
 apply weight_cancel hn
 apply weight_cancel hq
 rw[hX,weighed_singleton,weighed_singleton]
 let m:=b+(b-1)
 have hi:cap m (2*pathD d₀ B₁*(B₁*TT+C₁)-pathD d₀ C₁*(A₀*TT+B₁)
    + pd 2 C₁*(B₁*TT+C₁)+(pathD d₀ A₀+2*pd 2 B₁)*(C₁*TT)):=by
  unfold m
  exact(((((two_cap.mul (path d₀ ht)).mul hbt).mono (by omega)).sub
   ((path d₀ hC).mul hat)).add (((hC.pd 2).mul hbt).mono
    (by change b-1+b≤_;omega))).add ((htk.mul (hC.mul htc)).mono (by clear * - hb₁ hb hl₁ hl₃ hk; omega))
 exact((ha₁.mul hi).mono (by unfold m;clear * - hb h₁ hl₁ hl₃; omega)).sub (((htk.mul ht).mul
  (hC.add (((two_cap.mul ht).mul htc).mono (by clear * - hb₁ hb hl₁ hl₃; omega)))).mono (by omega))
theorem cut_edge [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hA:A₀.totalDegree≤b-2) (hb₁:B₁.totalDegree≤b-1)
  (hC:cap b C₁) (hb:8≤b) (hn:A₀≠0) (hΔ:Δ≠0)
  (h₀:A₀=K₁*J) (h₁:J.totalDegree+3≤Q.totalDegree)
  (h₂:J.totalDegree+2≤(pd 2 Q).totalDegree)
  (h₃:Δ=P*(R*Q)) (h₄:pd 2 Δ=P*(R*pd 2 Q))
  (hc:Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁)
  (h12:b=12) (hsC:WeightCap sl 15 C₁)
  (hT:(J.totalDegree+3≤(pd 2 Q).totalDegree∧J.totalDegree+4≤Q.totalDegree) ∨
   (pd 2 Δ).totalDegree+4≤cost (pd 2 Δ))
  (hN:(P*R).totalDegree+10≤K₁.totalDegree+18→cap (1+(K₁.totalDegree+18)) (K₁*N₁))
  (ha₀:WeightCap Fin.val 0 A₀) (hpr:WeightCap Fin.val 2 (P*R))
  (hf:(swift d₀ (2*A₀*(P*R)) (K₁*N₁)).Small Fin.val 3):
  (swift d₀ (2*J*(P*R)) N₁).Small (fun _=>1) (2*b-6) ∧
  (swift d₀ (2*J*(P*R)) N₁).Small Fin.val 3:=by
 have hn':K₁*J≠0:=by rwa[←h₀]
 have hk:=left_ne_zero_of_mul hn'
 have hj:=right_ne_zero_of_mul hn'
 have h₅:A₀.totalDegree=K₁.totalDegree+J.totalDegree:=by rw[h₀,totalDegree_mul_of_isDomain hk hj]
 rw[←mul_assoc] at h₃ h₄
 have hh:P*R*Q≠0:=by rwa[←h₃]
 have hq:=right_ne_zero_of_mul hh
 have hp:=left_ne_zero_of_mul hh
 have hh':P*R*pd 2 Q≠0:=by
  rw[←h₄];exact partial_drop (by omega) (by omega)
 have he₁:Δ.totalDegree=(P*R).totalDegree+Q.totalDegree:=by
  rw[h₃,totalDegree_mul_of_isDomain hp hq]
 have he₂:(pd 2 Δ).totalDegree=(P*R).totalDegree+(pd 2 Q).totalDegree:=by
  rw[h₄,totalDegree_mul_of_isDomain hp (right_ne_zero_of_mul hh')]
 have hval:Δ.totalDegree≤2*b-2:=by
  apply total_of_cap
  rw[he,sq]
  exact(((WeightCap.of_total hb₁).mul (WeightCap.of_total hb₁)).mono (by clear * - h12 hT hN; omega)).sub
   (((WeightCap.of_total hA).mul hC).mono (by clear * - h12 hT hN; omega))
 have hnum:cap (1+(2*b-6)) N₁∧J.totalDegree+(P*R).totalDegree≤2*b-6:=by
  by_cases hh':(P*R).totalDegree+10≤K₁.totalDegree+18
  · refine⟨?_,by clear * - hA h12 hT hN h₅ he₁ hval hh'; omega⟩
    apply weight_cancel hk
    rw[weighed_singleton]
    exact(hN hh').mono (by omega)
  obtain⟨ht,hu,hv⟩:=first_bounds ha hB he hl hC hb
  obtain⟨hz₀,hz₁⟩:=tilt_top ha hB he hl hsC
  have hz₂:=(tilt_bounds B₁).2
  have hₐ:A₀.totalDegree+4≤Q.totalDegree+K₁.totalDegree:=by clear * - hB h₁ h₂ h12 hT hN h₅ he₁ he₂ hh' ht hu hv hz₀ hz₁ hz₂; omega
  have hᵦ:max A₀.totalDegree (pd 2 B₁).totalDegree+B₁.totalDegree+b ≤
    Q.totalDegree+K₁.totalDegree+(1+(2*b-6)):=by clear * - hB h₂ h12 hT hN h₅ he₁ he₂ hval hh' ht hu hv hz₀ hz₁ hz₂ hₐ; omega
  exact⟨lower_edge ha hB he hl hA hb₁ hC hb hk hq hₐ hᵦ hc,by clear * - hB h12 h₅ he₁ hval hh' hz₀ hz₂ hₐ hᵦ; omega⟩
 constructor
 · have hJ:=WeightCap.of_total (le_rfl:J.totalDegree≤_)
   have hP:=WeightCap.of_total (le_rfl:(P*R).totalDegree≤_)
   exact swift_small d₀ ((two_cap.mul hJ).mul hP)
    hnum.1
    (by omega) (by change 1≤_;omega) (after_one 3)
 have hJ:WeightCap Fin.val 0 J:=by
  rw[h₀] at ha₀
  exact weight_cancel hk (ha₀.mono (Nat.zero_le _))
 have hV:WeightCap Fin.val (Fin.val (3:Coord)+3) (K₁*N₁):=by
  simpa only[swift,ite_true] using hf.velocity 3
 have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
 exact swift_small d₀ ((htwo.mul hJ).mul hpr)
  (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
theorem cut_long [CharP E 2130706433] (ha:active A₀ 0) (hn:A₀≠0)
  (hB:B₁.weightedTotalDegree Fin.val≤3) (he:Δ=B₁^2-A₀*C₁)
  (hr:R∣A₀) (hrel:Δ=P*(R*Q)) (hΔ:Δ≠0) (hact:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (hQ:0<Q.degreeOf 2) (hwP:P.weightedTotalDegree Fin.val≤1)
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
  (hB₁:B₁.totalDegree≤11) (hC:cap 12 C₁) (hD:Δ.totalDegree≤22):
  ∃J K U:MvPolynomial Coord E,A₀=K*J ∧
   numerator d₀ A₀ B₁ R P U₂ V₂=K*U∧(P*R).totalDegree≤K.totalDegree+20:=by
 have hΔ':Δ=P*R*Q:=by rw[hrel,mul_assoc]
 have hpn:P*R*Q≠0:=by rwa[←hΔ']
 rw[hΔ',totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) (right_ne_zero_of_mul hpn)] at hD
 by_cases hq:2≤Q.totalDegree
 · exact⟨A₀,1,_,(one_mul _).symm,(one_mul _).symm,by omega⟩
 have hqv:=degreeOf_le_totalDegree Q 2
 have hpd:=val_bound P
 have hPQ:P*(R*Q)≠0:=by rwa[←hrel]
 have hRQ:=right_ne_zero_of_mul hPQ
 have hR:=left_ne_zero_of_mul hRQ
 have h₂:R.degreeOf 2=0:=low_dvd ha hn hr _ Dp
 have hl:Δ.degreeOf 2=1:=by
  rw[hrel,degreeOf_mul_eq (left_ne_zero_of_mul hPQ) hRQ,
   degreeOf_mul_eq hR (right_ne_zero_of_mul hRQ)]
  omega
 have h₂':P.degreeOf 2=0:=by omega
 have hlead:pd 2 Δ=P*(R*pd 2 Q):=by
  rw[hrel,pderiv_mul,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h₂',
   pderiv_eq_zero_of_degreeOf_eq_zero h₂,zero_mul,zero_add,zero_mul,zero_add]
 have hne:pd 2 Δ≠0:=partial_drop (by omega) (by omega)
 let N:=numerator d₀ A₀ B₁ R P U₂ V₂
 have hadd:A₀∣pd 2 Q*N:=by
  apply clear hn ha hΔ he (lead_square ha hB he hl) _ (numerator_formula hrel hu hv)
  rw[hlead,hrel];unfold N;ring
 obtain⟨J,K,V,hA,hJ,hco⟩:=peel A₀ (pd 2 Q)
 have hk:K∣N:=by
  rw[hA,hJ,mul_assoc] at hadd
  rw[hA] at hn
  exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp hadd)
 obtain⟨U,hU⟩:=hk
 refine⟨J,K,U,(hA.trans (mul_comm ..)),hU,?_⟩
 rw[hlead] at hne
 have hlead':=right_ne_zero_of_mul hne
 have hnot:=right_ne_zero_of_mul hlead'
 have hnot':J*V≠0:=by rwa[←hJ]
 have hstep:(pd 2 Q).totalDegree+1≤Q.totalDegree:=by
  obtain⟨x,hx,he⟩:=(pd 2 Q).support.exists_mem_eq_sup (support_nonempty.mpr hnot) Finsupp.degree
  have hy:=mem_support_iff.mp hx
  rw[coeff_pderiv] at hy
  have hz:=le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
  change Finsupp.degree (x+Finsupp.single (2:Coord) 1)≤Q.totalDegree at hz
  rw[map_add Finsupp.degree,Finsupp.degree_single] at hz
  exact(Nat.add_le_add_right he.le 1).trans hz
 have hj:J.totalDegree=0:=by
  rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')] at hstep
  omega
 have hAK:A₀.totalDegree=K.totalDegree:=by
  rw[hA] at hn ⊢
  rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hj,zero_add]
 by_cases hka:1≤K.totalDegree
 · omega
 obtain⟨ht,hu₀,_⟩:=first_bounds ha hB he hl hC Dp
 rw[hlead,←mul_assoc,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) hnot] at hu₀
 clear * - hQ hB₁ hq hqv hstep hAK hka ht hu₀; omega
end ClearRate
set_option maxHeartbeats 3200000 in
theorem Flow.edge [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤39)
  (h12:b=12) (hslope:WeightCap Bevel.slope 15 H)
  (hsmall:(middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2≤2):
  ∃R V s t,Quick d₀ H R V s t∧((s=3*b-6∧t=2)∨(s=2*b-6∧t=3)):=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hu,hv⟩:=hf.priced_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 by_cases hw₁:P.weightedTotalDegree Fin.val≤1
 · have hpr:WeightCap Fin.val 1 (P*R):=
    (show WeightCap Fin.val 1 P from Finset.sup_le_iff.mp hw₁).mul
     (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
   have hfast:(swift d₀ L F).Small Fin.val 2:=
    fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
    Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
   have hnA:A≠0:=ha₀
   have hx:=numerator_formula hf₁ hu hv
   have hd₀:Δ.totalDegree≤2*b-2:=by
    apply total_of_cap
    rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
     ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
   have hd₁:A.totalDegree≤b-2:=total_of_cap ha₁
   obtain⟨J,K,N,hK,hN,hbound⟩:=ClearRate.cut_long hA hnA (Finset.sup_le_iff.mpr hb')
    (show Δ=B^2-A*C₀ from rfl) hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hdq hw₁ hu hv
    ((total_of_cap hb₁).trans (by change b-1≤11;omega)) (hc₁.mono (by omega)) (by omega)
   change A=K*J at hK
   have hnK:K*J≠0:=by rwa[←hK]
   have hk:=left_ne_zero_of_mul hnK
   have hj:=right_ne_zero_of_mul hnK
   have htotal:A.totalDegree=K.totalDegree+J.totalDegree:=by rw[hK,totalDegree_mul_of_isDomain hk hj]
   have hal:(P*R).totalDegree+Q.totalDegree≤2*b-2:=by
    rwa[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
   have htarget:(P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-6):=by clear * - h12 hbound; omega
   have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+(3*b-6)):=
    fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
     (by change 2*1≤b;omega) (by decide:1+0=1)
     (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
     (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
   let L':=2*J*(P*R)
   change A=K*J at hK
   have heL:L=K*L':=by unfold L L';rw[hK];ring
   have hnL:φ L≠0:=by
    have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
    have htwo:(2:Φ)≠0:=by
     rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
    unfold L;rw[map_mul,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
   rw[heL,map_mul] at hnL
   have hvel:φ N=φ L'*D₀ (φ TT):=by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
    change F=K*N at hN
    rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
    exact hV
   have hhL:active L' 2:=(low_factor (by rwa[←heL])
    (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
   change F=K*N at hN
   rw[hN] at hspeed hfast
   refine⟨L',N,3*b-6,2,⟨hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩,Or.inl ⟨rfl,rfl⟩⟩
   · have hh:WeightCap (fun _:Coord=>1) (1+(K.totalDegree+(3*b-6))) (K*N):=by
      simpa only[swift,ite_true] using hspeed.velocity 3
     apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
      (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
     · apply weight_cancel hk
       rw[weighed_singleton]
       exact hh.mono (by change 1+(K.totalDegree+(3*b-6))≤K.totalDegree+(1+(3*b-6));omega)
     · omega
     change 1≤_
     omega
   · have hJ:WeightCap Fin.val 0 J:=by
      change WeightCap Fin.val 0 A at ha
      rw[hK] at ha
      exact weight_cancel hk (ha.mono (Nat.zero_le _))
     have hV:WeightCap Fin.val (Fin.val (3:Coord)+2) (K*N):=by
      simpa only[swift,ite_true] using hfast.velocity 3
     have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
      simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
     exact swift_small d₀ ((htwo.mul hJ).mul hpr)
      (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
   intro x hx₁ hx₂ hx₃
   have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
   rw[heL,map_mul] at h
   exact right_ne_zero_of_mul h
 have hd₁:Δ.degreeOf 2=1:=by
  change Δ.degreeOf 2≤2 at hsmall
  by_contra he₂
  exact hw₁ (Conic.quadratic_price hp hφ hH hd hg hf hz ht hs hA hAn hB
   (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hf₁ hn htop hsq (by omega))
 have hpd:=hf.linear_case hp hφ hH hd hg hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hd₁
 obtain⟨J,K,N,hK,hN,hj,hj',hl',hTilt⟩:=
  ClearRate.shorten_edge hA (show A≠0 from ha₀) (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
  hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hsq hdq hu hv hd₁ hpd (by omega)
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 have hfast:(swift d₀ L F).Small Fin.val 3:=
  fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 let L':=2*J*(P*R)
 change A=K*J at hK
 have heL:L=K*L':=by unfold L L';rw[hK];ring
 have hnL:φ L≠0:=by
  have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
  have htwo:(2:Φ)≠0:=by
   rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
  unfold L;rw[map_mul,map_mul,map_ofNat]
  exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
 rw[heL,map_mul] at hnL
 have hv':φ N=φ L'*D₀ (φ TT):=by
  apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
  change F=K*N at hN
  rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
  exact hV
 have hhL:active L' 2:=(low_factor (by rwa[←heL])
  (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
 have hx:=numerator_formula hf₁ hu hv
 rw[hN] at hx
 unfold F at hfast
 rw[hN] at hfast
 have hwide:(P*R).totalDegree+10≤K.totalDegree+18 →
   WeightCap (fun _:Coord=>1) (1+(K.totalDegree+18)) (K*N):=by
  intro hq
  have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+18):=
   fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
    (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
  change F=K*N at hN
  rw[hN] at hspeed
  simpa only[swift,ite_true] using hspeed.velocity 3
 obtain⟨_,_,hCt⟩:=quad_ranges hslope Dp
 obtain⟨h₁,h₂⟩:=ClearRate.cut_edge hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl) hd₁
  (total_of_cap ha₁) (total_of_cap hb₁) hc₁ hbl ha₀ hn hK hj hj' hf₁ hl' hx h12 hCt hTilt hwide ha hpr hfast
 refine⟨L',N,2*b-6,3,⟨hhL,h₁,h₂,?_,rapid_contact hp hH hf hv'⟩,Or.inr ⟨rfl,rfl⟩⟩
 intro x hx₁ hx₂ hx₃
 have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
 rw[heL,map_mul] at h
 exact right_ne_zero_of_mul h
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂:MvPolynomial Coord E}
theorem quad_active7 [CharP E 2130706433] (hw:WeightCap Fin.val 7 H) (hb:H.totalDegree≤39):
  active (pd 3 (pd 3 H)) 1∧active (middle H) 2∧active (rootPart H) 2:=by
 obtain⟨h₁,h₂,h₃⟩:=quad_ranges hw Dp
 obtain⟨h₄,h₅,h₆⟩:=quad_ranges (WeightCap.of_total hb) Dp
 have ha:active (pd 3 (pd 3 H)) 1:=active_of_cap h₁
 have hb':active (middle H) 2:=by
  apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₅)) Dp)
  rw[middle,map_sub,pderiv_mul,ha.silent (show(1:Coord)<3 by decide)]
  simp
 refine⟨ha,hb',derivative_axis (lt_of_le_of_lt
  ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₆)) Dp) ?_⟩
 simp only[rootPart,map_sub,map_add,pderiv_mul,hb'.silent (show(2:Coord)<3 by decide),
  ha.silent (show(1:Coord)<3 by decide),pderiv_X_self]
 unfold middle
 ring
theorem Flow.clear_transport7 (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0) (hf:Flow φ d₀ D₀) (hz:D₀ z=0)
  (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 1) (hb:active B₁ 2) (hΔ:active Δ 2)
  (hg:φ G≠0) (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁):
  ∃Q:MvPolynomial Coord E,active Q 1∧Q≠0∧Δ∣(A₀*pathD d₀ Δ-B₁*pd 2 Δ)^2*Q:=by
 have hw:active (A₀*pathD d₀ Δ-B₁*pd 2 Δ) 2:=kept_iff.mp
  ((kept_iff.mpr (mult_active (ha.weaken Dp) hΔ.shifted)).sub
   (kept_iff.mpr (mult_active hb (active_pd hΔ))))
 have hb':active (A₀+A₀) 2:=
  kept_iff.mp ((kept_iff.mpr (ha.weaken Dp)).add (kept_iff.mpr (ha.weaken Dp)))
 have hc':active (-(pd 2 Δ)) 2:=
  kept_iff.mp ((kept_iff.mpr (active_pd hΔ)).neg)
 apply hf.clear_square hp hφ hH hz ht hs hg hΔ hw (floor_active φ hb') (floor_active φ hc') h₁
 have hv:=congrArg D₀ h₁
 rw[sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at hv
 rw[map_sub,map_mul,map_mul,map_add,map_neg]
 have hg':=congrArg φ h₂
 rw[map_add,map_mul] at hg'
 linear_combination -φ A₀*hv+φ (pd 2 Δ)*hg'
theorem Flow.velocity7 (hf:Flow φ d₀ D₀)
  (ha:active A₀ 1) (hA:φ A₀≠0) (hb:active B₁ 2) (hΔ:active Δ 2)
  (h₁:φ G^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (hg:φ G≠0) (h₃:Δ=B₁^2-A₀*C₁)
  (he:Δ=P*(R*Q))
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁):
  φ (numerator d₀ A₀ B₁ R P U₂ V₂)=φ (2*A₀*(P*R))*D₀ (φ TT):=by
 have hn:φ Δ≠0:=h₁ ▸ pow_ne_zero 2 hg
 have hnQ:φ Q≠0:=fun h=>hn (by rw[he,map_mul,map_mul,h,mul_zero,mul_zero])
 have hr:φ (headRise d₀ A₀ B₁)=D₀ (φ G)-φ A₀*D₀ (φ TT):=by
  rw[h₂,map_add,map_mul,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
   hf.short_chain (ha.weaken Dp),hf.short_chain hb,ha.silent (show(1:Coord)<2 by decide)]
  simp only[headRise,map_add,map_mul,map_zero]
  ring
 have h₅:=congrArg D₀ h₁
 rw[sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at h₅
 apply mul_left_cancel₀ hnQ
 rw[←map_mul,numerator_formula he hu hv,←h₂,map_sub,map_sub,map_mul,map_mul,
  map_mul,map_mul,hr]
 have h₆:Q*(2*A₀*(P*R))=2*A₀*Δ:=by rw[he];ring
 rw[←mul_assoc (φ Q),←map_mul φ Q,h₆,map_mul,map_mul]
 have h₂':=congrArg φ h₂
 rw[map_add,map_mul] at h₂'
 have h₃':=congrArg φ h₃
 rw[map_sub,map_pow,map_mul] at h₃'
 have h₇:φ (B₁*TT+C₁)= -φ G*φ TT:=by
  apply mul_left_cancel₀ hA
  rw[map_add,map_mul]
  linear_combination h₁+h₃'-(φ G+φ B₁)*h₂'
 rw[h₇,show φ 2=2 by rw[map_ofNat]]
 linear_combination -φ G*h₅+2*D₀ (φ G)*h₁
theorem width_seven_degree [CharP E 2130706433] (hn:H≠0)
  (hw:Banner.width H=7) (ha:active (pd 3 (pd 3 H)) 1)
  (hy:WeightCap Fin.val 7 (rootPart H)):
  4≤(middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight Banner.scale y)
 have htail:Banner.tail x=7:=he.symm.trans hw
 rw[Banner.tail_eq] at htail
 have hhead:Finsupp.single 3 1≤x:=Finsupp.single_le_iff.mpr (by omega)
 obtain⟨ν,rfl⟩:=exists_add_of_le hhead
 rw[add_comm] at hx
 simp only[Finsupp.add_apply,Finsupp.single_eq_same,
  Finsupp.single_eq_of_ne (by decide:(2:Coord)≠3)] at htail
 have hv:ν∈(pd 3 H).support:=by
  rw[MvPolynomial.mem_support_iff,coeff_pderiv]
  refine mul_ne_zero (mem_support_iff.mp hx) ?_
  rw[←Nat.cast_add_one,Ne,CharP.cast_eq_zero_iff E 2130706433]
  exact Nat.not_dvd_of_pos_of_lt (by clear * - htail; omega) (by omega)
 have hb:2≤(middle H).degreeOf 2:=by
  have h₁:=le_degreeOf_of_mem_support 2 hv
  have h₂:=degreeOf_add_le 2 (middle H) (pd 3 (pd 3 H)*TT)
  rw[middle,sub_add_cancel] at h₂
  have h₃:(pd 3 (pd 3 H)*TT).degreeOf 2≤0:=
   (degreeOf_mul_le ..).trans (by rw[low_two ha,degreeOf_X_of_ne Dp])
  unfold middle
  clear * - htail h₁ h₂ h₃; omega
 have hnb:middle H≠0:=by intro he;rw[he,degreeOf_zero] at hb;omega
 have hsq:(middle H*middle H).degreeOf 2=(middle H).degreeOf 2+(middle H).degreeOf 2:=degreeOf_mul_eq hnb hnb
 have hy':(rootPart H).weightedTotalDegree Fin.val≤7:=Finset.sup_le_iff.mpr hy
 have hl:(pd 3 (pd 3 H)*rootPart H).degreeOf 2≤3:=by
  have hx:=val_axis (rootPart H) 2
  change 2*(rootPart H).degreeOf 2≤_ at hx
  exact(degreeOf_mul_le ..).trans (by rw[low_two ha];omega)
 let R:=pd 3 (pd 3 H)*rootPart H
 have h₄:=degreeOf_add_le 2 (middle H^2-R) R
 rw[sub_add_cancel,sq] at h₄
 rw[sq]
 unfold R at h₄
 omega
theorem Flow.quotients7 [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1) (hg':φ G≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 1) (ha':φ A₀≠0)
  (hb:active B₁ 2)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤8) (hdeg:4≤Δ.degreeOf 2)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (h₃:Δ=B₁^2-A₀*C₁):
  ∃R P Q U V:MvPolynomial Coord E,R∣A₀∧Δ=P*(R*Q) ∧
   0<Q.degreeOf 2∧(P*R).weightedTotalDegree Fin.val≤2 ∧
   U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ∧Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁:=by
 obtain⟨W,hW,hnW,hsq⟩:=hf.clear_transport7 hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
 have h₀:A₀≠0:=fun h=>ha' (by rw[h,map_zero])
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hg' (h₁.trans (by rw[h,map_zero]))
 obtain⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩:=
  common_sheet (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=pathD d₀ Δ) h₀
   (by rwa[←h₃]) (by rwa[←h₃])
 rw[←h₃] at he
 have htop:P.degreeOf 2<(R*Q).degreeOf 2:=hf.half hp hφ hH hz ht hs hg'
  (by rwa[he]) hW hnW (h₁.trans (congrArg φ he.symm)) (quadratic_out hp hd hg) hdiv
 have hn':P*(R*Q)≠0:=he.symm ▸ hn
 have hrq:=right_ne_zero_of_mul hn'
 have hz':R.degreeOf 2=0:=by
  obtain⟨T,hT⟩:=hr
  have hh:=low_two ha
  rw[hT] at hh h₀
  rw[degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
  omega
 rw[←he,degreeOf_mul_eq (left_ne_zero_of_mul hn') hrq] at hdeg
 have hQ:3≤Q.degreeOf 2:=by
  rw[degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop hdeg
  omega
 refine⟨R,P,Q,U,V,hr,he.symm,by omega,?_,hu,hv⟩
 have h':=val_axis Q 2
 change 2*Q.degreeOf 2≤_ at h'
 rw[←he,←mul_assoc] at hw
 rw[←mul_assoc] at hn'
 rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')] at hw
 omega
theorem Flow.rapid7 [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 7 H) (hb:H.totalDegree≤b) (hw7:Banner.width H=7) (hbl:8≤b) (hbh:b≤39):
  ∃R V,Quick d₀ H R V (3*b-5) 4:=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active7 hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 8 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hu,hv⟩:=hf.quotients7 hp hφ hH hd hg hH hz ht hs hA hAn hB
  hΔ (Finset.sup_le_iff.mpr hc') (width_seven_degree (fun h=>ha₀ (by rw[h,map_zero,map_zero])) hw7 hA hc) he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity7 hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 refine⟨L,F,hL,?_,?_,rapid_nonzero hf₁ he,rapid_contact hp hH hf hV⟩
 · obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
   have h₀:Δ.totalDegree≤2*b-2:=by
    apply total_of_cap
    rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
     ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
   have hpr:(P*R).totalDegree≤2*b-3:=by
    rw[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
    have hh:=degreeOf_le_totalDegree Q 2
    omega
   exact fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total hpr)
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change 2*b-3+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
    (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
 have hpr:WeightCap Fin.val 2 (P*R):=Finset.sup_le_iff.mp hwp
 exact fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂ J₂:MvPolynomial Coord E}
namespace ClearRate
variable {F K₁ N₁ J:MvPolynomial Coord E}
local notation "cap" => WeightCap (fun _ : Coord => 1)
local notation "sl" => Bevel.slope
local notation "cost" => weightedTotalDegree Bevel.slope
theorem nB5y [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hC:WeightCap sl 16 C₁):
  2*cost (pd 2 B₁)≤A₀.totalDegree+12 ∧
  cost (pd 2 Δ)≤ max (cost B₁+cost (pd 2 B₁)) (A₀.totalDegree+14):=by
 have h₀:=ha.silent (show(0:Coord)<2 by decide)
 have hc:pd 2 (pd 2 Δ)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 2 Δ;omega)
 have hb':pd 2 (pd 2 B₁)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by
   have:=degreeOf_pderiv_le_sub_one 2 B₁;have:=val_bound B₁;omega)
 have hh:pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀];ring
 have ha₁:WeightCap sl A₀.totalDegree A₀:=Finset.sup_le_iff.mp (tilt_zero (univariate_degree ha)).le
 have ht:WeightCap sl 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=sl) (2:E)
 have hb₁:WeightCap sl (cost B₁) B₁:=Finset.sup_le_iff.mp le_rfl
 constructor
 · have eq:2*(pd 2 B₁*pd 2 B₁)=A₀*pd 2 (pd 2 C₁):=by
    rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀,zero_mul,zero_add,map_sub,
     map_add,pderiv_mul,pderiv_mul,pderiv_mul,h₀,hb'] at hc
    linear_combination hc
   by_cases hz:pd 2 B₁=0
   · simp[hz,weightedTotalDegree]
   have hv:WeightCap sl (A₀.totalDegree+12) (2*(pd 2 B₁*pd 2 B₁)):=by
    rw[eq]
    exact(ha₁.mul ((hC.pd 2).pd 2)).mono (by change _+(16-2-2)≤_;omega)
   have hdeg:cost (2*(pd 2 B₁*pd 2 B₁))≤_:=Finset.sup_le_iff.mpr hv
   rw[weightedTotalDegree_mul _ _ _ two (mul_ne_zero hz hz),weightedTotalDegree_mul _ _ _ hz hz] at hdeg
   omega
 · apply Finset.sup_le_iff.mpr
   rw[hh]
   have hv:WeightCap sl (cost (pd 2 B₁)) (pd 2 B₁):=Finset.sup_le_iff.mp le_rfl
   exact(((ht.mul hb₁).mul hv).mono (by omega)).sub
    ((ha₁.mul (hC.pd 2)).mono (by change A₀.totalDegree+(16-2)≤_;omega))
theorem nk1O [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hA:A₀.totalDegree≤b-2) (hb₁:B₁.totalDegree≤b-1)
  (hC:cap b C₁) (hb:8≤b) (hn:A₀≠0) (hΔ:Δ≠0)
  (h₀:A₀=K₁*J) (h₁:J.totalDegree+3≤Q.totalDegree)
  (h₂:J.totalDegree+2≤(pd 2 Q).totalDegree)
  (h₃:Δ=P*(R*Q)) (h₄:pd 2 Δ=P*(R*pd 2 Q))
  (hc:Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁)
  (h13:b=13) (hsC:WeightCap sl 16 C₁)
  (hT:(J.totalDegree+3≤(pd 2 Q).totalDegree∧J.totalDegree+4≤Q.totalDegree) ∨
   (pd 2 Δ).totalDegree+4≤cost (pd 2 Δ))
  (hN:(P*R).totalDegree+11≤K₁.totalDegree+20→cap (1+(K₁.totalDegree+20)) (K₁*N₁))
  (ha₀:WeightCap Fin.val 0 A₀) (hpr:WeightCap Fin.val 2 (P*R))
  (hf:(swift d₀ (2*A₀*(P*R)) (K₁*N₁)).Small Fin.val 3):
  (swift d₀ (2*J*(P*R)) N₁).Small (fun _=>1) (2*b-6) ∧
  (swift d₀ (2*J*(P*R)) N₁).Small Fin.val 3:=by
 have hn':K₁*J≠0:=by rwa[←h₀]
 have hk:=left_ne_zero_of_mul hn'
 have hj:=right_ne_zero_of_mul hn'
 have h₅:A₀.totalDegree=K₁.totalDegree+J.totalDegree:=by rw[h₀,totalDegree_mul_of_isDomain hk hj]
 rw[←mul_assoc] at h₃ h₄
 have hh:P*R*Q≠0:=by rwa[←h₃]
 have hq:=right_ne_zero_of_mul hh
 have hp:=left_ne_zero_of_mul hh
 have hh':P*R*pd 2 Q≠0:=by
  rw[←h₄];exact partial_drop (by omega) (by omega)
 have he₁:Δ.totalDegree=(P*R).totalDegree+Q.totalDegree:=by
  rw[h₃,totalDegree_mul_of_isDomain hp hq]
 have he₂:(pd 2 Δ).totalDegree=(P*R).totalDegree+(pd 2 Q).totalDegree:=by
  rw[h₄,totalDegree_mul_of_isDomain hp (right_ne_zero_of_mul hh')]
 have hval:Δ.totalDegree≤2*b-2:=by
  apply total_of_cap
  rw[he,sq]
  exact(((WeightCap.of_total hb₁).mul (WeightCap.of_total hb₁)).mono (by omega)).sub
   (((WeightCap.of_total hA).mul hC).mono (by clear * - h13 hT hN; omega))
 have hnum:cap (1+(2*b-6)) N₁∧J.totalDegree+(P*R).totalDegree≤2*b-6:=by
  by_cases hh':(P*R).totalDegree+11≤K₁.totalDegree+20
  · refine⟨?_,by clear * - hA h13 hT hN h₅ he₁ hval hh'; omega⟩
    apply weight_cancel hk
    rw[weighed_singleton]
    exact(hN hh').mono (by omega)
  obtain⟨ht,hu,hv⟩:=first_bounds ha hB he hl hC hb
  obtain⟨hz₀,hz₁⟩:=nB5y ha hB he hl hsC
  have hz₂:=(tilt_bounds B₁).2
  have hₐ:A₀.totalDegree+4≤Q.totalDegree+K₁.totalDegree:=by clear * - hB h₁ h₂ h13 hT hN h₅ he₁ he₂ hh' ht hu hv hz₀ hz₁ hz₂; omega
  have hᵦ:max A₀.totalDegree (pd 2 B₁).totalDegree+B₁.totalDegree+b ≤
    Q.totalDegree+K₁.totalDegree+(1+(2*b-6)):=by clear * - hB h₂ h13 hT hN h₅ he₁ he₂ hval hh' ht hu hv hz₀ hz₁ hz₂ hₐ; omega
  exact⟨lower_edge ha hB he hl hA hb₁ hC hb hk hq hₐ hᵦ hc,by clear * - hB h13 h₅ he₁ hval hh' hz₀ hz₂ hₐ hᵦ; omega⟩
 constructor
 · have hJ:=WeightCap.of_total (le_rfl:J.totalDegree≤_)
   have hP:=WeightCap.of_total (le_rfl:(P*R).totalDegree≤_)
   exact swift_small d₀ ((two_cap.mul hJ).mul hP)
    hnum.1
    (by omega) (by change 1≤_;omega) (after_one 3)
 have hJ:WeightCap Fin.val 0 J:=by
  rw[h₀] at ha₀
  exact weight_cancel hk (ha₀.mono (Nat.zero_le _))
 have hV:WeightCap Fin.val (Fin.val (3:Coord)+3) (K₁*N₁):=by
  simpa only[swift,ite_true] using hf.velocity 3
 have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
 exact swift_small d₀ ((htwo.mul hJ).mul hpr)
  (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
theorem nk1P [CharP E 2130706433] (ha:active A₀ 0) (hn:A₀≠0)
  (hB:B₁.weightedTotalDegree Fin.val≤3) (he:Δ=B₁^2-A₀*C₁)
  (hr:R∣A₀) (hrel:Δ=P*(R*Q)) (hΔ:Δ≠0) (hact:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (hQ:0<Q.degreeOf 2) (hwP:P.weightedTotalDegree Fin.val≤1)
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
  (hB₁:B₁.totalDegree≤12) (hC:cap 13 C₁) (hD:Δ.totalDegree≤24):
  ∃J K U:MvPolynomial Coord E,A₀=K*J ∧
   numerator d₀ A₀ B₁ R P U₂ V₂=K*U∧(P*R).totalDegree≤K.totalDegree+22:=by
 have hΔ':Δ=P*R*Q:=by rw[hrel,mul_assoc]
 have hpn:P*R*Q≠0:=by rwa[←hΔ']
 rw[hΔ',totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) (right_ne_zero_of_mul hpn)] at hD
 by_cases hq:2≤Q.totalDegree
 · exact⟨A₀,1,_,(one_mul _).symm,(one_mul _).symm,by omega⟩
 have hqv:=degreeOf_le_totalDegree Q 2
 have hpd:=val_bound P
 have hPQ:P*(R*Q)≠0:=by rwa[←hrel]
 have hRQ:=right_ne_zero_of_mul hPQ
 have hR:=left_ne_zero_of_mul hRQ
 have h₂:R.degreeOf 2=0:=low_dvd ha hn hr _ Dp
 have hl:Δ.degreeOf 2=1:=by
  rw[hrel,degreeOf_mul_eq (left_ne_zero_of_mul hPQ) hRQ,
   degreeOf_mul_eq hR (right_ne_zero_of_mul hRQ)]
  omega
 have h₂':P.degreeOf 2=0:=by omega
 have hlead:pd 2 Δ=P*(R*pd 2 Q):=by
  rw[hrel,pderiv_mul,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h₂',
   pderiv_eq_zero_of_degreeOf_eq_zero h₂,zero_mul,zero_add,zero_mul,zero_add]
 have hne:pd 2 Δ≠0:=partial_drop (by omega) (by omega)
 let N:=numerator d₀ A₀ B₁ R P U₂ V₂
 have hadd:A₀∣pd 2 Q*N:=by
  apply clear hn ha hΔ he (lead_square ha hB he hl) _ (numerator_formula hrel hu hv)
  rw[hlead,hrel];unfold N;ring
 obtain⟨J,K,V,hA,hJ,hco⟩:=peel A₀ (pd 2 Q)
 have hk:K∣N:=by
  rw[hA,hJ,mul_assoc] at hadd
  rw[hA] at hn
  exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp hadd)
 obtain⟨U,hU⟩:=hk
 refine⟨J,K,U,(hA.trans (mul_comm ..)),hU,?_⟩
 rw[hlead] at hne
 have hlead':=right_ne_zero_of_mul hne
 have hnot:=right_ne_zero_of_mul hlead'
 have hnot':J*V≠0:=by rwa[←hJ]
 have hstep:(pd 2 Q).totalDegree+1≤Q.totalDegree:=by
  obtain⟨x,hx,he⟩:=(pd 2 Q).support.exists_mem_eq_sup (support_nonempty.mpr hnot) Finsupp.degree
  have hy:=mem_support_iff.mp hx
  rw[coeff_pderiv] at hy
  have hz:=le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
  change Finsupp.degree (x+Finsupp.single (2:Coord) 1)≤Q.totalDegree at hz
  rw[map_add Finsupp.degree,Finsupp.degree_single] at hz
  exact(Nat.add_le_add_right he.le 1).trans hz
 have hj:J.totalDegree=0:=by
  rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')] at hstep
  omega
 have hAK:A₀.totalDegree=K.totalDegree:=by
  rw[hA] at hn ⊢
  rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hj,zero_add]
 by_cases hka:1≤K.totalDegree
 · omega
 obtain⟨ht,hu₀,_⟩:=first_bounds ha hB he hl hC Dp
 rw[hlead,←mul_assoc,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) hnot] at hu₀
 clear * - hQ hB₁ hq hqv hstep hAK hka ht hu₀; omega
end ClearRate
set_option maxHeartbeats 3200000 in
theorem Flow.edge13 [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤39)
  (h13:b=13) (hslope:WeightCap Bevel.slope 16 H)
  (hsmall:(middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2≤2):
  ∃R V s t,Quick d₀ H R V s t∧((s=3*b-6∧t=2)∨(s=2*b-6∧t=3)):=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hu,hv⟩:=hf.priced_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 by_cases hw₁:P.weightedTotalDegree Fin.val≤1
 · have hpr:WeightCap Fin.val 1 (P*R):=
    (show WeightCap Fin.val 1 P from Finset.sup_le_iff.mp hw₁).mul
     (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
   have hfast:(swift d₀ L F).Small Fin.val 2:=
    fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
    Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
   have hnA:A≠0:=ha₀
   have hx:=numerator_formula hf₁ hu hv
   have hd₀:Δ.totalDegree≤2*b-2:=by
    apply total_of_cap
    rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
     ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
   have hd₁:A.totalDegree≤b-2:=total_of_cap ha₁
   obtain⟨J,K,N,hK,hN,hbound⟩:=ClearRate.nk1P hA hnA (Finset.sup_le_iff.mpr hb')
    (show Δ=B^2-A*C₀ from rfl) hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hdq hw₁ hu hv
    ((total_of_cap hb₁).trans (by change b-1≤12;omega)) (hc₁.mono (by omega)) (by omega)
   change A=K*J at hK
   have hnK:K*J≠0:=by rwa[←hK]
   have hk:=left_ne_zero_of_mul hnK
   have hj:=right_ne_zero_of_mul hnK
   have htotal:A.totalDegree=K.totalDegree+J.totalDegree:=by rw[hK,totalDegree_mul_of_isDomain hk hj]
   have hal:(P*R).totalDegree+Q.totalDegree≤2*b-2:=by
    rwa[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
   have htarget:(P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-6):=by clear * - h13 hbound; omega
   have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+(3*b-6)):=
    fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
     (by change 2*1≤b;omega) (by decide:1+0=1)
     (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
     (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
   let L':=2*J*(P*R)
   change A=K*J at hK
   have heL:L=K*L':=by unfold L L';rw[hK];ring
   have hnL:φ L≠0:=by
    have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
    have htwo:(2:Φ)≠0:=by
     rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
    unfold L;rw[map_mul,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
   rw[heL,map_mul] at hnL
   have hvel:φ N=φ L'*D₀ (φ TT):=by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
    change F=K*N at hN
    rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
    exact hV
   have hhL:active L' 2:=(low_factor (by rwa[←heL])
    (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
   change F=K*N at hN
   rw[hN] at hspeed hfast
   refine⟨L',N,3*b-6,2,⟨hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩,Or.inl ⟨rfl,rfl⟩⟩
   · have hh:WeightCap (fun _:Coord=>1) (1+(K.totalDegree+(3*b-6))) (K*N):=by
      simpa only[swift,ite_true] using hspeed.velocity 3
     apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
      (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
     · apply weight_cancel hk
       rw[weighed_singleton]
       exact hh.mono (by change 1+(K.totalDegree+(3*b-6))≤K.totalDegree+(1+(3*b-6));omega)
     · omega
     change 1≤_
     omega
   · have hJ:WeightCap Fin.val 0 J:=by
      change WeightCap Fin.val 0 A at ha
      rw[hK] at ha
      exact weight_cancel hk (ha.mono (Nat.zero_le _))
     have hV:WeightCap Fin.val (Fin.val (3:Coord)+2) (K*N):=by
      simpa only[swift,ite_true] using hfast.velocity 3
     have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
      simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
     exact swift_small d₀ ((htwo.mul hJ).mul hpr)
      (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
   intro x hx₁ hx₂ hx₃
   have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
   rw[heL,map_mul] at h
   exact right_ne_zero_of_mul h
 have hd₁:Δ.degreeOf 2=1:=by
  change Δ.degreeOf 2≤2 at hsmall
  by_contra he₂
  exact hw₁ (Conic.quadratic_price hp hφ hH hd hg hf hz ht hs hA hAn hB
   (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hf₁ hn htop hsq (by omega))
 have hpd:=hf.linear_case hp hφ hH hd hg hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hd₁
 obtain⟨J,K,N,hK,hN,hj,hj',hl',hTilt⟩:=
  ClearRate.shorten_edge hA (show A≠0 from ha₀) (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
  hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hsq hdq hu hv hd₁ hpd (by omega)
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 have hfast:(swift d₀ L F).Small Fin.val 3:=
  fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 let L':=2*J*(P*R)
 change A=K*J at hK
 have heL:L=K*L':=by unfold L L';rw[hK];ring
 have hnL:φ L≠0:=by
  have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
  have htwo:(2:Φ)≠0:=by
   rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
  unfold L;rw[map_mul,map_mul,map_ofNat]
  exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
 rw[heL,map_mul] at hnL
 have hv':φ N=φ L'*D₀ (φ TT):=by
  apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
  change F=K*N at hN
  rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
  exact hV
 have hhL:active L' 2:=(low_factor (by rwa[←heL])
  (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
 have hx:=numerator_formula hf₁ hu hv
 rw[hN] at hx
 unfold F at hfast
 rw[hN] at hfast
 have hwide:(P*R).totalDegree+11≤K.totalDegree+20 →
   WeightCap (fun _:Coord=>1) (1+(K.totalDegree+20)) (K*N):=by
  intro hq
  have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+20):=
   fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
    (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
  change F=K*N at hN
  rw[hN] at hspeed
  simpa only[swift,ite_true] using hspeed.velocity 3
 obtain⟨_,_,hCt⟩:=quad_ranges hslope Dp
 obtain⟨h₁,h₂⟩:=ClearRate.nk1O hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl) hd₁
  (total_of_cap ha₁) (total_of_cap hb₁) hc₁ hbl ha₀ hn hK hj hj' hf₁ hl' hx h13 hCt hTilt hwide ha hpr hfast
 refine⟨L',N,2*b-6,3,⟨hhL,h₁,h₂,?_,rapid_contact hp hH hf hv'⟩,Or.inr ⟨rfl,rfl⟩⟩
 intro x hx₁ hx₂ hx₃
 have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
 rw[heL,map_mul] at h
 exact right_ne_zero_of_mul h
end
end Aster71.Plane
end
end
