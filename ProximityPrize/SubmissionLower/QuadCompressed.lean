import ProximityPrize.SubmissionLower.QuadMotion
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Tactic.LinearCombination
import ProximityPrize.SubmissionLower.QuadRead
import ProximityPrize.SubmissionLower.Arc029
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadCompress
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Quad
section
set_option Elab.async false
open MvPolynomial
private theorem primitive_quadratic_relation{F L:Type} [Field F][Field L][Algebra F L]
  {x z:L}{p:Polynomial F}(hp:p≠0)(hd:p.natDegree≤2)
  (hx:Polynomial.aeval x p=0)(hgen:IntermediateField.adjoin F {x}= ⊤)
  (hz:z∉(algebraMap F L).range):
  ∃c d:F,z^2=algebraMap F L c*z+algebraMap F L d:=by
 have hxi:IsIntegral F x:=isAlgebraic_iff_isIntegral.mp ⟨p,hp,hx⟩
 have hdim:Module.finrank F L=(minpoly F x).natDegree:=by
  calc
   _=Module.finrank F (⊤ : IntermediateField F L):=IntermediateField.finrank_top'.symm
   _=_:=by rw[←hgen,IntermediateField.adjoin.finrank hxi]
 have hpos:0<Module.finrank F L:=by rw[hdim];exact minpoly.natDegree_pos hxi
 letI:Module.Finite F L:=Module.finite_of_finrank_pos hpos
 have hzi:=IsIntegral.of_finite F z
 have hle:(minpoly F z).natDegree≤2:=
  (minpoly.natDegree_le z).trans
   (hdim.trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd F x hx) hp).trans hd))
 have he:(minpoly F z).natDegree=2:=
  hle.antisymm ((minpoly.two_le_natDegree_iff hzi).mpr hz)
 have hm:(minpoly F z).coeff 2=1:=by
  rw[←he]
  exact(minpoly.monic hzi).leadingCoeff
 have hv:=minpoly.aeval F z
 rw[Polynomial.aeval_eq_sum_range' (show(minpoly F z).natDegree<3 by omega),
  Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ] at hv
 simp only[Finset.range_zero,Finset.sum_empty,zero_add,Algebra.smul_def,
  pow_zero,pow_one,mul_one,hm,map_one,one_mul] at hv
 refine⟨-(minpoly F z).coeff 1,-(minpoly F z).coeff 0,?_⟩
 simp only[map_neg]
 linear_combination hv

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}

private theorem coeff_mem_roof(P:A E):frontMap φ P∈roofField φ:=by
 induction P using MvPolynomial.induction_on with
 | C e=>
  have he:algebraMap E Φ e∈roofField φ:=
   floor_le (floor_base ((base φ 2).algebraMap_mem e))
  simpa[frontMap] using he
 | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
 | mul_X P i hP=>
  have hi:i.castSucc≤(2:Fin 4):=by fin_cases i<;>decide
  rw[map_mul]
  refine mul_mem hP ?_
  simpa[frontMap,axis] using floor_le (floor_axis φ hi)

private theorem roof_generator(hφ:Fractions φ.toRingHom):
  IntermediateField.adjoin (roofField φ) {finalJet φ}= ⊤ := by
 let S:=IntermediateField.adjoin (roofField φ) {finalJet φ}
 have include_roof (v:Φ) (hv:v∈roofField φ):v∈S:=
  S.algebraMap_mem ⟨v,hv⟩
 have hi (i:Fin 4):φ (MvPolynomial.X i)∈S:=by
  by_cases h:i=3
  · subst i
    exact IntermediateField.mem_adjoin_simple_self (roofField φ) (finalJet φ)
  · exact include_roof _ (floor_le (floor_axis φ (by omega)))
 have hm (P:MvPolynomial (Fin 4) E):φ P∈S:=by
  induction P using MvPolynomial.induction_on with
  | C e=>
   apply include_roof
   change φ (algebraMap E (MvPolynomial (Fin 4) E) e)∈roofField φ
   rw[φ.commutes]
   exact floor_le (floor_base ((base φ 2).algebraMap_mem e))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hi i)
 apply top_unique
 intro v _
 obtain⟨P,Q,hq,he⟩:=hφ v
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hm P) (hm Q)

theorem quadratic_relation{z:Φ}(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hd:degreeOf 3 H=2)(hz:z∉roofField φ):
  ∃c d:roofField φ,
   z^2=algebraMap (roofField φ) Φ c*z+algebraMap (roofField φ) Φ d:=by
 let ψ:A E →+* roofField φ:=
  (frontMap φ).codRestrict (roofField φ).toSubfield coeff_mem_roof
 have hψ:(algebraMap (roofField φ) Φ).comp ψ=frontMap φ:=rfl
 have hi:Function.Injective (frontMap φ):=by
  intro f g he
  exact sub_eq_zero.mp (front_linear_independent φ (fun P hP=>(hp P).mp hP) hd 0 (f-g)
   (by rw[map_zero,zero_mul,zero_add,map_sub,he,sub_self])).2
 have hψi:Function.Injective ψ:=fun f g he=>hi (congrArg (algebraMap (roofField φ) Φ) he)
 let p:=(lastEquiv H).map ψ
 have hdeg:p.natDegree=2:=by
  change ((lastEquiv H).map ψ).natDegree=2
  rw[Polynomial.natDegree_map_eq_of_injective hψi,lastEquiv_natDegree,hd]
 have hroot:Polynomial.aeval (finalJet φ) p=0:=by
  change ((lastEquiv H).map ψ).eval₂ (algebraMap (roofField φ) Φ) (finalJet φ)=0
  rw[Polynomial.eval₂_map,hψ,lift_read]
  exact(hp H).mpr dvd_rfl
 refine primitive_quadratic_relation (p:=p) (fun h=>by simp[h] at hdeg) hdeg.le
  hroot (roof_generator hφ) ?_
 rintro ⟨c,rfl⟩
 exact hz c.property

end
section
variable{R Φ:Type} [CommRing R][IsDomain R][UniqueFactorizationMonoid R][Field Φ]
variable{f:Polynomial Φ}{G:Polynomial R}{z:Φ}{ψ:R →+* Φ}
variable{δ:Derivation ℤ Φ Φ}{F F':Subfield Φ}
set_option maxHeartbeats 220000
set_option maxRecDepth 5000
theorem fraction_pencil(hi:Function.Injective ψ)
  (hfR:∀ι:FractionRing R →+* Φ,ι.comp (algebraMap R (FractionRing R))=ψ →
   ι.fieldRange=F')
  (hn:z∉F')(hF:F≤F')(h:∃c d:Φ,c∈F'∧d∈F'∧z^2=c*z+d)
  (hf:Irreducible f)(hm:f.Monic)(hj:∃j,f.coeff j=z)
  (ha:∀i, ∃a b:Φ,a∈F∧b∈F∧δ a=0∧δ b=0 ∧
   f.coeff i=a+b*z)
  (hG:Irreducible G)(hdiv:f∣G.map ψ):
  ∃U V:Polynomial Φ,QuietRow F δ U∧QuietRow F δ V∧U.natDegree≤f.natDegree∧V.natDegree≤f.natDegree∧Pencil U V (G.map ψ):=by
 let K:=FractionRing R
 let ι:K →+* Φ:=IsFractionRing.lift hi
 let ρ:=algebraMap R K
 have hι:ι.comp ρ=ψ:=RingHom.ext fun x=>IsFractionRing.lift_algebraMap hi x
 have ht (x:Φ):x∈Set.range ι↔x∈F':=by
  change x∈ι.fieldRange↔_
  rw[hfR ι hι]
 obtain⟨c,d,hc,hd,hq⟩:=h
 obtain⟨c',rfl⟩:=(ht _).mpr hc
 obtain⟨d',rfl⟩:=(ht _).mpr hd
 have hpos:G.natDegree≠0:=by
  have hk:=hf.natDegree_pos.trans_le ((Polynomial.natDegree_le_of_dvd hdiv
   ((Polynomial.map_ne_zero_iff hi).mpr hG.ne_zero)).trans Polynomial.natDegree_map_le)
  exact hk.ne'
 letI:GCDMonoid R:=UniqueFactorizationMonoid.toGCDMonoid R
 have hir:Irreducible (G.map ρ):=
  ((hG.isPrimitive hpos).irreducible_iff_irreducible_map_fraction_map (K:=K)).mp hG
 have h₁:f∣(G.map ρ).map ι:=by rw[Polynomial.map_map,hι];exact hdiv
 have hf₁:∀x∈F,x∈Set.range ι:=fun x hx=>(ht x).mpr (hF hx)
 have hp:=plane_pencil hf₁ ha (fun h=>hn ((ht _).mp h)) hf hm hj hir h₁ ⟨c',d',hq⟩
 rw[Polynomial.map_map,hι] at hp
 exact hp

end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable{δ:Derivation ℤ Φ Φ}
variable{f:Polynomial Φ}{G:B E}{z:Φ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
theorem front_roof(P:A E):frontMap φ P∈roofField φ:=by
 induction P using MvPolynomial.induction_on with
 | C e=>
  have he:algebraMap E Φ e∈roofField φ:=
   floor_le (floor_base ((base φ 2).algebraMap_mem e))
  simpa[frontMap] using he
 | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
 | mul_X P i hP=>
  have hi:i.castSucc≤(2:Fin 4):=by fin_cases i<;>decide
  rw[map_mul]
  refine mul_mem hP ?_
  simpa[frontMap,axis] using floor_le (floor_axis φ hi)

theorem front_field(ι:FractionRing (A E) →+* Φ)
  (hi:ι.comp (algebraMap (A E) (FractionRing (A E)))=frontMap φ):
  ι.fieldRange=(roofField φ).toSubfield:=by
 rw[IsFractionRing.ringHom_fieldRange_eq_of_comp_eq hi]
 apply le_antisymm
 · apply Subfield.closure_le.mpr
   rintro z ⟨P,rfl⟩
   exact front_roof P
 let R:Subfield Φ:=Subfield.closure ((frontMap φ).range:Set Φ)
 have ha (i:Fin 4) (h:i≤2):axis φ i∈R:=by
  let j:Fin 3:=⟨i.val,by omega⟩
  have hej:j.castSucc=i:=Fin.ext rfl
  apply Subfield.subset_closure
  refine⟨MvPolynomial.X j,?_⟩
  simp[frontMap,axis,hej]
 have he (x:Φ) (hx:x∈base φ 2):x∈R:=by
  refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _=>x∈R)
   ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,hi,rfl⟩
    obtain⟨hi₂,hi₃⟩:=hi
    exact ha i (by omega)
  · intro e
    apply Subfield.subset_closure
    refine⟨MvPolynomial.C e,?_⟩
    simp[frontMap]
  · exact fun _ _ _ _ hx hy=>add_mem hx hy
  · exact fun _ _ h=>inv_mem h
  exact fun _ _ _ _ hx hy=>mul_mem hx hy
 intro x hx
 change x∈roofField φ at hx
 refine IntermediateField.adjoin_induction (F:=base φ 2) (motive:=fun x _=>x∈R)
   ?_ ?_ ?_ ?_ ?_ hx
 · rintro _ rfl
   exact ha 2 le_rfl
 · exact fun y=>he y y.property
 · exact fun _ _ _ _ hx hy=>add_mem hx hy
 · exact fun _ _ h=>inv_mem h
 exact fun _ _ _ _ hx hy=>mul_mem hx hy

theorem roof_pencil(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hd:degreeOf 3 H=2)(hz:z∉roofField φ)(hf:Irreducible f)
  (hm:f.Monic)(hj:∃j,f.coeff j=z)
  (ha:∀i, ∃a b:Φ,a∈base φ 2∧b∈base φ 2∧δ a=0∧δ b=0 ∧
   f.coeff i=a+b*z)
  (hG:Irreducible G)(hdiv:f∣G.map (frontMap φ)):
  ∃U V:Polynomial Φ,QuietRow (base φ 2).toSubfield δ U ∧
   QuietRow (base φ 2).toSubfield δ V∧U.natDegree≤f.natDegree∧V.natDegree≤f.natDegree∧Pencil U V (G.map (frontMap φ)):=by
 have hi:Function.Injective (frontMap φ):=by
  intro p q hpq
  exact sub_eq_zero.mp (front_linear_independent φ (fun F he=>(hp F).mp he) hd 0 (p-q)
   (by rw[map_zero,zero_mul,zero_add,map_sub,hpq,sub_self])).2

 obtain⟨c,d,hq⟩:=quadratic_relation hp hφ hd hz
 refine fraction_pencil (F':=(roofField φ).toSubfield) hi (front_field (φ:=φ))
  hz ?_ ⟨_,_,c.property,d.property,hq⟩ hf hm hj ha hG hdiv
 exact fun x hx=>floor_le (floor_base hx)

end
section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Deck Gauge Pool Finset Module
open scoped Classical Pointwise
open MvPolynomial Koala73.Geometry
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ] 
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable{δ:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
variable{h f:Polynomial Φ}{a b w n u l k:ℕ}
variable{w₁:Fin 4→ℕ}{t:ℕ}{x:Φ}
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
theorem cloud_factor_member(hh:h≠0)(hf:f∈parts h)
  (hx:x∈cloud E f)(n j:ℕ)(hj:j≤n*copies h f):
  h.leadingCoeff^n*x^j∈spread E h^n:=by
 unfold Pool.spread
 rw[mul_pow,←prod_pow]
 refine Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self _) _) ?_
 rw[←Finset.prod_erase_mul _ _ hf]
 have he:(1:Φ)∈ ∏g∈(parts h).erase f,(cloud E g^copies h g)^n:=by
  refine product_one fun g hg=> ?_
  have hm:=monic_cloud E (good hh (mem_of_mem_erase hg)).2.1
  simpa using Submodule.pow_mem_pow _ (Submodule.pow_mem_pow _ hm (copies h g)) n
 have ht:x^j∈ (cloud E f^copies h f)^n:=by
  rw[←pow_mul,mul_comm (copies h f)]
  exact one_up (monic_cloud E (good hh hf).2.1) hj
   (Submodule.pow_mem_pow _ hx j)
 simpa only[one_mul] using Submodule.mul_mem_mul he ht

theorem cloud_ribbon(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hp:cloud E h≤sheet φ w₁ w₁ t t)(hx:x∈cloud E f):
  Ribbon φ w₁ (x) (copies h f) t:=by
 obtain⟨y,c,hy,hs⟩:=asymptotic_spread hφ hh hp
 refine⟨c,fun n=>⟨y*h.leadingCoeff^n,mul_ne_zero hy
  (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hh)),fun j hj=> ?_⟩⟩
 rw[mul_assoc]
 exact hs n _ (cloud_factor_member hh hf hx n j hj)

theorem cloud_generator(hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hq:Banner.width H≤u)(hw:u*n<12*(k+1))
  (hh:h≠0)(hr:h∈Banner.roof φ l a w (n+1))(hf:f∈parts h)
  (hk:k<copies h f)(hx:x∈cloud E f)
  (ht:Transcendental (base φ 2) x):
  ∀y:Φ,y∈IntermediateField.adjoin (base φ 2) {x}:=by
 intro y
 by_contra hy
 have hi:LinearIndependent (IntermediateField.adjoin (base φ 2) {x})
   (fun i:Fin 2=>if i=0 then y else 1):=by
  apply linearIndependent_fin2.mpr
  simp only[one_ne_zero,↓reduceIte]
  refine⟨one_ne_zero,fun c hc=>hy ?_⟩
  rw[←hc,Algebra.smul_def,mul_one]
  exact c.property
 have hc:Cut φ 2 Banner.scale (Banner.width H):=
  make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hs:=hc.width_bound hφ (cloud_ribbon hφ hh hf (last_cap hr) hx) (trans_block ht hi)
 change 2*copies h f*(2*3)≤Banner.width H*n at hs
 have hv:=hs.trans (Nat.mul_le_mul_right _ hq)
 omega

end
section
open Polynomial
variable{K Φ:Type} [Field K][Field Φ][Algebra K Φ]{x z:Φ}
local notation "ι" => algebraMap K Φ
set_option maxHeartbeats 900000
private theorem mobius_or_constant(hz:Transcendental K z)
  (hx:x∈IntermediateField.adjoin K {z})
  (hg:Transcendental K x→z∈IntermediateField.adjoin K {x}):
  ∃a b c d:K,x*(ι c*z+ι d)=ι a*z+ι b∧ι c*z+ι d≠0:=by
 by_cases ht:Transcendental K x
 · exact mobius hz hx (hg ht)
 obtain⟨R,hR⟩:=transfer_rat hz
 obtain⟨r,s,hr⟩:=(IntermediateField.mem_adjoin_simple_iff K x).mp hx
 let f:=aeval (RatFunc.X:RatFunc K) r/aeval (RatFunc.X:RatFunc K) s
 have hf:R f=x:=by
  rw[hr,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have he:∃c,f=RatFunc.C c:=by
  by_contra hn
  apply ht
  rw[←hf]
  apply transcendental_iff_injective.mpr
  intro p q h
  rw[aeval_algHom_apply,aeval_algHom_apply] at h
  exact transcendental_iff_injective.mp (f.transcendental_of_ne_C hn) (R.injective h)
 obtain⟨c,hc⟩:=he
 rw[hc,←RatFunc.algebraMap_eq_C,R.commutes] at hf
 exact⟨0,c,0,1,by simp[hf],by simp⟩

private theorem affine_of_constant_denom{a b c d:K}
  (he:x*(ι c*z+ι d)=ι a*z+ι b)(hn:ι c*z+ι d≠0)(hc:c=0):
  ∃u v:K,x=ι u+ι v*z:=by
 subst c
 simp only[map_zero,zero_mul,zero_add] at he hn
 refine⟨b/d,a/d,?_⟩
 rw[map_div₀,map_div₀,div_mul_eq_mul_div,←add_div,eq_div_iff hn,he,add_comm]

theorem affine_generator(hz:Transcendental K z)
  (hx:x∈IntermediateField.adjoin K {z})
  (hg:∀t∈({x,x+z}:Set Φ),Transcendental K t→ ∀y:Φ,
   y∈IntermediateField.adjoin K {t}):
  ∃a b:K,x=ι a+ι b*z:=by
 obtain⟨a,b,c,d,hx₀,hd⟩:=mobius_or_constant hz hx (fun ht=>hg x (by simp) ht z)
 have hx':x+z∈IntermediateField.adjoin K {z}:=
  add_mem hx (IntermediateField.mem_adjoin_simple_self K z)
 obtain⟨A,B,C₀,D,hx₁,hD⟩:=mobius_or_constant hz hx' (fun ht=>hg (x+z) (by simp) ht z)
 let f:=C (c*C₀)*Polynomial.X^3+C (c*D+(d+a)*C₀-A*c)*Polynomial.X^2 +
  C ((d+a)*D+b*C₀-A*d-B*c)*Polynomial.X+C (b*D-B*d)
 have he:aeval z f=aeval z (0:K[X]):=by
  simp only[f,map_zero,map_add,map_mul,map_pow,map_sub,aeval_X,aeval_C]
  linear_combination (ι c*z+ι d)*hx₁-(ι C₀*z+ι D)*hx₀
 have hz':=congrArg (fun P:K[X]=>P.coeff 3)
  (transcendental_iff_injective.mp hz he)
 have hc:c*C₀=0:=by
  simp only[f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at hz'
  simpa using hz'
 rcases mul_eq_zero.mp hc with h|h
 · exact affine_of_constant_denom hx₀ hd h
 obtain⟨u,v,hv⟩:=affine_of_constant_denom hx₁ hD h
 refine⟨u,v-1,?_⟩
 rw[map_sub,map_one]
 linear_combination hv

end
section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Deck Gauge Pool Finset Module
open scoped Classical Pointwise
open MvPolynomial Koala73.Geometry
section
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ] 
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable{δ:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
variable{h f:Polynomial Φ}{a b w n u l k:ℕ}
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
theorem irreducible_last(hp:Banner.principal φ H)(hd:degreeOf 3 H=2):
  axis φ 3∉roofField φ:=by
 intro hx
 have hv:∃x∈floorRing φ, ∃y∈floorRing φ,y≠(0:Φ)∧axis φ 3*y=x:=by
  unfold roofField at hx
  obtain⟨x,hx,y,hy,h⟩:=IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases hy₀:y=0
  · refine⟨0,zero_mem _,1,one_mem _,one_ne_zero,?_⟩
    rw[h,hy₀,div_zero,mul_one]
  exact⟨x,hx,y,hy,hy₀,(eq_div_iff hy₀).mp h⟩
 obtain⟨x,hx,y,hy,hy₀,h⟩:=hv
 obtain⟨P,Q,hP,hQ,hn,hp'⟩:=chart_floor hx
 obtain⟨R,S,hR,hS,hs,hr'⟩:=chart_floor hy
 have hQ':=hQ.weaken (show(1:Fin 4)≤2 by decide)
 have hS':=hS.weaken (show(1:Fin 4)≤2 by decide)
 have hRQ:=Graph.last_free (mult_active hR hQ')
 have hPS:=Graph.last_free (mult_active hP hS')
 have hRQ₀:R*Q≠0:=by
  intro he
  have hv:=congrArg φ he
  rw[map_mul,hr',map_zero] at hv
  exact mul_ne_zero (mul_ne_zero hy₀ hs) hn hv
 have ht:degreeOf 3 (MvPolynomial.X 3*(R*Q)-P*S)≤1:=by
  refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
  · rw[degreeOf_X_self,hRQ,add_zero]
  rw[hPS]
  decide
 have hn₀:MvPolynomial.X 3*(R*Q)-P*S≠0:=by
  intro h₀
  have ht':degreeOf 3 (MvPolynomial.X 3*(R*Q))=degreeOf 3 (MvPolynomial.X 3:MvPolynomial (Fin 4) E)+degreeOf 3 (R*Q):=degreeOf_mul_eq (MvPolynomial.X_ne_zero _) hRQ₀
  rw[sub_eq_zero.mp h₀,hPS,hRQ,degreeOf_X_self] at ht'
  omega
 obtain⟨L,hL⟩:=(hp (MvPolynomial.X 3*(R*Q)-P*S)).mp (by
  rw[map_sub,map_mul,map_mul,map_mul,hp',hr',←h,axis]
  ring)
 rw[hL] at hn₀ ht
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn₀) (right_ne_zero_of_mul hn₀)] at ht
 omega

theorem one_parameter(hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hq:Banner.width H≤u)(hw:u*n<12*(k+1))
  (hh:h≠0)(hr:h∈Banner.roof φ l a w (n+1))(hf:f∈parts h)
  (hk:k<copies h f)(hd:degreeOf 3 H=2)(hd₀:Flow φ d₀ δ)
  (hs:coeffDer δ f=0)(j:ℕ)(ht:Transcendental (base φ 2) (f.coeff j)):
  f.coeff j∉roofField φ ∧
  ∀i, ∃a b:Φ,a∈base φ 2∧b∈base φ 2∧δ a=0∧δ b=0 ∧
   f.coeff i=a+b*f.coeff j:=by
 have hz:=cloud_generator hp hφ hn hq hw hh hr hf hk (cloud_coeff E f j) ht
 have hnz:f.coeff j∉roofField φ:=by
  intro h₀
  have hle:IntermediateField.adjoin (base φ 2) {f.coeff j}≤roofField φ:=
   IntermediateField.adjoin_simple_le_iff.mpr h₀
  exact irreducible_last hp hd (hle (hz (axis φ 3)))
 refine⟨hnz,fun i=> ?_⟩
 have hu:∀t∈({f.coeff i,f.coeff i+f.coeff j}:Set Φ),
   Transcendental (base φ 2) t →
   ∀y:Φ,y∈IntermediateField.adjoin (base φ 2) {t}:=by
  intro t hmem ht'
  apply cloud_generator hp hφ hn hq hw hh hr hf hk _ ht'
  rcases hmem with hmem|hmem
  · rw[hmem]
    exact cloud_coeff E f i
  change t=_ at hmem
  rw[hmem]
  exact Submodule.add_mem _ (cloud_coeff E f i) (cloud_coeff E f j)
 obtain⟨A,B,hAB⟩:=affine_generator ht (hz (f.coeff i)) hu
 have hf₀ (q:ℕ):δ (f.coeff q)=0:=by
  rw[←coeffDer_coeff,hs,Polynomial.coeff_zero]
 have hA:=hf₀ i
 rw[hAB,map_add,Derivation.leibniz,hf₀ j,smul_zero,zero_add,smul_eq_mul] at hA
 have hB:δ (algebraMap (base φ 2) Φ B)=0:=by
  by_contra hB
  apply hnz
  have hh':f.coeff j*δ (algebraMap (base φ 2) Φ B) =
    -δ (algebraMap (base φ 2) Φ A):=by
   rw[add_comm,add_eq_zero_iff_eq_neg] at hA
   exact hA
  rw[(eq_div_iff hB).mpr hh']
  exact div_mem (neg_mem (floor_le (hd₀.polynomial A))) (floor_le (hd₀.polynomial B))
 rw[hB,mul_zero,add_zero] at hA
 exact⟨_,_,A.property,B.property,hA,hB,hAB⟩

end
section
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP Φ 2130706433]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable{δ:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
variable{h f:Polynomial Φ}{a b w n l k:ℕ}{G:B E}
set_option maxHeartbeats 420000
set_option maxRecDepth 9000
theorem moving_pencil(hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<2130706433)
  (ht:H.totalDegree*a<2130706433)
  (hw:Banner.width H*n<12*(k+1))
  (hy:H.degreeOf 3=2)
  (hh:h≠0)(hr:h∈Banner.roof φ l a w (n+1))
  (hf:f∈parts h)(he:coeffDer δ f=0)
  (hg:¬ ∀i,IsAlgebraic E (f.coeff i))
  (hk:k<copies h f)(hG:Irreducible G)(hs:f∣G.map (frontMap φ)):
  ∃(η:Derivation ℤ Φ Φ) (U V:Polynomial Φ),Flow φ d₀ η ∧
   QuietRow (base φ 2).toSubfield η U∧QuietRow (base φ 2).toSubfield η V ∧
   U.natDegree≤G.natDegree∧V.natDegree≤G.natDegree ∧
   Pencil U V (G.map (frontMap φ)):=by
 obtain⟨η,hη,hδ⟩:=has_flow hd hn
 have hf₀:¬ ∀i,IsAlgebraic (base φ 2).toSubfield (f.coeff i):=by
  intro ha
  apply hg
  intro i
  have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
  exact constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr i)
   (copies_pos hf) ht (ha i) hz
 have ha₀:Function.Injective (frontMap φ):=by
  intro p q hpq
  exact sub_eq_zero.mp (front_linear_independent φ (fun F he=>(hp F).mp he) hy 0 (p-q)
   (by rw[map_zero,zero_mul,zero_add,map_sub,hpq,sub_self])).2
 have hs₁:coeffDer η f=0:=by
  ext i
  rw[coeffDer_coeff,Polynomial.coeff_zero]
  exact hδ _ (by rw[←coeffDer_coeff,he,Polynomial.coeff_zero])

 obtain⟨j,hj⟩:=not_forall.mp hf₀
 have ht':Transcendental (base φ 2) (f.coeff j):=hj
 obtain⟨hz,hf₁⟩:=one_parameter hp hφ hn le_rfl hw hh hr hf hk hy hη hs₁ j ht'
 obtain⟨U,V,hU,hV,hU',hV',hpen⟩:=roof_pencil hp hφ hy hz (good hh hf).1
  (good hh hf).2.1 ⟨j,rfl⟩ hf₁ hG hs
 have hdeg:=(Polynomial.natDegree_le_of_dvd hs
  ((Polynomial.map_ne_zero_iff ha₀).mpr hG.ne_zero)).trans Polynomial.natDegree_map_le
 exact⟨η,U,V,hη,hU,hV,hU'.trans hdeg,hV'.trans hdeg,hpen⟩

end
end
end Aster71.Plane.Quad
end
set_option maxHeartbeats 420000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace Aster71.Plane.Quad
open Deck Gauge Pool Finset Module
open scoped Classical Pointwise
open MvPolynomial Koala73.Geometry
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP Φ 2130706433]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable{δ:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
variable{h f:Polynomial Φ}{a b w n l k₀:ℕ}{G:B E}
variable{k:Type} [Field k][CharP k 2130706433][CharP E 2130706433]
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
open Aster71.Plane.QuadTaylor
theorem moving_pair(hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hbase:∀p:Polynomial k,d₀ (ν p)=ν p.derivative)
  (hv:H.totalDegree<2130706433)
  (ht:H.totalDegree*a<2130706433)
  (hw:Banner.width H*n<12*(k₀+1))
  (hy:H.degreeOf 3=2)
  (hh:h≠0)(hr:h∈Banner.roof φ l a w (n+1))
  (hf:f∈parts h)(he:coeffDer δ f=0)
  (hg:¬ ∀i,IsAlgebraic E (f.coeff i))
  (hk:k₀<copies h f)(hG:Irreducible G)(hs:f∣G.map (frontMap φ))
  (hV:Vertical G)(he':level (some 2) G=1)
  (hy':level (some 0) G≤85)(hx':level (some 1) G≤30)(ht':G.natDegree≤359):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤85∧degreeOf 2 R≤30 ∧
    degreeOf 3 R≤359) ∧
   (∀α:k, ¬ (MvPolynomial.X 0-MvPolynomial.C α∣P∧MvPolynomial.X 0-MvPolynomial.C α∣Q)) ∧
   Layered Q∧Compressed P Q∧ ∀(s:k) (y₀:Polynomial k),
    (G.map (MvPolynomial.eval ![ν y₀,ν y₀.derivative,ν y₀.derivative.derivative])).eval (ν (Polynomial.C s))=0 →
    sample s y₀ Q*y₀.derivative.derivative=sample s y₀ P:=by
 obtain⟨η,U,V,hη,hU,hV₀,hDU,hDV,hpencil⟩:=
  moving_pencil hp hφ hn hd hv ht hw hy hh hr hf he hg hk hG hs
 have hder (p:Polynomial k):
   η (((algebraMap E Φ).comp ν) p)=((algebraMap E Φ).comp ν) p.derivative:=by
  rw[RingHom.comp_apply,RingHom.comp_apply,hη.start,hbase]
 have htr:Transcendental (base φ 2) (axis φ 2):=
  axis_trans (independent hp hn) (2:Fin 3)
 have hnV:φ (MvPolynomial.X 2)∉(base φ 2).toSubfield:=by
  intro hx
  exact htr (isAlgebraic_algebraMap (A:=Φ) (⟨_,hx⟩:base φ 2))
 exact compressed_pair (φ:=φ) hU hV₀ hder (fun c=>(base φ 2).algebraMap_mem c)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
  (hη.next 0 (by decide)) (hη.next 1 (by decide)) hnV G hG hV he' hy' hx' ht' hDU hDV hpencil

end Aster71.Plane.Quad
end
