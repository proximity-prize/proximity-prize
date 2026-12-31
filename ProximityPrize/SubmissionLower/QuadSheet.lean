import ProximityPrize.SubmissionLower.QuadLift
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadSplit
import ProximityPrize.SubmissionLower.QuadCoeff
import ProximityPrize.SubmissionLower.Arc025
import ProximityPrize.SubmissionLower.Arc029
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.Quad
section
set_option linter.all false
open Polynomial
section
section
variable{C₀ Φ:Type} [CommRing C₀][IsDomain C₀][UniqueFactorizationMonoid C₀]
 [Field Φ]{φ:C₀ →+* Φ}{R G S:Polynomial C₀}{f:Polynomial Φ}

/-- Pick one irreducible component whose scalar extension contains the chosen factor. -/
private theorem find_component(hf:Irreducible f)(hr:R≠0)(hd:f∣R.map φ):
  ∃G:Polynomial C₀,Irreducible G∧G∣R∧f∣G.map φ:=by
 induction R using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact(hr rfl).elim
 | unit u hu=>
  exact(hf.not_isUnit (isUnit_of_dvd_unit hd (hu.map (mapRingHom φ)))).elim
 | mul a j ha hj ih=>
  rw[Polynomial.map_mul] at hd
  rcases hf.prime.dvd_or_dvd hd with he | he
  · exact⟨j,hj,dvd_mul_right _ _,he⟩
  · obtain⟨G,hG,hj,hg⟩:=ih ha he
    exact⟨G,hG,hj.trans (dvd_mul_left _ _),hg⟩

/-- Coprimeness over the fraction field persists after embedding in Φ. -/
private theorem contract_component(hi:Function.Injective φ)(hf:Irreducible f)
  (hG:Irreducible G)(hpos:G.natDegree≠0)
  (hg:f∣G.map φ)(hs:f∣S.map φ):G∣S:=by
 letI:GCDMonoid C₀:=UniqueFactorizationMonoid.toGCDMonoid C₀
 let F:=FractionRing C₀
 let j:=algebraMap C₀ F
 let ψ:F →+* Φ:=IsFractionRing.lift hi
 have hj:ψ.comp j=φ:=RingHom.ext fun x=>IsFractionRing.lift_algebraMap hi x
 have hP:=hG.isPrimitive hpos
 have hF:Irreducible (G.map j):=
  (hP.irreducible_iff_irreducible_map_fraction_map (K:=F)).mp hG
 rcases hF.isCoprime_or_dvd (S.map j) with hc | hd
 · have hc':=hc.map (mapRingHom ψ)
   rw[coe_mapRingHom,Polynomial.map_map,Polynomial.map_map,hj] at hc'
   exact(hf.not_isUnit (hc'.isUnit_of_dvd' hg hs)).elim
 · exact hP.dvd_of_fraction_map_dvd_fraction_map hd

/-- The degree bound excludes inseparability. The chosen factor occurs only once
in the scalar extension of the chosen component. -/
private theorem component_simple[CharP Φ 2130706433]
  (hi:Function.Injective φ)(hf:Irreducible f)(hG:Irreducible G)
  (hg:f∣G.map φ)(hp:0<G.natDegree)(hsmall:G.natDegree<2130706433)
  {U:Polynomial Φ}(hu:G.map φ=f*U):¬ f∣U:=by
 intro h
 have hdd:f∣(derivative G).map φ:=by
  rw[←derivative_map,hu,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)
 have hd:=contract_component hi hf hG hp.ne' hg hdd
 have hdn:derivative G≠0:=by
  intro he
  have he':=congrArg (fun P:Polynomial C₀=>P.coeff (G.natDegree-1)) he
  change (derivative G).coeff (G.natDegree-1)=(0:Polynomial C₀).coeff _ at he'
  rw[coeff_derivative, ←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp,coeff_zero] at he'
  have hn:(G.natDegree:C₀)≠0:=by
   intro hn'
   have hm:=congrArg φ hn'
   rw[map_natCast,map_zero,CharP.cast_eq_zero_iff Φ 2130706433] at hm
   exact hsmall.not_ge (Nat.le_of_dvd hp hm)
  exact(mul_ne_zero (leadingCoeff_ne_zero.mpr hG.ne_zero) hn) he'
 exact(natDegree_derivative_lt hp.ne').not_ge (natDegree_le_of_dvd hd hdn)

private theorem contract_power[CharP Φ 2130706433]
  (hi:Function.Injective φ)(hf:Irreducible f)(hG:Irreducible G)
  (hg:f∣G.map φ)(hsmall:G.natDegree<2130706433)
  {m:ℕ}(hd:f^m∣R.map φ):G^m∣R:=by
 have hp:0<G.natDegree:=
  (hf.natDegree_pos.trans_le (natDegree_le_of_dvd hg
   ((Polynomial.map_ne_zero_iff hi).mpr hG.ne_zero))).trans_le natDegree_map_le
 obtain⟨U,hU⟩:=hg
 have hu:=component_simple hi hf hG (Dvd.intro U hU.symm) hp hsmall hU
 induction m generalizing R with
 | zero=>rw[pow_zero];exact one_dvd _
 | succ m ih=>
  have hd₁:f∣R.map φ:=(dvd_pow_self _ (Nat.succ_ne_zero m)).trans hd
  obtain⟨S,rfl⟩:=contract_component hi hf hG hp.ne' (Dvd.intro U hU.symm) hd₁
  rw[pow_succ',Polynomial.map_mul,hU,mul_assoc,mul_dvd_mul_iff_left hf.ne_zero] at hd
  rw[pow_succ']
  exact mul_dvd_mul_left G (ih (hf.prime.pow_dvd_of_dvd_mul_left m hu hd))

end

theorem drop_factor{E Φ:Type} [Field E][Field Φ][CharP Φ 2130706433]
  {φ:A E →+* Φ}{R:B E}{h f:Polynomial Φ}{m:ℕ}
  (hi:Function.Injective φ)(hr:R≠0)(hd:h∣R.map φ)(hf:Irreducible f)
  (hm:f^m∣h)(hm0:0< m)(hdeg:R.natDegree<2130706433):
  ∃G:B E,Irreducible G∧G^m∣R∧f∣G.map φ:=by
 have h₁:f∣R.map φ:=(dvd_pow_self _ hm0.ne').trans (hm.trans hd)
 obtain⟨G,hG,hj,hg⟩:=find_component hf hr h₁
 exact⟨G,hG,contract_power hi hf hG hg ((natDegree_le_of_dvd hj hr).trans_lt hdeg) (hm.trans hd),hg⟩


/-- Two high-multiplicity components that both vary in a coordinate cannot be
distinct when their combined weight exceeds the width of the norm. -/
theorem unique_factor{E:Type} [Field E]{R G H:B E}
  {i:Option (Fin 3)}{k:ℕ}
  (hr:R≠0)(hg:Irreducible G)(hh:Irreducible H)
  (h₁:G^k∣R)(h₂:H^k∣R)
  (hp:0<level i G)(hq:0<level i H)
  (hw:level i R<2*k):Associated G H:=by
 by_contra h
 have hnd:¬ G∣H^k:=fun hd=>h (hg.associated_of_dvd hh (hg.prime.dvd_of_dvd_pow hd))
 obtain⟨S,rfl⟩:=h₂
 obtain⟨T,rfl⟩:=hg.prime.pow_dvd_of_dvd_mul_left k hnd h₁
 let ρ:=(MvPolynomial.optionEquivLeft E (Fin 3)).symm
 have hρ:∀Q:B E,Q≠0→ρ Q≠0:=
  fun _ hQ=>(map_ne_zero_iff _ ρ.injective).mpr hQ
 have hT:=right_ne_zero_of_mul (right_ne_zero_of_mul hr)
 have hG:=hρ G hg.ne_zero
 have hH:=hρ H hh.ne_zero
 change MvPolynomial.degreeOf i (ρ (H^k*(G^k*T)))<2*k at hw
 change 0<MvPolynomial.degreeOf i (ρ G) at hp
 change 0<MvPolynomial.degreeOf i (ρ H) at hq
 rw[map_mul,MvPolynomial.degreeOf_mul_eq (hρ _ (pow_ne_zero k hh.ne_zero))
  (hρ _ (right_ne_zero_of_mul hr)),map_mul,
  MvPolynomial.degreeOf_mul_eq (hρ _ (pow_ne_zero k hg.ne_zero)) (hρ _ hT),
  map_pow,map_pow,MvPolynomial.degreeOf_pow_eq i _ k hH,
  MvPolynomial.degreeOf_pow_eq i _ k hG] at hw
 have h₁:=Nat.le_mul_of_pos_right k hp
 have h₂:=Nat.le_mul_of_pos_right k hq
 omega

end
section
variable{E Φ:Type} [Field E][Field Φ]{ψ:A E →+* Φ}{x y:Φ}{P:Stack E}
/-- Clear the common denominator of the quadratic recurrence, one label coefficient at a time. -/
private theorem reduce_pair{a b c:A E}(ha:a≠0)
  (hq:∀t:Φ,t=x∨t=y→ψ a*t^2-ψ b*t+ψ c=0)
  (P:Stack E)(j:ℕ):
  ∃u v w:A E,u≠0 ∧
   ∀t:Φ,t=x∨t=y→ψ u*(read ψ t P).coeff j=ψ v*t+ψ w:=by
 induction P using Polynomial.induction_on with
 | C p=>
  refine⟨1,0,p.coeff j,one_ne_zero,fun t _=> ?_⟩
  simp[read,coe_mapRingHom]
 | add p q hp hq'=>
  obtain⟨u,v,w,hu,h⟩:=hp
  obtain⟨d,e,f,hd,h'⟩:=hq'
  refine⟨u*d,d*v+u*e,d*w+u*f,mul_ne_zero hu hd,fun t ht=> ?_⟩
  have he:=h t ht
  have he':=h' t ht
  simp only[read,eval₂_add,coeff_add,map_add,map_mul] at he he' ⊢
  linear_combination ψ d*he+ψ u*he'
 | monomial n p ih=>
  obtain⟨u,v,w,hu,h⟩:=ih
  refine⟨a*u,b*v+a*w,-(c*v),mul_ne_zero ha hu,fun t ht=> ?_⟩
  have he:=h t ht
  rw[pow_succ,←mul_assoc]
  simp only[read,eval₂_mul_X,coeff_mul_C,map_mul,map_add,map_neg] at he ⊢
  linear_combination ψ a*t*he+ψ v*hq t ht

/-- The two roots of the quadratic give the same kernel for label polynomials. -/
theorem conjugate_ne
  (hi:∀a b:A E,ψ a*x+ψ b=0→a=0∧b=0)
  (hs:∃a b:A E,a≠0∧ψ a*(x+y)=ψ b)
  (hp:∃a c:A E,a≠0∧ψ a*(x*y)=ψ c)
  (hn:read ψ x P≠0):read ψ y P≠0:=by
 obtain⟨a,b,ha,hs⟩:=hs
 obtain⟨d,c,hd,hp⟩:=hp
 have hy (u v:A E) (h:ψ u*y+ψ v=0):u=0∧v=0:=by
  have h':ψ (a*u)*x+ψ (-(b*u+a*v))=0:=by
   simp only[map_mul,map_add,map_neg]
   linear_combination ψ u*hs-ψ a*h
  have hu:=(mul_eq_zero.mp (hi _ _ h').1).resolve_left ha
  rw[hu,map_zero,zero_mul,zero_add] at h
  exact⟨hu,(hi 0 v (by rw[map_zero,zero_mul,zero_add,h])).2⟩
 have hq:∀t:Φ,t=x∨t=y →
   ψ (a*d)*t^2-ψ (b*d)*t+ψ (a*c)=0:=by
  intro t ht
  simp only[map_mul]
  rcases ht with rfl|rfl
  · linear_combination ψ d*t*hs-ψ a*hp
  · linear_combination ψ d*t*hs-ψ a*hp
 intro h
 apply hn
 ext j
 rw[coeff_zero]
 obtain⟨u,v,w,hu,hⱼ⟩:=reduce_pair (mul_ne_zero ha hd) hq P j
 have he:=hⱼ y (Or.inr rfl)
 rw[h,coeff_zero,mul_zero] at he
 obtain⟨rfl,rfl⟩:=hy _ _ he.symm
 have hn':ψ u≠0:=fun h=>hu (hi 0 u (by rw[map_zero,zero_mul,zero_add,h])).2
 have h':=hⱼ x (Or.inl rfl)
 rw[map_zero,zero_mul,add_zero] at h'
 exact(mul_eq_zero.mp h').resolve_left hn'


/-- The other root of a genuine quadratic with coefficients independent of the label. -/
theorem other_root{H:Stack E}
  (hi:∀a b:A E,ψ a*x+ψ b=0→a=0∧b=0)
  (hn:read ψ x P≠0)(h:read ψ x H=0)
  (hd:H.natDegree=2)(ht:∀j,(H.coeff j).natDegree=0):
  ∃y:Φ,read ψ y P≠0∧(H.coeff 2).map ψ≠0 ∧
   (H.coeff 2).map ψ*(C x+C y)= -(H.coeff 1).map ψ ∧
   (H.coeff 2).map ψ*(C x*C y)=(H.coeff 0).map ψ:=by
 let c:ℕ→ A E:=fun j=>(H.coeff j).coeff 0
 have hc (j:ℕ):H.coeff j=C (c j):=eq_C_of_natDegree_eq_zero (ht j)
 have hm (j:ℕ):(H.coeff j).map ψ=C (ψ (c j)):=by rw[hc j,map_C]
 have ha:c 2≠0:=by
  have hh:H≠0:=by intro he;rw[he,natDegree_zero] at hd;contradiction
  have hl:H.coeff H.natDegree≠0:=leadingCoeff_ne_zero.mpr hh
  rw[hd,hc 2,C_ne_zero] at hl
  exact hl
 have ha':ψ (c 2)≠0:=fun he=>
  ha (hi 0 (c 2) (by rw[map_zero,zero_mul,zero_add,he])).2
 have he:ψ (c 0)+ψ (c 1)*x+ψ (c 2)*x^2=0:=by
  apply(C_injective (R:=Φ))
  rw[read,eval₂_eq_sum_range,hd] at h
  simpa only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,coe_mapRingHom,
   hm,pow_zero,pow_one,mul_one,map_add,map_mul,map_pow,map_zero] using h
 let y:= -(ψ (c 1))/ψ (c 2)-x
 have hs:ψ (c 2)*(x+y)= -ψ (c 1):=by
  rw[show x+y= -ψ (c 1)/ψ (c 2) from by unfold y;ring,mul_div_cancel₀ _ ha']
 have hp:ψ (c 2)*(x*y)=ψ (c 0):=by
  linear_combination x*hs-he
 refine⟨y,conjugate_ne hi ⟨c 2,-(c 1),ha,by rw[map_neg];exact hs⟩
  ⟨c 2,c 0,ha,hp⟩ hn,?_,?_,?_⟩
 · rw[hm 2,C_ne_zero];exact ha'
 · rw[hm 2,hm 1,←C_add,←C_mul,hs,map_neg]
 · rw[hm 2,hm 0,←C_mul,←C_mul,hp]

end
end
section
variable{E Φ:Type} [Field E][Field Φ][CharP Φ 2130706433]
variable{ψ:A E →+* Φ}{x:Φ}{H P:Stack E}
variable{a b w n u v l m:ℕ}
set_option maxHeartbeats 1500000
section
set_option maxRecDepth 6000
theorem norm_exists
  (hi:∀a b:A E,ψ a*x+ψ b=0→a=0∧b=0)
  (hn:read ψ x P≠0)(h:read ψ x H=0)
  (hd:H.natDegree=2)(hH:Supported H b 7 u 0)(hP:Supported P a w n l)
  (hdeg:P.natDegree≤v):
  ∃R:B E,R≠0∧read ψ x P∣R.map ψ∧Caps R 1 a b w n u v l ∧
   (∀G:B E, ∀m:ℕ,G^m∣R→ Caps G m a b w n u v l):=by
 obtain⟨y,hy,h₂,hs,hp⟩:=other_root hi hn h hd (fun j=>Nat.eq_zero_of_le_zero (hH.label j))
 let R:=twiceNorm H P v
 have he:R.map ψ=(H.coeff 2).map ψ^v *
   (read ψ x P*read ψ y P+read ψ y P*read ψ x P):=
  map_twiceNorm (ρ:=Polynomial.mapRingHom ψ) (x:=Polynomial.C x) (y:=Polynomial.C y)
   (H:=H) hs hp hdeg
 have htwo:(2:Φ)≠0:=by
  simpa only[Nat.cast_ofNat] using
   ((CharP.cast_eq_zero_iff Φ 2130706433 2).not.mpr (by decide))
 have hr:R≠0:=by
  intro h0
  have hh:(2:Polynomial Φ)≠0:=by
   simpa only[map_ofNat] using (Polynomial.C_ne_zero.mpr htwo)
  rw[h0,Polynomial.map_zero,mul_comm (read ψ y P),←two_mul] at he
  exact(mul_ne_zero (pow_ne_zero _ h₂) (mul_ne_zero hh (mul_ne_zero hn hy))) he.symm
 refine⟨R,hr,?_,norm_caps hH hP hr (by simp[R]),fun G m hm=>norm_caps hH hP hr hm⟩
 rw[he]
 exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)) _


theorem pick_shared(bad:Polynomial Φ→ Prop){h:Polynomial Φ}
  (hi:Function.Injective ψ)
  (hb:∀f,bad f→Irreducible f∧f^m∣h ∧
   (∀G:B E,G≠0→f∣G.map ψ→0<level (some 2) G))
  (he:∃f,bad f)(hm:0< m)(hl:2*l<2130706433)
  (hw:2*n+u*v<4*m+6*v)
  {R:B E}(hr:R≠0)(hd:h∣R.map ψ)(hc:Caps R 1 a b w n u v l)
  (hp:∀G:B E, ∀j:ℕ,G^j∣R→ Caps G j a b w n u v l):
  ∃G:B E,Irreducible G∧level (some 2) G=1∧Caps G m a b w n u v l ∧
   ∀f,bad f→f∣G.map ψ:=by
 have hrw:level (some 2) R<2*m:=by have:=hc.d2;omega
 have hrn:R.natDegree<2130706433:=by have:=hc.label;omega
 obtain⟨f,hf⟩:=he
 obtain⟨hf₁,hf₂,hf₃⟩:=hb f hf
 obtain⟨G,hG,hg,hfG⟩:=drop_factor hi hr hd hf₁ hf₂ hm hrn
 have hpos:=hf₃ G hG.ne_zero hfG
 have hcaps:=hp G m hg
 refine⟨G,hG,?_,hcaps,?_⟩
 · by_contra h
   have h₁:=Nat.mul_le_mul_left (2*m) (show 2≤level (some 2) G by omega)
   have h₂:=hcaps.d2
   omega
 · intro f' hf'
   obtain⟨h₁,h₂,h₃⟩:=hb f' hf'
   obtain⟨G',hG',hg',hfG'⟩:=drop_factor hi hr hd h₁ h₂ hm hrn
   have ha:=unique_factor hr hG' hG hg' hg (h₃ G' hG'.ne_zero hfG') hpos hrw
   exact hfG'.trans (Polynomial.map_dvd ψ ha.dvd)

end
section
set_option maxRecDepth 5000
theorem common_norm(bad:Polynomial Φ→ Prop)(F:Subfield Φ)
  (hi:∀a b:A E,ψ a*x+ψ b=0→a=0∧b=0)
  (hn:read ψ x P≠0)(h:read ψ x H=0)
  (hd:H.natDegree=2)(hH:Supported H b 7 u 0)(hP:Supported P a w n l)
  (hdeg:P.natDegree≤n/3)
  (hf:∀t:A E,MvPolynomial.degreeOf 2 t=0→ψ t∈F)
  (hb:∀f,bad f→Irreducible f∧f.Monic∧f^m∣read ψ x P ∧
   (¬ ∀i,IsAlgebraic F (f.coeff i)))
  (he:∃f,bad f)(hl:2*l<2130706433)(hu:6≤u)
  (hw:u*n<12*m):
  ∃G:B E,Irreducible G∧level (some 2) G=1∧Caps G m a b w n u (n/3) l ∧
   ∀f,bad f→f∣G.map ψ:=by
 obtain⟨R,hR,h₁,h₂,h₃⟩:=norm_exists hi hn h hd hH hP hdeg
 have hj:Function.Injective ψ:=by
  intro p q hpq
  have h0:=(hi 0 (p-q) (by rw[map_zero,zero_mul,zero_add,map_sub,hpq,sub_self])).2
  exact sub_eq_zero.mp h0
 have hcut:2*n+u*(n/3)<4*m+6*(n/3):=by
  have hstep:=Nat.mul_le_mul_left (u-6) (show 3*(n/3)≤n by omega)
  rw[Nat.sub_mul,Nat.sub_mul,Nat.mul_left_comm u 3] at hstep
  have hbase:=Nat.mul_le_mul_right n hu
  omega
 refine pick_shared bad hj ?_ he (by omega) hl hcut hR h₁ h₂ h₃
 intro f hfb
 obtain⟨hir,hmo,hpow,hna⟩:=hb _ hfb
 refine⟨hir,hpow,fun G hg hdiv=> ?_⟩
 by_contra! hzero
 have hnG:G.map ψ≠0:=(Polynomial.map_ne_zero_iff hj).mpr hg
 refine hna (coeff_algebraic hnG hdiv hmo ?_)
 intro j
 rw[Polynomial.coeff_map]
 exact hf _ (Nat.eq_zero_of_le_zero ((level_some 2 G j).trans hzero))

end
end
section
set_option Elab.async false
set_option linter.all false
open MvPolynomial Koala73.Loom
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
theorem rawBounds_of_caps{H:MvPolynomial (Fin 4) E}{b w q:ℕ}
  (hb:H.totalDegree≤b)(hw:H.weightedTotalDegree Fin.val≤w)
  (hq:Banner.width H≤q):RawBounds b w q H:=by
 intro m hm
 have hi:=highest Fin.val H m hm
 have ht:=highest Banner.scale H m hm
 change Banner.tail m≤Banner.width H at ht
 rw[Banner.tail_eq] at ht
 exact⟨(MvPolynomial.le_totalDegree hm).trans hb,hi.trans hw,ht.trans hq⟩

theorem banner_roof_lift(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)
  {h:Polynomial Φ}{l a w n:ℕ}(hh:h∈Banner.roof φ l a w (n+1)):
  ∃P:Stack E,P.natDegree≤n/3∧CoeffBounds l a w n P ∧
   read (frontMap φ) (finalJet φ) P=h:=by
 change h∈Banner.palette l (Banner.tailView φ a w (n+1)) at hh
 obtain⟨hl,hp⟩:=Banner.mem_palette.mp hh
 refine roof_lift φ h l a w n hl fun t=> ?_
 obtain⟨F,hF,hφ⟩:=hp t
 refine⟨F, ?_,hφ⟩
 intro m hm
 obtain⟨ha,hw,ht⟩:=Banner.strip_mem.mp ((Banner.tail_mem.mp hF) m hm)
 rw[Banner.tail_eq] at ht
 exact⟨ha,hw,Nat.le_of_lt_succ ht⟩

theorem banner_quadratic_lift(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)
  {H:MvPolynomial (Fin 4) E}{b w q:ℕ}(hp:Banner.principal φ H)
  (hb:H.totalDegree≤b)(hw:H.weightedTotalDegree Fin.val≤w)
  (hq:Banner.width H≤q)(hd:H.degreeOf 3=2):
  (constantStack H).natDegree=2∧CoeffBounds 0 b w q (constantStack H) ∧
   read (frontMap φ) (finalJet φ) (constantStack H)=0 ∧
   ((constantStack H).coeff 2).natDegree=0∧((constantStack H).coeff 1).natDegree=0 ∧
   ∀a b:A E,frontMap φ a*finalJet φ+frontMap φ b=0→a=0∧b=0:=by
 refine⟨(constantStack_natDegree H).trans hd,constantStack_bounds (rawBounds_of_caps hb hw hq),
  ?_,constantStack_label_degree H 2,constantStack_label_degree H 1, ?_⟩
 · rw[constantStack_read,(hp H).mpr dvd_rfl,map_zero]
 · exact front_linear_independent φ (fun F he=>(hp F).mp he) hd

end
end Aster71.Plane.Quad
end
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Plane.Quad
open Deck Gauge Pool Finset Module
open scoped Classical Pointwise
open MvPolynomial Koala73.Geometry
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP Φ 2130706433]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable{δ:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
variable{h:Polynomial Φ}{a b w n u l k:ℕ}
/-- A single equation, linear in the second jet, covers all exceptional label factors. -/
theorem shared_equation(hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<2130706433)
  (ht:H.totalDegree*a<2130706433)
  (hb:H.totalDegree≤b)(hi:H.weightedTotalDegree Fin.val≤7)
  (hq:Banner.width H≤u)(hu:6≤u)(hy:H.degreeOf 3=2)
  (hw:u*n<12*(k+1))(hl:2*l<2130706433)
  (hh:h≠0)(hr:h∈Banner.roof φ l a w (n+1))
  (hfail:¬ Guarded E δ h k):
  ∃G:B E,Irreducible G∧level (some 2) G=1 ∧
   Caps G (k+1) a b w n u (n/3) l ∧
   ∀f∈parts h,coeffDer δ f=0→k<copies h f →
    (¬ ∀i,IsAlgebraic E (f.coeff i))→f∣G.map (frontMap φ):=by
 obtain⟨P,hP,hbound,hread⟩:=banner_roof_lift φ hr
 obtain⟨hdeg,hH,h0,_,_,hlin⟩:=banner_quadratic_lift φ hp hb hi hq hy
 let bad:Polynomial Φ→ Prop:=fun f=>f∈parts h∧coeffDer δ f=0 ∧
  k<copies h f∧ ¬ ∀i,IsAlgebraic E (f.coeff i)
 have hex:∃f,bad f:=by
  by_contra hx
  apply hfail
  intro f hf he hk
  by_contra hg
  exact hx ⟨f,hf,he,hk,hg⟩
 have hbnd:∀f,bad f→Irreducible f∧f.Monic ∧
   f^(k+1)∣read (frontMap φ) (finalJet φ) P ∧
   ¬ ∀i,IsAlgebraic (base φ 2).toSubfield (f.coeff i):=by
  rintro f ⟨hf,he,hk,hg⟩
  refine⟨(good hh hf).1,(good hh hf).2.1,?_,?_⟩
  · rw[hread]
    refine(pow_dvd_pow f hk).trans ?_
    have hu':f^(copies h f)∣ ∏g∈parts h,g^(copies h g):=
     Finset.dvd_prod_of_mem (fun g=>g^(copies h g)) hf
    conv_rhs=>rw[←rebuild h]
    exact dvd_mul_of_dvd_right hu' _
  · intro ha
    apply hg
    intro i
    have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
    exact constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr i)
     (copies_pos hf) ht (ha i) hz
 have low:∀t:A E,MvPolynomial.degreeOf 2 t=0 →
   frontMap φ t∈(base φ 2).toSubfield:=by
  apply front_low (fun x=>(base φ 2).algebraMap_mem x)
  · exact base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩
  · exact base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩
 obtain⟨G,hG,hlev,hsize,hall⟩:=common_norm bad (base φ 2).toSubfield
  hlin (show read (frontMap φ) (finalJet φ) P≠0 by rw[hread];exact hh)
  h0 hdeg (show Supported (constantStack H) b 7 u 0 from hH)
  (show Supported P a w n l from hbound) hP low hbnd hex hl hu hw
 exact⟨G,hG,hlev,hsize,fun f hf he hk hg=>hall f ⟨hf,he,hk,hg⟩⟩

end Aster71.Plane.Quad
end
