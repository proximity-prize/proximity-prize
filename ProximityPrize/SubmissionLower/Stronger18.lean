import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.AffineQuick
import ProximityPrize.SubmissionLower.RidgeSpace18
import Mathlib.RingTheory.Polynomial.IsIntegral
import ProximityPrize.SubmissionLower.AngleLayer18
import ProximityPrize.SubmissionLower.AngularView18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! Rational parametrizations and powers over their image fields. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Ratio18
open Module Polynomial Finset
open scoped Classical
variable {K Φ:Type} [Field K] [Field Φ] [Algebra K Φ]
 {x z:Φ} {f:RatFunc K} {P Q:Polynomial K} {n:ℕ}
theorem rep (hz:Transcendental K z) (hx:x∈IntermediateField.adjoin K {z}):
  ∃f:RatFunc K,x*aeval z f.denom=aeval z f.num:=by
 obtain⟨R,hR⟩:=transfer_rat hz
 obtain⟨u,v,he⟩:=(IntermediateField.mem_adjoin_simple_iff K x).mp hx
 let f:=aeval (RatFunc.X:RatFunc K) u/aeval (RatFunc.X:RatFunc K) v
 have hf:R f=x:=by rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have hd:aeval z f.denom≠0:=
  (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr f.denom_ne_zero
 refine⟨f,(eq_div_iff hd).mp ?_⟩
 rw[←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 simpa only[RatFunc.aeval_X_left_eq_algebraMap,RatFunc.num_div_denom] using hf.symm
theorem transfer_powers {L:Type} [Field L] [Algebra K L] (R:L →ₐ[K] Φ) {u y:L}
  (hi:LinearIndependent (IntermediateField.adjoin K {u}) (fun i:Fin n=>y^i.val)):
  LinearIndependent (IntermediateField.adjoin K {R u}) (fun i:Fin n=>(R y)^i.val):=by
 let A:=IntermediateField.adjoin K {u}
 let B:=IntermediateField.adjoin K {R u}
 have hc (s:B):∃t:A,R t=s:=by
  have h:(s:Φ)∈A.map R:=by
   rw[show A=IntermediateField.adjoin K {u} from rfl,IntermediateField.adjoin_map,Set.image_singleton]
   exact s.property
  obtain⟨v,hv,he⟩:=h
  exact⟨⟨v,hv⟩,he⟩
 apply Fintype.linearIndependent_iff.mpr
 intro g hg i
 choose h hh using fun i=>hc (g i)
 have hh': ∑j,h j•y^j.val=0:=by
  apply R.injective
  simp only[map_sum,Algebra.smul_def,IntermediateField.algebraMap_apply,
   map_mul,map_pow,map_zero]
  change ∑j,R ((h j):L)*(R y)^j.val=0
  simp_rw [hh]
  simpa only[Algebra.smul_def,IntermediateField.algebraMap_apply] using hg
 have hv:=Fintype.linearIndependent_iff.mp hi h hh' i
 apply Subtype.ext
 rw[←hh i,hv]
 exact R.map_zero
theorem independent (hz:Transcendental K z)
  (he:x*aeval z f.denom=aeval z f.num) (hc:¬∃c,f=RatFunc.C c):
  LinearIndependent (IntermediateField.adjoin K {x})
   (fun i:Fin (max f.num.natDegree f.denom.natDegree)=>z^i.val):=by
 obtain⟨R,hR⟩:=transfer_rat hz
 have hd:aeval z f.denom≠0:=
  (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr f.denom_ne_zero
 have hf:R f=x:=by
  have h:=(eq_div_iff hd).mpr he
  rw[←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀,
   RatFunc.aeval_X_left_eq_algebraMap,RatFunc.aeval_X_left_eq_algebraMap,
   RatFunc.num_div_denom] at h
  exact h.symm
 have h:=f.finrank_eq_max_natDegree
 rw[←(RatFunc.IntermediateField.adjoinXEquiv (IntermediateField.adjoin K {f})).toLinearEquiv.finrank_eq,
  IntermediateField.adjoin.finrank (f.isAlgebraic_adjoin_simple_X hc).isIntegral] at h
 rw[←h,←hR,←hf]
 exact transfer_powers R (linearIndependent_pow _)
theorem compare (hz:Transcendental K z) (he:x*aeval z Q=aeval z P)
  (ht:x*aeval z f.denom=aeval z f.num) (hc:IsCoprime P Q):
  P∣f.num∧Q∣f.denom:=by
 have hi:P*f.denom=Q*f.num:=by
  apply transcendental_iff_injective.mp hz
  rw[map_mul,map_mul,←he,←ht]
  ring
 exact⟨hc.dvd_of_dvd_mul_left (hi ▸ dvd_mul_right _ _),
  hc.symm.dvd_of_dvd_mul_left (hi.symm ▸ dvd_mul_right _ _)⟩
def Bounded (K:Type) [Field K] {Φ:Type} [Field Φ] [Algebra K Φ] (z x:Φ) (n:ℕ):Prop:=
 ∀m,Transcendental K x →
  LinearIndependent (IntermediateField.adjoin K {x}) (fun i:Fin m=>z^i.val)→m≤n
theorem bounds (hz:Transcendental K z) (he:x*aeval z f.denom=aeval z f.num)
  (h:Bounded K z x n):f.num.natDegree≤n∧f.denom.natDegree≤n:=by
 by_cases hc:∃c,f=RatFunc.C c
 · obtain⟨hp,hq⟩:=f.eq_C_iff.mp hc
   omega
 obtain⟨R,hR⟩:=transfer_rat hz
 have hd:aeval z f.denom≠0:=
  (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr f.denom_ne_zero
 have hf:R f=x:=by
  have ht:=(eq_div_iff hd).mpr he
  rw[←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀,
   RatFunc.aeval_X_left_eq_algebraMap,RatFunc.aeval_X_left_eq_algebraMap,
   RatFunc.num_div_denom] at ht
  exact ht.symm
 have ht:Transcendental K x:=fun ha=>
  f.transcendental_of_ne_C hc ((isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ ha))
 exact max_le_iff.mp (h _ ht (independent hz he hc))
theorem reduced_bounds (hz:Transcendental K z) (he:x*aeval z Q=aeval z P)
  (hc:IsCoprime P Q) (h:Bounded K z x n):P.natDegree≤n∧Q.natDegree≤n:=by
 have hq:Q≠0:=by
  intro heq
  have hp:P=0:=transcendental_iff_injective.mp hz (by rw[←he,heq,map_zero,mul_zero])
  obtain⟨a,b,h⟩:=hc
  simp[heq,hp] at h
 have hm:x∈IntermediateField.adjoin K {z}:=by
  refine(IntermediateField.mem_adjoin_simple_iff K x).mpr ⟨P,Q,?_⟩
  exact(eq_div_iff ((map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr hq)).mpr he
 obtain⟨f,hf⟩:=rep hz hm
 obtain⟨ha,hb⟩:=compare hz he hf hc
 obtain⟨hp,hq'⟩:=bounds hz hf h
 refine⟨?_,(natDegree_le_of_dvd hb f.denom_ne_zero).trans hq'⟩
 by_cases hne:f.num≠0
 · exact(natDegree_le_of_dvd ha hne).trans hp
 rw[not_ne_iff.mp hne,map_zero] at hf
 have hx:=(mul_eq_zero.mp hf).resolve_right
  ((map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr f.denom_ne_zero)
 have hp':P=0:=transcendental_iff_injective.mp hz (by rw[←he,hx,zero_mul,map_zero])
 simp[hp']
theorem denominator (hz:Transcendental K z) (he:x*aeval z Q=aeval z P)
  (hc:IsCoprime P Q) {r:ℕ} (h₀:Bounded K z x n) (h₁:Bounded K z (x+z^r) n):
  Q.natDegree+r≤n:=by
 have hq:Q≠0:=by
  intro heq
  have hp:P=0:=transcendental_iff_injective.mp hz (by rw[←he,heq,map_zero,mul_zero])
  obtain⟨a,b,h⟩:=hc
  simp[heq,hp] at h
 have ha:=(reduced_bounds hz he hc h₀).1
 have hh:(x+z^r)*aeval z Q=aeval z (P+Q*Polynomial.X^r):=by
  rw[add_mul,he,map_add,map_mul,map_pow,aeval_X,mul_comm (z^r)]
 have hb:=(reduced_bounds hz hh (hc.add_mul_left_left _) h₁).1
 have hw:=(natDegree_sub_le (P+Q*Polynomial.X^r) P).trans (max_le hb ha)
 rwa[add_sub_cancel_left,natDegree_mul hq (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hw
end Aster71.Plane.Ratio18
end
end
section
/-! Changing the order of the two rational coordinates in a projection. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Ratio18
open Module Polynomial Finset IntermediateField
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]{g z:Φ}{m n k t q:ℕ}
open AlgebraicIndependent in
theorem out{s:Set Φ}:
  z∉(matroid E Φ).closure s↔Transcendental (adjoin E s) z:=by
 rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,
  ←IntermediateField.isAlgebraic_adjoin_iff]
 rfl
open AlgebraicIndependent in
theorem swap(hz:Transcendental E z)(hg:Transcendental (adjoin E {z}) g):
  Transcendental (adjoin E {g}) z:=by
 let M:=matroid E Φ
 have hz':z∉M.closure ∅ := by
  unfold M
  rw[matroid_closure_eq,SetLike.mem_coe,Subalgebra.mem_algebraicClosure,Algebra.adjoin_empty]
  exact fun h=>hz (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
 apply out.mp
 intro h
 have ins (q:Φ):insert q (∅ : Set Φ)={q}:=by ext;simp
 have h':=Matroid.mem_closure_insert (f:=g) hz' (by rw[ins];exact h)
 rw[ins] at h'
 exact out.mpr hg h'
theorem swap_mem(z g x:Φ):
  x∈adjoin (adjoin E {z}) {g}↔x∈adjoin (adjoin E {g}) {z}:=by
 change x∈(adjoin (adjoin E {z}) {g}).restrictScalars E↔
  x∈(adjoin (adjoin E {g}) {z}).restrictScalars E
 rw[adjoin_adjoin_left,adjoin_adjoin_left,Set.union_comm]
theorem swap_block(hz:Transcendental E z)(hg:Transcendental (adjoin E {z}) g)
  {u:Fin m→Φ}(hi:LinearIndependent (adjoin (adjoin E {z}) {g}) u):
  ∀r,LinearIndependent (adjoin E {g})
   (fun p:Fin m×Fin r=>u p.1*z^p.2.val):=by
 apply trans_block (swap hz hg)
 change LinearIndependent ↥((adjoin (adjoin E {g}) {z}).restrictScalars E) u
 change LinearIndependent ↥((adjoin (adjoin E {z}) {g}).restrictScalars E) u at hi
 rw[adjoin_adjoin_left,Set.union_comm,←adjoin_adjoin_left]
 exact hi
local notation "Coord" => Fin 4
variable{φ ψ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {w:Coord→ℕ}
abbrev ground(φ:MvPolynomial Coord E →ₐ[E] Φ):=adjoin E {axis φ 0}
abbrev lower(φ:MvPolynomial Coord E →ₐ[E] Φ):=adjoin (ground φ) {axis φ 1}
abbrev center(φ:MvPolynomial Coord E →ₐ[E] Φ) (z:Φ):=adjoin (ground φ) {z}
theorem lower_eq(φ:MvPolynomial Coord E →ₐ[E] Φ):
  base φ 2=(lower φ).restrictScalars E:=by
 have he:outside 2=({0,1}:Set Coord):=by
  ext i
  change i≠2∧i≠3↔i=0∨i=1
  omega
 rw[base,he,Set.image_insert_eq,Set.image_singleton,lower,ground,
  adjoin_adjoin_left,Set.singleton_union]
theorem moving(hi:AlgebraicIndependent E (first φ)):
  Transcendental (ground φ) (axis φ 1):=by
 have h:=hi.transcendental_adjoin (i:=1) (s:={0}) (by simp)
 rw[Set.image_singleton,←IntermediateField.transcendental_adjoin_iff] at h
 exact h
theorem transposition(hi:AlgebraicIndependent E (first φ))
  (hz:Transcendental (base φ 2) z):Transcendental (center φ z) (axis φ 1):=by
 rw[lower_eq] at hz
 exact swap (moving hi) hz
theorem switch(hx:g∈adjoin (base φ 2) {z}):g∈adjoin (center φ z) {axis φ 1}:=by
 rw[lower_eq] at hx
 exact(swap_mem (E:=ground φ) (axis φ 1) z g).mp hx
theorem projected(hi:axis ψ 0=axis φ 0)(hg:axis ψ 2=g):
  base ψ 1=(adjoin (ground φ) {g}).restrictScalars E:=by
 have he:outside 1=({0,2}:Set Coord):=by
  ext i
  change i≠1∧i≠3↔i=0∨i=2
  omega
 rw[base,he,Set.image_insert_eq,Set.image_singleton,hi,hg,ground,
  adjoin_adjoin_left,Set.singleton_union]
theorem bound(hc:Plane.Cut ψ 1 w q)(hf:Fractions ψ.toRingHom)
  (ho:axis ψ 0=axis φ 0)(hx:axis ψ 2=g)
  (hz:Transcendental (base φ 2) z)(hr:Ribbon ψ w z m t)
  (hl:q*t<(n+1)*m*(w 1*w 3)):
  Bounded (center φ z) (axis φ 1) g n:=by
 rw[lower_eq] at hz
 change Transcendental (lower φ) z at hz
 have hz':Transcendental (ground φ) z:=hz.of_tower_top (ground φ)
 intro l hg hi
 have hb:∀r,LinearIndependent (base ψ 1)
   (fun p:Fin l×Fin r=>(axis φ 1)^p.1.val*z^p.2.val):=by
  rw[projected ho hx]
  exact swap_block hz' hg hi
 have ht:=hc.width_bound hf hr (u:=fun i:Fin l=>(axis φ 1)^i.val) hb
 by_contra! hn
 exact hl.not_ge ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)).trans ht)
end Aster71.Plane.Ratio18
end
end
section
/-! Two weighted projections, using either x + e c² or y + e c³ as a fixed axis. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Ratio18
open Finset MvPolynomial Census Contact Banner Koala73.Geometry Koala73.Loom
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {m n u w:ℕ}{z:Φ}
def coeffs(b:Bool)(e:E):Coord→MvPolynomial Coord E:=
 if b then ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 3,MvPolynomial.X 2-C e*MvPolynomial.X 1^3] else ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2-C e*MvPolynomial.X 1^2,MvPolynomial.X 3]
def shift(b:Bool)(e:E):MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E:=
 aeval (coeffs b e)
def scale(b:Bool):Coord→ℕ:=if b then ![0,1,3,2] else Fin.val
def sample(φ:MvPolynomial Coord E →ₐ[E] Φ)(b:Bool)(e:E):Φ:=
 if b then axis φ 3+algebraMap E Φ e*axis φ 1^3
 else axis φ 2+algebraMap E Φ e*axis φ 1^2
def project(φ:MvPolynomial Coord E →ₐ[E] Φ)(b:Bool)(e:E):
  MvPolynomial Coord E →ₐ[E] Φ:=
 aeval ![axis φ 0,axis φ 1,sample φ b e,axis φ (if b then 2 else 3)]
theorem undo(b:Bool)(e:E)(P:MvPolynomial Coord E):
  project φ b e (shift b e P)=φ P:=by
 have h:(project φ b e).comp (shift b e)=φ:=by
  ext i
  cases b<;>fin_cases i<;>simp[project,shift,coeffs,sample,axis]
 exact DFunLike.congr_fun h P
theorem fractions(hφ:Fractions φ.toRingHom)(b:Bool)(e:E):
  Fractions (project φ b e).toRingHom:=by
 intro x
 obtain⟨P,Q,hq,he⟩:=hφ x
 exact⟨shift b e P,shift b e Q,by change project φ b e _≠0;rwa[undo],
  by simpa only[AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,undo] using he⟩
theorem converted(b:Bool)(e:E)(h:WeightCap Fin.val n H):
  WeightCap (scale b) n (shift b e H):=by
 apply h.substitute (shift b e).toRingHom
 · intro c
   change WeightCap (scale b) 0 (shift b e (C c))
   rw[shift,aeval_C]
   exact WeightCap.const _
 intro i
 change WeightCap (scale b) i.val (shift b e (MvPolynomial.X i))
 rw[shift,aeval_X]
 cases b<;>fin_cases i
 · exact WeightCap.var 0
 · exact WeightCap.var 1
 · exact(WeightCap.var 2).sub ((WeightCap.const e).mul ((WeightCap.var 1).pow 2))
 · exact WeightCap.var 3
 · exact WeightCap.var 0
 · exact WeightCap.var 1
 · exact WeightCap.var 3
 · exact(WeightCap.var 2).sub ((WeightCap.const e).mul ((WeightCap.var 1).pow 3))
theorem pd(b:Bool)(e:E)(P:MvPolynomial Coord E):
  pderiv 3 (shift b e P)=shift b e (pderiv (if b then 2 else 3) P):=by
 have h (i:Coord):pderiv 3 (shift b e (MvPolynomial.X i))=
   shift b e (pderiv (if b then 2 else 3) (MvPolynomial.X i)):=by
  cases b<;>fin_cases i<;>simp[shift,coeffs,pderiv_X,pderiv_mul,pderiv_pow]
 induction P using MvPolynomial.induction_on with
 | C c=>simp[shift]
 | add P Q hP hQ=>rw[map_add,map_add,map_add,map_add,hP,hQ]
 | mul_X P i hP=>rw[map_mul,pderiv_mul,hP,h,pderiv_mul,map_add,map_mul,map_mul]
theorem ribbon(hr:Ribbon φ Fin.val z m w)(b:Bool)(e:E):
  Ribbon (project φ b e) (scale b) z m w:=by
 obtain⟨c,hc⟩:=hr
 refine⟨c,fun n=> ?_⟩
 obtain⟨d,hd,he⟩:=hc n
 refine⟨d,hd,fun i hi=> ?_⟩
 obtain⟨P,hP,_,hp⟩:=he i hi
 exact⟨_,converted b e hP,converted b e hP,(undo b e P).trans hp⟩
theorem trial(hφ:Fractions φ.toRingHom)(hw:WeightCap Fin.val u H)
  (he:φ H=0)(b:Bool)(e:E)(hn:φ (pderiv (if b then 2 else 3) H)≠0)
  (hz:Transcendental (base φ 2) z)(hr:Ribbon φ Fin.val z m w)
  (hm:u*w<(n+1)*m*(scale b 1*scale b 3)):
  Bounded (center φ z) (axis φ 1) (sample φ b e) n:=by
 have hc:Plane.Cut (project φ b e) 1 (scale b) u:=
  make_cut (by decide) (by cases b<;>decide) (by cases b<;>decide)
   (converted b e hw) ((undo b e H).trans he) (by rwa[pd,undo])
 exact bound hc (fractions hφ b e) (by simp[axis,project]) (by simp[axis,project])
  hz (ribbon hr b e) hm
theorem pd_x[CharP E 2130706433](hp:Banner.principal φ H)
  (ht:H.totalDegree<2130706433)(hd:H.degreeOf 3=2)
  (hq:8<Banner.width H):φ (pderiv 2 H)≠0:=by
 have hne:H≠0:=by intro h;simp[h] at hd
 obtain⟨ν,hν,hmax⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hne)
  (fun v=>Finsupp.weight Banner.scale v)
 have hv:8<Banner.tail ν:=by
  change 8<H.support.sup (fun v=>Finsupp.weight Banner.scale v) at hq
  rwa[hmax] at hq
 rw[Banner.tail_eq] at hv
 have hi:H.degreeOf 2≠0:=by
  have:=monomial_le_degreeOf 2 hν
  have:=monomial_le_degreeOf 3 hν
  omega
 exact fun h=>partial_out (partial_drop ((degreeOf_le_totalDegree ..).trans_lt ht) hi)
  (Ideal.mem_span_singleton.mpr ((hp _).mp h))
theorem degree_cases[CharP E 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(ht:H.totalDegree<2130706433)(hd:H.degreeOf 3=2)
  (hq:8<Banner.width H)
  (hz:Transcendental (base φ 2) z)(hr:Ribbon φ Fin.val z m w)
  (hm:idx H*w<12*m):
  (Bounded (center φ z) (axis φ 1) (axis φ 2) 3 ∧
   Bounded (center φ z) (axis φ 1) (axis φ 2+axis φ 1^2) 3) ∧
  (Bounded (center φ z) (axis φ 1) (axis φ 3) 5 ∧
   Bounded (center φ z) (axis φ 1) (axis φ 3+axis φ 1^3) 5):=by
 have hc:WeightCap Fin.val (idx H) H:=cap_equiv.mp le_rfl
 have he:φ H=0:=(hp H).mpr (dvd_refl _)
 have ha (e:E):=trial hφ hc he false e hn hz hr
  (show idx H*w<(3+1)*m*(scale false 1*scale false 3) by
   change idx H*w<(3+1)*m*(1*3);omega)
 have hb (e:E):=trial hφ hc he true e (pd_x hp ht hd hq) hz hr
  (show idx H*w<(5+1)*m*(scale true 1*scale true 3) by
   change idx H*w<(5+1)*m*(1*2);omega)
 exact⟨⟨by simpa[sample] using ha 0,by simpa[sample] using ha 1⟩,
  ⟨by simpa[sample] using hb 0,by simpa[sample] using hb 1⟩⟩
end Aster71.Plane.Ratio18
end
end
section
/-! A simple finite pole of x yields a triple pole of its derivative. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Ratio18
open Polynomial
open scoped Classical
variable{E K Φ:Type} [Field E][Field K][Field Φ][Algebra E Φ][Algebra K Φ]
 {D:Derivation ℤ Φ Φ}{c x y z:Φ}
 {P Q:Polynomial K}
theorem carries{L:Type} [Field L][Algebra L Φ]{S:Set Φ}{R:Subalgebra K Φ}
  (hm:∀x∈IntermediateField.adjoin L S,x∈R)
  (hS:∀x∈S,D x∈R)(hL:∀a:L,D (algebraMap L Φ a)∈R)
  (v:IntermediateField.adjoin L S):D v.val∈R:=by
 refine IntermediateField.adjoin_induction (F:=L) (motive:=fun x _=>D x∈R)
  hS hL ?_ ?_ ?_ v.property
 · intro x y _ _ hx hy
   rw[map_add]
   exact add_mem hx hy
 · intro x hx h
   rw[D.leibniz_inv,smul_eq_mul]
   exact mul_mem (hm _ (neg_mem (pow_mem (inv_mem hx) _))) h
 intro x y hx hy h g
 rw[D.leibniz,smul_eq_mul,smul_eq_mul]
 exact add_mem (mul_mem (hm _ hx) g) (mul_mem (hm _ hy) h)
theorem center_motion{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{d₀:Derivation ℤ E E}
  (hf:Flow φ d₀ D)(hz:D z=0)(v:center φ z):
  ∃P:Polynomial (center φ z),D v.val=aeval (axis φ 1) P:=by
 let L:=center φ z
 let R:=Algebra.adjoin L {axis φ 1}
 have hL (a:Φ) (ha:a∈L):a∈R:=R.algebraMap_mem ⟨a,ha⟩
 have hG (a:Φ) (ha:a∈ground φ):a∈R:=hL a (L.algebraMap_mem ⟨a,ha⟩)
 have hd (c:ground φ):D c.val∈R:=by
  refine carries hG ?_ ?_ c
  · rintro _ rfl
    rw[hf.next _ (by decide)]
    exact Algebra.subset_adjoin (Set.mem_singleton (axis φ 1))
  intro a
  rw[hf.start]
  exact hG _ ((ground φ).algebraMap_mem _)
 have h:D v.val∈R:=by
  refine carries hL ?_ hd v
  rintro _ rfl
  rw[hz]
  exact zero_mem _
 rw[show R=Algebra.adjoin L {axis φ 1} from rfl,Algebra.adjoin_singleton_eq_range_aeval] at h
 obtain⟨P,hP⟩:=h
 exact⟨P,hP.symm⟩
theorem polys(hK:∀a:K, ∃V:Polynomial K,D (algebraMap K Φ a)=aeval c V)
  (P:Polynomial K):
  ∃V W:Polynomial K,D (aeval c P)=aeval c V+D c*aeval c W:=by
 have powers (j:ℕ):∃W:Polynomial K,D (c^j)=D c*aeval c W:=by
  induction j with
  | zero=>exact⟨0,by simp⟩
  | succ j ih=>
   obtain⟨W,hW⟩:=ih
   refine⟨W*Polynomial.X+Polynomial.X^j,?_⟩
   rw[pow_succ,D.leibniz,smul_eq_mul,smul_eq_mul,hW,map_add,map_mul,map_pow,aeval_X]
   ring
 induction P using Polynomial.induction_on' with
 | add P Q ih ij=>
  obtain⟨V,W,h⟩:=ih
  obtain⟨U,T,g⟩:=ij
  exact⟨V+U,W+T,by rw[map_add,map_add,h,g,map_add,map_add];ring⟩
 | monomial i a=>
  obtain⟨V,h⟩:=hK a
  obtain⟨W,g⟩:=powers i
  refine⟨V*Polynomial.X^i,C a*W,?_⟩
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,
   D.leibniz,smul_eq_mul,smul_eq_mul,h,g,map_mul,map_mul,map_pow,aeval_X,aeval_C]
  ring
theorem triple(hc:Transcendental K c)
  (hK:∀a:K, ∃V:Polynomial K,D (algebraMap K Φ a)=aeval c V)
  (hy:Bounded K c (D (D c)) 5)(hy':Bounded K c (D (D c)+c^3) 5)
  (h:D c*aeval c Q=aeval c P)(hp:IsCoprime P Q)
  (hq:Q.Monic)(ht:Q.natDegree=1):False:=by
 obtain⟨V,W,hP⟩:=polys hK P
 obtain⟨U,hU⟩:=hK (Q.coeff 0)
 have hQ:D (aeval c Q)=D c+aeval c U:=by
  conv_lhs=>rw[hq.eq_X_add_C ht]
  rw[map_add,aeval_X,aeval_C,map_add,hU]
 have hs:=congrArg D h
 rw[D.leibniz,smul_eq_mul,smul_eq_mul,hQ,hP] at hs
 let A:= -(P^2)+Q*(V*Q+P*(W-U))
 have hA:D (D c)*aeval c (Q^3)=aeval c A:=by
  unfold A
  simp only[map_add,map_mul,map_sub,map_pow,map_neg,←h]
  linear_combination aeval c Q^2*hs
 have hp':IsCoprime A (Q^3):=
  ((((hp.pow_left (m:=2)).neg_left).add_mul_left_left _).pow_right)
 have hx:=denominator hc hA hp' hy hy'
 rw[natDegree_pow,ht] at hx
 omega
theorem pole_free(hc:Transcendental K c)
  (hK:∀a:K, ∃V:Polynomial K,D (algebraMap K Φ a)=aeval c V)
  (hx:D c∈IntermediateField.adjoin K {c})
  (h₁:Bounded K c (D c) 3)(h₂:Bounded K c (D c+c^2) 3)
  (h₃:Bounded K c (D (D c)) 5)(h₄:Bounded K c (D (D c)+c^3) 5):
  ∃P:Polynomial K,aeval c P=D c:=by
 obtain⟨f,hf⟩:=rep hc hx
 have h:=denominator hc hf f.isCoprime_num_denom h₁ h₂
 have ht:f.denom.natDegree≠1:=
  triple hc hK h₃ h₄ hf f.isCoprime_num_denom f.monic_denom
 have hq:f.denom=1:=f.monic_denom.natDegree_eq_zero.mp (by omega)
 rw[hq,map_one,mul_one] at hf
 exact⟨_,hf.symm⟩
end Aster71.Plane.Ratio18
end
end
section
/-! Denominators independent of the moving coordinate and degree under differentiation. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Ratio18
open Polynomial Finset
open scoped Classical
variable{F K Φ:Type} [Field F][Field K][Field Φ][Algebra F Φ][Algebra K Φ]
 {D:Derivation ℤ Φ Φ}{c x y z r:Φ}{P Q:Polynomial K}{d n:ℕ}
section
variable[Algebra F K][IsScalarTower F K Φ]
theorem flat_rep(hz:Transcendental F z)(hc:∃b:K,algebraMap K Φ b=c)
  (hx:x∈Algebra.adjoin (IntermediateField.adjoin F {z}) {c}):
  ∃(U:Polynomial K) (V:Polynomial F),V.Monic∧x*aeval z V=aeval z U:=by
 induction hx using Algebra.adjoin_induction with
 | mem a ha=>
  obtain⟨b,hb⟩:=hc
  obtain rfl:a=c:=ha
  exact⟨C b,1,monic_one,by rw[aeval_C,hb,map_one,mul_one]⟩
 | algebraMap a=>
  obtain⟨f,hf⟩:=rep hz a.property
  exact⟨f.num.map (algebraMap F K),f.denom,f.monic_denom,
   by rw[aeval_map_algebraMap];exact hf⟩
 | add a b _ _ ia ib=>
  obtain⟨U,V,hV,h⟩:=ia
  obtain⟨U',V',hV',h'⟩:=ib
  refine⟨U*V'.map (algebraMap F K)+U'*V.map (algebraMap F K),V*V',hV.mul hV',?_⟩
  rw[map_mul,map_add,map_mul,map_mul,aeval_map_algebraMap,aeval_map_algebraMap,←h,←h']
  ring
 | mul a b _ _ ia ib=>
  obtain⟨U,V,hV,h⟩:=ia
  obtain⟨U',V',hV',h'⟩:=ib
  refine⟨U*U',V*V',hV.mul hV',?_⟩
  rw[map_mul,map_mul,←h,←h']
  ring
theorem flat_integral(hz:Transcendental K z)(hc:∃b:K,algebraMap K Φ b=c)
  (hx:x∈Algebra.adjoin (IntermediateField.adjoin F {z}) {c})
  (he:x*aeval z Q=aeval z P)(hp:IsCoprime P Q)(hq:Q.Monic)(i:ℕ):
  IsIntegral F (Q.coeff i):=by
 obtain⟨U,V,hV,h⟩:=flat_rep (hz.of_tower_top F) hc hx
 have hi:P*V.map (algebraMap F K)=Q*U:=by
  apply transcendental_iff_injective.mp hz
  rw[map_mul,map_mul,aeval_map_algebraMap,←he,←h]
  ring
 exact Polynomial.isIntegral_coeff_of_dvd V Q hV hq
  (hp.symm.dvd_of_dvd_mul_left (hi.symm ▸ dvd_mul_right Q U)) i
end
theorem small_sum{ι:Type}{S:Finset ι}{f:ι→Φ}(hf:∀i∈S,Cubic18.Small K z n (f i)):
  Cubic18.Small K z n (∑i∈S,f i):=by
 induction S using Finset.induction_on with
 | empty=>rw[sum_empty];exact Cubic18.Small.zero
 | insert i S hi ih=>
  rw[sum_insert hi]
  exact(hf _ (mem_insert_self ..)).add (ih (fun j hj=>hf j (mem_insert_of_mem hj)))
theorem scaled_deriv(hz:D z=0)(hp:P.natDegree≤n)
  (hc:∀i,Cubic18.Small K z d (D (algebraMap K Φ (P.coeff i))*r)):
  Cubic18.Small K z (d+n) (D (aeval z P)*r):=by
 rw[aeval_eq_sum_range' (show P.natDegree<n+1 by omega),map_sum,sum_mul]
 apply small_sum
 intro i hi
 have h:D (z^i)=0:=by
  clear hi
  induction i with
  | zero=>simp
  | succ i ih=>
   rw[pow_succ,D.leibniz,hz,ih]
   simp
 rw[Algebra.smul_def,D.leibniz,h,smul_zero,zero_add,smul_eq_mul,mul_assoc]
 have hv:=((Cubic18.Small.self K z).pow i).mono (show i*1≤n by have:=mem_range.mp hi;omega)
 exact(hv.mul (hc i)).mono (by omega)
theorem small_affine(hx:Cubic18.Small K z 2 (x*r))(hr:Cubic18.Small K z 2 r)
  (ha:Cubic18.Small K x 1 y):Cubic18.Small K z 2 (y*r):=by
 obtain⟨P,hP,rfl⟩:=ha
 obtain⟨a,b,he⟩:=exists_eq_X_add_C_of_natDegree_le_one hP
 rw[he,map_add,map_mul,aeval_C,aeval_C,aeval_X,add_mul,mul_assoc]
 exact((Cubic18.Small.const a).mul hx).add ((Cubic18.Small.const b).mul hr)
theorem dy(hz:D z=0)(hp:P.natDegree≤2)(hq:Q.natDegree≤2)
  (he:x*aeval z Q=aeval z P)
  (hk:∀a:K,Cubic18.Small K x 1 (D (algebraMap K Φ a)))
  (ht:∀i,Cubic18.Small K z 0 (D (algebraMap K Φ (Q.coeff i)))):
  Cubic18.Small K z 4 (D x*(aeval z Q)^2):=by
 have hr:Cubic18.Small K z 2 (aeval z Q):=⟨Q,hq,rfl⟩
 have hx:Cubic18.Small K z 2 (x*aeval z Q):=⟨P,hp,he.symm⟩
 have hd:=scaled_deriv hz hp (fun i=>small_affine hx hr (hk (P.coeff i)))
 have hb:=scaled_deriv (r:=1) (d:=0) hz hq (fun i=>by rw[mul_one];exact ht i)
 rw[mul_one] at hb
 have hh:=hd.add (hb.mul hx).neg
 convert hh using 1
 rw[←he,D.leibniz,smul_eq_mul,smul_eq_mul]
 ring
end Aster71.Plane.Ratio18
end
end
section
/-! Low-degree parametrization of the two upper coordinates. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Ratio18
open Polynomial Finset Census Contact
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
 {d₀:Derivation ℤ E E}{D:Derivation ℤ Φ Φ}{z:Φ}{m w:ℕ}
private theorem pure_simple{F L:Type} [Field F][Field L][Algebra F L]
  {v r:L}(hz:Transcendental F v)
  (ha:r∈IntermediateField.adjoin F {v})(hy:IsAlgebraic F r):
  ∃c:F,r=algebraMap F L c:=by
 obtain⟨R,hR⟩:=transfer_rat hz
 obtain⟨p,q,he⟩:=(IntermediateField.mem_adjoin_simple_iff F r).mp ha
 let f:=aeval (RatFunc.X:RatFunc F) p/aeval (RatFunc.X:RatFunc F) q
 have hf:R f=r:=by
  rw[he,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have hg:IsAlgebraic F f:=(isAlgebraic_algHom_iff R R.injective).mp (hf.symm ▸ hy)
 have hc:∃c,f=RatFunc.C c:=by
  by_contra h
  exact f.transcendental_of_ne_C h hg
 obtain⟨c,hc⟩:=hc
 refine⟨c,?_⟩
 rw[←hf,hc]
 exact R.commutes c
theorem lower_deriv(hi:AlgebraicIndependent E (first φ))(hf:Flow φ d₀ D)
  (a:lower φ)(ha:IsIntegral (ground φ) a):
  ∃b:lower φ,D (algebraMap (lower φ) Φ a)=algebraMap (lower φ) Φ b:=by
 have ha':IsAlgebraic (ground φ) a.val:=
  (ha.map (IsScalarTower.toAlgHom (ground φ) (lower φ) Φ)).isAlgebraic
 obtain⟨c,hc⟩:=pure_simple (moving hi) a.property ha'
 let R:=(lower φ).toSubalgebra
 have hG (x:Φ) (hx:x∈ground φ):x∈R:=R.algebraMap_mem ⟨x,hx⟩
 have hd:D c.val∈R:=by
  refine carries hG ?_ ?_ c
  · rintro _ rfl
    rw[hf.next _ (by decide)]
    exact IntermediateField.mem_adjoin_simple_self (ground φ) (axis φ 1)
  intro x
  rw[hf.start]
  exact hG _ ((ground φ).algebraMap_mem _)
 exact⟨⟨_,hd⟩,congrArg D hc⟩
theorem motion[CharP E 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(ht:H.totalDegree<2130706433)
  (hd:H.degreeOf 3=2)(hq:8<Banner.width H)
  (hf:Flow φ d₀ D)(hD:D z=0)
  (hz:Transcendental (base φ 2) z)(hr:Ribbon φ Fin.val z m w)
  (hm:idx H*w<12*m)(hx:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hk:Bounded (base φ 2) z (axis φ 2) 2):
  ∃r:Φ,r≠0∧Cubic18.Small (base φ 2) z 2 r ∧
   Cubic18.Small (base φ 2) z 2 (axis φ 2*r) ∧
   Cubic18.Small (base φ 2) z 4 (axis φ 3*r^2):=by
 have hi:=Plane.independent hp hn
 obtain⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩:=degree_cases hp hφ hn ht hd hq hz hr hm
 have ha:D (axis φ 1)=axis φ 2:=hf.next _ (by decide)
 have hb:D (axis φ 2)=axis φ 3:=hf.next _ (by decide)
 have hc:axis φ 2∈Algebra.adjoin (center φ z) {axis φ 1}:=by
  obtain⟨P,hP⟩:=pole_free (D:=D) (transposition hi hz) (center_motion hf hD)
   (ha.symm ▸ switch hx) (by rwa[ha]) (by rwa[ha]) (by rwa[ha,hb]) (by rwa[ha,hb])
  rw[Algebra.adjoin_singleton_eq_range_aeval]
  exact⟨P,hP.trans ha⟩
 have hm':∀a:base φ 2,Cubic18.Small (base φ 2) (axis φ 2) 1
   (D (algebraMap (base φ 2) Φ a)):=Cubic18.base_motion hf
 rw[lower_eq] at hz hx hk hm' ⊢
 change Transcendental (lower φ) z at hz
 obtain⟨f,he⟩:=rep hz hx
 obtain⟨hp',hq'⟩:=bounds hz he hk
 have hc':∃b:lower φ,algebraMap (lower φ) Φ b=axis φ 1:=
  ⟨⟨_,IntermediateField.mem_adjoin_simple_self (ground φ) (axis φ 1)⟩,rfl⟩
 have ha':=flat_integral (F:=ground φ) hz hc' hc he f.isCoprime_num_denom f.monic_denom
 refine⟨aeval z f.denom,(map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr
  f.denom_ne_zero,⟨_,hq',rfl⟩,⟨_,hp',he.symm⟩,?_⟩
 rw[←hb]
 apply dy hD hp' hq' he hm'
 intro i
 obtain⟨b,hb'⟩:=lower_deriv hi hf _ (ha' i)
 rw[hb']
 exact Cubic18.Small.const _
end Aster71.Plane.Ratio18
end
end
section
/-! Clearing the base coefficients of a linear dependence without changing its support. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Ratio18
open Finset MvPolynomial Koala73.Geometry Koala73.Loom Pool
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P Q H:MvPolynomial Coord E}
 {s:Finset (ℕ×ℕ)}{ν:Coord →₀ ℕ}
def pair(ν:Coord →₀ ℕ):=(ν 2,ν 3)
def term(φ:MvPolynomial Coord E →ₐ[E] Φ)(j:ℕ×ℕ):=
 axis φ 2^j.1*axis φ 3^j.2
theorem coeff_low(hp:active P 1)(hn:ν∈P.support):pair ν=(0,0):=by
 have h (i:Coord) (hi:1< i):ν i=0:=by
  by_contra h
  exact hi.not_ge (hp i ((mem_vars_iff_mem_support _).mpr ⟨ν,hn,Finsupp.mem_support_iff.mpr h⟩))
 exact Prod.ext (h 2 (by decide)) (h 3 (by decide))
theorem coeff_term(hp:active P 1){j:ℕ×ℕ}
  (hn:ν∈(P*MvPolynomial.X 2^j.1*MvPolynomial.X 3^j.2).support):pair ν=j:=by
 obtain⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hn)
 obtain⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hx)
 rw[support_X_pow,mem_singleton] at hv hy
 subst v y
 have h:=coeff_low hp hu
 simp[pair] at h
 ext<;>simp[pair,h]
theorem coeff_tail{S:Finset s}(hq:active Q 1)
  (hp:∀μ∈P.support,∃j∈S,pair μ=j.val)(hn:ν∈(P*Q).support):
  ∃j∈S,pair ν=j.val:=by
 obtain⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hn)
 obtain⟨j,hj,h⟩:=hp _ hx
 refine⟨j,hj,?_⟩
 have hy':=coeff_low hq hy
 simp[pair] at hy'
 simpa[pair,hy'] using h
theorem lift(f:s→ base φ 2)(S:Finset s):
  ∃P Q,active Q 1∧φ Q≠0 ∧
   φ P=(∑j∈S,f j•term φ j.val)*φ Q ∧
   (∀μ∈P.support, ∃j∈S,pair μ=j.val) ∧
   (P=0→ ∀j∈S,f j=0):=by
 induction S using Finset.induction_on with
 | empty=>exact⟨0,1,kept_iff.mp WeightCap.one,by simp,by simp,by simp,by simp⟩
 | insert i S hi ih=>
  obtain⟨P,Q,hQ,hQ',he,hP,hz⟩:=ih
  obtain⟨p,q,hp,hq,hq',ha⟩:=chart_base (f i).property
  let R:=p*Q*MvPolynomial.X 2^i.val.1*MvPolynomial.X 3^i.val.2
  have hR (μ) (hm:μ∈R.support):pair μ=i.val:=coeff_term (mult_active hp hQ) hm
  have hu:=fun μ (hm:μ∈(P*q).support)=>coeff_tail hq hP hm
  refine⟨R+P*q,Q*q,mult_active hQ hq,by rw[map_mul];exact mul_ne_zero hQ' hq',?_,?_,?_⟩
  · rw[sum_insert hi,Algebra.smul_def,IntermediateField.algebraMap_apply]
    simp only[R,term,axis,map_add,map_mul,map_pow,he,ha]
    ring
  · intro μ hm
    rcases mem_union.mp (support_add hm) with h|h
    · exact⟨i,mem_insert_self ..,hR μ h⟩
    obtain⟨j,hj,h'⟩:=hu μ h
    exact⟨j,mem_insert_of_mem hj,h'⟩
  intro h
  have hR':R=0:=by
   by_contra hn
   obtain⟨μ,hm⟩:=support_nonempty.mpr hn
   have ht:μ∈(P*q).support:=by
    rw[eq_neg_of_add_eq_zero_left h] at hm
    simpa[mem_support_iff] using hm
   obtain⟨j,hj,hj'⟩:=hu μ ht
   exact hi ((show j=i from Subtype.ext (hj'.symm.trans (hR μ hm))) ▸ hj)
  have hP':P=0:=by
   by_contra hn
   rw[hR',zero_add] at h
   exact mul_ne_zero hn (show q≠0 from fun e=>hq' (by rw[e,map_zero])) h
  intro j hj
  rcases mem_insert.mp hj with rfl|hj'
  · have hp':p=0:=by
     by_contra hn
     exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn
      (show Q≠0 from fun e=>hQ' (by rw[e,map_zero])))
      (pow_ne_zero _ (MvPolynomial.X_ne_zero _))) (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) hR'
    rw[hp',map_zero] at ha
    exact Subtype.ext ((mul_eq_zero.mp ha.symm).resolve_right hq')
  exact hz hP' j hj'
theorem free(hp:Banner.principal φ H)
  (h:∀Q:MvPolynomial Coord E,Q≠0→(∀μ∈(H*Q).support,pair μ∈s)→False):
  LinearIndependent (base φ 2) (fun j:s=>term φ j.val):=by
 apply Fintype.linearIndependent_iff.mpr
 intro f hf j
 obtain⟨P,Q,_,_,he,hP,hz⟩:=lift f univ
 rw[hf,zero_mul] at he
 obtain⟨A,rfl⟩:=(hp _).mp he
 by_cases ha:A=0
 · exact hz (by rw[ha,mul_zero]) _ (mem_univ _)
 exfalso
 apply h A ha
 intro μ hm
 obtain⟨j,_,hj⟩:=hP μ hm
 exact hj.symm ▸ j.property
end Aster71.Plane.Ratio18
end
end
section
/-! Two sets of 29 monomials. One is free modulo H whenever the first
projection is large or the leading term for the angular weight is mixed. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Ratio18
open Finset MvPolynomial Koala73.Geometry Koala73.Loom Module
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "α₁" => Banner.Angle18.scale
local notation "β₁" => Cubic18.tilt
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ} {P Q H:MvPolynomial Coord E}
 {s:Finset (ℕ×ℕ)} {ν:Coord →₀ ℕ} {x y z r:Φ}
def panel (b:Bool):Finset (ℕ×ℕ):=
 (range 13 ×ˢ range 7).filter fun ij=>ij.1+2*ij.2≤12 ∧
  (if b then ij.1<5 else ij.1<3∨ij.2=0)
theorem panel_card (b:Bool):(panel b).card=29:=by
 cases b<;>decide+kernel
theorem panel_size {b:Bool} {ij:ℕ×ℕ} (h:ij∈panel b):
  ij.1+2*ij.2≤12∧(if b then ij.1<5 else ij.1<3∨ij.2=0):=
 (mem_filter.mp h).2
theorem free_large (hp:Banner.principal φ H) (hg:5≤H.degreeOf 2):
  LinearIndependent (base φ 2) (fun j:panel true=>term φ j.val):=by
 apply free hp
 intro Q hQ hs
 have hh:H≠0:=fun h=>by simp[h] at hg
 have h:(H*Q).degreeOf 2≤4:=
  degreeOf_le_iff.mpr (fun ν hν=>Nat.le_of_lt_succ ((panel_size (hs ν hν)).2))
 rw[degreeOf_mul_eq hh hQ] at h
 omega
theorem angular (H:MvPolynomial Coord E) (ν) (h:ν∈H.support):
  ν 2+2*ν 3≤weightedTotalDegree α₁ H:=by
 rw[←Banner.Angle18.tail_eq]
 exact highest α₁ H _ h
theorem inclined (H:MvPolynomial Coord E):
  2*weightedTotalDegree β₁ H≤3*weightedTotalDegree α₁ H:=by
 by_cases hh:H=0
 · simp[hh,weightedTotalDegree]
 obtain⟨ν,hν,h⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh) (Finsupp.weight β₁)
 have:=angular H ν hν
 rw[weightedTotalDegree,h,Cubic18.tilt_eq]
 omega
theorem tip (H:MvPolynomial Coord E) (hh:H≠0) (hq:8<Banner.width H):
  5≤weightedTotalDegree α₁ H:=by
 obtain⟨ν,hν,hmax⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh)
  (fun v=>Finsupp.weight Banner.scale v)
 have hv:8<Banner.tail ν:=by
  change 8<H.support.sup (fun v=>Finsupp.weight Banner.scale v) at hq
  rwa[hmax] at hq
 rw[Banner.tail_eq] at hv
 have:=angular H ν hν
 omega
theorem free_mid (hp:Banner.principal φ H) (hg:H.degreeOf 2≤4)
  (hh:H≠0) (hq:8<Banner.width H) (hw:∀ν∈H.support,ν 2+3*ν 3≤6):
  LinearIndependent (base φ 2) (fun j:panel false=>term φ j.val):=by
 apply free hp
 intro Q hQ hs
 have h₁:weightedTotalDegree β₁ H≤6:=
  cap_equiv.mpr (fun ν hν=>by rw[Cubic18.tilt_eq];exact hw ν hν)
 have h₂:=tip H hh hq
 have h₃:Q.degreeOf 2≤weightedTotalDegree α₁ Q:=
  degreeOf_le_iff.mpr (fun ν hν=>(Nat.le_add_right ..).trans (angular Q ν hν))
 have h₄:=inclined Q
 obtain⟨ν,hν,he⟩:=(H*Q).support.exists_mem_eq_sup (support_nonempty.mpr (mul_ne_zero hh hQ))
  (Finsupp.weight α₁)
 have ha:weightedTotalDegree α₁ (H*Q)=ν 2+2*ν 3:=
  he.trans (Banner.Angle18.tail_eq ν)
 have hb:ν 2+3*ν 3≤weightedTotalDegree β₁ (H*Q):=by
  rw[←Cubic18.tilt_eq]
  exact highest β₁ _ _ hν
 have hc:=monomial_le_degreeOf 2 hν
 rw[weight_mul _ hh hQ] at ha hb
 rw[degreeOf_mul_eq hh hQ] at hc
 have ht:ν 2<3∨ν 3=0:=(panel_size (hs ν hν)).2
 omega
open Polynomial in
theorem count_degree {J K:Type} [Fintype J] [Field K] [Algebra K Φ] {u:J→Φ} {p:ℕ}
  (hi:LinearIndependent K u) (hr:r≠0) (hd:∀j,Cubic18.Small K z p (r*u j)):
  Fintype.card J≤p+1:=by
 choose f hdeg hf using hd
 let g (i:J):degreeLT K (p+1):=
  ⟨f i,by rw[degreeLT_succ_eq_degreeLE,mem_degreeLE,←natDegree_le_iff_degree_le];exact hdeg i⟩
 have hi':LinearIndependent K g:=by
  apply LinearIndependent.of_comp ((Polynomial.aeval z).toLinearMap.comp (degreeLT K (p+1)).subtype)
  convert independent_times hi hr using 1
  funext i
  exact hf i
 have hi'':=hi'.map' (degreeLTEquiv K (p+1)).toLinearMap
  (LinearMap.ker_eq_bot.mpr (degreeLTEquiv K (p+1)).injective)
 have h:=hi''.fintype_card_le_finrank
 rwa[finrank_pi,Fintype.card_fin] at h
theorem limited {b:Bool}
  (hi:LinearIndependent (base φ 2) (fun j:panel b=>term φ j.val))
  (hr:r≠0) (h₀:Cubic18.Small (base φ 2) z 2 r)
  (h₁:Cubic18.Small (base φ 2) z 2 (axis φ 2*r))
  (h₂:Cubic18.Small (base φ 2) z 4 (axis φ 3*r^2)):False:=by
 have hs (i j:ℕ) (h:i+2*j≤12):Cubic18.Small (base φ 2) z 24 (r^12*term φ (i,j)):=by
  have he:r^12*term φ (i,j)=(r^(12-(i+2*j))*(axis φ 2*r)^i)*(axis φ 3*r^2)^j:=by
   simp only[term,mul_pow,←pow_mul]
   rw[show r^12=r^(12-(i+2*j))*(r^i*r^(2*j)) from
    by rw[←pow_add,←pow_add,Nat.sub_add_cancel h]]
   ring
  rw[he]
  exact(((h₀.pow _).mul (h₁.pow _)).mul (h₂.pow _)).mono (by omega)
 have h:=count_degree hi (pow_ne_zero 12 hr)
  (fun i=>hs _ _ (panel_size i.property).1)
 rw[Fintype.card_coe,panel_card] at h
 omega
theorem obstruction (hp:Banner.principal φ H)
  (hh:H≠0) (hq:8<Banner.width H) (hw:∀ν∈H.support,ν 2+3*ν 3≤6)
  (hr:r≠0) (h₀:Cubic18.Small (base φ 2) z 2 r)
  (h₁:Cubic18.Small (base φ 2) z 2 (axis φ 2*r))
  (h₂:Cubic18.Small (base φ 2) z 4 (axis φ 3*r^2)):False:=by
 by_cases hg:5≤H.degreeOf 2
 · exact limited (free_large hp hg) hr h₀ h₁ h₂
 exact limited (free_mid hp (by omega) hh hq hw) hr h₀ h₁ h₂
end Aster71.Plane.Ratio18
end
end
section
/-! A quadratic hypersurface puts every element in a quadratic tower. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Ratio18
open Finset MvPolynomial Koala73.Geometry Koala73.Loom Deck Gauge Pool
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {x y z:Φ}
theorem twice[CharP E 2130706433](hd:H.degreeOf 3=2):
  pderiv 3 (pderiv 3 H)≠0:=by
 have hn:H≠0:=fun h=>by simp[h] at hd
 obtain⟨ν,hν,hm⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun u=>u 3)
 rw[degreeOf_eq_sup,hm] at hd
 have he:Finsupp.single 3 2≤ν:=Finsupp.single_le_iff.mpr hd.ge
 obtain⟨μ,rfl⟩:=exists_add_of_le he
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hd
 have hμ:μ 3=0:=by omega
 have he:μ+Finsupp.single 3 1+Finsupp.single 3 1∈H.support:=by
  rw[add_assoc,←Finsupp.single_add,add_comm];exact hν
 intro h
 have hh:=congrArg (fun P:MvPolynomial Coord E=>P.coeff μ) h
 change (pderiv 3 (pderiv 3 H)).coeff μ=(0:MvPolynomial Coord E).coeff μ at hh
 have ht:(2:E)≠0:=by
  rw[←Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff E 2130706433]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by decide)
 rw[coeff_pderiv,coeff_pderiv,MvPolynomial.coeff_zero] at hh
 simp[hμ,one_add_one_eq_two,ht,mem_support_iff.mp he] at hh
theorem quadratic[CharP E 2130706433](hp:Banner.principal φ H)
  (hn:φ (pderiv 3 H)≠0)(hd:H.degreeOf 3=2)(ht:H.totalDegree<2130706433):
  ∃r s:Φ,r∈roofField φ∧s∈roofField φ∧axis φ 3^2=r*axis φ 3+s:=by
 have he:φ H=0:=(hp _).mpr dvd_rfl
 have hd':2≤H.totalDegree:=hd ▸ degreeOf_le_totalDegree H 3
 have hd₀:=degreeOf_pderiv_le_sub_one 3 H
 have hd₁:=degreeOf_pderiv_le_sub_one 3 (pderiv 3 H)
 have hdA:(pderiv 3 (pderiv 3 H)).degreeOf 3=0:=by omega
 have hA:active (pderiv 3 (pderiv 3 H)) 2:=by
  intro i hi
  by_contra h
  have:i=3:=by omega
  subst i
  exact mem_vars_iff_degreeOf_ne_zero.mp hi hdA
 obtain⟨_,hu,hv⟩:=quad_ranges (WeightCap.of_total (le_refl H.totalDegree)) (by simpa using hd')
 have hB:active (middle H) 2:=by
  apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap hu)) (by omega))
  rw[middle,map_sub,pderiv_mul,hA.silent (show(2:Coord)<3 by decide)]
  simp
 have hC:active (rootPart H) 2:=by
  apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap hv)) ht)
  simp only[rootPart,map_sub,map_add,pderiv_mul,hB.silent (show(2:Coord)<3 by decide),
   hA.silent (show(2:Coord)<3 by decide),pderiv_X_self]
  unfold middle
  ring
 let A:=pderiv 3 (pderiv 3 H)
 have ha:φ A≠0:=by
  intro h
  apply Projection.independent (twice hd) hdA (show pderiv 3 H≠0 from fun e=>hn (by rw[e,map_zero]))
  exact Ideal.mem_span_singleton.mpr ((hp _).mp h)
 have hm:=floor_le (floor_active φ hA)
 have hb:=floor_le (floor_active φ hB)
 have hc:=floor_le (floor_active φ hC)
 refine⟨-(φ (middle H)+φ (middle H))/φ A,-φ (rootPart H)/φ A,
  div_mem (neg_mem (add_mem hb hb)) hm,div_mem (neg_mem hc) hm,?_⟩
 field_simp
 unfold rootPart A axis
 simp only[map_sub,map_add,map_mul,he]
 ring
theorem top_adjoin(hφ:Fractions φ.toRingHom)(z:Φ):
  z∈IntermediateField.adjoin (roofField φ) {axis φ 3}:=by
 let L:=IntermediateField.adjoin (roofField φ) {axis φ 3}
 have hv (x:Φ) (hx:x∈roofField φ):x∈L:=L.algebraMap_mem ⟨x,hx⟩
 have hi (i:Coord):axis φ i∈L:=by
  by_cases h:i=3
  · rw[h];exact IntermediateField.mem_adjoin_simple_self _ _
  exact hv _ (floor_le (floor_axis φ (by omega)))
 have hm (P:MvPolynomial Coord E):φ P∈L:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact hv _ (floor_le (floor_active φ (kept_iff.mp (WeightCap.const _))))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hi i)
 obtain⟨P,Q,hq,he⟩:=hφ z
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hm P) (hm Q)
theorem order_of_two{K:Type} [Field K][Algebra K Φ]{r s:K}{m:ℕ}
  (he:z^2=algebraMap K Φ r*z+algebraMap K Φ s)
  (hi:LinearIndependent K (fun i:Fin m=>z^i.val)):m≤2:=by
 by_contra! h
 have hi':LinearIndependent K (fun i:Fin 3=>z^i.val):=
  hi.comp (Fin.castLE h) (Fin.castLE_injective _)
 have hg: ∑i:Fin 3, ![-s,-r,1] i•z^i.val=0:=by
  simp[Fin.sum_univ_succ,Algebra.smul_def,he]
 <;>ring
 exact one_ne_zero (Fintype.linearIndependent_iff.mp hi' _ hg 2)
theorem order[CharP E 2130706433](hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:H.degreeOf 3=2)(ht:H.totalDegree<2130706433)(z:Φ):
  Bounded (base φ 2) z (axis φ 2) 2:=by
 obtain⟨r,s,hr,hs,h⟩:=quadratic hp hn hd ht
 let L:IntermediateField (roofField φ) Φ:= ⊥
 have hu (a:Φ) (ha:a∈roofField φ):a∈L:=L.algebraMap_mem ⟨a,ha⟩
 obtain⟨u,v,hu,hv,he⟩:=Gate18.small_tower L (hu _ hr) (hu _ hs) h (top_adjoin hφ z)
 obtain⟨U,rfl⟩:=IntermediateField.mem_bot.mp hu
 obtain⟨V,rfl⟩:=IntermediateField.mem_bot.mp hv
 exact fun _ _ hi=>order_of_two he hi
end Aster71.Plane.Ratio18
end
end
section
/-! A width greater than eight forces a rank-two witness for every large factor. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Angular18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a w l:ℕ}{f h:Polynomial Φ}
theorem jet_ribbon(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hp:h∈roof φ l a w (w+1))(i:ℕ):
  Ribbon φ Fin.val (f.coeff i) (copies h f) w:=by
 apply ribbon_factor hφ hh hf _ i
 refine cloud_le.mpr fun j=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 j
 have hv:WeightCap Fin.val w P:=
  fun x hx=>(Banner.strip_mem.mp (Banner.tail_mem.mp hP x hx)).2.1
 exact⟨P,hv,hv,he⟩
theorem stronger[Infinite E][CharP E 2130706433][CharP Φ 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Deck.Follows φ H d₀ δ)(ht:H.totalDegree<2130706433)
  (hg:H.degreeOf 3=2)(hq:8<Banner.width H):
  Stronger φ δ H.totalDegree (idx H) 12:=by
 intro a w l i h
 by_cases hm:Plane.Multiplicity φ δ 2
 · exact stronger_of_multiple hp hφ hn hd ht hm
 have hw:=support_of_not_multiplicity hp hn hd hm
 rw[hg] at hw
 intro _ hc _ hu hr hh hb
 rw[mul_assoc] at hc
 unfold Guarded at hb
 push Not at hb
 obtain⟨f,hf,he,hk,j,hj⟩:=hb
 have hz:δ (f.coeff j)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 have hx:Transcendental (base φ 2) (f.coeff j):=fun ha=>
  hj (constant_of_fixed hp hφ hn hd ht (ribbon_total hφ hh hf hr j) (copies_pos hf)
   (show H.totalDegree*a<2130706433 by omega) ha hz)
 refine⟨f,hf,hk,j,hx,?_⟩
 by_cases ha:Plane.axis φ 2∈IntermediateField.adjoin (base φ 2) {f.coeff j}
 · obtain⟨D,hD,hDz⟩:=has_flow hd hn
   obtain⟨r,hr,h₀,h₁,h₂⟩:=Ratio18.motion hp hφ hn ht hg hq hD (hDz _ hz) hx
    (jet_ribbon hφ hh hf hr j) (by omega) ha (Ratio18.order hp hφ hn hg ht _)
   exact False.elim (Ratio18.obstruction hp (by intro e;simp[e] at hg) hq hw hr h₀ h₁ h₂)
 refine⟨(fun j:Fin 2=>if j=0 then Plane.axis φ 2 else 1),linearIndependent_fin2.mpr ?_⟩
 simp only[one_ne_zero,↓reduceIte]
 refine⟨one_ne_zero,fun b hb=>ha ?_⟩
 rw[←hb,Algebra.smul_def,mul_one]
 exact b.property
end Aster71.Swell.Angular18
end
