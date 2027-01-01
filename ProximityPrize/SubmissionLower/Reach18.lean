import Mathlib.Algebra.Polynomial.Expand
import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.Thin18
import Mathlib.Algebra.Polynomial.OfFn
import ProximityPrize.SubmissionLower.JetFacet
import ProximityPrize.SubmissionLower.EntryOrbit
import ProximityPrize.SubmissionLower.Bentcrop6_15
import ProximityPrize.SubmissionLower.LegacyPart122
import ProximityPrize.SubmissionLower.Tier18
import ProximityPrize.SubmissionLower.Trace18
import ProximityPrize.SubmissionLower.LegacyPart135
import ProximityPrize.SubmissionLower.Coupon18
import ProximityPrize.SubmissionLower.Sides18
import ProximityPrize.SubmissionLower.AffineQuick
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace Aster71.Plane
open Polynomial
variable{E:Type} [Field E]
local notation "p₁₈" => (2130706433 : ℕ)
/-- Combine the two equations after the substitution T ↦ T^2130706433. -/
def elim18(σ:E →+* E)(A B:Polynomial E)(a b c d:E):Polynomial E:=
 expand E p₁₈ (A.map σ)*(C b*A-C a*B)+expand E p₁₈ (B.map σ)*(C d*A-C c*B)
/-- When the second factor has degree below p, each coefficient of its product
with F(T^p) comes from a single pair of terms. -/
private theorem ndm4{p n i:ℕ}(F:Polynomial E){G:Polynomial E}
  (hg:G.natDegree<p)(hi:i<p):
  (expand E p F*G).coeff (p*n+i)=F.coeff n*G.coeff i:=by
 have hp:0<p:=(Nat.zero_le i).trans_lt hi
 rw[coeff_mul,Finset.sum_eq_single (p*n,i)]
 · exact congrArg (· * G.coeff i) (coeff_expand_mul' hp F n)
 · rintro ⟨r,s⟩ hmem hne
   have he:r+s=p*n+i:=Finset.mem_antidiagonal.mp hmem
   change (expand E p F).coeff r*G.coeff s=0
   by_cases hs:s<p
   · by_cases hr:p∣r
     · obtain⟨u,rfl⟩:=hr
       have hsi:s=i:=by
        have h:(p*u+s)%p=(p*n+i)%p:=congrArg (· % p) he
        rwa[Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hi] at h
       rw[hsi] at he
       exact(hne (Prod.ext (Nat.add_right_cancel he) hsi)).elim
     rw[coeff_expand hp,ite_eq_right hr,zero_mul]
   rw[coeff_eq_zero_of_natDegree_lt (hg.trans_le (le_of_not_gt hs)),mul_zero]
 · exact fun h=>(h (Finset.mem_antidiagonal.mpr rfl)).elim
/-- The normalized coefficients force a nonzero eliminant, of bounded degree. -/
theorem nm5i(σ:E →+* E){A B:Polynomial E}{a b c d:E}{n:ℕ}
  (hn:n<p₁₈)(hA:A.natDegree≤n)(hB:B.natDegree≤n)
  (hi:∃i,A.coeff i=1∧B.coeff i=0)
  (hAn:A.coeff n=0)(hBn:B.coeff n=1)(hdet:a*d-b*c≠0):
  elim18 σ A B a b c d≠0∧(elim18 σ A B a b c d).natDegree≤(p₁₈+1)*n:=by
 have hdeg (u v:E):(C u*A-C v*B).natDegree≤n:=
  (natDegree_sub_le ..).trans
   (max_le ((natDegree_C_mul_le ..).trans hA) ((natDegree_C_mul_le ..).trans hB))
 constructor
 · intro he
   have hcoeff (j:ℕ) (hj:j<p₁₈):d*A.coeff j-c*B.coeff j=0:=by
    have eq:=congrArg (fun P:Polynomial E=>P.coeff (p₁₈*n+j)) he
    change (elim18 σ A B a b c d).coeff (p₁₈*n+j)=(0:Polynomial E).coeff (p₁₈*n+j) at eq
    rw[elim18,coeff_add,ndm4 _ ((hdeg b a).trans_lt hn) hj,
     ndm4 _ ((hdeg d c).trans_lt hn) hj,coeff_map,coeff_map,hAn,hBn,
     map_zero,map_one,zero_mul,zero_add,one_mul,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_zero] at eq
    exact eq
   obtain⟨i,hAi,hBi⟩:=hi
   have hi':i<p₁₈:=(le_natDegree_of_ne_zero (hAi.trans_ne one_ne_zero)).trans_lt (hA.trans_lt hn)
   have hd:d=0:=by simpa only[hAi,hBi,mul_one,mul_zero,sub_zero] using hcoeff i hi'
   have hc:c=0:=by simpa only[hAn,hBn,mul_zero,mul_one,zero_sub,neg_eq_zero] using hcoeff n hn
   exact hdet (by rw[hc,hd,mul_zero,mul_zero,sub_zero])
 · have hex (F:Polynomial E) (hF:F.natDegree≤n):
     (expand E p₁₈ (F.map σ)).natDegree≤p₁₈*n:=by
    rw[natDegree_expand,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (natDegree_map_le.trans hF)
   rw[elim18,Nat.add_mul,Nat.one_mul]
   exact natDegree_add_le_of_degree_le
    (natDegree_mul_le_of_le (hex A hA) (hdeg b a))
    (natDegree_mul_le_of_le (hex B hB) (hdeg d c))
theorem nm5j(σ:E →+* E)(A B:Polynomial E)(a b c d «Z»:E):
  (elim18 σ A B a b c d).eval «Z» =
   (A.map σ).eval («Z»^p₁₈)*(b*A.eval «Z»-a*B.eval «Z») +
   (B.map σ).eval («Z»^p₁₈)*(d*A.eval «Z»-c*B.eval «Z»):=by
 simp only[elim18,eval_add,eval_mul,expand_eval,eval_sub,eval_C]
end Aster71.Plane
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Plane
open Gauge Polynomial
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {v:Scale Φ}{μ:ℚ}{f:Polynomial Φ}
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{u:Fin 4→E}
local notation "ι" => algebraMap E Φ
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
/-- Two identities for the eliminant allow the same estimate in either affine chart. -/
private theorem nm5l{a b c d U V P Q x y W:Φ}{s:ℚ}
  (ha:Holds v a 0)(hb:Holds v b 0)(hc:Holds v c 0)(hd:Holds v d 0)
  (hU:Holds v U 0)(hV:Holds v V 0)(hP:Holds v P 0)(hQ:Holds v Q 0)
  (hx:x≠0)(hy:y≠0)(hxy:v.val y=v.val x)
  (hm:y*(c*x+d)=a*x+b)
  (hF:Holds v (U*x+V) s)(hG:Holds v (P*y+Q) s)
  (hw:W=P*(b*U-a*V)+Q*(d*U-c*V))(hn:W≠0)(hv:v.val W=0):
  s≤ min (v.val x) 0:=by
 let r:=min (v.val x) 0
 have hxr:Holds v x r:=(Holds.self _ _).mono (min_le_left _ _)
 have hyr:Holds v y r:=fun _=>hxy.symm ▸ min_le_left _ _
 have hlin {e g:Φ} (he:Holds v e 0) (hg:Holds v g 0):Holds v (e*x+g) r:=
  ((he.mul hxr).mono (zero_add r).ge).add (hg.mono (min_le_right _ _))
 have hlin' {e g:Φ} (he:Holds v e 0) (hg:Holds v g 0):Holds v (e*P+g*Q) 0:=by
  simpa only[zero_add] using (he.mul hP).add (hg.mul hQ)
 rcases le_total 0 (v.val x) with h | h
 · have he:W=U*(c*x+d)*(P*y+Q)-(a*P+c*Q)*(U*x+V):=by
    rw[hw]
    linear_combination -U*P*hm
   have hW:Holds v W (r+s):=by
    rw[he]
    apply Holds.sub
    · simpa only[zero_add] using (hU.mul (hlin hc hd)).mul hG
    exact((hlin' ha hc).mul hF).mono (add_le_add_left (min_le_right _ _) _)
   have ht:=hW hn
   rw[hv,show r=0 from min_eq_right h,zero_add] at ht
   rwa[min_eq_right h]
 have he:W*x*y=(b*P+d*Q)*y*(U*x+V)-V*(a*x+b)*(P*y+Q):=by
  rw[hw]
  linear_combination -V*Q*hm
 have hW:Holds v (W*x*y) (r+s):=by
  rw[he]
  simpa only[zero_add] using
   (((hlin' hb hd).mul hyr).mul hF).sub ((hV.mul (hlin ha hb)).mul hG)
 have ht:=hW (mul_ne_zero (mul_ne_zero hn hx) hy)
 rw[v.times _ _ (mul_ne_zero hn hx) hy,v.times _ _ hn hx,hv,hxy,zero_add,
  show r=v.val x from min_eq_left h] at ht
 rw[min_eq_left h]
 exact le_of_add_le_add_left ht
/-- A label where the eliminant is nonzero cannot give positive lift. -/
theorem nm5k
  (hv:Gauge.Local v φ.toRingHom u)(σ:E ≃+* E)(θ:Φ ≃+* Φ)
  (hθ:∀c:E,θ (ι c)=ι (σ c))(hs:∀x,v.val (θ x)=v.val x)
  («Z» : E) (hz : σ «Z» = «Z»^2130706433) (hμ : 0 < μ) (hmon : f.Monic)
  (A B:Polynomial E)(x:Φ)(hx:x≠0)
  (hf:∀i,f.coeff i=ι (A.coeff i)*x+ι (B.coeff i))
  (hi:∃i,f.coeff i=x)(a b c d:E)
  (hm:θ x*(ι c*x+ι d)=ι a*x+ι b)
  (hne : (elim18 σ.toRingHom A B a b c d).eval «Z» ≠ 0) :
  Gauge.lift v μ (ι «Z») f ≤ 0 := by
 have hbase:min (v.val x) 0≤ score v 0 f:=by
  refine le_score hmon.ne_zero fun i=> ?_
  rw[zero_mul,sub_zero,hf]
  exact(((hv.constant _).mul (Holds.self v x)).mono (by rw[zero_add];exact min_le_left _ _)).add
   ((hv.constant _).mono (min_le_right _ _))
 have hrep:f=A.map ι*C x+B.map ι:=by
  ext i
  rw[coeff_add,coeff_mul_C,coeff_map,coeff_map,hf]
 have heval : f.eval (ι «Z») = ι (A.eval «Z»)*x + ι (B.eval «Z») := by
  rw[hrep,eval_add,eval_mul,eval_C,eval_map_apply,eval_map_apply]
 let s := score v μ (taylor (ι «Z») f)
 have hF : Holds v (ι (A.eval «Z»)*x + ι (B.eval «Z»)) s := by
  have h := v.coeff μ (taylor (ι «Z») f) 0
  rw[taylor_coeff_zero,heval,Nat.cast_zero,mul_zero,sub_zero] at h
  exact h
 have hG : Holds v (ι (σ (A.eval «Z»))*θ x + ι (σ (B.eval «Z»))) s := by
  rw[←hθ,←hθ,←map_mul,←map_add]
  intro h
  rw[hs]
  exact hF ((map_ne_zero_iff _ θ.injective).mp h)
 have hmap (R : Polynomial E) : (R.map σ.toRingHom).eval («Z»^2130706433) = σ (R.eval «Z») := by
  rw [← show σ.toRingHom «Z» = «Z»^2130706433 from hz,eval_map_apply]
  rfl
 let W := (elim18 σ.toRingHom A B a b c d).eval «Z»
 have hw:ι W =
   ι (σ (A.eval «Z»))*(ι b*ι (A.eval «Z»)-ι a*ι (B.eval «Z»)) +
   ι (σ (B.eval «Z»))*(ι d*ι (A.eval «Z»)-ι c*ι (B.eval «Z»)) := by
  simp only[W,nm5j,hmap,map_add,map_mul,map_sub]
 have hbound:s≤ min (v.val x) 0:=
  nm5l (hv.constant a) (hv.constant b) (hv.constant c) (hv.constant d)
   (hv.constant _) (hv.constant _) (hv.constant _) (hv.constant _) hx
   ((map_ne_zero_iff _ θ.injective).mpr hx) (hs x) hm hF hG hw
   ((map_ne_zero_iff _ (ι).injective).mpr hne) (hv.scalar hne)
 exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound.trans hbase)) hμ.le
end Aster71.Plane
end
end
section
/-! Transport a differential equation through a coefficient automorphism preserving its law. -/
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Plane
open MvPolynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
/-- Two fraction presentations with the same kernel give a field isomorphism. -/
private theorem nnr9{R F:Type} [CommRing R][Field F]
  {f g:R →+* F}(hf:Fractions f)(hg:Fractions g)
  (hk:∀a,f a=0↔g a=0):
  ∃θ:F ≃+* F, ∀a,θ (f a)=g a:=by
 choose a b hb ha using hf
 have hb' (x:F):g (b x)≠0:=fun h=>hb x ((hk _).mpr h)
 let T (x:F):=g (a x)/g (b x)
 have eval (x:F):T x*g (b x)=g (a x):=div_mul_cancel₀ _ (hb' x)
 have spec (x:F) (p q:R) (he:f p=x*f q):T x*g q=g p:=by
  have h₀:f (p*b x-a x*q)=0:=by
   rw[map_sub,map_mul,map_mul,he,ha]
   ring
  have h:=(hk _).mp h₀
  rw[map_sub,map_mul,map_mul,sub_eq_zero] at h
  apply mul_right_cancel₀ (hb' x)
  rw[h,mul_right_comm (T x),eval]
 have him (p:R):T (f p)=g p:=by
  simpa only[map_one,mul_one] using spec (f p) p 1 (by simp)
 have hprod (x y:F):g (b x*b y)≠0:=by
  rw[map_mul]
  exact mul_ne_zero (hb' x) (hb' y)
 let t:F →+* F:={
  toFun:=T
  map_zero':=by simpa only[map_zero] using him 0
  map_one':=by simpa only[map_one] using him 1
  map_add':=by
   intro x y
   apply mul_right_cancel₀ (hprod x y)
   rw[spec (x+y) (a x*b y+a y*b x) (b x*b y) (by
    simp only[map_add,map_mul,ha];ring)]
   simp only[map_add,map_mul,←eval]
   ring
  map_mul':=by
   intro x y
   apply mul_right_cancel₀ (hprod x y)
   rw[spec (x*y) (a x*a y) (b x*b y) (by
    simp only[map_mul,ha];ring)]
   simp only[map_mul,←eval]
   ring }
 have hsur:Function.Surjective t:=by
  intro x
  obtain⟨p,q,hq,he⟩:=hg x
  refine⟨f p/f q,?_⟩
  rw[map_div₀]
  change T (f p)/T (f q)=x
  rw[him,him,he,mul_div_cancel_right₀ _ hq]
 exact⟨RingEquiv.ofBijective t ⟨t.injective,hsur⟩,him⟩
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {σ:E ≃+* E}{θ:Φ ≃+* Φ}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
theorem njz1(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (σ:E ≃+* E)(hs:Associated (MvPolynomial.map σ.toRingHom H) H):
  ∃θ:Φ ≃+* Φ, ∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P):=by
 let τ:=MvPolynomial.mapEquiv Coord σ
 refine nnr9 (g:=φ.toRingHom.comp τ.toRingHom) hφ ?_ ?_
 · intro x
   obtain⟨p,q,hq,he⟩:=hφ x
   refine⟨τ.symm p,τ.symm q,?_,?_⟩
   · change φ (τ (τ.symm q))≠0
     rw[τ.apply_symm_apply]
     exact hq
   change φ (τ (τ.symm p))=x*φ (τ (τ.symm q))
   rw[τ.apply_symm_apply,τ.apply_symm_apply]
   exact he
 intro P
 change φ P=0↔φ (MvPolynomial.map σ.toRingHom P)=0
 rw[hp,hp]
 exact(map_dvd_iff (a:=H) (b:=P) τ).symm.trans hs.dvd_iff_dvd_left
private theorem ndl1(hc:∀e,d₀ (σ e)=σ (d₀ e))(P:MvPolynomial Coord E):
  dr d₀ 1 (after 3) (MvPolynomial.map σ.toRingHom P) =
   MvPolynomial.map σ.toRingHom (dr d₀ 1 (after 3) P):=by
 have ha (i:Coord):
   MvPolynomial.map σ.toRingHom (after 3 i:MvPolynomial Coord E)=after 3 i:=by
  unfold after
  split<;>simp
 have hd:Aster71.shift d₀ (MvPolynomial.map σ.toRingHom P) =
   MvPolynomial.map σ.toRingHom (Aster71.shift d₀ P):=by
  ext i
  rw[shift_coeff,coeff_map,coeff_map,shift_coeff]
  exact hc _
 simp only[dr_apply,map_add,map_mul,map_one,map_sum,pderiv_map,ha,hd]
/-- The unit relating the two equations rescales the derivation.
Leibniz terms involving its derivative vanish on the hypersurface. -/
private theorem njz3(hp:Banner.principal φ H)
  (hs:Associated (MvPolynomial.map σ.toRingHom H) H)
  (hθ:∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P))
  (hd:Deck.Follows φ H d₀ δ)(hc:∀e,d₀ (σ e)=σ (d₀ e)):
  ∃c:Φ, ∀P,δ (θ (φ P))=θ (δ (φ P))*c:=by
 have hh:φ (MvPolynomial.map σ.toRingHom H)=0:=by
  rw[←hθ,(hp H).mpr (dvd_refl _),map_zero]
 obtain⟨u,hu⟩:=hs
 let c:=φ (u:MvPolynomial Coord E)
 have hscale (D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)):
   φ (D H)=φ (D (MvPolynomial.map σ.toRingHom H))*c:=by
  conv_lhs=>rw[←hu,D.leibniz,smul_eq_mul,smul_eq_mul]
  rw[map_add,map_mul,map_mul,hh,zero_mul,zero_add,mul_comm]
 have hp':=hscale ((pderiv (R:=E) 3).restrictScalars ℤ)
 change φ (pderiv 3 H)=φ (pderiv 3 (MvPolynomial.map σ.toRingHom H))*c at hp'
 rw[pderiv_map] at hp'
 have hd':=hscale (dr d₀ 1 (after 3))
 rw[ndl1 hc] at hd'
 refine⟨c,fun P=> ?_⟩
 rw[hθ,hd,hd,hθ]
 simp only[Deck.shift,Implicit.delta_formula,map_sub,map_mul,ndl1 hc,pderiv_map,hp',hd']
 ring
theorem njz2(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hs:Associated (MvPolynomial.map σ.toRingHom H) H)
  (hθ:∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P))
  (hd:Deck.Follows φ H d₀ δ)(hc:∀e,d₀ (σ e)=σ (d₀ e)):
  ∀z,δ z=0→δ (θ z)=0:=by
 obtain⟨c,hc'⟩:=njz3 hp hs hθ hd hc
 intro z hz
 obtain⟨a,b,hb,he⟩:=hφ z
 change φ a=z*φ b at he
 change φ b≠0 at hb
 have hD:=congrArg δ he
 rw[δ.leibniz,smul_eq_mul,smul_eq_mul,hz,mul_zero,add_zero] at hD
 have hT:=congrArg δ (congrArg θ he)
 rw[map_mul θ,δ.leibniz,smul_eq_mul,smul_eq_mul,hc',hc',hD,map_mul] at hT
 apply mul_left_cancel₀ ((map_ne_zero_iff θ θ.injective).mpr hb)
 rw[mul_zero]
 linear_combination -hT
end Aster71.Plane
end
end
section
/-! A coefficient automorphism fixing a sample preserves its local order. -/
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Plane
open MvPolynomial Koala73.Geometry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}{v:Gauge.Scale Φ}
 {σ:E ≃+* E}{θ:Φ ≃+* Φ}
/-- Both ideals defining proximity are invariant. For the sample ideal it suffices
to check ordinary evaluation and then take powers. -/
private theorem net0
  (hθ:∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P))
  (hu:∀i,σ (u i)=u i)(P:MvPolynomial Coord E)(n:ℕ):
  Near φ.toRingHom u n (MvPolynomial.map σ.toRingHom P)↔Near φ.toRingHom u n P:=by
 let T:=MvPolynomial.map (σ:=Coord) σ.toRingHom
 have hT:Function.Bijective T:=(MvPolynomial.mapEquiv Coord σ).bijective
 have hk:Ideal.comap T (RingHom.ker φ.toRingHom)=RingHom.ker φ.toRingHom:=by
  ext Q
  rw[Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
  change φ (MvPolynomial.map σ.toRingHom Q)=0↔φ Q=0
  rw[←hθ,map_eq_zero_iff θ θ.injective]
 have ht:Ideal.comap T (thick u 1)=thick u 1:=by
  ext Q
  have he:=MvPolynomial.map_eval σ.toRingHom u Q
  rw[show σ.toRingHom ∘ u=u from funext hu] at he
  rw[Ideal.mem_comap,thick_one,thick_one,aeval_eq_eval]
  change MvPolynomial.eval u (MvPolynomial.map σ.toRingHom Q)=0↔_
  rw[←he,map_eq_zero_iff σ.toRingHom σ.injective]
 have hk':=Ideal.map_comap_of_surjective T hT.2 (RingHom.ker φ.toRingHom)
 have ht':=Ideal.map_comap_of_surjective T hT.2 (thick u 1)
 rw[hk] at hk'
 rw[ht] at ht'
 have hn:Ideal.map T (thick u n)=thick u n:=by
  rw[thick_eq_pow u n,Ideal.map_pow,ht']
 have he:=Ideal.comap_map_of_bijective T hT (I:=RingHom.ker φ.toRingHom⊔thick u n)
 rw[Ideal.map_sup,hk',hn] at he
 change P∈Ideal.comap T (RingHom.ker φ.toRingHom⊔thick u n)↔_
 rw[he,Near]
theorem njz4(hφ:Fractions φ.toRingHom)
  (hθ:∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P))
  (hv:Gauge.Local v φ.toRingHom u)(hu:∀i,σ (u i)=u i):
  ∀x,v.val (θ x)=v.val x:=by
 have hpoly (P:MvPolynomial Coord E):v.val (θ (φ P))=v.val (φ P):=by
  by_cases hp:φ P=0
  · rw[hp,map_zero]
  have hq:φ (MvPolynomial.map σ.toRingHom P)≠0:=by
   rw[←hθ]
   exact(map_ne_zero_iff θ θ.injective).mpr hp
  obtain⟨m,hm,hm'⟩:=hv.order (P:=P) hp
  obtain⟨n,hn,hn'⟩:=hv.order (P:=MvPolynomial.map σ.toRingHom P) hq
  rw[hθ]
  exact le_antisymm
   (hn.le.trans (hv.iff_near.mpr ((net0 hθ hu P n).mp hn') hp))
   (hm.le.trans (hv.iff_near.mpr ((net0 hθ hu P m).mpr hm') hq))
 intro x
 by_cases hx:x=0
 · rw[hx,map_zero]
 obtain⟨P,Q,hQ,he⟩:=hφ x
 change φ P=x*φ Q at he
 change φ Q≠0 at hQ
 have hp:=hpoly P
 rw[he,map_mul,v.times _ _ ((map_ne_zero_iff θ θ.injective).mpr hx)
  ((map_ne_zero_iff θ θ.injective).mpr hQ),hpoly Q,v.times _ _ hx hQ] at hp
 exact add_right_cancel hp
end Aster71.Plane
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Plane
open Pool Polynomial
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ]{δ:Derivation ℤ Φ Φ}
 {h f:Polynomial Φ}{k:ℕ}
theorem ng3T(hf:f∈parts h):f.natDegree≤h.natDegree:=
 (Nat.le_mul_of_pos_left _ (copies_pos hf)).trans (size_le hf)
/-- One product excludes all bad labels. The multiplicity of each selected
factor pays for at least k+1 times its degree. -/
theorem ng3S(hh:h≠0)(R:Polynomial Φ→E→ Prop)
  (hall:∀f∈parts h,coeffDer δ f=0→k<copies h f →
   ∃W:Polynomial E,W≠0∧W.natDegree≤(2130706433+1)*f.natDegree ∧
    ∀z:E,W.eval z≠0→R f z):
  ∃W:Polynomial E,W≠0∧W.natDegree*(k+1)≤(2130706433+1)*h.natDegree ∧
   ∀z:E,W.eval z≠0→ ∀f∈parts h,coeffDer δ f=0→k<copies h f→R f z:=by
 have hchoice (f:Polynomial Φ):
   ∃W:Polynomial E,W≠0 ∧
    W.natDegree*(k+1)≤(2130706433+1)*(copies h f*f.natDegree) ∧
    (f∈parts h→coeffDer δ f=0→k<copies h f →
     ∀z:E,W.eval z≠0→R f z):=by
  by_cases hs:f∈parts h∧coeffDer δ f=0∧k<copies h f
  · obtain⟨hf,hδ,hk⟩:=hs
    obtain⟨W,hn,hd,hw⟩:=hall f hf hδ hk
    refine⟨W,hn,?_,fun _ _ _=>hw⟩
    refine(Nat.mul_le_mul_right (k+1) hd).trans ?_
    rw[Nat.mul_assoc,Nat.mul_comm f.natDegree]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
  exact⟨1,one_ne_zero,by simp,fun hf hδ hk=>(hs ⟨hf,hδ,hk⟩).elim⟩
 choose W hn hd hw using hchoice
 refine⟨∏f∈parts h,W f,Finset.prod_ne_zero_iff.mpr (fun f _=>hn f),?_,?_⟩
 · rw[natDegree_prod _ _ (fun f _=>hn f),Finset.sum_mul,←budget h,Finset.mul_sum]
   exact Finset.sum_le_sum fun f _=>hd f
 intro z hz f hf hδ hk
 rw[eval_prod] at hz
 exact hw f hf hδ hk z (Finset.prod_ne_zero_iff.mp hz f hf)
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
open Module
variable{t a k l w:ℕ}{w₁:Coord→ℕ}{f h:Polynomial Φ}
local notation "K₂" => base φ 2
local notation "ι" => algebraMap E Φ
variable{σ:E ≃+* E}{θ:Φ ≃+* Φ}{u:Coord→E}{v:Scale Φ}{μ:ℚ}
structure Twist(φ:MvPolynomial Coord E →ₐ[E] Φ) (δ:Derivation ℤ Φ Φ)
  (σ:E ≃+* E)(θ:Φ ≃+* Φ):Prop where
 mapped:∀P,θ (φ P)=φ (MvPolynomial.map σ.toRingHom P)
 fixed:∀z,δ z=0→δ (θ z)=0
theorem Twist.scalar(T:Twist φ δ σ θ)(a:E):θ (ι a)=ι (σ a):=by
 rw[←φ.commutes]
 change θ (φ (C a))=_
 rw[T.mapped,map_C]
 exact φ.commutes _
theorem Twist.ribbon(T:Twist φ δ σ θ)(hr:Ribbon φ w₁ x m t):
  Ribbon φ w₁ (θ x) m t:=by
 obtain⟨r,hr⟩:=hr
 refine⟨r,fun j=> ?_⟩
 obtain⟨d,hd,h⟩:=hr j
 refine⟨θ d,(map_ne_zero_iff θ θ.injective).mpr hd,fun i hi=> ?_⟩
 obtain⟨P,ha,hb,he⟩:=h i hi
 exact⟨_,ha.mapped σ.toRingHom,hb.mapped σ.toRingHom,by rw[←T.mapped,he,map_mul,map_pow]⟩
theorem Twist.narrow(T:Twist φ δ σ θ)(hx:Narrow φ δ m a t x):
  Narrow φ δ m a t (θ x):=
 ⟨T.fixed _ hx.fixed,T.ribbon hx.total,T.ribbon hx.width⟩
theorem twist_nonconstant(T:Twist φ δ σ θ)(ht:Transcendental E x)(e:E):
  θ x≠ι e:=by
 intro he
 have hx:x=ι (σ.symm e):=θ.injective (by rw[T.scalar,σ.apply_symm_apply,he])
 apply ht
 rw[hx]
 exact isIntegral_algebraMap.isAlgebraic
theorem twist_mobius[CharP Φ 2130706433](F:Frame φ H d₀ δ m a t)
  (T:Twist φ δ σ θ)(hx:Narrow φ δ m a t x)(ht:Transcendental K₂ x):
  ∃a b c d:E,θ x*(ι c*x+ι d)=ι a*x+ι b∧a*d-b*c≠0:=by
 have ht':=ht.restrictScalars (algebraMap E K₂).injective
 have hc:=twist_nonconstant T ht'
 have hy:=T.narrow hx
 rcases F.either hx ht hy with hv|⟨e,he⟩
 case inr=>exact(hc e he).elim
 obtain⟨a,b,c,d,he,hne⟩:=mobius ht' (F.rational hx ht hy) hv
 refine⟨a,b,c,d,he,fun h=> ?_⟩
 have he':ι a*ι d=ι b*ι c:=by rw[←map_mul,←map_mul,sub_eq_zero.mp h]
 by_cases hz:c=0
 · subst c
   rw[map_zero,zero_mul,zero_add] at he hne
   rw[map_zero,mul_zero] at he'
   rw[(mul_eq_zero.mp he').resolve_right hne,zero_mul,zero_add] at he
   exact hc (b/d) (by rw[map_div₀,eq_div_iff hne];exact he)
 have hz':=(map_ne_zero_iff ι (algebraMap E Φ).injective).mpr hz
 apply hc (a/c)
 rw[map_div₀,eq_div_iff hz']
 apply mul_right_cancel₀ hne
 linear_combination ι c*he-he'
theorem affine_unique{a b c d:E}(ht:Transcendental E x)
  (h:ι a*x+ι b=ι c*x+ι d):a=c∧b=d:=by
 have he:a=c:=by
  by_contra hn
  have hh:ι (a-c)≠0:=(map_ne_zero_iff ι (algebraMap E Φ).injective).mpr (sub_ne_zero.mpr hn)
  have hs:x=ι ((d-b)/(a-c)):=by
   rw[map_div₀,eq_div_iff hh,map_sub,map_sub]
   linear_combination h
  apply ht
  rw[hs]
  exact isIntegral_algebraMap.isAlgebraic
 rw[he] at h
 exact⟨he,(algebraMap E Φ).injective (add_left_cancel h)⟩
theorem nf9E(ht:Transcendental E x)(hmon:f.Monic)
  (hi:∃i,f.coeff i=x)(hf:∀i,∃a b:E,f.coeff i=ι a*x+ι b):
  ∃A B:Polynomial E,A.natDegree≤f.natDegree∧B.natDegree≤f.natDegree ∧
    (∃i,A.coeff i=1∧B.coeff i=0)∧A.coeff f.natDegree=0 ∧
    B.coeff f.natDegree=1∧ ∀i,f.coeff i=ι (A.coeff i)*x+ι (B.coeff i):=by
 choose a b h using hf
 let n:=f.natDegree+1
 let A:=Polynomial.ofFn n (fun i=>a i)
 let B:=Polynomial.ofFn n (fun i=>b i)
 have eq (i:ℕ):f.coeff i=ι (A.coeff i)*x+ι (B.coeff i):=by
  unfold A B
  by_cases hn:i<n
  · rw[Polynomial.ofFn_coeff_eq_val_of_lt _ hn,Polynomial.ofFn_coeff_eq_val_of_lt _ hn]
    exact h i
  rw[Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hn),
   Polynomial.ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hn),map_zero,zero_mul,zero_add]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (le_of_not_gt hn)
 obtain⟨i,hi⟩:=hi
 have hm:=affine_unique (a:=A.coeff f.natDegree) (b:=B.coeff f.natDegree) (c:=0) (d:=1)
  ht (by rw[←eq,map_zero,map_one,zero_mul,zero_add];exact hmon)
 have hn:1≤n:=by unfold n;omega
 refine⟨A,B,Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt hn _),
  Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt hn _),⟨i,affine_unique ht ?_⟩,hm.1,hm.2,eq⟩
 rw[←eq,hi,map_one,one_mul,map_zero,add_zero]
variable[CharP Φ 2130706433]
def Protect(φ:MvPolynomial Coord E →ₐ[E] Φ)(σ:E ≃+* E)
  (f:Polynomial Φ)(z:E):Prop:=
 σ z=z^2130706433→ ∀v:Scale Φ, ∀u:Coord→E,Gauge.Local v φ.toRingHom u →
  (∀i,σ (u i)=u i)→ ∀μ:ℚ,0<μ→f.eval (ι z)≠0→lift v μ (ι z) f≤0
theorem Twist.protect(T:Twist φ δ σ θ)
  (F:Frame φ H d₀ δ (copies h f) a t)(hh:h≠0)
  (hr:h∈Banner.roof φ l a w (t+1))(hf:f∈parts h)
  (he:coeffDer δ f=0)(hn:h.natDegree<2130706433):
  ∃W:Polynomial E,W≠0∧W.natDegree≤(2130706433+1)*f.natDegree ∧
   ∀z:E,W.eval z≠0→ Protect φ σ f z:=by
 have fx (i:ℕ):δ (f.coeff i)=0:=by
  rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 have hx (i:ℕ):Narrow φ δ (copies h f) a t (f.coeff i):=
  narrow_of_cloud F.hφ hh hf hr (cloud_coeff E f i) (fx i)
 by_cases hc:∀i,IsAlgebraic K₂ (f.coeff i)
 · refine⟨1,one_ne_zero,by simp,fun z _ _ v u hv _ μ hμ hz=> ?_⟩
   exact hv.no_gain isIntegral_algebraMap.isAlgebraic hμ (good hh hf).2.1.ne_zero hz
    (fun i=>constant_of_fixed F.hp F.hφ F.hn F.hd F.hv (hx i).total F.hm F.ht (hc i) (fx i))
 obtain⟨i,hi⟩:=not_forall.mp hc
 have ht:Transcendental K₂ (f.coeff i):=hi
 have ht':=ht.restrictScalars (algebraMap E K₂).injective
 have hmon:=(good hh hf).2.1
 obtain⟨A,B,hA,hB,hAB,hAn,hBn,hff⟩:=nf9E ht' hmon ⟨i,rfl⟩
  (fun j=>F.line (hx i) ht (hx j) (narrow_of_cloud F.hφ hh hf hr
   (add_mem (cloud_coeff E f i) (cloud_coeff E f j)) (by rw[map_add,fx,fx,add_zero])))
 obtain⟨a,b,c,d,hm,hd⟩:=twist_mobius F T (hx i) ht
 have he:=nm5i σ.toRingHom ((ng3T hf).trans_lt hn) hA hB hAB hAn hBn hd
 refine⟨_,he.1,he.2,fun z hw hz v u hv hu μ hμ _=> ?_⟩
 exact nm5k hv σ θ T.scalar (njz4 F.hφ T.mapped hv hu) z hz hμ hmon
  A B _ ht'.ne_zero hff ⟨i,rfl⟩ a b c d hm hw
theorem Twist.guard(T:Twist φ δ σ θ)
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)(hdg:3≤H.degreeOf 3)
  (hv:H.totalDegree<2130706433)(ht:H.totalDegree*a<2130706433)(ha:0<a)
  (hc:100*H.totalDegree*a*a<2130706433*(k+1)*(k+1))
  (hu:Banner.width H*t<12*(k+1))(hh:h≠0)
  (hr:h∈Banner.roof φ l a w (t+1))(hl:l<2130706433):
  ∃W:Polynomial E,W≠0∧W.natDegree*(k+1)≤(2130706433+1)*h.natDegree ∧
   ∀z:E,W.eval z≠0→ ∀f∈parts h,coeffDer δ f=0→k<copies h f→ Protect φ σ f z:=by
 refine ng3S hh (Protect φ σ) fun f hf he hk=>T.protect (d₀:=d₀) (H:=H)
  ⟨hp,hφ,hn,hd,hdg,hv,ht,copies_pos hf,ha,?_,?_⟩ hh hr hf he ?_
 · exact hc.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hk)
 · exact hu.trans_le (Nat.mul_le_mul_left _ hk)
 exact(Banner.mem_palette.mp hr).1.trans_lt hl
end Gate18
end Aster71.Plane
end
end
section
section FacetToll
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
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
theorem Local.siftedJet(hv:Local v φ.toRingHom u)(hd:Steady v δ)(hc:δ z=0)
  (hz:Holds v z 0)(hz':IsAlgebraic E z)(hμ:0<μ)(hh:h≠0)
  (hu:0≤score v 0 h)(hl:h.natDegree≤l)(he:h.eval z≠0)
  (hm:∀f∈parts h,coeffDer δ f=0→a<copies h f→f.eval z≠0→lift v μ z f≤0)(ha:(a:ℚ)≤τ)(hl':τ≤l)(hs:slanted φ u μ τ z h):
  ∀(x y:ℚ),0≤x→0≤y →
   v.val (collision h l)≤x→v.val (moving δ h l ⌈τ⌉₊)≤y →
   collision h l≠0→moving δ h l ⌈τ⌉₊ ≠ 0 →
   0<a→(a:ℚ)<τ→1≤x/(μ*auctionWidth μ τ a*(τ-a))+y/(τ*τ):=by
 intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
 have ht:=lt_of_le_of_lt (Nat.cast_nonneg _) hlt
 have h₁:=mul_pos (mul_pos hμ (auctionWidth_pos μ ht (by exact_mod_cast ha₀:(0:ℚ)<a))) (sub_pos.mpr hlt)
 have h₂:0<τ*τ:=by positivity
 have h₃:=hv.sloped hz hh hu hs
 by_cases ht':free v μ z h a
 · have hr:=(auctionRetained ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
   exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
 let F:=(parts h).filter (fun f=>0<lift v μ z f)
 have ha':∃f∈F,a<copies h f:=by
  unfold free at ht'
  push Not at ht'
  obtain⟨f,hf,hg,hb⟩:=ht'
  exact⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
 obtain⟨g,hg,hb⟩:=ha'
 obtain⟨f,hf,hmax⟩:=exists_max_image F (copies h) ⟨g,hg⟩
 have hb':=hb.trans_le (hmax g hg)
 obtain⟨hf,hg⟩:=mem_filter.mp hf
 have hfree:free v μ z h (copies h f):=fun j hj pos=>
  hmax j (mem_filter.mpr ⟨hj,pos⟩)
 have hd':coeffDer δ f≠0:=by
  intro hd₀
  have he':f.eval z≠0:=by
   obtain⟨r,hr⟩:=(good hh hf).2.2
   intro he₀
   exact he (by rw[hr,Polynomial.eval_mul,he₀,zero_mul])
  exact hg.not_ge (hm f hf hd₀ hb' he')
 have hm':=(moving_gain_capped (a:=⌈τ⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
 have hcast:τ≤(⌈τ⌉₊:ℚ):=Nat.le_ceil _
 rw[Nat.cast_min] at hm'
 by_cases ht'':(copies h f:ℚ)≤τ
 · rw[min_eq_right (ht''.trans hcast)] at hm'
   have hr:=(auctionRetained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
   have hq:=auction_ratio hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
    (by exact_mod_cast hb'.le:(a:ℚ)≤copies h f) ht''
   have hz₂:(τ*τ-(copies h f:ℚ)*copies h f)/(τ*τ)≤x/(μ*auctionWidth μ τ a*(τ-a)):=by
    rw[div_le_div_iff₀ h₂ h₁]
    exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
   refine le_trans ?_ (add_le_add hz₂ (div_le_div_of_nonneg_right hm' h₂.le))
   rw[←add_div,sub_add_cancel,div_self h₂.ne']
 have hh':=le_of_not_ge ht''
 exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr
  ((mul_le_mul (le_min hcast hh') hh' ht.le (ht.le.trans (le_min hcast hh'))).trans hm'))
end Aster71.Gauge
end
end FacetToll
section FacetDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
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
variable{J:Type}{I₀ I₁ I₂ I₃:Finset J}
 {j₀:J→ Coord→E}{v₀:J→ Scale Φ}{ζ:J→E}
 {A₀ C₀:ℚ}{b₀ u₀ l₀:ℕ}
open Layers
variable{d₀:Derivation ℤ E E}
theorem Setting.siftedJet[CharP Φ 2130706433]
  (hb:Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
  (hf:Fractions φ.toRingHom)(hd:Follows φ H d₀ δ)
  (hi:Function.Injective ζ)(hz:∀z,d₀ (ζ z)=0)
  (ha:∀z∈I₀,Aligned d₀ (j₀ z) 3)(hs:b₀-1≤s)(ht:u₀-3+1≤t)
  (hh:h≠0)(hp:h∈Banner.roof φ l a b n)(hl:l<2130706433)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  {Q₀:Polynomial E}(hq:Q₀≠0)
  (hguard:∀z∈I₀,Q₀.eval (ζ z)≠0→ ∀f∈parts h,coeffDer δ f=0 →
   k<copies h f→f.eval (algebraMap E Φ (ζ z))≠0 →
   lift (v₀ z) μ (algebraMap E Φ (ζ z)) f≤0)
  (hslant:∀z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h):
  (I₀.card:ℚ)≤(Q₀.natDegree:ℚ)+auctionCost l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t):=by
 have hcap:=main_cap hb.scene.standard hp
 have hlen:=(Banner.mem_palette.mp hp).1
 let J₁:=I₀.filter fun z=>Q₀.eval (ζ z)=0
 let I₁:=I₀.filter fun z=>Q₀.eval (ζ z)≠0
 have ht₁:J₁.card≤Q₀.natDegree:=
  Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq hi.injOn (fun z hz=>(mem_filter.mp hz).2)
 have hsplit₁:J₁.card+I₁.card=I₀.card:=
  card_filter_add_card_filter_not (s:=I₀) _
 rw[←hsplit₁,Nat.cast_add]
 refine add_le_add (Nat.cast_le.mpr ht₁) ?_
 let I:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))≠0
 let J₀:=I₁.filter fun z=>h.eval (algebraMap E Φ (ζ z))=0
 have hsI:I⊆I₀:=(filter_subset _ I₁).trans (filter_subset ..)
 have ht₀:J₀.card≤l:=by
  have hg:=(algebraMap E Φ).injective.comp hi
  exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
   (fun z hz=>(mem_filter.mp hz).2)).trans hlen
 have hsplit:J₀.card+I.card=I₁.card:=
  card_filter_add_card_filter_not (s:=I₁) _
 have hg:=hd.growth hb.scene.standard hb.model.law hs ht hcap
 have he:=collision_ne hh (hlen.trans_lt hl) l
 have he':=moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
 have hx:=hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
  (collision_space E hh hlen) he hsI
 have hy:=hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
  (moving_space E hh δ l ⌈τ⌉₊) he' hsI
 rw[charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
 rw[charge_add,charge_mul,charge_mul] at hy
 push_cast at hy
 let L:=collision h l
 let R:=moving δ h l ⌈τ⌉₊
 let x:=fun z=>max 0 ((v₀ z).val L)
 let y:=fun z=>max 0 ((v₀ z).val R)
 have h₁:(∑z∈I,x z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b:=by
  unfold ticket x L
  linarith only[hx]
 have h₂:(∑z∈I,y z)≤2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
   (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t:=by
  unfold ticket y R
  linarith only[hy]
 have h₃:∀z∈I,1≤x z/(μ*auctionWidth μ τ k*(τ-k))+y z/(τ*τ):=by
  intro z hI
  obtain⟨hz₀,hne⟩:=mem_filter.mp hI
  obtain⟨hZ,hgood⟩:=mem_filter.mp hz₀
  have hv:=hb.points z hZ
  have hh₀:=hb.scene.orders z hZ
  rw[thick_one,aeval_eq_eval] at hh₀
  exact hv.siftedJet (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
   (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
   (hguard z hZ hgood) hk.le hτ (hslant z hZ) (x z) (y z)
   (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ hk
 have h₄:=sum_le_sum h₃
 rw[sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
 have hpτ:=lt_of_le_of_lt (Nat.cast_nonneg _) hk
 have hW:=auctionWidth_pos μ hpτ (by exact_mod_cast hk₀:(0:ℚ)<k)
 rw[←hsplit,Nat.cast_add,auctionCost,add_assoc]
 refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
 · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
 exact div_le_div_of_nonneg_right h₂ (by positivity)
end Aster71.Deck
end
end FacetDeck
end
section
/-! A full hypersurface is preserved by a coefficient automorphism fixing enough samples. -/
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {H:MvPolynomial (Fin 4) E}{b u:ℕ}
 {f:Family}{I:Finset K}{J:K→Fin 4→E}
theorem Full.nB3j(h:Full f J H b u I)(g:MidSetup f J)(σ:E ≃+* E)
  (hfix:∀z∈I, ∀i,σ (J z i)=J z i)
  (hn:mid_slice b u b u<(I.card:ℚ)):
  Associated (MvPolynomial.map σ.toRingHom H) H:=by
 have hd:=Factors.mapped_degree σ.toRingHom H
 have hframe:MvPolynomial.map σ.toRingHom H∈flat.frame E b u:=
  flat_mem.mpr ⟨(hd.trans h.degree).le,((Factors.mapped_index σ.toRingHom H).trans h.index).le⟩
 have hv (z:K) (hz:z∈I):eval (J z) (MvPolynomial.map σ.toRingHom H)=0:=by
  have he:=map_eval σ.toRingHom (J z) H
  rw[show σ.toRingHom ∘ J z=J z from funext (hfix z hz),h.vanishes z hz,map_zero] at he
  exact he.symm
 have hdvd:H∣MvPolynomial.map σ.toRingHom H:=by
  by_contra hh
  exact hn.not_ge (h.mid_intersection g hframe hh hv)
 have hne:MvPolynomial.map σ.toRingHom H≠0:=
  (map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.toRingHom.injective)).mpr h.prime.ne_zero
 exact(Factors.equal_degree hdvd hne hd.le).symm
/-- The upper corner (39,19) realizes this bound. -/
theorem nqD6(hb:b≤39)(hl:3≤u)(hu:u≤19):
  mid_slice b u b u≤25048301132732625/4:=by
 have hb':(b:ℚ)≤39:=by exact_mod_cast hb
 have hu':(u:ℚ)≤19:=by exact_mod_cast hu
 have hv:(vRate u:ℚ)≤33:=by
  exact_mod_cast (show vRate u≤33 by unfold vRate;omega)
 have hs:(originRate b u:ℚ)≤1520:=by
  exact_mod_cast (show originRate b u≤1520 by unfold originRate vRate;omega)
 have he:(vRate u:ℚ)=2*(u:ℚ)-5:=by
  rw[vRate,Nat.cast_sub (by omega:5≤2*u)]
  push_cast
  rfl
 have hm:(vRate u:ℚ)*(12*b-11*u)≤8547:=by
  calc
   _≤(vRate u:ℚ)*(12*39-11*u):=by gcongr
   _≤8547:=by
    rw[he]
    have hpos:0≤573-22*(u:ℚ):=by linarith only[hu']
    nlinarith only[mul_nonneg (sub_nonneg.mpr hu') hpos]
 calc
  _=(117879^2/720:ℚ)*vRate u*u*
    (20*((vRate u:ℚ)*(12*b-11*u))+12*u*originRate b u):=by
   unfold mid_slice costM
   ring
  _≤(117879^2/720:ℚ)*vRate u*u*(20*8547+12*u*originRate b u):=by gcongr
  _≤(117879^2/720:ℚ)*33*19*(20*8547+12*19*1520):=by gcongr
  _=_:=by norm_num
theorem nes6(hb:b≤39)(hl:3≤u)(hu:u≤19):
  mid_slice b u b u≤10000000000000000:=
 (nqD6 hb hl hu).trans (by norm_num)
end Aster71.Layers
end
end
section
/-! Extend coefficient Frobenius to the rational function field, fixing the variable. -/
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Contact
open Polynomial Koala73.Protocol Koala73.Slices.Orbit
open ProximityPrize.Benchmark
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][IsAlgClosed k]
local notation "ν" => algebraMap (Polynomial k) E
private theorem nB3Q(f:k →+* k)(P:Polynomial k)(i:Fin 4):
  (state P i).map f=state (P.map f) i:=by
 fin_cases i<;>simp[state,derivative_map]
theorem nc7v(ρ:K →+* k){fam:Family}{d:Derivation ℤ E E}
  (hd:NaturalDeriv k d)(hf:∀z∈fam.labels,turn (fam.g z)=fam.g z):
  ∃σ:E ≃+* E,(∀e,d (σ e)=σ (d e)) ∧
   (∀z∈fam.labels, ∀i,σ (fieldJet E ρ fam z i)=fieldJet E ρ fam z i) ∧
   (∀z:K,σ (lifted E (ρ z))=lifted E (ρ z)^2130706433):=by
 let τ:=Polynomial.mapEquiv (frobeniusEquiv k 2130706433)
 let σ:E ≃+* E:=IsFractionRing.ringEquivOfRingEquiv τ
 have hσ (P:Polynomial k):σ (ν P)=ν (P.map (frobenius k 2130706433)):=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K:=E) (L:=E) τ P
 refine⟨σ,?_,?_,?_⟩
 · intro e
   have hp (P:Polynomial k):d (σ (ν P))=σ (d (ν P)):=by
    rw[hd,hσ,hσ,hd,derivative_map]
   obtain⟨p,q,hq,he⟩:=fractions_field k E e
   apply mul_left_cancel₀ ((map_ne_zero_iff σ σ.injective).mpr hq)
   have hh:=hp p
   rw[he,map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
   exact add_left_cancel hh
 · intro z hz i
   have h:=congrArg (Polynomial.map ρ) (hf z hz)
   change ((fam.g z).map (frobenius K 2130706433)).map ρ=(fam.g z).map ρ at h
   rw[Polynomial.map_map,RingHom.frobenius_comm] at h
   rw[fieldJet,point,hσ,nB3Q,Polynomial.map_map,h]
 intro z
 change σ (ν (C (ρ z)))=(ν (C (ρ z)))^2130706433
 rw[hσ,Polynomial.map_C,frobenius_def,map_pow,map_pow]
end Aster71.Contact
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
open Plane
open Plane.Gate18
namespace Lane18
variable{row:Lane18}{loss:ℕ}{ρ:K →+* k₀}
def Stable(d:Derivation ℤ E E)(J:K→ Coord→E)(I₀:Finset K)
  (ζ:K →+* E):Prop:=
 ∃σ:E ≃+* E,(∀x,d (σ x)=σ (d x))∧(∀z∈I₀, ∀i,σ (J z i)=J z i) ∧
  ∀z,σ (ζ z)=ζ z^2130706433
def Covered(φ:MvPolynomial Coord E →ₐ[E] Φ)(H:MvPolynomial Coord E)
  (d:Derivation ℤ E E)(row:Lane18)(loss:ℕ):Prop:=
 ∃δ,Follows φ H d δ∧(Plane.Multiplicity φ δ row.mult ∨
  (0<loss∧row.mult=2∧3≤H.degreeOf 3))
structure Guide(φ:MvPolynomial Coord E →ₐ[E] Φ) (H:MvPolynomial Coord E)
  (d:Derivation ℤ E E)(J:K→ Coord→E)(I₀:Finset K)(row:Lane18)(loss:ℕ):Prop where
 covered:Covered φ H d row loss
 width:Banner.width H≤row.q
 degree:(row.hazard=1∧H.degreeOf 3≤1)∨(row.hazard=2∧H.degreeOf 3≤5)
 runs:Runs18 H d J I₀ row.s row.t
def Risk(b a l loss k:ℕ):Prop:=
 loss=0∨(100*b*a*a<2130706433*(k+1)*(k+1)∧(2130706433+1)*l≤loss*(k+1))
theorem Covered.sieve[CharP Φ 2130706433]
  (hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hc:Covered φ H g.d row loss)(hst:Stable g.d J I₀ ξ)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hn:mid_slice b u₁ b u₁<(I₀.card:ℚ))
  (ht:h≠0)(hr:h∈Banner.roof φ l a w (n+1))(ha:0<a)
  (hsmall:b*a<2130706433)(hl:l<4000000)
  (hw:Banner.width H*n<6*row.mult*(k+1))(hk:Risk b a l loss k):
  ∃(δ:Derivation ℤ Φ Φ) (W:Polynomial E),Follows φ H g.d δ∧W≠0∧W.natDegree≤loss ∧
   ∀z∈I₀,W.eval (ξ z)≠0→ ∀v:Scale Φ,Gauge.Local v φ.toRingHom (J z) →
   ∀μ:ℚ,0<μ→ ∀f∈parts h,coeffDer δ f=0→k<copies h f →
    f.eval (algebraMap E Φ (ξ z))≠0→lift v μ (algebraMap E Φ (ξ z)) f≤0:=by
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall hk
 obtain⟨δ,hd,hm|⟨hpos,hrow,hdg⟩⟩:=hc
 · have hg:=Plane.guarded hφ hf hsep hd hb hsmall hm hw ht hr
   refine⟨δ,1,hd,one_ne_zero,by simp,?_⟩
   intro z _ _ v hv μ hμ f hfx he hcopies hne
   exact hv.no_gain (isAlgebraic_algebraMap _) hμ (good ht hfx).1.ne_zero hne (hg f hfx he hcopies)
 obtain⟨σ,hs,hj,hz⟩:=hst
 have hm:=hh.nB3j g.toMidSetup σ hj hn
 obtain⟨θ,hθ⟩:=njz1 hφ hf σ hm
 have hT:Twist φ δ σ θ:=⟨hθ,njz2 hφ hf hm hθ hd hs⟩
 obtain⟨hrisk,hpay⟩:=Or.resolve_left hk hpos.ne'
 rw[hrow] at hw
 obtain⟨W,hW,hdeg,hg⟩:=hT.guard hφ hf hsep hd hdg hb hsmall ha hrisk hw ht hr
  (hl.trans (by decide))
 have hw':W.natDegree≤loss:=
  Nat.le_of_mul_le_mul_right (hdeg.trans ((Nat.mul_le_mul_left _ (Banner.mem_palette.mp hr).1).trans hpay))
   (Nat.succ_pos k)
 refine⟨δ,W,hd,hW,hw',?_⟩
 intro z hzi he v hv μ hμ f hfx hdf hcopy hne
 exact hg _ he f hfx hdf hcopy (hz z) v _ hv (hj z hzi) μ hμ hne
theorem Guide.select
  (hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (fit:Guide φ H g.d J I₀ row loss)(ok:Allowed b u₁ row)
  (hst:Stable g.d J I₀ ((lifted E).comp ρ))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (hn:mid_slice b u₁ b u₁<(I₀.card:ℚ))
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)
  (h₀:h≠0)(hr:h∈Banner.roof φ l a w (n+1))(ha:0<a)
  (hsmall:b*a<2130706433)(hl:l<4000000)
  (hw:Banner.width H*n<6*row.mult*(k+1))(hk:Risk b a l loss k)
  (hμ:0<μ)(hk₀:0<k)(hk':(k:ℚ)<τ)(hτ:τ≤l)
  (hslant:∀z∈I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  (I₀.card:ℚ)≤(loss:ℚ)+auctionCost l k μ τ (pairPrice row b u₁ a w)
   (pairPrice row b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨e,m,c,hc⟩:=ok.ticket
 obtain⟨B,v,hB,hSet⟩:=nb1o hh g hφ hf ok.positive ok.spacing he ht₀ ht hR
  ok.maximum ok.speed fit.runs hc
 obtain⟨δ,Q,hd,hQ,hdeg,hguard⟩:=fit.covered.sieve hh g hst hφ hf hn h₀ hr ha hsmall hl hw hk
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.siftedJet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by have:=hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ hQ
  (fun z hz he=>hguard z hz he _ (hSet.points z hz) μ hμ) hslant
 rw[ticket_pair row hB,ticket_pair row hB] at hsum
 exact hsum.trans (add_le_add (Nat.cast_le.mpr hdeg) le_rfl)
theorem Guide.reject{o:Tiers}
  (hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (fit:Guide φ H g.d J I₀ row loss)(ok:Allowed b u₁ row)
  (hst:Stable g.d J I₀ ((lifted E).comp ρ))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (hn:mid_slice b u₁ b u₁<(I₀.card:ℚ))
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)
  (hp:o.test18 row b u₁ a w l e p loss=true)
  (hcost:(loss:ℚ)+1000000*((p:ℚ)+4)<I₀.card)
  (hr:h∈Banner.roof φ l a w (n+1))(hn':n≤w)
  (hd:d≤1074)
  (hsl:∀z∈I₀,∀i' j':ℕ,47224*j'+d*i'≤o.rowFee w u₁ (Banner.width H) n →
   row.hazard*j'≤e→h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)):
  h=0:=by
 by_contra h₀
 obtain⟨he',ha,_,_,_,hs,hl,_⟩:=Tiers.base18 hp
 obtain⟨k,hw,hk,hnode⟩:=Tiers.node18 hp
  ((Banner.width_bound H).trans hh.index.le) fit.width (Plane.partial_width hh.derivative) hn'
 obtain⟨μ,τ,κ,hμ,hk₀,hk',hτ,hκ,hx,hb,hc,htoll⟩:=node_sound hnode he' hl ok
 refine hcost.not_ge (le_trans
  (fit.select hh g ok hst hφ hf he hn ht₀ ht hR h₀ hr ha hs hl hw hk hμ hk₀ hk' hτ ?_)
  (add_le_add le_rfl htoll))
 intro z hz i' j' hij
 have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have h₂:(d:ℚ)≤κ*μ:=by rw[hx];exact_mod_cast hd
 have h₃:κ*(μ*τ)<o.rowFee w u₁ (Banner.width H) n+1:=hb.trans_lt (by linarith)
 obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
  h₂ hμ.le h₃ hc hij
 exact hsl z hz i' j' h₅ h₆
end Lane18
end Aster71.Swell
end
end
section
/-! Choose a divisor of exactly the degree gap and retain the residue equation. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Contact Banner Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open ProximityPrize.Benchmark
open scoped Classical
variable{k:Type} [Field k]{fam:Family}{a:ℕ}{w:K}
 {B V:Polynomial K}{F:Decoders}
theorem npg3[IsAlgClosed k](ρ:K →+* k)
  (h:Chord fam.r fam.g fam.labels B V F a w)
  (lo:a+953≤B.natDegree)(hi:B.natDegree+a≤1074):
  ∃D:Polynomial k,D∣B.map ρ∧D.natDegree=B.natDegree-a ∧
   JetTrace18 ρ fam D (axis ρ F V w):=by
 obtain⟨D,hD,he⟩:=split_factor (P:=B.map ρ) (n:=B.natDegree-a)
  (by rw[Polynomial.natDegree_map_eq_of_injective ρ.injective];exact Nat.sub_le ..)
 refine⟨D,hD,he,by omega,by omega,by omega,?_,?_,?_,?_⟩
 · intro z hz
   exact(h.degree z hz).trans (by omega)
 · intro i
   apply IsCoprime.of_isCoprime_of_dvd_left _ hD
   apply IsCoprime.symm
   refine(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
   intro hx
   have hv:(B.map ρ).eval (grid ρ i)=0:=Polynomial.dvd_iff_isRoot.mp hx
   rw[grid,Polynomial.eval_map_apply] at hv
   exact(h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
 · have ha:=(Polynomial.isCoprime_map ρ).mpr (h.clean w h.anchor)
   rw[h.affine w,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
   exact IsCoprime.of_isCoprime_of_dvd_left
    (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
 · intro z hz
   have ht:=(Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
   rw[h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
    Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
   unfold Axis.residue Axis.factorAt axis
   dsimp only
   apply hD.trans
   convert dvd_neg.mpr ht using 1
   rw[map_sub]
   ring
theorem nau9[IsAlgClosed k](ρ:K →+* k)
  (h:Chord fam.r fam.g fam.labels B V F a w)
  (lo:a+953≤B.natDegree)(hi:B.natDegree+a≤1074):
  ∃D S,JetTrace18 ρ fam D S:=by
 obtain⟨D,_,_,hD⟩:=npg3 ρ h lo hi
 exact⟨D,_,hD⟩
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
theorem naL1(α β:k):Precision α β 1 0:=by
 constructor
 · rw[pow_zero];exact one_dvd _
 rw[map_one,pow_one,lineX,C_dvd_iff_dvd_coeff]
 intro h
 have hh:=h 0
 simp only[coeff_one,if_pos rfl] at hh
 have:=Polynomial.natDegree_le_of_dvd hh (by simp)
 simp[localX] at this
theorem JetTrace18.forbid
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (hn:mid_slice H.totalDegree (Raw.index H) H.totalDegree (Raw.index H)<(I₀.card:ℚ))
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hfix:Lane18.Stable g.d jets I₀ ((lifted E).comp ρ))
  (fit:Guide φ (toE H) g.d jets I₀ row loss)(ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:(loss:ℚ)+1000000*((p:ℚ)+4)<I₀.card)
  (hp:o.test18 row H.totalDegree (Raw.index H) a w l e p loss=true)
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hf₀:Funding H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):False:=by
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 have h₁:(toE H).totalDegree≤a:=(base_degree _).le.trans hf₀.meter.size
 have h₂:idx (toE H)≤w:=(base_index _).le.trans hf₀.meter.width
 have h₄ (t:ℕ):=(view_increment hφ h.prime.ne_zero h₁ h₂ t).2
 simp_rw [base_degree,base_index] at h₄
 have hsav:=Tiers.bound18 hp ((width_bound (toE H)).trans h.index.le) fit.width
  (Plane.partial_width h.derivative) h₄
 obtain⟨t,ht',y,hy,hy',hny⟩:=interpolate hA τ.positive (S.stable (l:=l))
  hμ IRSProfile.card_index hφ hf₀ (bdr:=o.rowFee w (Raw.index H) (width (toE H))) hsav
 refine hny (fit.reject h g ok hfix hφ hf he hn ht₀ ht hR hp hcost hy' ht' τ.tight ?_)
 intro z hz i' j' h1 h2
 have hg:z∈visible (toE H) (toE (1:Form k)) jets (hits fam jets H):=by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hz,he z hz⟩,by simp⟩
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have hdeg:=fit.degree
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 exact τ.naK2 hdeg hμ (fun i=>naL1 _ _) hφ
  (by rw[hx,add_zero];exact ha) (by rw[hx,add_zero])
  (by simp only[add_zero];exact le_rfl) hy hg h1 h2
def rate18(b u:ℕ):=117879^2*Tests.mv b u (originRate b u) b u
theorem ne8e(b u:ℕ):(rate18 b u:ℚ)=720*mid_slice b u b u:=by
 rw[rate18,Nat.cast_mul,Tests.mv_eq (show 33*vRate u≤originRate b u from le_max_left ..),Layers.mid_slice]
 push_cast
 ring
structure Grant18(b u n p loss:ℕ):Prop where
 fees:720*(loss+1000000*(p+4))+rate18 b u≤720*n
 large:10000000000000000≤loss+1000000*(p+4)
 smooth:2379734000000*(2*(u-3)+1)^2*b≤loss+1000000*(p+4)
 limit:u≤19
structure Window18 where
 a:ℕ
 w:ℕ
 l:ℕ
 block:Swell.Block
 tier:Swell.Tiers
def Window18.passes(b u p loss i:ℕ)(row:Lane18)(z:Window18):Bool:=
 decide (z.a≤z.l) && z.block.na2k b u z.a z.w z.l z.tier.cap i &&
  z.tier.test18 row b u z.a z.w z.l z.block.scale p loss
def ready18(b u p loss j:ℕ)(row:Lane18):ℕ→ List Window18→Bool
 | i,[]=>decide (j< i)
 | i,z::zs=>z.passes b u p loss i row && ready18 b u p loss j row (z.block.top+1) zs
structure Fund18(b u p loss i j:ℕ) (row:Lane18):Prop where
 get:∀L h,953≤h→h≤1074→i≤L→ L≤j→(131071+h)*b≤L →
  ∃(a w l m e δ:ℕ) (o:Tiers),o.test18 row b u a w l e p loss=true ∧
   Biv.allowed (131071+h) L m e∧Funding b u L h l a w m e δ o.cap
theorem naa2{zs:List Window18}(h:ready18 b u p loss j row i zs=true):
  Fund18 b u p loss i j row:=by
 induction zs generalizing i with
 | nil=>
  rw[ready18,decide_eq_true_eq] at h
  exact⟨fun L _ _ _ hi hj=>by omega⟩
 | cons z zs ih=>
  simp only[ready18,Window18.passes,Bool.and_eq_true,decide_eq_true_eq] at h
  refine⟨fun L h₀ hf hg hi hj hd=> ?_⟩
  by_cases he:L≤z.block.top
  · obtain⟨ha,hm⟩:=coupon18 h.1.1.1 h.1.1.2 hf hg hi he hd
    exact⟨_,_,_,_,_,_,_,h.1.2,ha,hm⟩
  exact(ih h.2).get L h₀ hf hg (Nat.lt_of_not_ge he) hj hd
structure Supply18(b u n L:ℕ) (row:Lane18) (loss:ℕ):Prop where
 ok:Lane18.Allowed b u row
 proof:∃p,Grant18 b u n p loss∧Fund18 b u p loss (132024*b) L row
theorem Grant18.regular{J:K→ Coord→E}{P:MvPolynomial Coord E}
  (hc:Grant18 b u n p loss)(h:Full fam J P b u I₀)(g:MidSetup fam J)
  (hn:n<I₀.card):
  loss+1000000*(p+4)<(clearSet P J I₀).card:=by
 have hs:=h.mid_singular g
 have he:((I₀.filter (fun z=>eval (J z) (pderiv 3 P)=0)).card:ℚ) +
   (clearSet P J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 P)=0)
 have hq:720*(↑(loss+1000000*(p+4):ℕ):ℚ)+(rate18 b u:ℚ)≤720*n:=by exact_mod_cast hc.fees
 rw[ne8e] at hq
 unfold Layers.mid_discard at hs
 apply(Nat.cast_lt (α:=ℚ)).mp
 linarith only[hs,he,hq,(Nat.cast_lt.mpr hn:(n:ℚ)<I₀.card)]
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
theorem JetTrace18.solo[IsAlgClosed k]
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hfix:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (fit:Guide φ (toE H) g.d jets activeSites row loss)
  (hp:Supply18 H.totalDegree (Raw.index H) n j row loss)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,hc,hr⟩:=hp.proof
 have hv:=hc.regular hh.full g.toMidSetup hh.large
 have ht:=hc.large.trans_lt hv
 have hs:activeSites⊆hits fam jets H:=filter_subset ..
 have h':=hh.full.restrict hs (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈activeSites,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp hz).2
 have hn:mid_slice H.totalDegree (Raw.index H) H.totalDegree (Raw.index H) <
   ((activeSites).card:ℚ):=(nes6 hp.ok.maximum hh.full.low hc.limit).trans_lt
    (by exact_mod_cast ht)
 have hd:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 132024≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨a,w,l,m,e,δ,o,htest,ha,hpay⟩:=hr.get _ _ τ.floor τ.tight (hd₀.trans hd) hh₁ hd
 obtain⟨σ,hσ,hj₀,hz⟩:=nc7v ρ g.properties.deriv hfix
 have hstable:Lane18.Stable g.d jets activeSites ((lifted E).comp ρ):=
  ⟨σ,hσ,fun z hz=>hj₀ z (h'.inside hz),hz⟩
 exact τ.forbid hh.toAtom h' g hR hφ hf hs he hn ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt hv) hstable fit hp.ok (by exact_mod_cast hv) htest ha hpay
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18 Plane Deck
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
namespace Reach18
structure High(b u n L:ℕ):Prop where
 bound:L≤1100000000
 tall:High18.Quote (117879^2) b u 303 132 (n+1)
 high:∃s,High18.schedule b u (n+1) (L+1) s=true
theorem High.low(hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))
  (τ:JetTrace18 ρ fam D S)(hl:High H.totalDegree (Raw.index H) n j):
  altitude (131071+D.natDegree) H≤j:=by
 have hd:131071+D.natDegree≤132145:=by have:=τ.tight;omega
 have hfit:Contact.Fits fam 132145:=fun z hz=>(τ.fits z hz).trans hd
 obtain⟨s,hs⟩:=hl.high
 exact(altitude_mono hd H).trans (Nat.le_of_lt_succ
  (High18.upper hh.toAtom hh.full g hH hfit hh.large hl.tall hs))
theorem supply_clear(hp:Supply18 H.totalDegree (Raw.index H) n j row loss)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets):
  Full fam jets (toE H) H.totalDegree (Raw.index H) activeSites:=by
 obtain⟨_,hc,_⟩:=hp.proof
 have ht:=hc.large.trans_lt (hc.regular hh.full g.toMidSetup hh.large)
 exact hh.full.restrict (filter_subset ..) (card_pos.mp (lt_trans (by decide) ht))
def Strong(b u n L:ℕ):Prop:=
 ∃(row:Lane18) (loss:ℕ),Supply18 b u n L row loss ∧
  row.q=u∧row.mult=2∧row.hazard=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t∧0<loss
def Linear(b u n L:ℕ)(q d:ℕ):Prop:=
 ∃row:Lane18,Supply18 b u n L row 0 ∧
  row.q=q∧row.mult=d∧row.hazard=1∧b-1≤row.s∧u-3+1≤row.t
def Simple(b u n L:ℕ):Prop:=
 ∃row:Lane18,Supply18 b u n L row 0 ∧
  row.q=u∧row.mult=1∧row.hazard=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t
variable{J:K→ Coord→E}{P₀:MvPolynomial Coord E}
theorem small_degrees(h:Full fam J P₀ b u I₀)(hu:u≤17):P₀.degreeOf 3≤5:=by
 have hw:WeightCap Fin.val u P₀:=Finset.sup_le_iff.mp h.index.le
 refine degreeOf_le_iff.mpr fun x hx=> ?_
 have ho:Contact.ord x≤u:=hw x hx
 rw[Contact.ord_eq] at ho
 omega
theorem Strong.run(hs:Strong b u n j)(h:Full fam J P₀ b u I₀)
  (g:MidConcrete k fam J)(hφ:principal φ P₀)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 P₀)≠0)
  (hu:u≤17)(hdg:3≤P₀.degreeOf 3∨ ∃δ,Follows φ P₀ g.d δ∧Plane.Multiplicity φ δ 2):
  ∃row loss,Guide φ P₀ g.d J I₀ row loss∧Supply18 b u n j row loss:=by
 obtain⟨r,l,hp,hq,hm,hz,h₁,h₂,hpos⟩:=hs
 have hw:WeightCap Fin.val u P₀:=Finset.sup_le_iff.mp h.index.le
 have hl:Law P₀ 3 b u:=⟨h.degree.le,hw,fun i _=>by omega⟩
 have hc:Lane18.Covered φ P₀ g.d r l:=by
  rcases hdg with hdg|⟨δ,hd,hδ⟩
  · obtain⟨δ,hd⟩:=has_shift hφ hf g.d
    exact⟨δ,hd,.inr ⟨hpos,hm,hdg⟩⟩
  exact⟨δ,hd,.inl (by rw[hm];exact hδ)⟩
 refine⟨r,l,⟨hc,?_,.inr ⟨hz,small_degrees h hu⟩,?_⟩,hp⟩
 · rw[hq];exact(width_bound _).trans h.index.le
 exact Runs18.ordinary (g.jets_at h.inside) h.vanishes he hl (hp.ok.positive.trans hp.ok.spacing) h₁ h₂
theorem linear_run(h₁:Linear b u n j 6 1)(h₂:Linear b u n j u 2)
  (h:Full fam J P₀ b u I₀)
  (g:MidConcrete k fam J)(hφ:principal φ P₀)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 P₀)≠0)
  (hdg:P₀.degreeOf 3≤1):
  ∃row loss,Guide φ P₀ g.d J I₀ row loss∧Supply18 b u n j row loss:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hw:WeightCap Fin.val u P₀:=Finset.sup_le_iff.mp h.index.le
 have hl:Law P₀ 3 b u:=⟨h.degree.le,hw,fun i _=>by omega⟩
 have h₃:pderiv 3 (pderiv 3 P₀)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 P₀;omega)
 have hsep:φ (pderiv 3 P₀)≠0:=fun he=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 have main (q d:ℕ) (pay:Linear b u n j q d) (hm:Plane.Multiplicity φ δ d)
   (hq:width P₀≤q):∃row loss,Guide φ P₀ g.d J I₀ row loss∧Supply18 b u n j row loss:=by
  obtain⟨r,hp,rfl,rfl,hz,hs,ht⟩:=pay
  exact⟨r,0,⟨⟨δ,hd,.inl hm⟩,hq,.inl ⟨hz,hdg⟩,Runs18.linear (g.jets_at h.inside)
   h.vanishes he hl (hp.ok.positive.trans hp.ok.spacing) hs ht h₃⟩,hp⟩
 rcases degree_multiplicity hφ hsep hd with hm|hw
 · exact main u 2 h₂ hm ((width_bound _).trans h.index.le)
 exact main 6 1 h₁ (Plane.single φ δ) (by omega)
theorem Simple.run(hs:Simple b u n j)(h:Full fam J P₀ b u I₀)
  (g:MidConcrete k fam J)(hφ:principal φ P₀)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 P₀)≠0)
  (hu:u≤17):
  ∃row loss,Guide φ P₀ g.d J I₀ row loss∧Supply18 b u n j row loss:=by
 obtain⟨r,hp,hq,hm,hz,h₁,h₂⟩:=hs
 have hw:WeightCap Fin.val u P₀:=Finset.sup_le_iff.mp h.index.le
 have hl:Law P₀ 3 b u:=⟨h.degree.le,hw,fun i _=>by omega⟩
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 refine⟨r,0,⟨⟨δ,hd,.inl (by rw[hm];exact Plane.single φ δ)⟩,?_,.inr ⟨hz,small_degrees h hu⟩,?_⟩,hp⟩
 · rw[hq];exact(width_bound _).trans h.index.le
 exact Runs18.ordinary (g.jets_at h.inside) h.vanishes he hl (hp.ok.positive.trans hp.ok.spacing) h₁ h₂
theorem rigid[IsAlgClosed k]
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hfix:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:High H.totalDegree (Raw.index H) n j)
  (hu:Raw.index H≤17)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:Strong H.totalDegree (Raw.index H) n j):
  (toE H).degreeOf 3<3∧ ∀δ,Follows φ (toE H) g.d δ→ ¬ Plane.Multiplicity φ δ 2:=by
 suffices hs':¬(3≤(toE H).degreeOf 3∨ ∃δ,Follows φ (toE H) g.d δ ∧
   Plane.Multiplicity φ δ 2) from
  ⟨lt_of_not_ge (fun h=>hs' (.inl h)),fun δ hd hm=>hs' (.inr ⟨δ,hd,hm⟩)⟩
 intro hdg
 have hc:=supply_clear (E:=E) (ρ:=ρ) (H:=H) (Classical.choose_spec (Classical.choose_spec hs)).1 hh g
 obtain⟨r,l,hg,hp⟩:=hs.run hc g hφ hf
  (fun z hz=>(mem_filter.mp hz).2) hu hdg
 exact τ.solo hh g hfix hφ hf hg hp hl.bound (hl.low hh g hH τ)
theorem straight[IsAlgClosed k]
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hfix:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:High H.totalDegree (Raw.index H) n j)
  (hu:Raw.index H≤17)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (h₀:Linear H.totalDegree (Raw.index H) n j 6 1)
  (h₁:Linear H.totalDegree (Raw.index H) n j (Raw.index H) 2):
  2≤(toE H).degreeOf 3:=by
 by_contra h
 have hc:=supply_clear (E:=E) (ρ:=ρ) (H:=H) (Classical.choose_spec h₁).1 hh g
 obtain⟨r,l,hg,hp⟩:=linear_run h₀ h₁ hc g hφ hf
  (fun z hz=>(mem_filter.mp hz).2) (by omega)
 exact τ.solo hh g hfix hφ hf hg hp hl.bound (hl.low hh g hH τ)
theorem single[IsAlgClosed k]
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hfix:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:High H.totalDegree (Raw.index H) n j)
  (hu:Raw.index H≤17)
  (hs:Simple H.totalDegree (Raw.index H) n j):False:=by
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) hh.full.prime
 have hc:=supply_clear (E:=E) (ρ:=ρ) (H:=H) (Classical.choose_spec hs).1 hh g
 obtain⟨r,l,hg,hp⟩:=hs.run hc g hφ hf (fun z hz=>(mem_filter.mp hz).2) hu
 exact τ.solo hh g hfix hφ hf hg hp hl.bound (hl.low hh g hH τ)
end Reach18
end Aster71.Swell
end
end
