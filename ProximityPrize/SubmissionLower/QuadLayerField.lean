import ProximityPrize.SubmissionLower.QuadFormalImage
import ProximityPrize.SubmissionLower.QuadFocusPlus
import ProximityPrize.SubmissionLower.QuadVerticalPair
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Ray

open MvPolynomial Aster71.Plane
variable{k:Type} [Field k]

def LayerData(P Q R:Form k)(n:ℕ):Prop:=
 ∃(Φ L:Type) (_:Field Φ) (_:Field L) (ι:k →+* L) (x y v:L)
  (ν:L →+* Φ)(V W:Φ)(E B₂:L)(B D:Polynomial L),
  Function.Injective (MvPolynomial.eval₂Hom ι ![x,y,v]:
   MvPolynomial (Fin 3) k →+* L) ∧
  (∀U T:Polynomial L,U.eval₂ ν V*W+T.eval₂ ν V=0→U=0∧T=0) ∧
  E≠0∧B.natDegree≤2∧D.natDegree≤3∧B.coeff 2=B₂ ∧
  ν E*W^2=B.eval₂ ν V*W-D.eval₂ ν V ∧
  (∀ξ z:L,E*ξ=B₂ →
   let ev:=MvPolynomial.eval₂Hom ι ![x,y,v,z]
   ev R*ξ= -(n:L)*ev (pderiv 2 R)) ∧
  Quad.RankedFull (ν.comp ι) (ν x) (ν y) (ν v) P Q ∧
  Quad.RootedFull (ν.comp ι) (ν x) (ν y) (ν v) V W P Q

end Aster71.Plane.QuadTaylor.Ray

namespace Aster71.Plane.Quad.RayField
open MvPolynomial Aster71.Plane.QuadTaylor
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable(L:IntermediateField E Φ)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

def top(y v:L):A E →+* Polynomial L:=
 eval₂Hom (Polynomial.C.comp (algebraMap E L)) ![pc y,pc v,px]

theorem top_eval(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)(P:A E):
  (top L (y₀ L φ hy) (v₀ L φ hv) P).eval₂ (algebraMap L Φ) (φ (X 2))=frontMap φ P:=by
 have he:(Polynomial.eval₂RingHom (algebraMap L Φ) (φ (X 2))).comp
   (top L (y₀ L φ hy) (v₀ L φ hv))=frontMap φ:=by
  ext i
  · simp[frontMap,top]
  · fin_cases i<;>simp[top,frontMap,y₀,v₀]
 exact DFunLike.congr_fun he P

theorem top_monomial(y v:L)(m:Fin 3 →₀ ℕ)(a:E):
  top L y v (monomial m a) =
   pc (algebraMap E L a*y^(m 0)*v^(m 1))*px^(m 2):=by
 rw[monomial_eq,Finsupp.prod_pow,Fin.prod_univ_three]
 simp[top,map_mul,map_pow,mul_assoc]

theorem top_bound(y v:L)(P:A E):(top L y v P).natDegree≤P.degreeOf 2:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
 intro m hm
 rw[top_monomial]
 exact(Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_X_pow _).trans_le (monomial_le_degreeOf _ hm))

theorem top_two(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  {b:ℕ}(hb:RawBounds b 7 7 H):
  algebraMap L Φ ((top L (y₀ L φ hy) (v₀ L φ hv) ((lastEquiv H).coeff 1)).coeff 2) =
   frontMap φ (mixed223 H):=by
 unfold mixed223
 conv_lhs=>rw[((lastEquiv H).coeff 1).as_sum,map_sum,Polynomial.finsetSum_coeff,map_sum]
 rw[map_sum]
 refine Finset.sum_congr rfl ?_
 intro m hm
 have h:=weight_one hb hm
 rw[top_monomial,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
 by_cases h₂:m 2=2
 · simp[h₂,show m 1=0 by omega,frontMap,y₀]
 simp[h₂,Ne.symm h₂]

variable{k:Type} [Field k]
variable(ν:Polynomial k →+* E)

theorem recover{R:Form k}(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (hR:degreeOf 3 R=0)(z:L):
  algebraMap L Φ (eval₂Hom (coeffs ν L) ![time ν L,y₀ L φ hy,v₀ L φ hv,z] R) =
  frontMap φ (map ν (restore R)):=by
 let ψ:=eval₂Hom (coeffs ν L) ![time ν L,y₀ L φ hy,v₀ L φ hv,z]
 change ((algebraMap L Φ).comp ψ) R=((frontMap φ).comp ((map ν).comp restore)) R
 apply hom_congr_vars _ _ rfl
 · ext a
   simp[ψ,coeffs,restore,frontMap]
 · intro i hi _
   have h3:(3:Fin 4)∉R.vars:=fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hR
   have h':i≠3:=fun h=>h3 (h ▸ hi)
   cases i using Fin.cases with
   | zero=>simp[ψ,time,restore,frontMap]
   | succ j=>
    simp only[RingHom.comp_apply,ψ,restore,eval₂Hom_X',Fin.cons_succ,map_X,frontMap,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rename_X]
    fin_cases j<;>first | rfl | exact(h' rfl).elim

private theorem pd_restore(R:Form k):
  pderiv 1 (map ν (restore R))=map ν (restore (pderiv 2 R)):=by
 rw[pderiv_map]
 congr 1
 induction R using MvPolynomial.induction_on with
 | C a=>simp[restore]
 | add F G hF hG=>rw[map_add,map_add,map_add,map_add,hF,hG]
 | mul_X F i hF=>
  rw[map_mul,pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,hF]
  congr 2
  refine Fin.cases ?_ (fun j=> ?_) i
  · simp[restore,pderiv_X]
  rw[restore,eval₂Hom_X',Fin.cons_succ]
  fin_cases j<;>simp[pderiv_X]

private theorem independent_z(R:Form k)(h:degreeOf 3 R=0):
  degreeOf 3 (pderiv 2 R)=0:=by
 apply Nat.le_zero.mp
 rw[←h]
 conv_lhs=>rw[R.as_sum,map_sum]
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd=> ?_)
 rw[pderiv_monomial]
 by_cases h₁:R.coeff d*(d 2:k)=0
 · simp[h₁]
 · rw[degreeOf_monomial_eq _ _ h₁,Finsupp.tsub_apply]
   exact(Nat.sub_le _ _).trans (monomial_le_degreeOf 3 hd)

private theorem pd_factor{R:Form k}(hν:Function.Injective ν)
  (hr:0<degreeOf 2 R)
  {U:A E}(hu:U≠0)(hd:degreeOf 1 U≤1)(hf:map ν (restore R)∣U):
  (map ν (restore R))*pderiv 1 U=U*map ν (restore (pderiv 2 R)):=by
 obtain⟨a,ha⟩:=hf
 have hF:0<degreeOf 1 (map ν (restore R)):=by
  rw[degreeOf_eq_sup,support_map_of_injective _ hν,←degreeOf_eq_sup]
  have h:=degree_lower (restore R) 1
  rw[lower_restore] at h
  exact hr.trans_le h
 rw[ha] at hu hd
 obtain⟨hu₀,hu₁⟩:=mul_ne_zero_iff.mp hu
 rw[degreeOf_mul_eq hu₀ hu₁] at hd
 have hd':degreeOf 1 a=0:=by omega
 have hz:pderiv 1 a=0:=
  pderiv_eq_zero_of_notMem_vars (fun he=>mem_vars_iff_degreeOf_ne_zero.mp he hd')
 rw[ha,pderiv_mul,hz,pd_restore]
 ring

private theorem raw_coeff(H:MvPolynomial (Fin 4) E){b:ℕ}(hφ:φ H=0)
  (h₂:H.degreeOf 3=2)(hb:RawBounds b 7 7 H):
  let e:=(lastEquiv H).coeff 2
  let u:=(lastEquiv H).coeff 1
  let v:=(lastEquiv H).coeff 0
  e≠0∧degreeOf 1 e≤1∧degreeOf 2 e=0 ∧
   degreeOf 2 u≤2∧degreeOf 2 v≤3 ∧
   frontMap φ e*φ (X 3)^2+frontMap φ u*φ (X 3)+frontMap φ v=0:=by
 have hd:=(lastEquiv_natDegree H).trans h₂
 have he:(lastEquiv H).coeff 2≠0:=by
  rw[←hd,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr fun ht=>by simp[ht] at hd
 have hdeg (i:ℕ) (hi:i≤2):
   degreeOf 1 ((lastEquiv H).coeff i)+3*i≤7 ∧
   2*degreeOf 2 ((lastEquiv H).coeff i)+3*i≤7:=by
  by_cases hzero:(lastEquiv H).coeff i=0
  · simp[hzero];omega
  exact(lifted_coeff_bounds hb i hzero).2
 have he':=hdeg 2 (by decide)
 have hu:=hdeg 1 (by decide)
 have hv:=hdeg 0 (by decide)
 refine⟨he,by omega,by omega,by omega,by omega,?_⟩
 rw[←lift_read φ,Polynomial.eval₂_eq_sum_range' _ (n:=3) (by omega)] at hφ
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_one,pow_zero,mul_one,
  finalJet] at hφ
 linear_combination hφ


theorem collect_layer{P Q R:Form k}{n b:ℕ}
  (hν:Function.Injective ν)(hy:φ (X 0)∈L)(hv:φ (X 1)∈L)
  (he:∀z:L,ratio φ (z:Φ))
  (ht:Transcendental L (φ (X 2)))
  (hp:∀F,φ F=0→H∣F)(hh:H.degreeOf 3=2)
  (hi:Function.Injective (frontMap φ))
  (hm:RankedFull (((algebraMap E Φ).comp ν).comp Polynomial.C)
   (algebraMap E Φ (ν Polynomial.X)) (φ (X 0)) (φ (X 1)) P Q)
  (hr:RootedFull (((algebraMap E Φ).comp ν).comp Polynomial.C)
   (algebraMap E Φ (ν Polynomial.X)) (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) P Q)
  (hb:RawBounds b 7 7 H)(hφ:φ H=0)
  (hi₀:mixed223 H=(n:A E)*pderiv 1 ((lastEquiv H).coeff 2))
  (hR:degreeOf 3 R=0)(hrv:0<degreeOf 2 R)
  (hdiv:map ν (restore R)∣(lastEquiv H).coeff 2):
  Ray.LayerData P Q R n:=by
 obtain⟨h₂,h₁,h₀,hr₁,hr₀,hrel⟩:=raw_coeff H hφ hh hb
 let M:=top L (y₀ L φ hy) (v₀ L φ hv)
 let U:=(lastEquiv H).coeff 2
 let B:=(lastEquiv H).coeff 1
 let D:=(lastEquiv H).coeff 0
 let e:=(M U).coeff 0
 have em:(algebraMap L Φ) e=frontMap φ U:=by
  have hx:(M U).natDegree=0:=
   Nat.le_zero.mp ((top_bound ..).trans_eq h₀)
  have h:=top_eval L hy hv U
  rw[Polynomial.eq_C_of_natDegree_eq_zero hx,Polynomial.eval₂_C] at h
  exact h
 have he₀:e≠0:=by
  intro h
  apply h₂
  exact hi (em.symm.trans (by rw[h,map_zero,map_zero]))
 refine⟨Φ,L,inferInstance,inferInstance,coeffs ν L,time ν L,y₀ L φ hy,v₀ L φ hv,
  algebraMap L Φ,φ (X 2),φ (X 3),e,-(M B).coeff 2,-M B,M D,evaluation ν L hy hv hi hν,
  no_linear he ht hp hh,he₀,?_,?_,Polynomial.coeff_neg ..,?_,?_,hm,hr⟩
 · rw[Polynomial.natDegree_neg]
   exact(top_bound ..).trans hr₁
 · exact(top_bound ..).trans hr₀
 · rw[em,Polynomial.eval₂_neg]
   change _= -((M B).eval₂ _ _)*_-(M D).eval₂ _ _
   have hB:=top_eval L hy hv B
   have hD:=top_eval L hy hv D
   rw[hB,hD]
   change frontMap φ U*φ (X 3)^2+frontMap φ B*φ (X 3)+frontMap φ D=0 at hrel
   linear_combination hrel
 intro ξ z hξ
 have hb₂:=congrArg (algebraMap L Φ) hξ
 rw[map_mul,em,map_neg,top_two L hy hv hb,hi₀,map_mul,map_natCast] at hb₂
 have hfac:=congrArg (frontMap φ) (pd_factor ν hν hrv h₂ h₁ hdiv)
 rw[map_mul,map_mul] at hfac
 dsimp only
 apply(algebraMap L Φ).injective
 rw[map_mul,map_mul,map_neg,map_natCast,recover L ν hy hv hR,
  recover L ν hy hv (independent_z R hR)]
 apply mul_left_cancel₀ (show frontMap φ U≠0 from fun h=>he₀
  ((algebraMap L Φ).injective (em.trans (h.trans (map_zero _).symm))))
 change frontMap φ (map ν (restore R))*frontMap φ (pderiv 1 U) =
  frontMap φ U*frontMap φ (map ν (restore (pderiv 2 R))) at hfac
 change frontMap φ U*(algebraMap L Φ) ξ= -((n:Φ)*frontMap φ (pderiv 1 U)) at hb₂
 linear_combination frontMap φ (map ν (restore R))*hb₂-(n:Φ)*hfac

end Aster71.Plane.Quad.RayField

namespace Aster71.Plane.QuadTaylor.Ray
open MvPolynomial

variable{k:Type} [Field k]

def LayerWitness(P Q:Form k):Prop:=
 ∃(F T:Form k) (j n:ℕ),0<n∧n≤30∧0<j∧Q=F^j*T ∧
  degreeOf 2 T=0∧degreeOf 2 F≤1∧degreeOf 3 F=0∧LayerData P Q F n

end Aster71.Plane.QuadTaylor.Ray

end
