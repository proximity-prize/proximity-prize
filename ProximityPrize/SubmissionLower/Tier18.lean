import ProximityPrize.SubmissionLower.Arc005
import Mathlib.RingTheory.Filtration
import ProximityPrize.SubmissionLower.EntrySolid
import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.AffineSelect
import ProximityPrize.SubmissionLower.QuinticTangent18
import ProximityPrize.SubmissionLower.AffineQuick
import ProximityPrize.SubmissionLower.AffineCard
import ProximityPrize.SubmissionLower.JetFacet
import ProximityPrize.SubmissionLower.HingeEdges
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
local notation "A₄" => MvPolynomial (Fin 4) E
local notation "A₃" => MvPolynomial (Fin 3) E
variable{R f g:MvPolynomial (Fin 4) E}{x:Fin 4→E}{P J:Ideal (MvPolynomial (Fin 4) E)}{n k t:ℕ}
namespace Smooth18
def jet(P:Ideal A₄)(x:Fin 4→E)(n:ℕ):Ideal A₄:=P⊔thick x n
theorem jet_anti(P:Ideal A₄)(x:Fin 4→E){a b:ℕ}(h:a≤b):
  jet P x b≤jet P x a:=sup_le_sup_left (thick_anti x h) _
theorem jet_mul_le(P:Ideal A₄)(x:Fin 4→E)(a b:ℕ):
  jet P x a*jet P x b≤jet P x (a+b):=by
 unfold jet
 rw[Ideal.sup_mul,Ideal.mul_sup (thick x a)]
 refine sup_le (Ideal.mul_le_left.trans le_sup_left)
  (sup_le (Ideal.mul_le_right.trans le_sup_left) ?_)
 exact(Ideal.mul_le.mpr fun _ hf _ hg=>thick_mul hf hg).trans le_sup_right
def param(x:Fin 4→E):A₃ →ₐ[E] A₄:=aeval fun i=>offset x i.castSucc
theorem mul_offset{p:A₃}(i:Fin 3)(h:f-param x p∈jet P x n):
  offset x i.castSucc*f-param x (MvPolynomial.X i*p)∈jet P x (n+1):=by
 rw[map_mul,show param x (MvPolynomial.X i)= offset x i.castSucc by simp[param],
  ←mul_sub,add_comm n 1]
 exact jet_mul_le P x 1 n (Ideal.mul_mem_mul (Ideal.mem_sup_right (offset_mem _ _)) h)
theorem represent(hx:x∈zeroLocus (k:=E) E P) (hR:R∈P)
  (hs:eval x (pderiv 3 R)≠0)(n:ℕ)(f:A₄):
  ∃p:A₃,p.totalDegree≤n∧f-param x p∈jet P x (n+1):=by
 induction n generalizing f with
 | zero=>
  refine⟨C (eval x f),by simp,Ideal.mem_sup_right ?_⟩
  rw[thick_one]
  simp[param,aeval_eq_eval]
 | succ n ih=>
  let D:=thick x 1
  let B:=Ideal.span {offset x 0}⊔Ideal.span {offset x 1}⊔Ideal.span {offset x 2}
  have hD:D^1≤P⊔B⊔D^(1+1):=by
   rw[pow_one]
   apply regular_point hx hR hs (le_sup_left.trans le_sup_left) le_sup_right
   intro i
   apply Ideal.mem_sup_left
   apply Ideal.mem_sup_right
   fin_cases i
   · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
   · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
   · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hB:D≤jet P x (n+2)⊔B:=by
   have hh:=thicken_lift hD (n+2)
   rw[pow_one,sup_right_comm] at hh
   unfold jet
   rwa[thick_eq_pow]
  have hf:f-C (eval x f)∈D:=by rw[show D=thick x 1 from rfl,thick_one];simp[aeval_eq_eval]
  obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp (hB hf)
  obtain⟨w,hw,c,hc,rfl⟩:=Submodule.mem_sup.mp hv
  obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hw
  obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp ha
  obtain⟨b,rfl⟩:=Ideal.mem_span_singleton.mp hb
  obtain⟨c,rfl⟩:=Ideal.mem_span_singleton.mp hc
  obtain⟨p,hp,hp'⟩:=ih a
  obtain⟨q,hq,hq'⟩:=ih b
  obtain⟨r,hr,hr'⟩:=ih c
  have hdeg (i:Fin 3) (z:A₃) (hz:z.totalDegree≤n):(MvPolynomial.X i*z).totalDegree≤n+1:=
   (totalDegree_mul _ _).trans (by rw[totalDegree_X];omega)
  refine⟨C (eval x f)+(MvPolynomial.X 0*p+MvPolynomial.X 1*q+MvPolynomial.X 2*r),?_,?_⟩
  · exact(totalDegree_add ..).trans (max_le (by simp)
     ((totalDegree_add ..).trans (max_le
      ((totalDegree_add ..).trans (max_le (hdeg 0 _ hp) (hdeg 1 _ hq))) (hdeg 2 _ hr))))
  rw[map_add,map_add,map_add,show param x (C (eval x f))=C (eval x f) by simp[param],
   ←sub_sub,←he,add_sub_assoc,add_sub_add_comm,add_sub_add_comm]
  exact Ideal.add_mem _ hu (Ideal.add_mem _
   (Ideal.add_mem _ (mul_offset 0 hp') (mul_offset 1 hq')) (mul_offset 2 hr'))
theorem size_four(x:Fin 4→E)(n:ℕ):
  localSize ⊥ x n=(n+4).choose 4:=by
 have hs:localSize ⊥ x n=affineHilbertFunction (⊥ : Ideal A₄) n:=by
  simpa only[volume,sum_singleton,card_singleton,one_mul] using volume_bot {x} n
 rw[hs,affineHilbertFunction_bot,Nat.card_eq_fintype_card,Fintype.card_fin]
theorem size_three(E:Type)[Field E](n:ℕ):
  Module.finrank E (quotientDegreeLE (⊥ : Ideal (MvPolynomial (Fin 3) E)) n) =
   (n+3).choose 3:=by
 simpa only[affineHilbertFunction,Nat.card_eq_fintype_card,Fintype.card_fin] using
  affineHilbertFunction_bot (σ:=Fin 3) (k:=E) n
theorem size_lower(hx:x∈zeroLocus E (Ideal.span {R}))(n:ℕ):
  (n+3).choose 3≤localSize (Ideal.span {R}) x n:=by
 have hP:Ideal.span {R}≤thick x 1:=fun f hf=>thick_one.mpr (hx _ hf)
 cases n with
 | zero=>
  have he:localSize (Ideal.span {R}) x 0=localSize ⊥ x 0:=by
   rw[localSize,localSize,bot_sup_eq,sup_eq_right.mpr hP]
  rw[he,size_four]
  decide
 | succ n=>
  have hh:=local_step ⊥ ⊥ R x n 1 bot_le (hP (Ideal.mem_span_singleton_self _))
  rw[bot_sup_eq,size_four,size_four,show n+1+4=(n+4).succ by omega,
   Nat.choose_succ_succ (n+4) 3] at hh
  rw[show n.succ+3=n+4 by omega]
  exact Nat.le_of_add_le_add_right hh
theorem param_zero(hx:x∈zeroLocus E (Ideal.span {R}))
  (hs:eval x (pderiv 3 R)≠0){p:A₃}(hp:p.totalDegree≤n)
  (he:param x p∈jet (Ideal.span {R}) x (n+1)):p=0:=by
 let A:=jet (Ideal.span {R}) x (n+1)
 let q:=(Ideal.Quotient.mkₐ E A).comp (param x)
 let L:=Ideal.Quotient.liftₐ (⊥ : Ideal A₃) q (by simp)
 let F:=L.toLinearMap.domRestrict (quotientDegreeLE ⊥ n)
 letI:Module.Finite E (A₄ ⧸ A):=thick_finite (Ideal.span {R}) x n
 have hsur:Function.Surjective F:=by
  intro y
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective y
  obtain⟨g,hg,hg'⟩:=represent hx (Ideal.mem_span_singleton_self _) hs n f
  exact⟨⟨Ideal.Quotient.mk ⊥ g,mk_mem_quotientDegreeLE hg⟩,(Ideal.Quotient.eq.mpr hg').symm⟩
 have hfin:Module.finrank E (quotientDegreeLE (⊥ : Ideal A₃) n) =
   Module.finrank E (A₄ ⧸ A):=by
  refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective hsur)
  rw[size_three]
  exact size_lower hx n
 have hinj:Function.Injective F:=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsur
 have hz:(⟨Ideal.Quotient.mk ⊥ p,mk_mem_quotientDegreeLE hp⟩:
   quotientDegreeLE (⊥ : Ideal A₃) n)=0:=
  (injective_iff_map_eq_zero F).mp hinj _ (Ideal.Quotient.eq_zero_iff_mem.mpr he)
 have hh:Ideal.Quotient.mk (⊥ : Ideal A₃) p=0:=congrArg Subtype.val hz
 exact Ideal.Quotient.eq_zero_iff_mem.mp hh
theorem product_nonzero(hx:x∈zeroLocus E (Ideal.span {R}))
  (hs:eval x (pderiv 3 R)≠0)
  (hf:f∈jet (Ideal.span {R}) x k)(hf':f∉jet (Ideal.span {R}) x (k+1))
  (hg:g∈jet (Ideal.span {R}) x n)(hg':g∉jet (Ideal.span {R}) x (n+1)):
  f*g∉jet (Ideal.span {R}) x (k+n+1):=by
 intro hz
 let P:=Ideal.span {R}
 obtain⟨p,hp,hu⟩:=represent hx (Ideal.mem_span_singleton_self _) hs k f
 obtain⟨q,hq,hv⟩:=represent hx (Ideal.mem_span_singleton_self _) hs n g
 have hp':p≠0:=by intro e;apply hf';simpa[e] using hu
 have hq':q≠0:=by intro e;apply hg';simpa[e] using hv
 have hpk:param x p∈jet P x k:=by
  have hh:=Ideal.sub_mem _ hf (jet_anti P x (Nat.le_succ k) hu)
  rwa[sub_sub_cancel] at hh
 have h1:=jet_mul_le P x (k+1) n (Ideal.mul_mem_mul hu hg)
 have h2:=jet_mul_le P x k (n+1) (Ideal.mul_mem_mul hpk hv)
 rw[show k+1+n=k+n+1 by omega] at h1
 apply mul_ne_zero hp' hq'
 apply param_zero hx hs ((totalDegree_mul ..).trans (Nat.add_le_add hp hq))
 rw[map_mul,show param x p*param x q =
   f*g-((f-param x p)*g+param x p*(g-param x q)) by ring]
 exact Ideal.sub_mem _ hz (Ideal.add_mem _ h1 h2)
theorem first{F:ℕ→ Prop}(h₀:F 0)(ht:¬ F t):
  ∃k<t,F k∧ ¬ F (k+1):=by
 induction t with
 | zero=>exact(ht h₀).elim
 | succ t ih=>
  by_cases h:F t
  · exact⟨t,Nat.lt_succ_self _,h,ht⟩
  obtain⟨k,hk,hk'⟩:=ih h
  exact⟨k,Nat.lt_succ_of_lt hk,hk'⟩
theorem jet_zero(P:Ideal A₄)(x:Fin 4→E):jet P x 0= ⊤ := by
 apply top_unique
 exact le_sup_of_le_right (fun _ _=>in_thick.mpr fun _ h=>(Nat.not_lt_zero _ h).elim)
theorem minimal(hp:P.IsPrime)(hx:x∈zeroLocus E P)(hJ:¬ J≤P):
  ∃k,J≤jet P x k∧ ¬ J≤jet P x (k+1):=by
 letI:P.IsPrime:=hp
 let D:=(thick x 1).map (Ideal.Quotient.mk P)
 have hD:D≠ ⊤ := by
  intro h
  have h1:(1:A₄ ⧸ P)∈D:=(Ideal.eq_top_iff_one _).mp h
  obtain⟨r,hr,hr'⟩:=(Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
  have he:r-1∈P:=Ideal.Quotient.eq.mp (hr'.trans (map_one _).symm)
  have hh:=hx _ he
  rw[map_sub,thick_one.mp hr,map_one] at hh
  simpa using hh
 have hex:∃n, ¬ J≤jet P x n:=by
  by_contra! h
  apply hJ
  intro f hf
  have hh:Ideal.Quotient.mk P f∈ ⨅ i:ℕ,D^i:=by
   apply Ideal.mem_iInf.mpr
   intro i
   have h':=Ideal.mem_map_of_mem (Ideal.Quotient.mk P) (h i hf)
   rw[jet,Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,thick_eq_pow,Ideal.map_pow] at h'
   exact h'
  rw[Ideal.iInf_pow_eq_bot_of_isDomain D hD] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp hh
 obtain⟨n,hn⟩:=hex
 obtain⟨k,_,hk⟩:=first (F:=fun i=>J≤jet P x i) (by rw[jet_zero];exact le_top) hn
 exact⟨k,hk⟩
theorem cancel(hx:x∈zeroLocus E (Ideal.span {R}))(hs:eval x (pderiv 3 R)≠0)
  (hf:f∈jet (Ideal.span {R}) x k)(hf':f∉jet (Ideal.span {R}) x (k+1))
  (he:f*g∈jet (Ideal.span {R}) x (k+t)):g∈jet (Ideal.span {R}) x t:=by
 by_contra hn
 obtain⟨d,hd,hg,hg'⟩:=first (F:=fun i=>g∈jet (Ideal.span {R}) x i)
  (by rw[jet_zero];exact Submodule.mem_top) hn
 exact product_nonzero hx hs hf hf' hg hg' (jet_anti _ _ (by omega) he)
theorem finite_image(A:Ideal A₄)(hA:thick x (n+1)*J≤A):
  Module.Finite E ((J.restrictScalars E).map (Ideal.Quotient.mkₐ E A).toLinearMap):=by
 have hJ:J.FG:=IsNoetherian.noetherian J
 induction J,hJ using Submodule.fg_induction with
 | singleton f=>
  let D:=thick x (n+1)
  let L:(A₄ ⧸ D) →ₗ[A₄] (A₄ ⧸ A):=
   Submodule.liftQ D
    ((Ideal.Quotient.mkₐ A₄ A).toLinearMap.comp (LinearMap.mulLeft A₄ f))
    (by
     intro p hp
     rw[LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem,mul_comm]
     exact hA (Ideal.mul_mem_mul hp (Ideal.mem_span_singleton_self _)))
  let H:=(thick_equiv x n).some
  letI:Module.Finite E (A₄ ⧸ D):=Module.Finite.of_surjective H.toLinearMap H.surjective
  have hle:((Ideal.span {f}).restrictScalars E).map (Ideal.Quotient.mkₐ E A).toLinearMap ≤
    LinearMap.range (L.restrictScalars E):=by
   intro y hy
   obtain⟨g,hg,rfl⟩:=Submodule.mem_map.mp hy
   obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp (show g∈Ideal.span {f} from hg)
   exact⟨Ideal.Quotient.mk D q,rfl⟩
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
 | sup B C _ _ hB hC=>
  rw[Ideal.mul_sup,sup_le_iff] at hA
  letI:=hB hA.1
  letI:=hC hA.2
  rw[Submodule.restrictScalars_sup,Submodule.map_sup]
  exact Submodule.finite_sup _ _
theorem finite_spot{V:Submodule E A₄}(hV:V≤J.restrictScalars E)
  (P:Ideal A₄)(x:Fin 4→E)(n:ℕ):
  Module.Finite E (LinearMap.range (spot P J V x (n+1))):=by
 let A:=lands P J x (n+1)
 letI:=finite_image (J:=J) (x:=x) (n:=n) A le_sup_right
 have hle:LinearMap.range (spot P J V x (n+1)) ≤
   (J.restrictScalars E).map (Ideal.Quotient.mkₐ E A).toLinearMap:=by
  rw[spot,LinearMap.range_domRestrict]
  exact Submodule.map_mono hV
 exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
end Smooth18
open Smooth18
variable{ι:Type}{T:Finset ι}{u:ι→Fin 4→E}
 {V:Submodule E (MvPolynomial (Fin 4) E)}{z:ι}
theorem Separates.smooth_three
  (h:Separates (Ideal.span {R}) J V T u t)(hz:z∈T)
  (hp:(Ideal.span {R}).IsPrime)(hJ:¬ J≤Ideal.span {R})
  (hx:u z∈zeroLocus E (Ideal.span {R}))(hs:eval (u z) (pderiv 3 R)≠0):
  (t+2).choose 3≤ spotRank (Ideal.span {R}) J V (u z) t:=by
 cases t with
 | zero=>exact Nat.zero_le _
 | succ n=>
  let P:=Ideal.span {R}
  let x:=u z
  let A:=lands P J x (n+1)
  obtain⟨k,hk,hk'⟩:=minimal hp hx hJ
  obtain⟨f,hf,hf'⟩:=Set.not_subset.mp hk'
  have hA:A≤jet P x (k+(n+1)):=by
   refine sup_le le_sup_left ?_
   rw[mul_comm]
   exact(Ideal.mul_mono hk le_sup_right).trans (jet_mul_le P x k (n+1))
  let q:=(Ideal.Quotient.mkₐ E A).comp (param x)
  let L:=Ideal.Quotient.liftₐ (⊥ : Ideal A₃) q (by simp)
  let F:=((LinearMap.mulLeft E (Ideal.Quotient.mk A f)).comp
   L.toLinearMap).domRestrict (quotientDegreeLE ⊥ n)
  have hF (g:A₃) (hg:g.totalDegree≤n):
    F ⟨Ideal.Quotient.mk ⊥ g,mk_mem_quotientDegreeLE hg⟩ =
     Ideal.Quotient.mk A (f*param x g):=(map_mul (Ideal.Quotient.mk A) f (param x g)).symm
  have hinj:Function.Injective F:=by
   apply(injective_iff_map_eq_zero F).mpr
   rintro ⟨y,hy⟩ he
   obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hy
   rw[hF g hg,Ideal.Quotient.eq_zero_iff_mem] at he
   have hg':=param_zero hx hs hg (cancel hx hs (hk hf) hf' (hA he))
   apply Subtype.ext
   change Ideal.Quotient.mk ⊥ g=0
   rw[hg',map_zero]
  have hle:LinearMap.range F≤LinearMap.range (spot P J V x (n+1)):=by
   rintro _ ⟨⟨y,hy⟩,rfl⟩
   obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hy
   obtain⟨v,hv,he,_⟩:=h.split z hz _ (Ideal.mul_mem_right (param x g) J hf)
   rw[hF g hg]
   exact⟨⟨v,hv⟩,(Ideal.Quotient.eq.mpr he).symm⟩
  letI:=finite_spot h.included P x n
  have hr:=Submodule.finrank_mono hle
  rw[LinearMap.finrank_range_of_inj hinj,size_three] at hr
  exact hr
theorem Smooth18.cube_le(t:ℕ):t^3≤6*(t+2).choose 3:=by
 have h:=Nat.descFactorial_eq_factorial_mul_choose (t+2) 3
 rw[show Nat.factorial 3=6 by decide] at h
 rw[←h]
 simp only[Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,
  Nat.add_sub_cancel,Nat.add_sub_cancel_right,mul_one]
 rw[show t+2-1=t+1 by omega,show t^3=t*(t*t) by ring]
 exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
theorem Covered.card_smooth_three{F:ℕ→ℕ}{a:ℚ}
  (h:Covered (Ideal.span {R}) T u F)(hp:(Ideal.span {R}).IsPrime)
  (hx:∀z∈T,u z∈zeroLocus E (Ideal.span {R}))
  (hs:∀z∈T,eval (u z) (pderiv 3 R)≠0)(hF:Cap F 3 a):
  (T.card:ℚ)≤6*7^3*a:=by
 obtain⟨l,hl⟩:=h
 have hN (N:ℕ):T.card*N^3≤6*7^3*F (N+(l+7)):=by
  let t:=N/7+1
  obtain⟨J,V,hJ,hV,hw,hsep⟩:=hl t (N+(l+7)) (by unfold t;omega)
  have ht:T.card*(t+2).choose 3≤F (N+(l+7)):=by
   refine le_trans ?_ (hsep.total.trans hw)
   rw[←smul_eq_mul,←sum_const]
   exact sum_le_sum fun z hz=>hsep.smooth_three hz hp hJ (hx z hz) (hs z hz)
  calc
   T.card*N^3≤T.card*(7*t)^3:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold t;omega) _)
   _=7^3*(T.card*t^3):=by ring
   _≤7^3*(T.card*(6*(t+2).choose 3)):=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cube_le t))
   _=6*7^3*(T.card*(t+2).choose 3):=by ring
   _≤_:=Nat.mul_le_mul_left _ ht
 obtain⟨Q,hq,hc,he⟩:=hF
 let M:=Polynomial.C (T.card:ℚ)*Polynomial.X^3
 let L:=Polynomial.C (6*7^3:ℚ)*Polynomial.taylor ((l+7:ℕ):ℚ) Q
 have hm:M.natDegree≤3:=(Polynomial.natDegree_C_mul_le _ _).trans (by simp)
 have hl':L.natDegree≤3:=(Polynomial.natDegree_C_mul_le _ _).trans
   (by rw[Polynomial.natDegree_taylor];exact hq)
 have hcoeff:M.coeff 3≤L.coeff 3:=by
  apply Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm hl'
  obtain⟨N,h'⟩:=eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold M L
  rw[Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
   Polynomial.eval_mul,Polynomial.eval_C,Polynomial.taylor_eval,←Nat.cast_add]
  exact(show(T.card:ℚ)*n^3≤6*7^3*F (n+(l+7)) by exact_mod_cast hN n).trans
   (mul_le_mul_of_nonneg_left (h' _ (by omega)) (by positivity))
 unfold M L at hcoeff
 rw[Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,if_pos rfl,mul_one,
  Polynomial.coeff_C_mul,Polynomial.coeff_taylor_of_natDegree_le _ hq] at hcoeff
 exact hcoeff.trans (mul_le_mul_of_nonneg_left hc (by positivity))
end Aster71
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
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
theorem JetData.mid_ambientFreshWide
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)(ht:2379734000000*v₀^2*R.totalDegree<T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hW:(scalarMotion d R).Small Fin.val v₀)(hv₀:0<v₀):
  (scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∉Ideal.span {R}:=by
 intro hc
 have hp:=Ideal.isPrime_span_singleton_of_prime hq
 have hd:dim (Ideal.span {R})=3:=by
  have hh:=natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
  rw[Nat.card_eq_fintype_card,Fintype.card_fin] at hh
  exact Nat.succ.inj hh
 have hs (z:K) (hz:z∈T):j₀ z∈zeroLocus E (Ideal.span {R}):=by
  intro F hF
  rw[aeval_eq_eval]
  exact(Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
 have hm (z:K) (hz:z∈T):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z hz).full_regular (hv z hz) (ha z hz)
 have ht':Tangent ((scalarMotion d R).differential d) (Ideal.span {R}):=
  Tangent.principal (by rw[scalar_fixed];exact Ideal.zero_mem _)
 have hn:=hb.length
 have hx:=hr.bounds.2.2.1
 obtain⟨F,inst,φ,he,⟨g⟩⟩:=h.mid_assemble rfl hm hr (by omega) hp ht₀ hs ht'
  (by rw[scalar_rate,sub_self];exact Ideal.zero_mem _) hc
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hseen:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ e
  exact point_le fun i=>e i (g.orbit.lower i)
 have hG:R∈RingHom.ker φ:=he ▸ Ideal.mem_span_singleton_self R
 have hd':dim (RingHom.ker φ)=3:=he ▸ hd
 have hg:=g.covered (lifted E) hbase h rfl hm hseen (by rwa[←he]) hx (by omega)
 let L:=(affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hl:0<L:=leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hu:=g.scalar_rank (m:=2) hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
  hW (fun i hi=>by omega) hv₀ hG hR (chart_three hG hR hq.ne_zero) hd'
  (e:=10001*L/10000) (by change L<10001*L/10000;linarith)
  (a:=6938000000*(v₀:ℚ)^2*L) (by
   push_cast
   norm_num
   linarith only[show 0<(v₀:ℚ)^2*L by positivity])
 rw[←he] at hg
 have hh:=hg.card_smooth_three hp hs ha hu
 have he':(6:ℚ)*L=R.totalDegree:=by
  have hh':=affineDegree_span_singleton hq.ne_zero
  rw[he,affineDegree,show(affineHilbertPolynomial (RingHom.ker φ)).natDegree=3 from hd'] at hh'
  simpa[Nat.factorial,L] using hh'
 have hh':(T.card:ℚ)≤2379734000000*(v₀:ℚ)^2*R.totalDegree:=by
  rw[←he']
  convert hh using 1<;>ring
 exact(not_lt_of_ge hh') (by exact_mod_cast ht)
end Aster71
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
namespace Aster71
structure Ticket18(b s t price extra steps limit:ℕ):Prop where
 positive:0<steps
 small:steps<2130706433
 tangent:b*((37236*37236+2*37236)*s)≤ steps*limit
 vertical:3*limit≤49200*t
 room:(extra≤1240∧steps*1240≤extra*21000000) ∨
  (1240≤extra∧steps≤21000000+(extra-1240)*12158)
 cost:(1≤extra∧7745500000+117879*(extra-1)≤price^2) ∨
  (1240≤extra∧89000^2+117879*(extra-1240)≤price^2)
structure Reserve18(r:MidRate) (d b s t price extra steps limit:ℕ):Prop where
 ticket:Ticket18 b s t price extra steps limit
 upper:(r.c+1)*(r.surface+extra)≤price^2
 room:r.wt d+steps≤(r.x-18850)*(r.surface+extra)
variable{r:MidRate}{b s t price extra steps limit d l:ℕ}
theorem Ticket18.reserve(h:Ticket18 b s t price extra steps limit)(hr:r.Valid d):
  Reserve18 r d b s t price extra steps limit:=by
 obtain⟨_,hx,_,_,hc,_⟩:=hr.bounds
 obtain⟨hh,_,hp,_⟩:=hr.charges
 have hs:=hr.fresh_cost
 refine⟨h,?_,?_⟩
 · rcases h.cost with ⟨he,hcst⟩ | ⟨he,hcst⟩
   · have h₁:=Nat.mul_le_mul_right (extra-1) hc
     rw[Nat.mul_sub,Nat.mul_one] at h₁
     rw[Nat.mul_add]
     omega
   have hp':=hr.pole_product
   have h₁:=Nat.mul_le_mul_right (extra-1240) hc
   rw[Nat.mul_sub] at h₁
   rw[Nat.mul_add] at hp' ⊢
   omega
 rw[mul_comm r.surface] at hh
 rw[Nat.mul_add] at hs ⊢
 rcases h.room with ⟨he,hs'⟩ | ⟨he,hs'⟩
 · let x:=r.x-18850
   let r₁:=x*r.surface-r.wt d
   have hg:21000000≤r₁+x*1240:=by unfold r₁ x;omega
   have h₁:=hs'.trans (Nat.mul_le_mul_left _ hg)
   rw[mul_add,mul_comm extra r₁,←mul_assoc,mul_comm extra x] at h₁
   have h₂:=Nat.mul_le_mul_left r₁ he
   change r.wt d+steps≤x*r.surface+x*extra
   have h₃:r.wt d+r₁=x*r.surface:=by unfold r₁ x;omega
   omega
 have hx':12158≤r.x-18850:=by omega
 have h₂:=Nat.mul_le_mul_left (r.x-18850) he
 have h₁:=Nat.mul_le_mul_right (extra-1240) hx'
 rw[mul_comm 12158,Nat.mul_sub (r.x-18850)] at h₁
 omega
theorem Reserve18.money(h:Reserve18 r d b s t price extra steps limit):
  ((r.c+1:ℚ)/l)*((↑(r.surface+extra:ℕ):ℚ)/l)≤(price:ℚ)^2/(l:ℚ)^2:=by
 rw[div_mul_div_comm,pow_two (l:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast h.upper
end Aster71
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
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
variable{price extra steps limit:ℕ}
theorem Heavy.mid_weakerFresh{c:ℚ}(h:Heavy B₀ D T j₀ s v₀ l c (r.surface+extra)):
  Heavy B₀ D T j₀ s v₀ l c r.surface:=by
 refine⟨h.prime,h.dim_eq,h.sites,h.scale,h.left,h.right,h.pos,h.curves,?_⟩
 intro h'
 apply h.excess
 exact cap_mono h' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
   (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))
theorem Heavy.nv5N[CharP E 2130706433]
  (spec:Reserve18 r b.d b₀ s v₀ price extra steps limit)
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 3 n)
  (hm:∀z∈T,M.Regular d (j₀ z))
  (hs:Speeds B₀ l s v₀)(h₁:M.Small B₀.S s)
  (h₂:M.Small B₀.T v₀)
  (hv:M.value=0)(hs':v₀≤ s)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤39)
  (hsep:pderiv 3 R∉D)(hzero:Tangent (M.differential d) (Ideal.span {R}))
  (hf:M.mid_check d b ι u n r.x∉Ideal.span {R}):
  Tangent (M.differential d) D∧M.mid_check d b ι u n r.x∈D:=by
 let M₀:=M
 let Q:=M₀.mid_check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hw:18850<r.x:=by omega
 have he:=spec.room
 generalize hδ:(18850:ℕ)=δ₁ at hw he
 have hc:=Motion.controlled h₁ h₂ hm
 have hQ:Still (M₀.differential d) D steps Q:=h.still hfee
  (t:=r.x-δ₁) (by omega) he (hJ.mid_check hm hv b hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) hc.deriv
 refine⟨?_,hQ 0 spec.ticket.positive⟩
 have hvert:=spec.ticket.vertical
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤limit
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) (by decide) (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤limit:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 49200:=by
    constructor
    · rw[hs.first]
      exact(WeightCap.of_total hh).mono (by omega)
    rw[hs.second]
    exact(weight_ordinary (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.still ht' (t:=1) (by decide) (by omega)
    (fun z hz=>thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.ticket.small
 have hd:Q.totalDegree≤(37236*37236+2*37236)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:r.x≤37236:=hr.bounds.2.2.1.trans (by decide)
  have hw':r.wt b.d≤37236*37236+2*37236:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*limit:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.ticket.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.ticket.positive))
end Aster71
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
namespace Aster71
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:MidRate}{basis:f.MidBasis}
 {P:Ideal (MvPolynomial Coord E)}
variable{R:MvPolynomial Coord E}{c:ℚ}
structure MidSteady18(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.MidBasis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:MidRate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T (7*v)
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).mid_check d basis ι u n r.x∈P
theorem MidSteady18.reconstruct(h:MidSteady18 P T basis ι u d j n r B l s v Q)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.surface):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P=RingHom.ker φ ∧
   Nonempty (MidReconstruction φ basis ι u (scalarMotion d Q) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P h.heavy.prime
 have hD:φ (scalarMotion d Q).D≠0:=by
  have h₀:φ (pderiv 3 Q)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.surface:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.mid_pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
theorem MidSteady18.closed(h:MidSteady18 D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:0<v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*((7*v₀:ℕ):ℚ)*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) (by omega) h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   linarith only[show 0<(v₀:ℚ)*L by positivity])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply quick_scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end
section
theorem Motion.Small.nm9p{E:Type} [Field E]{M:Motion E (Fin 4)}
  {W:Fin 4→ℕ}{s v:ℕ}(h:M.Small W s)(hv:s≤v):M.Small W v:=
 ⟨h.denom.mono hv,h.rate.mono hv,fun i=>(h.velocity i).mono (Nat.add_le_add_left hv _),h.start.trans hv⟩
end
end Aster71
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
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
variable{price extra steps limit:ℕ}
theorem JetData.nmI1[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)
  (ht:2379734000000*w₀^2*b₀<T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s v₀)(hs':v₀≤ s)
  (hdeg:R.totalDegree≤b₀)(hmax:b₀≤39)
  (hW:(scalarMotion d R).Small Fin.val w₀)(hw₀:0<w₀)(hw:w₀≤7*v₀)
  (hquick:∀z∈T,M.Regular d (j₀ z))(hm:M.value=0)
  (hp₁:M.Small B₀.S s)(hp₂:M.Small B₀.T v₀)
  (hpar:Parallel d (Ideal.span {R}) M (scalarMotion d R))
  (hnorm:M.differential d M.D-M.D*M.R∈Ideal.span {R})
  (hzero:Tangent (M.differential d) (Ideal.span {R}))
  (ticket:Ticket18 b₀ s v₀ price extra steps limit):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((price:ℕ):ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have ht':=(Nat.mul_le_mul_left (2379734000000*w₀^2) hdeg).trans_lt ht
 have hf:=h.mid_ambientFreshWide hb hr ht₀ ht' hq hR hv ha hW hw₀
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have htβ:=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hzero':M.value=(scalarMotion d R).value:=hm
 have hc':=M.onCurve hquick (by rw[hm];exact h.init) h.constant h.unit h.char h.fresh
  h.inside h.inj hs.pos hp₁ hp₂ hs.horizontal hs.vertical
 have hcurve:RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c:ℚ)/6):=by
  refine hc'.mid_all hr (by omega) (by omega) ?_
  simpa only[Motion.flow,hm,eval_X] using h.values
 have spec:=ticket.reserve hr
 refine RateCap.mono ?_ (spec.money (l:=6))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hsep':M.D∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>(hquick z (hu hz)).unit (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.bounds;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hhP:Ideal.span {R}≤P) (hu:pderiv 3 R∉P) (hf₀:M.D∉P)
   (htan:Tangent (M.differential d) P):
   M.mid_check d b ι (ν Polynomial.X) n r.x∈P↔
   (scalarMotion d R).mid_check d b ι (ν Polynomial.X) n r.x∈P:=
   hpar.coupled_check hp hhP hf₀ (hp.mul_notMem hu hu) htan
    hnorm (scalar_rate d R) hzero' h.char b ι _ hb' (by omega)
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq) le_rfl
  (fun hx=>hsep (hD hx)) (fun hx=>hsep' (hD hx)) hzero).mp hf
 have hr':=fun z hz=>hquick z (hu hz)
 obtain⟨htan,hsing⟩:=hH.nv5N spec hr (by omega) (h.sub hu (le_refl 3))
  hr' hs hp₁ hp₂ hm hs' hD' hq hdeg hmax hsep hzero haux
 have hI:MidSteady18 D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R:=
  ⟨hH.mid_weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW.nm9p hw,hpar.tangent hp hD hsep' htan,
   (hcomp _ hp hD hsep hsep' htan).mp hsing⟩
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index (by decide)
  (by decide) hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end Aster71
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
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast Plane
variable{p e₀ m₀ c₀:ℕ}
def Runs18(R:MvPolynomial Coord E)(d:Derivation ℤ E E)
  (J:K→ Coord→E)(T:Finset K)(s t:ℕ):Prop:=
 ∃M:Motion E Coord,(∀z∈T,M.Regular d (J z))∧M.value=0 ∧
  M.Small (fun _=>1) s∧M.Small Fin.val t ∧
  Parallel d (Ideal.span {R}) M (scalarMotion d R)∧Normal d M ∧
  Tangent (M.differential d) (Ideal.span {R})
theorem Runs18.rate[CharP E 2130706433]
  (run:Runs18 R d j₀ T s v₀)
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht₀:1<T.card)
  (ht:2379734000000*(2*(w₀-3)+1)^2*b₀<T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s v₀)(hs':v₀≤ s)
  (hdeg:Law R 3 b₀ w₀)(hmax:b₀≤39)(hw:2*(w₀-3)+1≤7*v₀)
  (ticket:Ticket18 b₀ s v₀ p e₀ m₀ c₀):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((p:ℕ):ℚ)^2/(6:ℚ)^2):=by
 obtain⟨M,hh,hm,h₁,h₂,hpar,hnorm,hzero⟩:=run
 exact h.nmI1 hb hr ht₀ ht hq hR hv ha hs hs' hdeg.ordinary hmax
  (hdeg.second (by rfl)) (by omega) hw hh hm (by rw[hs.first];exact h₁)
  (by rw[hs.second];exact h₂) hpar (by rw[show _=_ from hnorm,sub_self];exact Ideal.zero_mem _) hzero ticket
variable(hj:JetData f ι u d j₀ T 3 n)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
include hj hv ha
theorem Runs18.ordinary(hdeg:Law R 3 b₀ w₀)(hs:0<s)(hs':2*(b₀-1)≤ s)
  (hw:2*(w₀-3)+1≤v₀):Runs18 R d j₀ T s v₀:=
 ⟨scalarMotion d R,fun z hz=>(hj.aligned z hz).full_regular (hv z hz) (ha z hz),
  rfl,hdeg.first hs hs',hdeg.second hw,fun _=>by rw[sub_self];exact Ideal.zero_mem _,
  scalar_rate d R,Tangent.principal (by rw[scalar_fixed];exact Ideal.zero_mem _)⟩
theorem Runs18.linear(hdeg:Law R 3 b₀ w₀)(hs:0<s)(hs':b₀-1≤ s)
  (hw:w₀-3+1≤v₀)(h₃:pderiv 3 (pderiv 3 R)=0):
  Runs18 R d j₀ T s v₀:=by
 refine⟨simple R d,fun z hz=>simple_regular (hj.aligned z hz) (hv z hz) (ha z hz) h₃,
  rfl,simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hs' hs,
  simple_small hdeg.index (after_index 3) hw (Nat.zero_le _),
  simple_parallel d R _,simple_global h₃ d,Tangent.principal ?_⟩
 change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
 rw[Implicit.delta_Q];exact Ideal.zero_mem _
theorem Runs18.fast{F₀ G₀:MvPolynomial Coord E}
  (hq:Quick d R F₀ G₀ s v₀)(hh:∀z∈T,eval (j₀ z) (pderiv 3 (pderiv 3 R))≠0):
  Runs18 R d j₀ T s v₀:=
 ⟨swift d F₀ G₀,fun z hz=>hq.samples (hj.aligned z hz) (hv z hz) (ha z hz) (hh z hz),
  rfl,hq.first,hq.second,hq.parallel,hq.normal,hq.invariant⟩
end Aster71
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
variable{p e₀ m₀ c₀:ℕ}
theorem nb1o(h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hs:0<t)(hs':t<s)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)(hmax:b≤39)(hw:2*(u₁-3)+1≤7*t)
  (run:Runs18 H g.d J I₀ s t)(ticket:Ticket18 b s t p e₀ m₀ c₀):
  ∃(B:Box Coord) (ξ:K→ Scale Φ),Tile B s t ∧
   Setting B H φ b u₁ 6 I₀ J ξ ((p:ℚ)^2) (117879/6):=by
 obtain⟨B,hB⟩:=tile hs hs'
 have hj:=g.jets_at h.inside
 have hm:=h.model hB.toRoom
 have hv:=run.rate hj g.properties g.rates ht₀ ht h.prime hR h.vanishes he
  hB.speed hs'.le hm.law hmax hw ticket
 have h₁:∀z∈I₀,H∈thick (J z) 1:=fun z hz=>by
  rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 obtain⟨M,hq,hm',h1,h2,_⟩:=run
 have hc':=M.onCurve hq (by rw[hm'];exact hj.init) hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hB.speed.pos (by rw[hB.speed.first];exact h1)
   (by rw[hB.speed.second];exact h2) hB.speed.horizontal hB.speed.vertical
 have hb:=g.rates.bounds
 have hc:RateCap (B.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((g.rate.c:ℚ)/6):=by
  refine hc'.mid_all g.rates (by omega) (by omega) ?_
  simpa only[Motion.flow,hm',eval_X] using hj.values
 have hn:g.rate.c≤117879:=by omega
 have hT:B.Scene H I₀ J (fun _=>1) ((p:ℚ)^2/(6:ℚ)^2) (117879/(6:ℚ)):=
  ⟨h.prime,hB.toStandard,h₁,h₂,hv,hc.mono (by gcongr;exact_mod_cast hn),by positivity,by positivity⟩
 obtain⟨v,hv⟩:=has_setting (A₀:=((p:ℚ)^2)) (l₀:=6) hφ hf hm
  (by decide) (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
end Aster71.Swell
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
namespace Aster71.Swell.MidPlane18
open Deck Gauge Pool Finset Module
open scoped Classical Pointwise
open MvPolynomial Koala73.Geometry Koala73.Protocol Layers Census Plane
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP E 2130706433]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
 {b:ℕ}{d:Derivation ℤ E E}
end Aster71.Swell.MidPlane18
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
structure Lane18 where
 q:ℕ
 s:ℕ
 t:ℕ
 mult:ℕ
 hazard:ℕ
 price:ℕ
deriving DecidableEq
namespace Lane18
structure Allowed(b u:ℕ) (row:Lane18):Prop where
 positive:0<row.t
 spacing:row.t<row.s
 maximum:b≤39
 speed:2*(u-3)+1≤7*row.t
 ticket:∃e m c,Ticket18 b row.s row.t row.price e m c
def Fitted(φ:MvPolynomial Coord E →ₐ[E] Φ)(H:MvPolynomial Coord E)
  (d:Derivation ℤ E E)(J:K→ Coord→E)(I₀:Finset K)(row:Lane18):Prop:=
 (∃δ:Derivation ℤ Φ Φ,Follows φ H d δ∧Plane.Multiplicity φ δ row.mult) ∧
 Banner.width H≤row.q ∧
 ((row.hazard=1∧pderiv 3 (pderiv 3 H)=0)∨row.hazard=2) ∧
 Runs18 H d J I₀ row.s row.t
theorem Fitted.setup{row:Lane18}
  (h:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)(fit:Fitted φ H g.d J I₀ row)(ok:Allowed b u₁ row):
  ∃(B:Box Coord) (ξ:K→ Scale Φ),Tile B row.s row.t ∧
   Setting B H φ b u₁ 6 I₀ J ξ ((row.price:ℚ)^2) (117879/6):=by
 obtain⟨e,m,c,hc⟩:=ok.ticket
 exact nb1o h g hφ hf ok.positive ok.spacing he ht₀ ht hR ok.maximum ok.speed fit.2.2.2 hc
variable(g:MidConcrete k₀ family J)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (he₂:pderiv 3 (pderiv 3 H)≠0→ ∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
include hφ hf he he₂
end Lane18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Aster71.Swell.Lane18
set_option backward.isDefEq.respectTransparency false
open Deck Gauge Koala73.Geometry
variable{row:Lane18}{a b u w i j m n t l e p k y:ℕ}{μ τ:ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
def pairPrice(row:Lane18)(b u a w:ℕ):ℚ:=
 (row.price:ℚ)^2*Census.mixed row.s row.t b u a w
theorem ticket_pair(row:Lane18){B:Box (Fin 4)}
  (hB:Tile B row.s row.t)(b u a w:ℕ):
  ticket B 6 b u ((row.price:ℚ)^2) a w=pairPrice row b u a w:=by
 unfold ticket Aster71.Layers.charge pairPrice
 rw[hB.x,hB.y]
 unfold Census.mixed
 push_cast
 ring
def gross(row:Lane18)(b u a w:ℕ):ℕ:=
 row.price^2*row.t*((6*u*a+6*w*b)*row.t+12*u*w*row.s-11*u*w*row.t)
def bill(row:Lane18)(b u a w:ℕ):ℕ:=
 (gross row b u a w+35999999)/36000000
def both(row:Lane18)(b u a w l:ℕ):ℕ:=2*l*bill row b u a w
def drift(row:Lane18)(b u l:ℕ):ℕ:=l*bill row b u (b-1) (u-2)
private theorem gross_eq(ok:Allowed b u row)(a w:ℕ):
  (gross row b u a w:ℚ)=36*pairPrice row b u a w:=by
 have he:11*u*w*row.t≤(6*u*a+6*w*b)*row.t+12*u*w*row.s:=by
  refine(Nat.mul_le_mul_left _ ok.spacing.le).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold gross pairPrice
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold Census.mixed
 push_cast
 ring
private theorem pairPrice_le(ok:Allowed b u row)(a w:ℕ):
  pairPrice row b u a w≤1000000*(bill row b u a w:ℚ):=by
 have he:=gross_eq ok a w
 have hh:(gross row b u a w:ℚ)≤36000000*(bill row b u a w:ℚ):=by
  exact_mod_cast (show gross row b u a w≤36000000*bill row b u a w by unfold bill;omega)
 linarith only[he,hh]
def cutTest(p m n t x y z r:ℕ):Bool:=
 decide (1074*(m+n*x)*(y*z)+t*(x*r)<p*(x*r)*(y*z))
def nodeTest(row:Lane18)(b u a w l e p k y:ℕ):Bool:=
 let m:=both row b u a w l
 let n:=drift row b u l
 decide (0<k∧1074*k<y∧y≤1074*l) &&
  cutTest p (1074*(m+n)) n (39*1074*m*47224) y (y-1074*k) (38*y+40*1074*k) y &&
  cutTest p (1074*(m+n)) n (39*1074*(m*row.hazard)*y) y (y-1074*k) ((38*y+40*1074*k)*e) y
private theorem cut_sound{r:ℕ}(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:cutTest p m n t i j k r=true):Cut p m n t i j k ((r:ℚ)/1074):=by
 simp only[cutTest,decide_eq_true_eq] at h
 have he:1074*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(p:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
private def Slash(p m n k:ℕ)(μ τ:ℚ):Prop:=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.auctionWidth μ τ k*(τ-k))<p
private theorem slash(hk:0<k)(ha:1074*k<y)(he:0<e)
  (hc:cutTest p (1074*(m+n)) n (39*1074*m*47224) y (y-1074*k) (38*y+40*1074*k) y=true)
  (hd:cutTest p (1074*(m+n)) n (39*1074*(m*t)*y) y (y-1074*k)
   ((38*y+40*1074*k)*e) y=true):
  Slash p m n k (1074/max 47224 ((t:ℚ)*y/e)) (y/1074):=by
 have hy:=(Nat.zero_le _).trans_lt ha
 have h₀:=cut_sound hy (Nat.sub_pos_of_lt ha)
  (show 0<38*y+40*1074*k by positivity) hy hc
 have h₁:=cut_sound hy (Nat.sub_pos_of_lt ha)
  (show 0<(38*y+40*1074*k)*e by positivity) hy hd
 unfold Cut at h₀ h₁
 rw[Nat.cast_sub ha.le] at h₀ h₁
 push_cast at h₀ h₁
 have hpay:(1074:ℚ)*(m+n)/(y*(y/1074))=((m:ℚ)+n)/((y/1074)*(y/1074)):=by ring
 rw[hpay] at h₀ h₁
 have hk':(0:ℚ)<k:=by exact_mod_cast hk
 have hp:(1074:ℚ)*k<y:=by exact_mod_cast ha
 have hf:=sub_pos.mpr hp
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hy':(0:ℚ)<y:=by exact_mod_cast hy
 have hsmall:(1074:ℚ)/max 47224 ((t:ℚ)*y/e)≤1/40:=by
  have hm:(47224:ℚ)≤ max 47224 ((t:ℚ)*y/e):=le_max_left ..
  rw[div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
  linarith only[hm]
 have hR:(y:ℚ)/1074-k=(y-1074*k)/1074:=by ring
 unfold Slash
 rw[Gauge.auctionWidth,ite_eq_left hsmall,Gauge.discreteWidth,hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) h₁
   field_simp
  <;>ring
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) h₀
   field_simp
  <;>ring
private theorem toll(ok:Allowed b u row)(hl:l<4000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)
  (hh:Slash p (both row b u a w l) (drift row b u l) k μ τ):
  Deck.auctionCost l k μ τ (pairPrice row b u a w) (pairPrice row b u (b-1) (u-2)) ≤
   1000000*((p:ℚ)+4):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.auctionWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.auctionWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*pairPrice row b u a w≤1000000*(both row b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (pairPrice_le ok a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*pairPrice row b u (b-1) (u-2)≤1000000*x*(drift row b u l:ℚ):=by
  unfold drift
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (pairPrice_le ok (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤4000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift row b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both row b u a w l:ℚ)+1000000*(τ+1)*(drift row b u l:ℚ))/(τ*τ) =
   1000000*(((both row b u a w l:ℚ)+drift row b u l)/(τ*τ)+(drift row b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both row b u a w l:ℚ)+drift row b u l)/(τ*τ)+(drift row b u l:ℚ)/τ+
  (both row b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
theorem node_sound(h:nodeTest row b u a w l e p k y=true)
  (he:0<e)(hl:l<4000000)(ok:Allowed b u row):
  ∃μ τ κ:ℚ,0<μ∧0<k∧(k:ℚ)<τ∧τ≤l∧47224≤κ∧κ*μ=1074 ∧
   κ*(μ*τ)≤y∧row.hazard*(μ*τ)≤e ∧
   Deck.auctionCost l k μ τ (pairPrice row b u a w) (pairPrice row b u (b-1) (u-2)) ≤
    1000000*((p:ℚ)+4):=by
 simp only[nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 let κ:ℚ:=max 47224 ((row.hazard:ℚ)*y/e)
 have hκ:47224≤κ:=le_max_left ..
 have hκ':0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have hμ:0<1074/κ:=by positivity
 have hτ:(k:ℚ)<y/1074:=by
  have ha':(1074:ℚ)*k<y:=by exact_mod_cast ha
  linarith only[ha']
 refine⟨1074/κ,y/1074,κ,hμ,hk,hτ,?_,hκ,?_,?_,?_,toll ok hl hμ hk hτ
  (slash hk ha he h₀ h₁)⟩
 · have hb':(y:ℚ)≤1074*l:=by exact_mod_cast hb
   linarith only[hb']
 · field_simp
 · exact le_of_eq (by field_simp)
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hz:(row.hazard:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
 field_simp
 linarith only[hz]
def atom {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.casesOn (Nat.add x 1) (f 0) f
theorem atom_eq {α : Type} (x : ℕ) (f : ℕ → α) : atom x f = f x := rfl
def fastNode (mn n m1 m2 e p l k y : ℕ) : Bool :=
 atom (Nat.mul 1074 k) fun k1074 =>
 Nat.blt 0 k && Nat.blt k1074 y && Nat.ble y (Nat.mul 1074 l) &&
 atom (Nat.sub y k1074) fun dy =>
 atom (Nat.add (Nat.mul 38 y) (Nat.mul 40 k1074)) fun y2 =>
 atom (Nat.mul y y) fun yy =>
 atom (Nat.mul 1074 (Nat.add mn (Nat.mul n y))) fun lhsA =>
 atom (Nat.mul p yy) fun pyy =>
 atom (Nat.mul dy y2) fun dyy =>
 Nat.blt (Nat.add (Nat.mul lhsA dyy) (Nat.mul m1 yy)) (Nat.mul pyy dyy) &&
 atom (Nat.mul dyy e) fun dyye =>
 Nat.blt (Nat.add (Nat.mul lhsA dyye) (Nat.mul (Nat.mul m2 y) yy)) (Nat.mul pyy dyye)
theorem fastNode_eq (row : Lane18) (b u a w l e p k y : ℕ) :
  fastNode (Nat.mul 1074 (Nat.add (both row b u a w l) (drift row b u l)))
   (drift row b u l) (Nat.mul (Nat.mul (Nat.mul 39 1074) (both row b u a w l)) 47224)
   (Nat.mul (Nat.mul 39 1074) (Nat.mul (both row b u a w l) row.hazard)) e p l k y =
  nodeTest row b u a w l e p k y := by
 unfold fastNode nodeTest cutTest
 generalize both row b u a w l = m
 generalize drift row b u l = n
 generalize row.hazard = hz
 repeat rw [atom_eq]
 apply Bool.eq_iff_iff.mpr
 simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq, and_assoc]
 have h0 : 40 * (1074 * k) = 40 * 1074 * k := by ring
 have h1 : (y - 1074 * k) * (38 * y + 40 * 1074 * k) * e = (y - 1074 * k) * ((38 * y + 40 * 1074 * k) * e) := by ring
 change (0 < k ∧ 1074 * k < y ∧ y ≤ 1074 * l ∧
   1074 * (1074 * (m + n) + n * y) * ((y - 1074 * k) * (38 * y + 40 * (1074 * k))) + 39 * 1074 * m * 47224 * (y * y) <
    p * (y * y) * ((y - 1074 * k) * (38 * y + 40 * (1074 * k))) ∧
   1074 * (1074 * (m + n) + n * y) * ((y - 1074 * k) * (38 * y + 40 * (1074 * k)) * e) + 39 * 1074 * (m * hz) * y * (y * y) <
    p * (y * y) * ((y - 1074 * k) * (38 * y + 40 * (1074 * k)) * e)) ↔ _
 rw [h0, h1]
end Aster71.Swell.Lane18
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Aster71.Swell.Tiers
set_option backward.isDefEq.respectTransparency false
open Finset
variable{o:Tiers}{row:Lane18}{b u a w l e p loss q n:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
private def nb2x(row:Lane18)(b u a w l e p loss k y:ℕ):Bool:=
 decide (loss=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
  (2130706433+1)*l≤loss*(k+1))) &&
 Lane18.nodeTest row b u a w l e p k y
def test18(o:Tiers)(row:Lane18)(b u a w l e p loss:ℕ):Bool:=
 decide (0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult) &&
 (valid o.z o.levels &&
  Tests.check (fun q=>decide ((Biv.massFast a w-Biv.massFast (a-b) (w-u))*o.z ≤
   o.cap+rebate a w b u o.z (q+3) o.levels)) (min u row.q-2)) &&
 nb2x row b u a w l e p loss (row.q*w/(6*row.mult)) o.z &&
 o.levels.all (fun t=>
  let k:=t.1/row.mult
  decide (t.1+1≤row.mult*(k+1)) && nb2x row b u a w l e p loss k t.2)
theorem base18(hp:o.test18 row b u a w l e p loss=true):
  0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult:=by
 simp only[test18,Bool.and_eq_true,decide_eq_true_eq] at hp
 exact hp.1.1.1
theorem node18(hp:o.test18 row b u a w l e p loss=true)
  (hqu:q≤u)(hqr:q≤row.q)(h3:3≤q)(hn:n≤w):
  ∃k:ℕ,q*n<6*row.mult*(k+1) ∧
   (loss=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
    (2130706433+1)*l≤loss*(k+1))) ∧
   Lane18.nodeTest row b u a w l e p k (o.rowFee w u q n)=true:=by
 simp only[test18,nb2x,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨⟨_,_,_,_,_,_,_,hm⟩,_⟩,hz⟩,ht⟩:=hp
 unfold rowFee
 generalize o.levels=xs at ht ⊢
 induction xs with
 | nil=>
  refine⟨row.q*w/(6*row.mult),?_,hz⟩
  exact(Nat.mul_le_mul hqr hn).trans_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos (by decide) hm))
 | cons t xs ih=>
  simp only[List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ht
  rw[feeAt]
  split
  · rename_i h
    have hx:n≤(6*t.1+5)/q:=le_trans h (min_le_right ..)
    have hy:=(Nat.le_div_iff_mul_le (by omega:0<q)).mp hx
    rw[Nat.mul_comm n] at hy
    refine⟨t.1/row.mult,?_,ht.1.2⟩
    rw[Nat.mul_assoc]
    exact(show q*n<6*(t.1+1) by omega).trans_le (Nat.mul_le_mul_left 6 ht.1.1)
  exact ih ht.2
theorem bound18(hp:o.test18 row b u a w l e p loss=true)
  (hqu:q≤u)(hqr:q≤row.q)(h3:3≤q)
  (hf:∀t,(Banner.row (a-b) (w-u) q t).card≤(Banner.row a w 0 t).card):
  (∑t∈range (w+1),Banner.increment a w b u q t*o.rowFee w u q t)≤o.cap:=by
 simp only[test18,Bool.and_eq_true,decide_eq_true_eq] at hp
 obtain⟨⟨⟨⟨_,_,ha,hu,hr,_⟩,hv,hc⟩,_⟩,_⟩:=hp
 have hs:=savings hf ha hr h3 hqu hu hv
 have ht:=of_decide_eq_true (Tests.checked hc (show q-3< min u row.q-2 by omega))
 rw[Nat.sub_add_cancel h3] at ht
 exact Nat.le_of_add_le_add_right (hs.trans ht)
end Aster71.Swell.Tiers
end
end
