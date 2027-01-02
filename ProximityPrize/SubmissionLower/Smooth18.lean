import ProximityPrize.SubmissionLower.Arc005
import Mathlib.RingTheory.Filtration
/-! A direct local length bound on a smooth hypersurface in affine four-space.
The three lower coordinates give a basis of each truncated local ring. At a
point where an ideal J has order k, multiplying this basis by an element of
order k gives independent classes in J modulo the t-th point-ideal power
times J. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
local notation "A₄" => MvPolynomial (Fin 4) E
local notation "A₃" => MvPolynomial (Fin 3) E
variable{R f g:MvPolynomial (Fin 4) E}{x:Fin 4→E}{P J:Ideal (MvPolynomial (Fin 4) E)}{n k t:ℕ}
namespace uIk
/-- The filtration on the local ring, written before taking the quotient. -/
def jet(P:Ideal A₄)(x:Fin 4→E)(n:ℕ):Ideal A₄:=P⊔afE x n
theorem uIn(P:Ideal A₄)(x:Fin 4→E){a b:ℕ}(h:a≤b):
  jet P x b≤jet P x a:=sup_le_sup_left (al0 x h) _
theorem uIo(P:Ideal A₄)(x:Fin 4→E)(a b:ℕ):
  jet P x a*jet P x b≤jet P x (a+b):=by
 unfold jet
 rw[Ideal.sup_mul,Ideal.mul_sup (afE x a)]
 refine sup_le (Ideal.mul_le_left.trans le_sup_left)
  (sup_le (Ideal.mul_le_right.trans le_sup_left) ?_)
 exact(Ideal.mul_le.mpr fun _ hf _ hg=>al1 hf hg).trans le_sup_right
def param(x:Fin 4→E):A₃ →ₐ[E] A₄:=aeval fun i=>offset x i.castSucc
theorem uIq{p:A₃}(i:Fin 3)(h:f-param x p∈jet P x n):
  offset x i.castSucc*f-param x (MvPolynomial.X i*p)∈jet P x (n+1):=by
 rw[map_mul,show param x (MvPolynomial.X i)= offset x i.castSucc by simp[param],
  ←mul_sub,add_comm n 1]
 exact uIo P x 1 n (Ideal.mul_mem_mul (Ideal.mem_sup_right (apq _ _)) h)
/-- A polynomial of degree at most n represents each n-jet. -/
theorem h5B(hx:x∈zeroLocus (k:=E) E P) (hR:R∈P)
  (hs:eval x (pderiv 3 R)≠0)(n:ℕ)(f:A₄):
  ∃p:A₃,p.totalDegree≤n∧f-param x p∈jet P x (n+1):=by
 induction n generalizing f with
 | zero=>
  refine⟨C (eval x f),by simp,Ideal.mem_sup_right ?_⟩
  rw[afF]
  simp[param,aeval_eq_eval]
 | succ n ih=>
  let D:=afE x 1
  let B:=Ideal.span {offset x 0}⊔Ideal.span {offset x 1}⊔Ideal.span {offset x 2}
  have hD:D^1≤P⊔B⊔D^(1+1):=by
   rw[pow_one]
   apply apB hx hR hs (le_sup_left.trans le_sup_left) le_sup_right
   intro i
   apply Ideal.mem_sup_left
   apply Ideal.mem_sup_right
   fin_cases i
   · exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
   · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
   · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hB:D≤jet P x (n+2)⊔B:=by
   have hh:=aoK hD (n+2)
   rw[pow_one,sup_right_comm] at hh
   unfold jet
   rwa[anC]
  have hf:f-C (eval x f)∈D:=by rw[show D=afE x 1 from rfl,afF];simp[aeval_eq_eval]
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
   (Ideal.add_mem _ (uIq 0 hp') (uIq 1 hq')) (uIq 2 hr'))
theorem uIt(x:Fin 4→E)(n:ℕ):
  amX ⊥ x n=(n+4).choose 4:=by
 have hs:amX ⊥ x n=affineHilbertFunction (⊥ : Ideal A₄) n:=by
  simpa only[volume,sum_singleton,card_singleton,one_mul] using apU {x} n
 rw[hs,affineHilbertFunction_bot,Nat.card_eq_fintype_card,Fintype.card_fin]
theorem uIv(E:Type)[Field E](n:ℕ):
  Module.finrank E (quotientDegreeLE (⊥ : Ideal (MvPolynomial (Fin 3) E)) n) =
   (n+3).choose 3:=by
 simpa only[affineHilbertFunction,Nat.card_eq_fintype_card,Fintype.card_fin] using
  affineHilbertFunction_bot (σ:=Fin 3) (k:=E) n
/-- A principal equation can remove at most all jets of one degree less. -/
theorem uIu(hx:x∈zeroLocus E (Ideal.span {R}))(n:ℕ):
  (n+3).choose 3≤amX (Ideal.span {R}) x n:=by
 have hP:Ideal.span {R}≤afE x 1:=fun f hf=>afF.mpr (hx _ hf)
 cases n with
 | zero=>
  have he:amX (Ideal.span {R}) x 0=amX ⊥ x 0:=by
   rw[amX,amX,bot_sup_eq,sup_eq_right.mpr hP]
  rw[he,uIt]
  decide
 | succ n=>
  have hh:=a4q ⊥ ⊥ R x n 1 bot_le (hP (Ideal.mem_span_singleton_self _))
  rw[bot_sup_eq,uIt,uIt,show n+1+4=(n+4).succ by omega,
   Nat.choose_succ_succ (n+4) 3] at hh
  rw[show n.succ+3=n+4 by omega]
  exact Nat.le_of_add_le_add_right hh
/-- The dimension comparison makes the degree-bounded representatives unique. -/
theorem uIr(hx:x∈zeroLocus E (Ideal.span {R}))
  (hs:eval x (pderiv 3 R)≠0){p:A₃}(hp:p.totalDegree≤n)
  (he:param x p∈jet (Ideal.span {R}) x (n+1)):p=0:=by
 let A:=jet (Ideal.span {R}) x (n+1)
 let q:=(Ideal.Quotient.mkₐ E A).comp (param x)
 let L:=Ideal.Quotient.liftₐ (⊥ : Ideal A₃) q (by simp)
 let F:=L.toLinearMap.domRestrict (quotientDegreeLE ⊥ n)
 letI:Module.Finite E (A₄ ⧸ A):=apK (Ideal.span {R}) x n
 have hsur:Function.Surjective F:=by
  intro y
  obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective y
  obtain⟨g,hg,hg'⟩:=h5B hx (Ideal.mem_span_singleton_self _) hs n f
  exact⟨⟨Ideal.Quotient.mk ⊥ g,mk_mem_quotientDegreeLE hg⟩,(Ideal.Quotient.eq.mpr hg').symm⟩
 have hfin:Module.finrank E (quotientDegreeLE (⊥ : Ideal A₃) n) =
   Module.finrank E (A₄ ⧸ A):=by
  refine le_antisymm ?_ (LinearMap.finrank_le_finrank_of_surjective hsur)
  rw[uIv]
  exact uIu hx n
 have hinj:Function.Injective F:=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsur
 have hz:(⟨Ideal.Quotient.mk ⊥ p,mk_mem_quotientDegreeLE hp⟩:
   quotientDegreeLE (⊥ : Ideal A₃) n)=0:=
  (injective_iff_map_eq_zero F).mp hinj _ (Ideal.Quotient.eq_zero_iff_mem.mpr he)
 have hh:Ideal.Quotient.mk (⊥ : Ideal A₃) p=0:=congrArg Subtype.val hz
 exact Ideal.Quotient.eq_zero_iff_mem.mp hh
/-- Replacing a factor of exact order k by its degree-k representative
changes a product with an order-n element only in order k+n+1. -/
theorem uIs(hx:x∈zeroLocus E (Ideal.span {R}))
  (hs:eval x (pderiv 3 R)≠0)
  (hf:f∈jet (Ideal.span {R}) x k)(hf':f∉jet (Ideal.span {R}) x (k+1))
  (hg:g∈jet (Ideal.span {R}) x n)(hg':g∉jet (Ideal.span {R}) x (n+1)):
  f*g∉jet (Ideal.span {R}) x (k+n+1):=by
 intro hz
 let P:=Ideal.span {R}
 obtain⟨p,hp,hu⟩:=h5B hx (Ideal.mem_span_singleton_self _) hs k f
 obtain⟨q,hq,hv⟩:=h5B hx (Ideal.mem_span_singleton_self _) hs n g
 have hp':p≠0:=by intro e;apply hf';simpa[e] using hu
 have hq':q≠0:=by intro e;apply hg';simpa[e] using hv
 have hpk:param x p∈jet P x k:=by
  have hh:=Ideal.sub_mem _ hf (uIn P x (Nat.le_succ k) hu)
  rwa[sub_sub_cancel] at hh
 have h1:=uIo P x (k+1) n (Ideal.mul_mem_mul hu hg)
 have h2:=uIo P x k (n+1) (Ideal.mul_mem_mul hpk hv)
 rw[show k+1+n=k+n+1 by omega] at h1
 apply mul_ne_zero hp' hq'
 apply uIr hx hs ((totalDegree_mul ..).trans (Nat.add_le_add hp hq))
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
theorem uIp(P:Ideal A₄)(x:Fin 4→E):jet P x 0= ⊤ := by
 apply top_unique
 exact le_sup_of_le_right (fun _ _=>aku.mpr fun _ h=>(Nat.not_lt_zero _ h).elim)
/-- Krull intersection in the coordinate domain ensures that every
nonzero ideal has an element of finite minimal order at the point. -/
theorem minimal(hp:P.IsPrime)(hx:x∈zeroLocus E P)(hJ:¬ J≤P):
  ∃k,J≤jet P x k∧ ¬ J≤jet P x (k+1):=by
 letI:P.IsPrime:=hp
 let D:=(afE x 1).map (Ideal.Quotient.mk P)
 have hD:D≠ ⊤ := by
  intro h
  have h1:(1:A₄ ⧸ P)∈D:=(Ideal.eq_top_iff_one _).mp h
  obtain⟨r,hr,hr'⟩:=(Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
  have he:r-1∈P:=Ideal.Quotient.eq.mp (hr'.trans (map_one _).symm)
  have hh:=hx _ he
  rw[map_sub,afF.mp hr,map_one] at hh
  simpa using hh
 have hex:∃n, ¬ J≤jet P x n:=by
  by_contra! h
  apply hJ
  intro f hf
  have hh:Ideal.Quotient.mk P f∈ ⨅ i:ℕ,D^i:=by
   apply Ideal.mem_iInf.mpr
   intro i
   have h':=Ideal.mem_map_of_mem (Ideal.Quotient.mk P) (h i hf)
   rw[jet,Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,anC,Ideal.map_pow] at h'
   exact h'
  rw[Ideal.iInf_pow_eq_bot_of_isDomain D hD] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp hh
 obtain⟨n,hn⟩:=hex
 obtain⟨k,_,hk⟩:=first (F:=fun i=>J≤jet P x i) (by rw[uIp];exact le_top) hn
 exact⟨k,hk⟩
theorem cancel(hx:x∈zeroLocus E (Ideal.span {R}))(hs:eval x (pderiv 3 R)≠0)
  (hf:f∈jet (Ideal.span {R}) x k)(hf':f∉jet (Ideal.span {R}) x (k+1))
  (he:f*g∈jet (Ideal.span {R}) x (k+t)):g∈jet (Ideal.span {R}) x t:=by
 by_contra hn
 obtain⟨d,hd,hg,hg'⟩:=first (F:=fun i=>g∈jet (Ideal.span {R}) x i)
  (by rw[uIp];exact Submodule.mem_top) hn
 exact uIs hx hs hf hf' hg hg' (uIn _ _ (by omega) he)
/-- An ideal killed by the (n+1)-st power of the point ideal after
projection has finite-dimensional image. It suffices to check one generator. -/
theorem finite_image(A:Ideal A₄)(hA:afE x (n+1)*J≤A):
  Module.Finite E ((J.restrictScalars E).map (Ideal.Quotient.mkₐ E A).toLinearMap):=by
 have hJ:J.FG:=IsNoetherian.noetherian J
 induction J,hJ using Submodule.fg_induction with
 | singleton f=>
  let D:=afE x (n+1)
  let L:(A₄ ⧸ D) →ₗ[A₄] (A₄ ⧸ A):=
   Submodule.liftQ D
    ((Ideal.Quotient.mkₐ A₄ A).toLinearMap.comp (LinearMap.mulLeft A₄ f))
    (by
     intro p hp
     rw[LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem,mul_comm]
     exact hA (Ideal.mul_mem_mul hp (Ideal.mem_span_singleton_self _)))
  let H:=(kX5 x n).some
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
theorem uIm{V:Submodule E A₄}(hV:V≤J.restrictScalars E)
  (P:Ideal A₄)(x:Fin 4→E)(n:ℕ):
  Module.Finite E (LinearMap.range (aoH P J V x (n+1))):=by
 let A:=aoi P J x (n+1)
 letI:=finite_image (J:=J) (x:=x) (n:=n) A le_sup_right
 have hle:LinearMap.range (aoH P J V x (n+1)) ≤
   (J.restrictScalars E).map (Ideal.Quotient.mkₐ E A).toLinearMap:=by
  rw[aoH,LinearMap.range_domRestrict]
  exact Submodule.map_mono hV
 exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
end uIk
open uIk
variable{ι:Type}{T:Finset ι}{u:ι→Fin 4→E}
 {V:Submodule E (MvPolynomial (Fin 4) E)}{z:ι}
/-- Each smooth point charges the whole three-dimensional jet space,
including when the separated ideal vanishes at that point. -/
theorem anO.uIw
  (h:anO (Ideal.span {R}) J V T u t)(hz:z∈T)
  (hp:(Ideal.span {R}).IsPrime)(hJ:¬ J≤Ideal.span {R})
  (hx:u z∈zeroLocus E (Ideal.span {R}))(hs:eval (u z) (pderiv 3 R)≠0):
  (t+2).choose 3≤aoI (Ideal.span {R}) J V (u z) t:=by
 cases t with
 | zero=>exact Nat.zero_le _
 | succ n=>
  let P:=Ideal.span {R}
  let x:=u z
  let A:=aoi P J x (n+1)
  obtain⟨k,hk,hk'⟩:=minimal hp hx hJ
  obtain⟨f,hf,hf'⟩:=Set.not_subset.mp hk'
  have hA:A≤jet P x (k+(n+1)):=by
   refine sup_le le_sup_left ?_
   rw[mul_comm]
   exact(Ideal.mul_mono hk le_sup_right).trans (uIo P x k (n+1))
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
   have hg':=uIr hx hs hg (cancel hx hs (hk hf) hf' (hA he))
   apply Subtype.ext
   change Ideal.Quotient.mk ⊥ g=0
   rw[hg',map_zero]
  have hle:LinearMap.range F≤LinearMap.range (aoH P J V x (n+1)):=by
   rintro _ ⟨⟨y,hy⟩,rfl⟩
   obtain⟨g,hg,rfl⟩:=mem_quotientDegreeLE.mp hy
   obtain⟨v,hv,he,_⟩:=h.split z hz _ (Ideal.mul_mem_right (param x g) J hf)
   rw[hF g hg]
   exact⟨⟨v,hv⟩,(Ideal.Quotient.eq.mpr he).symm⟩
  letI:=uIm h.included P x n
  have hr:=Submodule.finrank_mono hle
  rw[LinearMap.finrank_range_of_inj hinj,uIv] at hr
  exact hr
theorem uIk.uIl(t:ℕ):t^3≤6*(t+2).choose 3:=by
 have h:=Nat.descFactorial_eq_factorial_mul_choose (t+2) 3
 rw[show Nat.factorial 3=6 by decide] at h
 rw[←h]
 simp only[Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,
  Nat.add_sub_cancel,Nat.add_sub_cancel_right,mul_one]
 rw[show t+2-1=t+1 by omega,show t^3=t*(t*t) by ring]
 exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
/-- We can evaluate the original cap at N + l + 7 by using t = N/7 + 1.
A fixed translation leaves the cubic coefficient unchanged. -/
theorem anK.nbc{F:ℕ→ℕ}{a:ℚ}
  (h:anK (Ideal.span {R}) T u F)(hp:(Ideal.span {R}).IsPrime)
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
   exact sum_le_sum fun z hz=>hsep.uIw hz hp hJ (hx z hz) (hs z hz)
  calc
   T.card*N^3≤T.card*(7*t)^3:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold t;omega) _)
   _=7^3*(T.card*t^3):=by ring
   _≤7^3*(T.card*(6*(t+2).choose 3)):=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (uIl t))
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
end aaa
end
