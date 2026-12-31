import ProximityPrize.SubmissionLower.QuadCompress
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import ProximityPrize.SubmissionLower.QuadPoleHead
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import ProximityPrize.SubmissionLower.QuadThinTags
import ProximityPrize.SubmissionLower.QuadPivotLead
import ProximityPrize.SubmissionLower.QuadLabelCubicLog
import ProximityPrize.SubmissionLower.QuadEulerGrid
import ProximityPrize.SubmissionLower.QuadArrowDPair
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.QuadArrowGather
import ProximityPrize.SubmissionLower.QuadPoleCancel
import ProximityPrize.SubmissionLower.QuadArrowRow
import ProximityPrize.SubmissionLower.QuadAngleTerms
import ProximityPrize.SubmissionLower.QuadQuarticFinish
import ProximityPrize.SubmissionLower.TwinJetFlow
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "Fr4" => MvPolynomial (Fin 4) k
local notation "xc" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ip" => (algebraMap K[X] L)
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
section
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

def view (m : Form k →+* K) (a : k) : Form k →+* RatFunc K :=
  (ip).comp (Label.strand (m.comp xc) (m (xx 0)) (m (xx 1)) (m (xc a)))

def vel (m : Form k →+* K) (a : k) (P Q : Form k) := view m a P / view m a Q
def jet (m : Form k →+* K) (a : k) (P Q : Form k) :=
  view m a (Ray.chartJetFull P Q) / (view m a Q)^3

theorem view_const (a : k) (hQ : degreeOf 2 Q=0) :
    view m a Q = den₁ := by
  change ip (Label.strand ι₁ ξ₁ γ₁ (ι₁ a) Q) = _
  rw [←gen_eval,gen_const _ _ _ hQ,eval_C]

theorem view_shift {f : RatFunc K →+ RatFunc K} (hd : Sense m j d) (hf : Shift d f)
    (a : k) (F : Form k) :
    f (view m a F) = if j=0 ∨ j=1 then view m a (pderiv j F) else 0 := by
  have hc (b:k) : f (cc (m (xc b)))=0 := by
    rw [hf.const,hd.apply,MvPolynomial.pderiv_C,map_zero,map_zero]
  have hx (i:Fin 4) : f (view m a (xx i))=
      if j=0 ∨ j=1 then view m a (pderiv j (xx i)) else 0 := by
    have hx' : f (ip «X»)=0 := by
      have : act d «X»=0 := by
        ext n
        rw [act_coeff,coeff_X,coeff_zero]
        split <;> simp [hd.one]
      rw [hf.poly,this,map_zero]
    fin_cases i <;> fin_cases j <;>
      simp [view,Label.strand,hx',hf.const,hd.apply,MvPolynomial.pderiv_X] <;> exact hx'
  induction F using MvPolynomial.induction_on with
  | C b =>
    rw [MvPolynomial.pderiv_C,map_zero,ite_self,view,RingHom.comp_apply,
      Label.strand,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply,
      RatFunc.algebraMap_C]
    exact hc b
  | add A B ha hb =>
    rw [map_add,map_add,ha,hb,map_add,map_add]
    split <;> simp
  | mul_X A i ha =>
    rw [map_mul,hf.prod,ha,hx,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    split <;> simp <;> ring

theorem vel_static {f : RatFunc K →+ RatFunc K} (hd : Sense m j d) (hf : Shift d f)
    (hj : ¬(j=0 ∨ j=1)) (a : k) (P : Form k) (hq : view m a Q≠0) :
    f (vel m a P Q)=0 := by
  simp only [vel,hf.quot hq,view_shift hd hf,if_neg hj]
  ring

theorem jet_rule {d₀ d₁ : K→+K} {f₀ f₁ : RatFunc K →+ RatFunc K}
    (h₀ : Sense m 0 d₀) (h₁ : Sense m 1 d₁) (hf₀ : Shift d₀ f₀) (hf₁ : Shift d₁ f₁)
    (a : k) (P : Form k) (hQ : degreeOf 2 Q=0) (hq : view m a Q≠0) :
    jet m a P Q = f₀ (vel m a P Q) + cc (ι₁ a) * f₁ (vel m a P Q) +
      vel m a P Q * vel m a (pderiv 2 P) Q := by
  have hq₂ : pderiv 2 Q=0 := by
    exact MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun h => MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp h hQ)
  have he : view m a (xx 2) = cc (ι₁ a) := by simp [view,Label.strand]
  simp only [vel,jet,Ray.chartJetFull,Ray.chartJet,Rank.side,hq₂,map_add,map_mul,map_pow,map_sub,
    map_zero,he,hf₀.quot hq,hf₁.quot hq,view_shift h₀ hf₀,view_shift h₁ hf₁,
    true_or,or_true,ite_true]
  field_simp
  ring

theorem gen_deriv (ι : k→+*K) (ξ y : K) (F : Form k) :
    derivative (generic ι ξ y F) = generic ι ξ y (pderiv 2 F) := by
  induction F using MvPolynomial.induction_on with
  | C b => simp [generic,curve]
  | add A B ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul_X A i ha =>
    rw [map_mul,derivative_mul,ha,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    fin_cases i <;> simp [generic,curve,MvPolynomial.pderiv_X] <;> ring

end Positive


end
section
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

structure Model (m : Form k →+* K) (P Q : Form k) (H : MvPolynomial (Fin 4) (Polynomial k))
    (z : RatFunc K) (e : K) (A B D w : K[X]) : Prop where
  hc : (coef H (curve (m.comp xc) (m (xx 0)) (m (xx 1)) 0 0)).e=C e
  he : e≠0
  hE : (coef H (curve (m.comp xc) (m (xx 0)) (m (xx 1)) 0 0)).E≠0
  hQ : degreeOf 2 Q=0
  hq : ip (Label.strand (m.comp xc) (m (xx 0)) (m (xx 1)) 0 Q)≠0
  hz : ¬IsAlgebraic K z
  hA : A.natDegree=1
  hN : goldN (m.comp xc) (m (xx 0)) (m (xx 1)) P Q H =
      D.map cc + A.map cc * C z + B.map cc * C z⁻¹
  hY : goldY (m.comp xc) (m (xx 0)) (m (xx 1)) P Q H =
      (goldN (m.comp xc) (m (xx 0)) (m (xx 1)) P Q H-w.map cc)*
        (A.map cc*C z - B.map cc*C z⁻¹)

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

theorem Model.nonzero (h : Model m P Q H z e A B D w) : z≠0 :=
  fun h' => h.hz (by rw [h'];exact isAlgebraic_zero)

theorem Model.nat (h : Model m P Q H z e A B D w) (a:k) :
    cc e ^ 2 * vel m a P Q = cc (D.eval (ι₁ a)) + cc (A.eval (ι₁ a))*z +
    cc (B.eval (ι₁ a))*z⁻¹ := by
  have hh := congrArg (eval (cc (ι₁ a))) h.hN
  rw [vel,view_const a h.hQ,div_eq_inv_mul]
  simp only [goldN,h.hc,Polynomial.map_C,eval_pow,eval_mul,eval_C,gen_eval,eval_add,
    eval_map_apply] at hh
  exact hh

theorem Model.line (h : Model m P Q H z e A B D w) (a:k) :
    Line z (vel m a P Q) (A.eval (ι₁ a)/e^2) (D.eval (ι₁ a)/e^2) (B.eval (ι₁ a)/e^2) :=
  Line.div h.he (h.nat a)

theorem Model.slope (h : Model m P Q H z e A B D w) (a:k) :
    Line z (vel m a (pderiv 2 P) Q) (A.coeff 1/e^2)
      (D.derivative.eval (ι₁ a)/e^2) (B.derivative.eval (ι₁ a)/e^2) := by
  have hh := congrArg (fun p : Polynomial L => p.derivative.eval (cc (ι₁ a))) h.hN
  have ha : A.derivative=C (A.coeff 1) := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h.hA.le]
    simp
  apply Line.div h.he
  rw [vel,view_const a h.hQ,div_eq_inv_mul]
  simp only [goldN,h.hc,Polynomial.map_C,derivative_mul,derivative_C,derivative_pow,
    derivative_map,gen_deriv,ha,map_add,zero_mul,mul_zero,zero_add,add_zero,
    eval_pow,eval_mul,eval_C,gen_eval,eval_add,eval_map_apply,Polynomial.map_C,map_pow] at hh
  exact hh

theorem Model.charge [CharP K 2130706433] (h : Model m P Q H z e A B D w) (a:k)
    {α β:K} (hw : Top z (jet m a P Q) α β) : (c₁).E.eval (ι₁ a)*α=0 := by
  apply cost (p:=(c₁).p.eval (ι₁ a)) (q:=(c₁).q.eval (ι₁ a)) (d:=w.eval (ι₁ a))
    h.hz h.he hw (h.nat a)
  have hh := congrArg (eval (cc (ι₁ a))) h.hY
  simp only [goldY,goldN,Coef.map,coe_mapRingHom,h.hc,Polynomial.map_C,eval_mul,eval_add,
    eval_sub,eval_ofNat,eval_pow,eval_C,gen_eval,eval_map_apply] at hh
  unfold jet vel
  rw [view_const a h.hQ,div_eq_inv_mul,div_eq_inv_mul,←inv_pow]
  exact hh

end Positive


end
section
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

theorem Model.Ane (h : Model m P Q H z e A B D w) : A≠0 := by
  intro ht
  have ha := h.hA
  rw [ht,natDegree_zero] at ha
  contradiction

theorem Model.pair_rate [CharP K 2130706433] [Infinite k]
    (h : Model m P Q H z e A B D w)
    {d₀ d₁ : K→+K} {f₀ f₁ : RatFunc K→+RatFunc K}
    (h₀ : Sense m 0 d₀) (h₁ : Sense m 1 d₁)
    (hf₀ : Shift d₀ f₀) (hf₁ : Shift d₁ f₁)
    {r s t r' s' t' : K}
    (h₀' : Speed z (f₀ z) r s t) (h₁' : Speed z (f₁ z) r' s' t') : r'=0 ∧ -r=A.coeff 1/e^2 := by
  have hr : (c₁).E * (A * (C r + «X»*C r'+C (A.coeff 1/e^2))) = 0 := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (ι₁).injective).mono
    rintro _ ⟨x,rfl⟩
    have hq : view m x Q≠0 := by rw [view_const x h.hQ];exact h.hq
    obtain ⟨y,hy⟩ := jet_lead h.nonzero (h.line x) (h.slope x) hf₀ hf₁ h₀' h₁'
       (jet_rule h₀ h₁ hf₀ hf₁ x P h.hQ hq)
    have hc := h.charge x hy
    simp only [Set.mem_setOf_eq,eval_mul,eval_add,eval_C,eval_X,eval_zero]
    have he := h.he
    field_simp at hc ⊢
    simpa only [mul_zero] using hc
  have hs := (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left h.hE)).resolve_left h.Ane
  have hh := congrArg (fun p:K[X] => p.coeff 1) hs
  have h' : r'=0 := by simpa [coeff_C_mul,coeff_mul_C] using hh
  refine ⟨h',?_⟩
  have h₀ := congrArg (eval 0) hs
  simp at h₀
  exact (neg_eq_of_add_eq_zero_right h₀)

theorem Model.vertical [CharP K 2130706433] [Infinite k]
    (h : Model m P Q H z e A B D w)
    {d₀ d₁ : K→+K} {f₀ f₁ : RatFunc K→+RatFunc K}
    (h₀ : Sense m 0 d₀) (h₁ : Sense m 1 d₁)
    (hf₀ : Shift d₀ f₀) (hf₁ : Shift d₁ f₁)
    {r s t r' s' t' : K}
    (h₀' : Speed z (f₀ z) r s t) (h₁' : Speed z (f₁ z) r' s' t') : r'=0 := (h.pair_rate h₀ h₁ hf₀ hf₁ h₀' h₁').1

private theorem trace_eval (hd : Sense m j d) (x : k) (F : K[X]) :
    (act d F).eval (ι₁ x) = d (F.eval (ι₁ x)) := by
  have hx : d (ι₁ x)=0 := by rw [RingHom.comp_apply,hd.apply,MvPolynomial.pderiv_C,map_zero]
  induction F using Polynomial.induction_on' with
  | add A B ha hb => rw [map_add,eval_add,eval_add,map_add,ha,hb]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial]
    have hc : act d («X»^n)=0 := by
      ext i
      rw [act_coeff,coeff_X_pow,coeff_zero]
      split <;> simp [hd.one]
    have hn : d (ι₁ x ^ n)=0 := by
      clear hc
      induction n with
      | zero => rw [pow_zero,hd.one]
      | succ n ih => rw [pow_succ,hd.prod,hx,ih,zero_mul,mul_zero,zero_add]
    rw [hd.act_mul,act_C,hc,mul_zero,add_zero,eval_mul,eval_C,eval_pow,eval_X,
      eval_mul,eval_C,eval_pow,eval_X,hd.prod,hn,mul_zero,add_zero]

theorem Model.fixed [Infinite k] (h : Model m P Q H z e A B D w)
    {f : RatFunc K→+RatFunc K} (hd : Sense m j d) (hf : Shift d f)
    (hj : ¬(j=0 ∨ j=1)) {r s t : K} (h' : Speed z (f z) r s t)
    {U : K[X]} {u : K} (ha : A=C u*U) :
    r=0 ∧ ∃c:K,act d U=C c*U := by
  let θ := u/e^2
  have hu : u≠0 := by intro h'; exact h.Ane (by rw [ha,h',map_zero,zero_mul])
  have ht : θ≠0 := div_ne_zero hu (pow_ne_zero _ h.he)
  have hh (x:k) :
      θ*U.eval (ι₁ x)*r=0 ∧ d (θ*U.eval (ι₁ x))+θ*U.eval (ι₁ x)*s=0 := by
    have hq : view m x Q≠0 := by rw [view_const x h.hQ];exact h.hq
    have hv := (h.line x).shift hf h' h.nonzero
    rw [vel_static hd hf hj _ _ hq] at hv
    have he : A.eval (ι₁ x)/e^2=θ*U.eval (ι₁ x) := by
      rw [ha,eval_mul,eval_C,show θ=u/e^2 from rfl,div_mul_eq_mul_div]
    rw [he] at hv
    exact hv.zero h.hz
  constructor
  · have hU : U≠0 := by intro hz;exact h.Ane (by rw [ha,hz,mul_zero])
    have hg : C θ * U * C r=0 := by
      apply eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (ι₁).injective).mono
      rintro _ ⟨x,rfl⟩
      simpa only [Set.mem_setOf_eq,eval_mul,eval_C,eval_zero] using (hh x).1
    exact C_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left (mul_ne_zero (C_ne_zero.mpr ht) hU))
  refine ⟨-(d θ+θ*s)/θ,?_⟩
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (ι₁).injective).mono
  rintro _ ⟨x,rfl⟩
  rw [Set.mem_setOf_eq,trace_eval hd,eval_mul,eval_C,div_mul_eq_mul_div,eq_div_iff ht]
  have hg := (hh x).2
  rw [hd.prod] at hg
  linear_combination hg

end Positive


end
section
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

theorem Model.axis [CharP K 2130706433] [Infinite k]
    (h : Model m P Q H z e A B D w)
    (hm : Function.Injective m) (hfrac : ∀ c:K,∃ p q:Form k,m q≠0 ∧ c=m p/m q)
    {U V A' : K[X]} (hu : U.natDegree=1) (hv : V.natDegree=1)
    (hn : ¬∃v:K,V=C v*U) (h₁ : A*V=A'*U)
    {i : Fin 4} {F G : Form k}
    (hr : ip (lift_line U (row m i F) (row m i G))≠0)
    (hz : z * ip (lift_line U (row m i F) (row m i G)) =
        ip (lift_line V (row m i F) (row m i G)))
    (hs : ∀ j, j ≠ i →
      row m i (pderiv j F) ∈ Submodule.span K {row m i F,row m i G} ∧
      row m i (pderiv j G) ∈ Submodule.span K {row m i F,row m i G}) :
    Positive m i F G U := by
  have hp : Prime U := prime_of_degree_eq_one (by
    rw [degree_eq_natDegree (show U≠0 from by intro he;rw [he,natDegree_zero] at hu;contradiction),hu];rfl)
  have ht : U ∣ A := by
    refine (hp.dvd_or_dvd (show U ∣ A*V by rw [h₁];exact dvd_mul_left _ _)).resolve_right ?_
    intro e
    exact hn (scaled_of_dvd hp.ne_zero e (hv.trans hu.symm).le)
  obtain ⟨u,ha⟩ := scaled_of_dvd hp.ne_zero ht (h.hA.trans hu.symm).le
  have aux (j : Fin 4) (d : K→+K) (hd : Sense m j d) :
      ∃ (f : RatFunc K→+RatFunc K) (r s t:K), Shift d f ∧ Speed z (f z) r s t ∧
      (r=0→∃w:K,act d (lift_line U (row m i F) (row m i G))=
        C w*lift_line U (row m i F) (row m i G)) := by
    obtain ⟨f,hf⟩ := hd.shift
    have hg : act d (row m i F) ∈ Submodule.span K {row m i F,row m i G} ∧
        act d (row m i G) ∈ Submodule.span K {row m i F,row m i G} := by
      by_cases hji : j=i
      · subst j
        rw [hd.act_self,hd.act_self]
        exact ⟨zero_mem _,zero_mem _⟩
      rw [hd.act_row hji,hd.act_row hji]
      exact hs j hji
    obtain ⟨r,s,t,hg',he⟩ := speed hu hv hn hd hf hg.1 hg.2 hr hz
    exact ⟨f,r,s,t,hf,hg',he⟩
  refine ⟨fun he => hr (by rw [he,map_zero]), ?_⟩
  intro j hj d hd
  obtain ⟨f,r,s,t,hf,hg,he⟩ := aux j d hd
  by_cases hj' : j=1
  · subst j
    obtain ⟨d₀,h₀⟩ := sense_exists hm hfrac 0
    obtain ⟨f₀,r₀,s₀,t₀,hf₀,hg₀,-⟩ := aux 0 d₀ h₀
    exact ⟨he (h.vertical h₀ hd hf₀ hf hg₀ hg), fun hne => absurd rfl hne⟩
  have hh := h.fixed hd hf (not_or.mpr ⟨hj,hj'⟩) hg ha
  exact ⟨he hh.1,fun _ => hh.2⟩

end Positive
end
section
namespace Positive

variable {z v w : RatFunc K} {e E p q α β γ a b c d : K}

theorem cost_low [CharP K 2130706433] (hz : ¬IsAlgebraic K z)
    (he : e≠0) (hw : Top z w α β)
    (hN : cc e^2*v=cc b+cc a*z+cc c*z⁻¹)
    (hY : cc e^3*(2*cc E*w+(cc e*v^2+cc p*v+cc q)) =
       (cc e^2*v-cc d)*(cc c*z⁻¹-cc a*z)) : e^3*(E*α) = -(a*a) := by
  have nz : z≠0 := fun h => hz (by rw [h];exact isAlgebraic_zero)
  have hv := Line.div he hN
  have hl := ((hw.scale (2*E)).add ((((hv.prod hv nz).scale e).add
    ((hv.top nz).scale p)).add (const z q))).scale (e^3)
  have hu : Line z (cc e^2*v-cc d) a (b-d) c := by
    unfold Line
    rw [hN,map_sub];ring
  have ht : Line z (cc c*z⁻¹-cc a*z) (-a) 0 c := by
    unfold Line
    rw [map_zero,map_neg];ring
  have h := hl.sub (hu.prod ht nz)
  rw [map_pow,map_mul,map_ofNat,←pow_two,hY,sub_self] at h
  have hs := (h.zero hz).1
  have heq : e^3 * (2*E*α + (e*(a/e^2*(a/e^2))+p*0+0)) - a * (-a) =
      2*(e^3*(E*α)+a*a) := by field_simp;ring
  rw [heq] at hs
  have h2 : (2:K) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp Dp)
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hs).resolve_left h2)


theorem Line.flip {u : RatFunc K} (h : Line z u a b c) :
    Line z⁻¹ u c b a := by
  unfold Line at *
  rw [inv_inv,h];ring

theorem Speed.flip {d : K→+K} {f : RatFunc K→+RatFunc K} (hf : Shift d f)
    (hz : z≠0) (hs : Speed z (f z) a b c) :
    Speed z⁻¹ (f z⁻¹) (-c) (-b) (-a) := by
  have h : f 1=0 := by have := hf.prod 1 1;simpa using this
  unfold Speed at *
  rw [←one_div z,hf.quot hz,h,hs,map_neg,map_neg,map_neg]
  field_simp
  ring

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

theorem Model.charge_low [CharP K 2130706433] (h : Model m P Q H z e A B D w) (a:k)
    {α β:K} (hw : Top z⁻¹ (jet m a P Q) α β) :
    e^3*((c₁).E.eval (ι₁ a)*α) = -(B.eval (ι₁ a)*B.eval (ι₁ a)) := by
  have hn : cc e ^ 2 * vel m a P Q = cc (D.eval (ι₁ a)) + cc (B.eval (ι₁ a))*z⁻¹ +
      cc (A.eval (ι₁ a))*(z⁻¹)⁻¹ := by rw [inv_inv,h.nat a];ring
  apply cost_low (p:=(c₁).p.eval (ι₁ a)) (q:=(c₁).q.eval (ι₁ a)) (d:=w.eval (ι₁ a))
    (fun hx => h.hz (IsAlgebraic.inv_iff.mp hx)) h.he hw hn
  rw [inv_inv]
  have hh := congrArg (eval (cc (ι₁ a))) h.hY
  simp only [goldY,goldN,Coef.map,coe_mapRingHom,h.hc,Polynomial.map_C,eval_mul,eval_add,
    eval_sub,eval_ofNat,eval_pow,eval_C,gen_eval,eval_map_apply] at hh
  unfold jet vel
  rw [view_const a h.hQ,div_eq_inv_mul,div_eq_inv_mul,←inv_pow]
  exact hh

end Positive


end
section
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

private theorem point_zero (hd : Sense m j d) {f : RatFunc K→+RatFunc K}
    (hf : Shift d f) {s a:K} (ha : d a=0) {u v:K[X]}
    (hu : u.eval a≠0) (hv : u.eval a=v.eval a) (hz : z=ip u/ip v)
    (hg : f z=cc s*z) : s=0 := by
  have hv' : ip v ≠ 0 := by
    intro he
    have hh := (map_eq_zero_iff ip (RatFunc.algebraMap_injective K)).mp he
    exact hu (by rw [hv,hh,eval_zero])
  have he (p:K[X]) : (act d p).eval a=d (p.eval a) := by
    induction p using Polynomial.induction_on' with
    | add A B ha hb => rw [map_add,eval_add,eval_add,map_add,ha,hb]
    | monomial n x =>
      rw [←C_mul_X_pow_eq_monomial]
      have hn : d (a ^ n)=0 := by
        induction n with
        | zero => rw [pow_zero,hd.one]
        | succ n ih => rw [pow_succ,hd.prod,ha,ih,zero_mul,mul_zero,zero_add]
      have hc : act d («X»^n)=0 := by
        ext i
        rw [act_coeff,coeff_X_pow,coeff_zero]
        split <;> simp [hd.one]
      rw [hd.act_mul,act_C,hc,mul_zero,add_zero,eval_mul,eval_C,eval_pow,eval_X,
        eval_mul,eval_C,eval_pow,eval_X,hd.prod,hn,mul_zero,add_zero]
  rw [hz,hf.quot hv',hf.poly,hf.poly] at hg
  field_simp at hg
  have hp : act d u*v-u*act d v=C s*u*v := by
    apply RatFunc.algebraMap_injective K
    rw [map_sub,map_mul,map_mul,map_mul,map_mul,RatFunc.algebraMap_C]
    linear_combination hg
  have hh := congrArg (eval a) hp
  rw [eval_sub,eval_mul,eval_mul,eval_mul,eval_mul,eval_C,he,he,←hv,mul_comm (d _),sub_self] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hu)).resolve_right hu

theorem Model.static [Infinite k]
    (h : Model m P Q H z e A B D w) (hB : B≠0)
    {f : RatFunc K→+RatFunc K} (hd : Sense m j d) (hf : Shift d f)
    (hj : ¬(j=0 ∨ j=1)) {r s t : K} (h' : Speed z (f z) r s t)
    {a:K} (ha : d a=0) {u v:K[X]} (hu : u.eval a≠0)
    (hv : u.eval a=v.eval a) (hz : z=ip u/ip v) :
    d (A.coeff 1/e^2)=0 := by
  have hq (x:k) : view m x Q≠0 := by rw [view_const x h.hQ];exact h.hq
  have he (x:k) : A.eval (ι₁ x)/e^2*r=0 ∧ B.eval (ι₁ x)/e^2*(-t)=0 := by
    have h₀ := (h.line x).shift hf h' h.nonzero
    have h₁ := (h.line x).flip.shift hf (h'.flip hf h.nonzero) (inv_ne_zero h.nonzero)
    rw [vel_static hd hf hj _ _ (hq x)] at h₀ h₁
    exact ⟨(h₀.zero h.hz).1,(h₁.zero (fun hx => h.hz (IsAlgebraic.inv_iff.mp hx))).1⟩
  have kill (R : K[X]) (b:K) (hne:R≠0) (h₀:∀x:k,R.eval (ι₁ x)/e^2*b=0) : b=0 := by
    by_contra hb
    apply hne
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (ι₁).injective).mono
    rintro _ ⟨x,rfl⟩
    rw [Set.mem_setOf_eq,eval_zero]
    by_contra hx
    exact mul_ne_zero (div_ne_zero hx (pow_ne_zero _ h.he)) hb (h₀ x)
  have hr := kill A r h.Ane (fun x => (he x).1)
  have ht := neg_eq_zero.mp (kill B (-t) hB (fun x => (he x).2))
  have hs : s=0 := point_zero hd hf ha hu hv hz (by
    unfold Speed at h'
    rwa [hr,ht,map_zero,zero_mul,zero_add,add_zero] at h')
  have hh := (h.slope 0).shift hf h' h.nonzero
  rw [vel_static hd hf hj _ _ (hq 0)] at hh
  simpa [hs] using (hh.zero h.hz).2

end Positive
end
section
def beam (m : Form k →+* K) (i : Fin 4) (F G : Form k) (U : K[X]) :=
  lift_line U (row m i F) (row m i G)

structure PoleRate (m : Form k →+* K) (i : Fin 4) (F G : Form k) (U V : K[X]) (a:K) : Prop where
  pos : Positive m i F G U
  nz : a ≠ 0
  indep : ¬∃c:K, beam m i F G V=C c * beam m i F G U
  held : ∀ j, ¬(j=0 ∨ j=1) → j≠i → ∀ d:K→+K,Sense m j d → d a=0
  rate : ∀ d:K→+K,Sense m 0 d →
    ∃c:K,act d (beam m i F G U)=C c * beam m i F G U + C a * beam m i F G V

namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

theorem Model.track [CharP K 2130706433] [Infinite k]
    (h : Model m P Q H z e A B D w)
    (hm : Function.Injective m) (hfrac : ∀ c:K,∃ p q:Form k,m q≠0 ∧ c=m p/m q)
    {U V A' : K[X]} (hu : U.natDegree=1) (hv : V.natDegree=1)
    (hn : ¬∃v:K,V=C v*U) (h₁ : A*V=A'*U)
    {i : Fin 4} {F G : Form k}
    (hr : ip (lift_line U (row m i F) (row m i G))≠0)
    (hz : z * ip (lift_line U (row m i F) (row m i G)) =
        ip (lift_line V (row m i F) (row m i G)))
    (hs : ∀ j, j ≠ i →
      row m i (pderiv j F) ∈ Submodule.span K {row m i F,row m i G} ∧
      row m i (pderiv j G) ∈ Submodule.span K {row m i F,row m i G})
    (hB : B≠0) {u v : K[X]}
    (hu₀ : u.eval (m (xx i))≠0) (hv₀ : u.eval (m (xx i))=v.eval (m (xx i)))
    (heq : z=ip u/ip v) :
    PoleRate m i F G U V (A.coeff 1/e^2) := by
  have aux (j : Fin 4) (d : K→+K) (hd : Sense m j d) :
      ∃ (f : RatFunc K→+RatFunc K) (r s t:K), Shift d f ∧ Speed z (f z) r s t ∧
      (∃w:K,act d (beam m i F G U)=
        C w*beam m i F G U-C r*beam m i F G V) := by
    obtain ⟨f,hf⟩ := hd.shift
    have hg : act d (row m i F) ∈ Submodule.span K {row m i F,row m i G} ∧
        act d (row m i G) ∈ Submodule.span K {row m i F,row m i G} := by
      by_cases hji : j=i
      · subst j
        rw [hd.act_self,hd.act_self]
        exact ⟨zero_mem _,zero_mem _⟩
      rw [hd.act_row hji,hd.act_row hji]
      exact hs j hji
    obtain ⟨r,s,t,hg',he⟩ := speed_full hu hv hn hd hf hg.1 hg.2 hr hz
    exact ⟨f,r,s,t,hf,hg',he⟩
  refine ⟨h.axis hm hfrac hu hv hn h₁ hr hz hs,?_,?_,?_,?_⟩
  · apply div_ne_zero _ (pow_ne_zero _ h.he)
    rw [←h.hA,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h.Ane
  · rintro ⟨c,hc⟩
    have he : z=cc c := by
      apply mul_right_cancel₀ hr
      rw [hz]
      change ip (beam m i F G V) = cc c * ip (beam m i F G U)
      rw [hc,map_mul,RatFunc.algebraMap_C]
    apply h.hz
    rw [he,←RatFunc.algebraMap_eq_C]
    exact isAlgebraic_algebraMap (A:=RatFunc K) c
  · intro j hj hj' d hd
    obtain ⟨f,r,s,t,hf,hg,-⟩ := aux j d hd
    exact h.static hB hd hf hj hg
      (by rw [hd.apply,MvPolynomial.pderiv_X_of_ne (Ne.symm hj'),map_zero]) hu₀ hv₀ heq
  intro d hd
  obtain ⟨d₁,h₁⟩ := sense_exists hm hfrac 1
  obtain ⟨f,r,s,t,hf,hg,c,hc⟩ := aux 0 d hd
  obtain ⟨f₁,r₁,s₁,t₁,hf₁,hg₁,-⟩ := aux 1 d₁ h₁
  have hr₀ := (h.pair_rate hd h₁ hf hf₁ hg hg₁).2
  exact ⟨c,by rw [hc,←hr₀,map_neg,neg_mul,sub_eq_add_neg]⟩

end Positive
end
end
section
variable {m : MvPolynomial (Fin 4) k →+* K} {i j : Fin 4} {d e : K→+K}
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
theorem Sense.comm (h : Sense m i d) (g : Sense m j e)
    (hfrac : ∀ c:K,∃ p q:Form k,m q≠0 ∧ c=m p/m q) (x:K) : d (e x)=e (d x) := by
  have hg (p:Form k) : d (e (m p))=e (d (m p)) := by
    rw [h.apply,g.apply,h.apply,g.apply,MvPolynomial.pderiv_comm]
  obtain ⟨p,q,hq,hx⟩ := hfrac x
  have hp : m p = m q*x := ((div_eq_iff hq).mp hx.symm).trans (mul_comm _ _)
  have he := hg p
  rw [hp,g.prod,map_add,h.prod,h.prod,h.prod (m q) x,map_add,g.prod,g.prod,hg] at he
  apply mul_left_cancel₀ hq
  linear_combination he

theorem Sense.quot_zero (h : Sense m i d) {a b : K} (hb : b ≠ 0)
    (ha : d a=0) (hc : d b=0) : d (a/b)=0 := by
  have he := h.prod (a/b) b
  rw [div_mul_cancel₀ _ hb,ha,hc,mul_zero,add_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hb

end
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
namespace Meet
variable {m : MvPolynomial (Fin 4) k →+* K} {i j : Fin 4} {d d₀ : K→+K}
variable {U V : K[X]} {F G : Form k} {a b : K}

theorem lock (h : Positive m i F G U) (hu : U.natDegree=1)
    (hj : ¬ (j=0 ∨ j=1)) (hd : Sense m j d) : d (ratio U)=0 := by
  obtain ⟨c,hc⟩ := (h.2 j (not_or.mp hj).1 d hd).2 (not_or.mp hj).2
  have he (n:ℕ) : d (U.coeff n)=c*U.coeff n := by rw [←act_coeff,hc,coeff_C_mul]
  have hz := hd.prod (ratio U) (U.coeff 1)
  unfold ratio at *
  rw [div_mul_cancel₀ _ (one_ne hu),he,he,mul_left_comm _ c,div_mul_cancel₀ _ (one_ne hu)] at hz
  apply mul_right_cancel₀ (one_ne hu)
  linear_combination -hz

def normrow (m : Form k →+* K) (i : Fin 4) (F G : Form k) (U : K[X]) :=
  row m i F + C (ratio U)*row m i G

theorem beam_norm (m : Form k →+* K) (i : Fin 4) (F G : Form k) (hu : U.natDegree=1) :
    beam m i F G U=C (U.coeff 1)*normrow m i F G U := by
  unfold beam lift_line normrow ratio
  rw [mul_add,←mul_assoc,←map_mul,mul_div_cancel₀ _ (one_ne hu)]

theorem normrow_zero (hd : Sense m i d) (h : d (ratio U)=0) (F G : Form k) :
    act d (normrow m i F G U)=0 := by
  rw [normrow,map_add,hd.act_mul,act_C,h,map_zero,hd.act_self,hd.act_self];ring

theorem rate_norm (h : PoleRate m i F G U V a) (hu : U.natDegree=1) (hv : V.natDegree=1)
    (hab : a*V.coeff 1=b*U.coeff 1)
    (h₀ : Sense m 0 d₀) :
    ∃ c:K, act d₀ (normrow m i F G U)=
      C c*normrow m i F G U+C b*normrow m i F G V := by
  obtain ⟨p,hp⟩ := h.rate d₀ h₀
  rw [beam_norm _ _ _ _ hu,beam_norm _ _ _ _ hv,h₀.act_mul,act_C,
    ←mul_assoc (C a),←map_mul,hab,map_mul] at hp
  refine ⟨p - d₀ (U.coeff 1)/U.coeff 1, ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr (one_ne hu))
  have he : C (U.coeff 1)*C (d₀ (U.coeff 1)/U.coeff 1)=C (d₀ (U.coeff 1)) := by
    rw [←map_mul,mul_div_cancel₀ _ (one_ne hu)]
  rw [map_sub]
  linear_combination hp + normrow m i F G U * he

theorem rate_at_base (h : PoleRate m i F G U V a) (h' : PoleRate m j F G V U b)
    (hu : U.natDegree=1) (hv : V.natDegree=1) (hab : a*V.coeff 1=b*U.coeff 1)
    (h₀ : Sense m 0 d₀) (hd : Sense m i d) (hi : ¬(i=0 ∨ i=1)) (hij : i≠j)
    (hfrac : ∀ c:K,∃ p q:Form k,m q≠0 ∧ c=m p/m q) :
    ∃ c:K, d c=0 ∧ d₀ (m F + ratio U*m G)=c*(m F + ratio U*m G)+b*(m F + ratio V*m G) := by
  obtain ⟨c,hc⟩ := rate_norm h hu hv hab h₀
  have he : act d (normrow m i F G U)=0 := normrow_zero hd (lock h.pos hu hi hd) _ _
  have he' : act d (normrow m i F G V)=0 := normrow_zero hd (lock h'.pos hv hi hd) _ _
  have hg : act d (act d₀ (normrow m i F G U))=0 := by
    rw [show act d (act d₀ (normrow m i F G U))=act d₀ (act d (normrow m i F G U)) by
      ext n; simp only [act_coeff,hd.comm h₀ hfrac],he,map_zero]
  rw [hc,map_add,hd.act_mul,hd.act_mul,act_C,act_C,h'.held i hi hij d hd,he,he',
    map_zero,zero_mul,mul_zero,mul_zero,add_zero,add_zero,add_zero] at hg
  have hne : normrow m i F G U ≠ 0 := by
    intro e
    have hx : beam m i F G U ≠ 0 := h.pos.1
    exact hx (by rw [beam_norm _ _ _ _ hu,e,mul_zero])
  refine ⟨c,C_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right hne),?_⟩
  have hx := act_at h₀ (normrow m i F G U) (m (xx i))
  rw [hc,h₀.apply,MvPolynomial.pderiv_X_of_ne (not_or.mp hi).1,map_zero,zero_mul,add_zero] at hx
  simpa only [normrow,eval_row,eval_C,eval_add,eval_mul] using hx

end Meet
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
open Polynomial LocalRow
open MvPolynomial (pderiv degreeOf)
variable {k K : Type} [Field k] [Field K]
variable {m : Form k →+* K} {j i : Fin 4} {d : K →+ K}
local notation "con" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
private theorem spots_move [Infinite k] {P Q : k[X]} (hp : BasisPair P Q) (hq : Q≠0)
    (ρ : k →+* K) {R T : K[X]} (hne : R ≠ 0) (hi : ¬∃ c:K,T=C c * R) :
    ∃ s t : k, Spots P Q s t ∧ R.eval (ρ s) ≠ 0 ∧
      T.eval (ρ t) ≠ (R.eval (ρ t)/R.eval (ρ s))*T.eval (ρ s) := by
  have hmap : P.map ρ ≠ 0 :=
    fun h => hp.1 (Polynomial.map_injective ρ ρ.injective (h.trans (Polynomial.map_zero ρ).symm))
  obtain ⟨s,hs⟩ := avoid ρ _ (mul_ne_zero hmap hne)
  rw [eval_mul,eval_map,eval₂_at_apply] at hs
  obtain ⟨hs',hr⟩ := mul_ne_zero_iff.mp hs
  have hs₀ : P.eval s ≠ 0 := fun h => hs' (by rw [h,map_zero])
  obtain ⟨_,w,_,_,hw,hv⟩ := hp.2.2.2.resolve_left hq
  have hd : C (P.eval s)*Q-C (Q.eval s)*P ≠ 0 := by
    intro h
    have hh := congrArg (fun R : k[X] => R.eval w) h
    simp only [eval_sub,eval_mul,eval_C,hw,hv,mul_one,mul_zero,sub_zero,eval_zero] at hh
    exact hs₀ hh

  have hc : C (R.eval (ρ s))*T - C (T.eval (ρ s))*R ≠ 0 := by
    intro hz
    refine hi ⟨T.eval (ρ s)/R.eval (ρ s), ?_⟩
    apply mul_left_cancel₀ (C_ne_zero.mpr hr)
    rw [←mul_assoc,←map_mul,mul_div_cancel₀ _ hr]
    exact sub_eq_zero.mp hz
  have hd' := (map_ne_zero_iff (mapRingHom ρ) (Polynomial.map_injective ρ ρ.injective)).mpr hd
  obtain ⟨t,ht⟩ := avoid ρ _ (mul_ne_zero (mul_ne_zero hmap hd') hc)
  simp only [coe_mapRingHom,eval_mul,eval_sub,eval_C,eval_map,eval₂_at_apply,
    map_ne_zero_iff _ ρ.injective,mul_ne_zero_iff,sub_ne_zero] at ht
  refine ⟨s,t,⟨hs₀,ht.1.1,ht.1.2⟩,hr,?_⟩
  intro he
  apply ht.2
  rw [he,←mul_assoc,mul_div_cancel₀ _ hr,mul_comm]

private theorem local_const (h : Sense m j d) {a b c : K} (hb : b≠0)
    (ha : d a = c*a) (hc : d b = c*b) : d (a/b) = 0 := by
  have hz := h.prod (a/b) b
  rw [div_mul_cancel₀ a hb,ha,hc,mul_left_comm _ c,div_mul_cancel₀ a hb] at hz
  have he : d (a/b) * b = 0 := by linear_combination -hz
  exact (mul_eq_zero.mp he).resolve_right hb

private theorem local_at (h : Sense m j d) {R : K[X]} {c : K}
    (hr : act d R = C c * R) (x : k) : d (R.eval (m (con x))) = c * R.eval (m (con x)) := by
  rw [act_at h,hr,eval_mul,eval_C,h.apply,MvPolynomial.pderiv_C,map_zero,zero_mul,add_zero]


theorem moving [Infinite k] {A B : Form k} {U V : K[X]} {a : K}
    (hu : U.natDegree=1) (h : PoleRate m i A B U V a)
    {P Q : k[X]} (hp : BasisPair P Q) (hq : Q≠0)
    (hd : Sense m 0 d) :
    ∃ (s t : k) (v : K), Spots P Q s t ∧ Still m v ∧ d v≠0 ∧
        m (pin i t A) + ratio U * m (pin i t B) =
        v * (m (pin i s A) + ratio U * m (pin i s B)) := by
  let R := beam m i A B U
  let T := beam m i A B V
  let ρ : k →+* K := m.comp con
  obtain ⟨s,t,hst,hs,hst'⟩ := spots_move hp hq ρ (show R ≠ 0 from h.pos.1) h.indep
  let v := R.eval (ρ t) / R.eval (ρ s)
  have hv : Still m v := by
    intro l hl d' hd'
    obtain ⟨c,hc⟩ := (h.pos.2 l hl d' hd').1
    exact local_const hd' hs (local_at hd' hc t) (local_at hd' hc s)
  have h₀ : R.eval (ρ t) = v * R.eval (ρ s) := (div_mul_cancel₀ _ hs).symm
  refine ⟨s,t,v,hst,hv,?_,?_⟩
  · obtain ⟨c,hc⟩ := h.rate d hd
    have hg (x:k) : d (R.eval (ρ x))= c*R.eval (ρ x)+a*T.eval (ρ x) := by
      change d ((beam m i A B U).eval (m (con x))) = _
      rw [act_at hd,hc,eval_add,eval_mul,eval_C,eval_mul,eval_C,hd.apply,
        MvPolynomial.pderiv_C,map_zero,zero_mul,add_zero]
      rfl
    intro hz
    have he := congrArg d h₀
    rw [hd.prod,hg,hg,hz] at he
    apply hst'
    apply mul_left_cancel₀ h.nz
    change a*T.eval (ρ t)=a*(v*T.eval (ρ s))
    linear_combination he - c*h₀
  have he (x:k) : R.eval (ρ x) =
      U.coeff 1 * (m (pin i x A) + ratio U * m (pin i x B)) := by
    rw [show R= _ from beam_norm m i A B hu]
    simp only [normrow,ρ,RingHom.comp_apply,eval_add,eval_mul,eval_C,pin_row]
  rw [he,he] at h₀
  apply mul_left_cancel₀ (one_ne hu)
  linear_combination h₀

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "Fr4" => MvPolynomial (Fin 4) k
local notation "xc" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ip" => (algebraMap K[X] L)
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
namespace Meet
variable {m : MvPolynomial (Fin 4) k →+* K} {i j : Fin 4} {d d₀ : K→+K}
variable {U V : K[X]} {F G : Form k} {a b : K}

theorem decompose (hfrac : ∀ c:K,∃ p q:Form k,m q≠0 ∧ c=m p/m q)
    (h : PoleRate m 2 F G U V a) (h' : PoleRate m 3 F G V U b)
    (hu : U.natDegree=1) (hv : V.natDegree=1) (hne : ratio U ≠ ratio V)
    (hab : a*V.coeff 1=b*U.coeff 1)
    (he : a*(m F+ratio U*m G)=b*(m F+ratio V*m G))
    {d₂ d₃ : K→+K} (h₀ : Sense m 0 d₀) (h₂ : Sense m 2 d₂) (h₃ : Sense m 3 d₃) :
    ∃ α β:K,d₂ α=0 ∧ d₃ β=0 ∧
        m (pderiv 0 G)=α*(m F+ratio U*m G)+β*(m F+ratio V*m G) := by
  obtain ⟨c,hc,hx⟩ := rate_at_base h h' hu hv hab h₀ h₂ Dp Dp hfrac
  obtain ⟨g,hg,hy⟩ := rate_at_base h' h hv hu hab.symm h₀ h₃ Dp Dp hfrac
  let Δ := ratio U-ratio V
  have hn : Δ ≠ 0 := sub_ne_zero.mpr hne
  let w := d₀ Δ/Δ
  have hw : w*Δ=d₀ Δ := div_mul_cancel₀ _ hn
  have ht {j:Fin 4} {δ:K→+K} (hd : Sense m j δ) (hj:¬(j=0 ∨ j=1)) :
      δ Δ=0 ∧ δ w=0 := by
    have hz : δ Δ=0 := by
      rw [show Δ=ratio U-ratio V from rfl,map_sub,lock h.pos hu hj hd,lock h'.pos hv hj hd,sub_zero]
    exact ⟨hz,hd.quot_zero hn (by rw [hd.comm h₀ hfrac,hz,map_zero]) hz⟩
  obtain ⟨hz,hz'⟩ := ht h₂ Dp
  obtain ⟨hz₃,hz₃'⟩ := ht h₃ Dp
  refine ⟨(c-w)/Δ,(w-g)/Δ,h₂.quot_zero hn (by rw [map_sub,hc,hz',sub_zero]) hz,
    h₃.quot_zero hn (by rw [map_sub,hz₃',hg,sub_zero]) hz₃,?_⟩
  rw [map_add,h₀.prod,h₀.apply G] at hx hy
  apply mul_left_cancel₀ hn
  rw [mul_add,←mul_assoc,←mul_assoc Δ,mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn]
  dsimp only [Δ] at hw ⊢
  rw [map_sub] at hw
  linear_combination hx-hy-he+m G*hw


theorem eval_linear {x:K} (ha : m F=m G*x) (hu : U.natDegree=1) :
    U.coeff 1*(m F+ratio U*m G)=U.eval x*m G := by
  conv_rhs => arg 1; rw [eq_X_add_C_of_natDegree_le_one hu.le]
  rw [eval_add,eval_mul,eval_C,eval_X,eval_C,ratio,mul_add,←mul_assoc _ _ (m G),
    mul_div_cancel₀ _ (one_ne hu),ha]
  ring

end Meet
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
set_option linter.all false
open Polynomial LocalRow
open MvPolynomial (pderiv degreeOf)
variable {k K : Type} [Field k] [Field K]
    {m : Form k →+* K} {i j : Fin 4} {d e : K →+ K}
    {F D : Form k} {U : K[X]}
set_option maxHeartbeats 1150000
set_option maxRecDepth 11000
theorem same_rate (h : Sense m i d) {a b c : K} (hb : b≠0)
    (ha : d a=c*a) (hc : d b=c*b) : d (a/b) = 0 := by
  have hz := h.prod (a/b) b
  rw [div_mul_cancel₀ a hb,ha,hc,mul_left_comm _ c,div_mul_cancel₀ a hb] at hz
  have he : d (a/b) * b = 0 := by linear_combination -hz
  exact (mul_eq_zero.mp he).resolve_right hb

theorem ratio_fixed (hu : U.natDegree=1) (pos : Positive m i F D U)
    (hj : Sense m j e) (hj₀ : j≠0) (hj₁ : j≠1) : e (ratio U) = 0 := by
  obtain ⟨c,hc⟩ := (pos.2 j hj₀ e hj).2 hj₁
  have h (n : ℕ) : e (U.coeff n)=c*U.coeff n := by rw [←act_coeff,hc,coeff_C_mul]
  exact same_rate hj (one_ne hu) (h 0) (h 1)

theorem cross_rate (hu : U.natDegree=1) (pos : Positive m i F D U)
    (hi : Sense m i d) (hj : Sense m j e)
    (hi₀ : i≠0) (hi₁ : i≠1) (hj₀ : j≠0) (hj₁ : j≠1) (hne : j≠i)
    (hc : ∀ x:K, d (e x)=e (d x)) :
    ∃ l:K, d l=0 ∧ e (m F+ratio U*m D)=l*(m F+ratio U*m D) := by
  have ha := ratio_fixed hu pos hi hi₀ hi₁
  let R := row m i F+C (ratio U)*row m i D
  have he : lift_line U (row m i F) (row m i D)=C (U.coeff 1)*R := by
    unfold R lift_line ratio
    rw [mul_add,←mul_assoc,←map_mul,mul_div_cancel₀ _ (one_ne hu)]
  have hr : R≠0 := fun hh => pos.1 (by rw [he,hh,mul_zero])
  have hr' : act d R=0 := by
    unfold R
    rw [map_add,hi.act_mul,act_C,ha,hi.act_self,hi.act_self,map_zero]
    ring
  obtain ⟨c,hc'⟩ := (pos.2 j hj₀ e hj).1
  obtain ⟨a,ha'⟩ := (pos.2 j hj₀ e hj).2 hj₁
  have h₁ : e (U.coeff 1) = a*U.coeff 1 := by rw [←act_coeff,ha',coeff_C_mul]
  rw [he,hj.act_mul,act_C,h₁,map_mul] at hc'
  have hl : act e R=C (c-a)*R := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (one_ne hu))
    rw [map_sub]
    linear_combination hc'
  refine ⟨c-a,?_,?_⟩
  · obtain ⟨n,hn⟩ : ∃ n, R.coeff n≠0 := by
      by_contra! h
      exact hr (by ext n;rw [h,coeff_zero])
    have hv : d (R.coeff n)=0 := by rw [←act_coeff,hr',coeff_zero]
    have hw : e (R.coeff n)=(c-a)*R.coeff n := by rw [←act_coeff,hl,coeff_C_mul]
    have h := hc (R.coeff n)
    rw [hv,hw,hi.prod,hv,map_zero,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hn
  let x := m (MvPolynomial.X i)
  have hx : e x=0 := by
    unfold x
    rw [hj.apply,MvPolynomial.pderiv_X_of_ne (Ne.symm hne),map_zero]
  have hval : R.eval x=m F+ratio U*m D := by
    unfold x R
    rw [eval_add,eval_mul,eval_C,eval_row,eval_row]
  rw [←hval,act_at hj,hl,hx,eval_mul,eval_C,zero_mul,add_zero]

theorem swap_rate (hi : Sense m i d) (hj : Sense m j e)
    (hc : ∀ x:K,d (e x)=e (d x)) {u l:K} (hu:u≠0)
    (hl : d l=0) (he : e u=l*u) : e (d u/u)=0 := by
  apply same_rate hj hu _ he
  rw [←hc,he,hi.prod,hl,zero_mul,zero_add]

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
end
noncomputable section
namespace Aster71.Plane.Cubic.Angle
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Module MvPolynomial
open QuadTaylor.Euler.Simple
open scoped Classical
variable {k α : Type} [Field k] [CharP k 2130706433] {ι : Type*}
    {D N : Four k} {S T : α → k}
    {Γ : Finset α} {δ : α → Polynomial k} {I : Finset ι} {site value : ι → k}
set_option maxHeartbeats 420000
set_option maxRecDepth 7000
theorem price (h : Grid.Chart Γ δ I site value)
    (hd : narrow D) (hn : narrow N) (hw : degreeOf 1 D ≤ 170)
    (hD : pick D 0 0 = 0) (hY : pick D 0 1 = 0)
    (hN : pick N 0 0 = 0) (hX : pick N 1 0 = 0)
    (hL : pick N 0 1 = pick D 1 0)
    (hne : ∃ b, pick D 0 b ≠ 0) (hc : Conditions D N)
    (hs : ∀ z∈Γ,eval ![S z,T z] (pick D 1 0) ≠ 0)
    (hz : ∀ z∈Γ,(δ z).coeff 0=0)
    (he : ∀ z∈Γ,Polynomial.X^132400 ∣
      applyTo (δ z) (S z) (T z) D * (δ z).derivative - applyTo (δ z) (S z) (T z) N) :
    Γ.card ≤ 6*132400*194310^2 := by
  rcases Γ.eq_empty_or_nonempty with rfl|hΓ
  · simp
  have hneL : pick D 1 0≠0 := fun e => hs _ hΓ.choose_spec (by rw [e,map_zero])
  obtain ⟨m,hm,hhi,hx,hl⟩ := Fuss.find_main hw hD hY hne
  let c := (algebraMap (Grid.Bi k) (FieldOf k)).comp (MvPolynomial.C (σ:=Fin 2))
  letI : CharP (FieldOf k) 2130706433 := charP_of_injective_ringHom c.injective _
  refine (hc.cert hd hn hw hm hhi hl hneL).price h ?_ ?_ (Fuss.valid hw hm hx hl)
    ?_ hz hs fun z h' => Fuss.law hD hY hN hX hL (hs z h') (hz z h') (he z h')
  · intro u l hg;exact ⟨3,budget u l hg⟩
  · intro Γ φ δ γ a b c Q v W m i₀ hv hw hf hz hd ψ hψ hQ hne
    exact Fuss.packet hv hw hf hz hd ψ hψ hQ hne
  · rw [Fuss.main_coeff]; exact neg_ne_zero.mpr hx
end Aster71.Plane.Cubic.Angle
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial FormalFlow Arrow
section
open MvPolynomial (degreeOf pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "ip" => (algebraMap K[X] (RatFunc K))
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
variable {m : Form k →+* K} {i : Fin 4} {A B P Q : Form k} {L : (Form k)[X]}
set_option maxHeartbeats 1550000
set_option maxRecDepth 16500
theorem retrace_injective (hm : Function.Injective m) (i : Fin 4) :
    Function.Injective (retrace m i) := by
  apply Function.Injective.comp (RatFunc.algebraMap_injective K)
  intro F G he
  apply hm
  rw [←row_eval m i,he,row_eval]

theorem fixed_row (hm : Function.Injective m) (hL : Irreducible L)
    (hd : L.natDegree=1) (hn : retrace m i (pair L).2≠0)
    (hx : IsAlgebraic K (rootAt m i L)) :
    RowStable m i (pair L).1 (pair L).2 := by
  classical
  let u := Arrow.row m i (pair L).1
  let v := Arrow.row m i (pair L).2
  have hv : ip v≠0 := hn
  obtain ⟨z,hz⟩ := not_not.mp (mt (RatFunc.transcendental_of_ne_C (rootAt m i L)) (not_not.mpr hx))
  change ip u/ip v=cc z at hz
  have he : u=C z*v := RatFunc.algebraMap_injective K (by rw [map_mul,RatFunc.algebraMap_C];exact (div_eq_iff hv).mp hz)
  have hu : IsUnit v := (row_coprime hL hd m hm i).isRelPrime dvd_rfl
    (show v∣u by rw [he];exact dvd_mul_left ..)
  have hdv : v.natDegree=0 := natDegree_eq_zero_of_isUnit hu
  have hdu : u.natDegree=0 := Nat.eq_zero_of_le_zero (by rw [he];exact (natDegree_C_mul_le ..).trans_eq hdv)
  have hm' {F : Form k} (hf : (Arrow.row m i F).natDegree=0) (j : Fin 4) :
      Arrow.row m i (pderiv j F) ∈ Submodule.span K {u,v} := by
    rw [row_width_eq m hm] at hf
    have hm₁ : (Arrow.row m i (pderiv j F)).natDegree≤v.natDegree := by
      rw [row_width_eq m hm,hdv]
      exact (PoleChart.partial_degree ..).trans_eq hf
    obtain ⟨a,h₁⟩ := scaled_of_dvd hu.ne_zero hu.dvd hm₁
    rw [h₁,←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact fun j _ => ⟨hm' (F:=(pair L).1) hdu j,hm' (F:=(pair L).2) hdv j⟩

theorem inspect_safe [Infinite k] (ι : k →+* K) {A B E : K[X]}
    (h : ¬Linked A B) (he : E≠0) :
    ∃ v w : k, E.eval (ι v)≠0 ∧ E.eval (ι w)≠0 ∧
      A.eval (ι v)*B.eval (ι w)≠A.eval (ι w)*B.eval (ι v) := by
  have hn : ¬Linked (A*E) (B*E) := by
    intro hl
    apply h
    by_cases hb : B=0
    · rw [hb];intro i j;simp
    obtain ⟨z,hz⟩ := hl.scale (mul_ne_zero hb he)
    rw [←mul_assoc] at hz
    rw [mul_right_cancel₀ he hz]
    apply linked_const
  unfold Linked at hn
  push Not at hn
  obtain ⟨v,w,hw⟩ := inspect ι hn
  simp only [eval_mul] at hw
  refine ⟨v,w,fun hz => hw (by simp [hz]),fun hz => hw (by simp [hz]),?_⟩
  intro hz
  apply hw
  linear_combination E.eval (ι v)*E.eval (ι w)*hz

theorem column_row (m : Form k →+* K) (hi : i=2 ∨ i=3) (v : k) (P : Form k) :
    (column i (retrace m i) P).eval (cc (m (c₀ v)))=ip (Arrow.row m i (loom i v P)) := by
  suffices (evalRingHom (cc (m (c₀ v)))).comp (column i (retrace m i)) =
      (ip).comp ((Arrow.row m i).comp (loom i v)) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a;simp [column,pack,retrace,Arrow.row,loom,RatFunc.algebraMap_C]
  intro j
  rcases hi with rfl|rfl <;> fin_cases j <;>
    simp [column,pack,retrace,Arrow.row,loom,RatFunc.algebraMap_C,RatFunc.algebraMap_X]

theorem lift_bounded {r s E : K[X]} (hs : ip s≠0) (he : E.natDegree≤1) :
    (E.map cc).eval (ip r/ip s)*ip s=ip (lift_line E r s) := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one he]
  rw [Polynomial.map_add,Polynomial.map_mul,map_X,map_C,map_C,eval_add,eval_mul,eval_C,
    eval_X,eval_C,add_mul,mul_assoc,div_mul_cancel₀ _ hs]
  simp only [lift_line,map_add,map_mul,RatFunc.algebraMap_C]

end
section
open MvPolynomial (degreeOf)
variable {k K : Type} [Field k] [Field K] [CharP K 2130706433]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "ip" => (algebraMap K[X] (RatFunc K))
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "μ" => (mapRingHom cc)
variable {m : Form k →+* K} {i : Fin 4} {P Q : Form k} {L : (Form k)[X]}
variable {A B a b E F : K[X]} {l : RatFunc K} {V : Polynomial (RatFunc K)}
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
private theorem eval_velocity {v : K} (ha : a.eval v≠0)
    (h : 4*μ a*V+2*μ b=μ A*C l+μ B*C l⁻¹) :
    V.eval (cc v)=cc ((-2*b.eval v)/(4*a.eval v))+
      cc (A.eval v/(4*a.eval v))*l+cc (B.eval v/(4*a.eval v))*l⁻¹ := by
  have h₁ := congrArg (eval (cc v)) h
  simp only [coe_mapRingHom,eval_add,eval_mul,eval_C,eval_map_apply,eval_ofNat] at h₁
  have hn : cc (4:K)*cc (a.eval v)≠0 :=
    mul_ne_zero ((map_ne_zero_iff _ (cc).injective).mpr four_ne)
      ((map_ne_zero_iff _ (cc).injective).mpr ha)
  rw [map_ofNat] at hn
  simp only [map_div₀,map_mul,map_ofNat,map_neg]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,←add_div,eq_div_iff hn]
  linear_combination h₁

theorem project [Infinite k] (hm : Function.Injective m) (hi : i=2 ∨ i=3)
    (hL : Irreducible L) (hd : L.natDegree=1) (hn : retrace m i (pair L).2≠0)
    (hw : three_space m i P Q) (hq : degreeOf 2 Q=0)
    (hQ : column i (retrace m i) Q≠0)
    (hP : column i (retrace m i) P=column i (retrace m i) Q*V)
    (ha : a≠0) (hab : ¬Linked A B) (hl : ¬IsAlgebraic K l)
    (h : 4*μ a*V+2*μ b=μ A*C l+μ B*C l⁻¹)
    (hE : E.natDegree≤1) (hF : F.natDegree≤1)
    (hE' : (μ E).eval (rootAt m i L)≠0)
    (he : l*(μ E).eval (rootAt m i L)=(μ F).eval (rootAt m i L)) :
    RowStable m i (pair L).1 (pair L).2 := by
  let r := Arrow.row m i (pair L).1
  let s := Arrow.row m i (pair L).2
  have hs : ip s≠0 := hn
  have h₁ : ip (lift_line E r s)≠0 := by
    rw [←lift_bounded hs hE];exact mul_ne_zero hE' hs
  have h₂ : l*ip (lift_line E r s)=ip (lift_line F r s) := by
    rw [←lift_bounded hs hE,←lift_bounded hs hF,←mul_assoc]
    exact congrArg (·*ip s) he
  have hΩ (t : k) : (column i (retrace m i) Q).eval (cc (m (c₀ t))) =
      ip (Arrow.row m i (loom i 0 Q)) := by
    rw [←column_row m hi,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
      ((column_bound (retrace m i) i Q).trans_eq hq)),eval_C,eval_C]
  have hn' : ip (Arrow.row m i (loom i 0 Q))≠0 := by
    rw [←hΩ 0]
    have ht := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
      ((column_bound (retrace m i) i Q).trans_eq hq))
    rw [ht,eval_C]
    exact C_ne_zero.mp (ht ▸ hQ)
  let φ := m.comp c₀
  have hr (t : k) (ht : a.eval (φ t)≠0) :
      ip (Arrow.row m i (loom i t P))=ip (Arrow.row m i (loom i 0 Q))*
       (cc ((-2*b.eval (φ t))/(4*a.eval (φ t)))+cc (A.eval (φ t)/(4*a.eval (φ t)))*l+
          cc (B.eval (φ t)/(4*a.eval (φ t)))*l⁻¹) := by
    rw [←column_row m hi,hP,eval_mul,hΩ,←eval_velocity ht h];rfl
  obtain ⟨v,w,hv,hw',hvw⟩ := inspect_safe φ hab ha
  have hu : A.eval (φ v)/(4*a.eval (φ v))*(B.eval (φ w)/(4*a.eval (φ w))) ≠
      A.eval (φ w)/(4*a.eval (φ w))*(B.eval (φ v)/(4*a.eval (φ v))) := by
    rw [div_mul_div_comm,div_mul_div_comm,mul_comm (4*a.eval (φ w)) (4*a.eval (φ v))]
    exact fun e => hvw ((div_left_inj' (mul_ne_zero (mul_ne_zero four_ne hv) (mul_ne_zero four_ne hw'))).mp e)
  obtain ⟨W,hfin,hk,hW⟩ := hw
  exact row_project hm (row_coprime hL hd m hm i).symm hl h₁ h₂ (lift_mem E r s) (lift_mem F r s)
    hn' (hr v hv) (hr w hw') hu hk (hW Q (by simp) 0) (hW P (by simp) v) (hW P (by simp) w)

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.Cubic.Angle
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open MvPolynomial
open Grid (Bi RingAt)
open QuadTaylor.Singular.Fine.Arrow.Meet (Vanish)
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {a b c d : k} {P L : Bi k}
set_option maxHeartbeats 500000
set_option maxRecDepth 7000
def origin (a b c d : k) : Bi k :=
  (C b - C a * «X» 0) * (C d - C c * «X» 1)

def Par (a b c d : k) (L P : Bi k) : Prop :=
  ∃r s:k, P=C r * L + C s * origin a b c d

structure Turn (a b c d : k) where
  u : k
  v : k
  w : k
  t : k
  fst : u*a+v*b=1
  snd : w*c+t*d=1

private theorem dual {a b : k} (h : a≠0 ∨ b≠0) : ∃ u v:k,u*a+v*b=1 := by
  rcases h with h|h
  · exact ⟨a⁻¹,0,by rw [inv_mul_cancel₀ h,zero_mul,add_zero]⟩
  · exact ⟨0,b⁻¹,by rw [inv_mul_cancel₀ h,zero_mul,zero_add]⟩

theorem turn (h : a≠0 ∨ b≠0) (g : c≠0 ∨ d≠0) : Nonempty (Turn a b c d) := by
  obtain ⟨u,v,e⟩ := dual h
  obtain ⟨w,t,f⟩ := dual g
  exact ⟨⟨u,v,w,t,e,f⟩⟩

namespace Turn
variable (g : Turn a b c d)

def B : Bi k := (C g.u + C g.v * «X» 0) * (C d - C c * «X» 1)
def C₀ : Bi k := (C b - C a * «X» 0) * (C g.w + C g.t * «X» 1)
def D₀ : Bi k := (C g.u + C g.v * «X» 0) * (C g.w + C g.t * «X» 1)

theorem quad : origin a b c d*g.D₀ = g.B*g.C₀ := by
  simp only [origin,D₀,B,C₀]; ring

private theorem switch {u v a b : k} (he : u*a+v*b=1) (i : Fin 2) (x y : k) :
    C x+C y*«X» i = C (x*v-y*u)*(C b-C a*«X» i)+C (x*a+y*b)*(C u+C v*«X» i) := by
  have h : C u*C a+C v*C b = (1:Bi k) := by rw [←map_mul,←map_mul,←map_add,he,map_one]
  simp only [map_sub,map_add,map_mul]
  linear_combination -(C x+C y*«X» i)*h

theorem expand {x y z w : k} (he : P=C x+C y*«X» 0+C z*«X» 1+C w*(«X» 0*«X» 1)) :
    ∃ i j h:k, P=C i*origin a b c d+C j*g.B+C h*g.C₀+C (x*a*c+y*b*c+z*a*d+w*b*d)*g.D₀ := by
  subst P
  have hs :
      (C x+C y*«X» 0+C z*«X» 1+C w*(«X» 0*«X» 1) : Bi k) =
      (C (x*g.v-y*g.u)+C (z*g.v-w*g.u)*«X» 1)*(C b-C a*«X» 0) +
      (C (x*a+y*b)+C (z*a+w*b)*«X» 1)*(C g.u+C g.v*«X» 0) := by
    rw [show (C x+C y*«X» 0+C z*«X» 1+C w*(«X» 0*«X» 1) : Bi k) =
      (C x+C y*«X» 0)+(C z+C w*«X» 0)*«X» 1 by ring,
      switch g.fst 0 x y,switch g.fst 0 z w]
    ring
  rw [hs,switch g.snd,switch g.snd 1 (x*a+y*b)]
  refine ⟨(x*g.v-y*g.u)*g.t-(z*g.v-w*g.u)*g.w,
          (x*a+y*b)*g.t-(z*a+w*b)*g.w,
          (x*g.v-y*g.u)*c+(z*g.v-w*g.u)*d,?_⟩
  rw [show x*a*c+y*b*c+z*a*d+w*b*d=(x*a+y*b)*c+(z*a+w*b)*d by ring]
  simp only [origin,C₀,B,D₀];ring

theorem vanish (h : Vanish a b c d P) : ∃i j r:k,P=C i*origin a b c d+C j*g.B+C r*g.C₀ := by
  obtain ⟨x,y,z,w,e,f⟩ := h
  obtain ⟨i,j,r,hi⟩ := g.expand e
  rw [f,map_zero,zero_mul,add_zero] at hi
  exact ⟨i,j,r,hi⟩

theorem lines (σ : Bi k →ₗ[k] R) (h : Vanish a b c d P) :
    σ P ∈ Submodule.span k {σ (origin a b c d),σ g.B,σ g.C₀} := by
  obtain ⟨i,j,r,e⟩ := g.vanish h
  rw [e,map_add,map_add,←smul_eq_C_mul,←smul_eq_C_mul,←smul_eq_C_mul,map_smul,map_smul,map_smul]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _
    (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _
    (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem full (σ : Bi k →ₗ[k] R) (h : ∀i,degreeOf i P≤1) :
    σ P ∈ Submodule.span k {σ (origin a b c d),σ g.B,σ g.C₀,σ g.D₀} := by
  obtain ⟨x,y,z,w,e⟩ := bi_form h
  obtain ⟨i,j,r,hi⟩ := g.expand e
  rw [hi]
  rw [map_add,map_add,map_add,←smul_eq_C_mul,←smul_eq_C_mul,←smul_eq_C_mul,←smul_eq_C_mul,map_smul,map_smul,map_smul,map_smul]
  repeat' first | apply Submodule.add_mem | apply Submodule.smul_mem | apply Submodule.subset_span
  all_goals simp

theorem quad_map (L : Bi k) :
    ratio L (origin a b c d) * ratio L g.D₀ = ratio L g.B * ratio L g.C₀ := by
  rw [ratio_mul,ratio_mul L g.B g.C₀,g.quad]

theorem parallel (h : Par a b c d L P) {W : Submodule k (RingAt (Grid.incl L))}
    (ho : (1:RingAt (Grid.incl L))∈W) (he : ratio L (origin a b c d)∈W) : ratio L P∈W := by
  obtain ⟨r,s,rfl⟩ := h
  rw [map_add,←smul_eq_C_mul,←smul_eq_C_mul,map_smul,map_smul,ratio_self]
  exact W.add_mem (W.smul_mem _ ho) (W.smul_mem _ he)

end Turn
end
section
open Finset Module MvPolynomial
open Grid (Bi RingAt incl ρ)
open QuadTaylor.Singular.Fine.Arrow.Meet (Vanish)
open QuadTaylor.Euler.Simple
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {a b c d : k} {P L : Bi k} {D N : Four k} {m : ℕ}
set_option maxHeartbeats 500000
set_option maxRecDepth 7000
def Multiple (P L : Bi k) : Prop := ∃r:k, P=C r*L

structure Secant (D N : Four k) (a b c d : k) : Prop where
  live : a≠0 ∨ b≠0
  live' : c≠0 ∨ d≠0
  line : Vanish a b c d (pick D 1 0)
  second : ∀i j:ℕ,i+j=2 → Vanish a b c d (pick D i j) ∧ Vanish a b c d (pick N i j)
  pureD : ∀j:ℕ,2≤j → j≤170 → Vanish a b c d (pick D 0 j)
  extra : ¬Multiple (pick D 1 0) (origin a b c d) →
    ¬Multiple (pick D 0 2) (pick D 1 0) →
      Vanish a b c d (pick D 1 2) ∧ Vanish a b c d (pick N 0 3) ∧
      Par a b c d (pick D 1 0) (pick D 0 2) ∧ Par a b c d (pick D 1 0) (pick D 1 1) ∧
      Par a b c d (pick D 1 0) (pick N 0 2)

theorem van_neg (h : Vanish a b c d P) : Vanish a b c d (-P) := by
  obtain ⟨x,y,z,w,e,r⟩ := h
  refine ⟨-x,-y,-z,-w,?_,?_⟩
  · rw [e,map_neg,map_neg,map_neg,map_neg];ring
  · linear_combination -r


theorem Secant.pair (h : Secant D N a b c d) {i : Idx} (hi : i∈Fuss.support D N)
    (h₂ : ar i+br i=2) : Vanish a b c d (coeffR D N i) := by
  rcases (Fuss.source i hi).2.2 with ⟨_,e⟩|⟨_,e⟩
  · rw [e];exact (h.second _ _ h₂).2
  · rw [e];exact van_neg (h.second _ _ h₂).1

theorem Secant.minor (h : Secant D N a b c d) (hw : degreeOf 1 D≤170)
    {i : Idx} (hi : i∈Fuss.support D N)
    (ha : ar i+br i=2 ∨ ar i=0 ∧ cr i=1) : Vanish a b c d (coeffR D N i) := by
  rcases ha with ha|⟨ha,hc⟩
  · exact h.pair hi ha
  obtain ⟨h₂,h₃,h₄⟩ := Fuss.source i hi
  have e := h₄.resolve_left (fun e => by omega)
  rw [e.2,ha] at h₃ ⊢
  exact van_neg (h.pureD _ (by omega) ((Fuss.le_width (neg_ne_zero.mp h₃)).trans hw))

private theorem scale_frame {x y z p : R} {r : k} (h : (1:R)=r • x)
    (hr : r≠0) (hm : x*p=y*z) :
    x=r⁻¹ • (1:R) ∧ p=r • (y*z) := by
  constructor
  · conv_rhs => rw [h]
    rw [inv_smul_smul₀ hr]
  · rw [←hm,←smul_mul_assoc,←h,one_mul]

private theorem triple_mem {x y z : R} {W : Submodule k R}
    (hx : x∈W) (hy : y∈W) (hz : z∈W) : Submodule.span k {x,y,z} ≤ W := by
  refine Submodule.span_le.mpr ?_
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl <;> assumption

private theorem quad_mem {x y z q : R} {W : Submodule k R}
    (hx : x∈W) (hy : y∈W) (hz : z∈W) (hq : q∈W) :
    Submodule.span k {x,y,z,q} ≤ W := by
  refine Submodule.span_le.mpr ?_
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> assumption

private theorem flat_layer {i j n e f : ℕ} (h : 2≤n+e) (hc : f≤1)
    (hij : i+j+1 ≤ n+e) : Layer .flat (n+e) 1 i j 0 (e+f) :=
  ⟨rfl,hij,by omega⟩

theorem Secant.flat (h : Secant D N a b c d) (hd : narrow D) (hn : narrow N)
    (hne : pick D 1 0≠0) (hm : Multiple (pick D 1 0) (origin a b c d)) :
    Certificate (pick D 1 0) (Fuss.support D N) ar br cr (coeffR D N) := by
  obtain ⟨g⟩ := turn h.live h.live'
  let L := pick D 1 0
  obtain ⟨r,hr⟩ := hm
  have hu : r≠0 := fun e => hne (by rw [hr,e,map_zero,zero_mul])
  have he : 1 = r • ratio L (origin a b c d) := by
    rw [←map_smul,smul_eq_C_mul,←hr];exact (ratio_self L).symm
  obtain ⟨h₀,h₁⟩ := scale_frame he hu (g.quad_map L)
  let «Z» : Coords (RingAt (incl L)) := ⟨ratio L g.B,ratio L g.C₀,0,ρ (incl L) («X» 2)⟩
  have hx : «Z».x∈box k .flat «Z» 2 0 := by
    simpa [Coords.term] using (place (k:=k) (C:=«Z») (show Layer .flat 2 0 1 0 0 0 by simp [Layer]))
  have hy : «Z».y∈box k .flat «Z» 2 0 := by
    simpa [Coords.term] using (place (k:=k) (C:=«Z») (show Layer .flat 2 0 0 1 0 0 by simp [Layer]))
  have hz : «Z».x*«Z».y∈box k .flat «Z» 2 0 := by
    simpa [Coords.term] using (place (k:=k) (C:=«Z») (show Layer .flat 2 0 1 1 0 0 by simp [Layer]))
  refine ⟨.flat,.none,«Z»,rfl,Or.inl rfl,⟨rfl,?_⟩,?_⟩
  · intro P hP
    refine quad_mem ?_ hx hy ?_ (g.full (ratio L) hP)
    · rw [h₀];exact Submodule.smul_mem _ _ (mono (by decide : 0≤2) le_rfl one)
    · rw [h₁];exact Submodule.smul_mem _ _ hz
  intro i hi
  obtain ⟨hab,_,hcase⟩ := Fuss.source i hi
  have hc : cr i≤1 := hcase.elim (fun e => by omega) (fun e => by omega)
  let W := charge k .flat «Z» (ar i) (br i) (cr i)
  have hz₀ : ratio L (origin a b c d)∈W := by
    rw [h₀]
    apply Submodule.smul_mem
    simpa [Coords.term] using (pay (k:=k) (C:=«Z») (d:=ar i) (e:=br i) (i:=cr i)
      (flat_layer (i:=0) (j:=0) hab hc (by omega)))
  have hx₀ : «Z».x∈W := by
    simpa [Coords.term] using (pay (k:=k) (C:=«Z») (d:=ar i) (e:=br i) (i:=cr i)
      (flat_layer (i:=1) (j:=0) hab hc (by omega)))
  have hy₀ : «Z».y∈W := by
    simpa [Coords.term] using (pay (k:=k) (C:=«Z») (d:=ar i) (e:=br i) (i:=cr i)
      (flat_layer (i:=0) (j:=1) hab hc (by omega)))
  by_cases h₂ : ar i+br i=2
  · exact triple_mem hz₀ hx₀ hy₀ (g.lines (ratio L) (h.pair hi h₂))
  refine quad_mem hz₀ hx₀ hy₀ ?_ (g.full (ratio L) (Fuss.support_bound hd hn i hi))
  rw [h₁]
  apply Submodule.smul_mem
  change «Z».x*«Z».y∈W
  simpa [Coords.term] using (pay (k:=k) (C:=«Z») (d:=ar i) (e:=br i) (i:=cr i)
    (flat_layer (i:=1) (j:=1) hab hc (by omega)))

end
end Aster71.Plane.Cubic.Angle
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Euler.Simple Cubic.Angle
open Cubic.Grid (Bi)
variable {k : Type} [Field k] {A B G E : Polynomial k} {D N : Form k} {ξ : k}
local notation "a₀" => A.eval ξ
local notation "b₀" => B.eval ξ
local notation "c₀" => G.eval ξ
local notation "d₀" => E.eval ξ
set_option maxHeartbeats 320000
set_option maxRecDepth 8000
def tangent (ξ : k) (A B G E : Polynomial k) (P : Bi k) :=
  polarEval (A.derivative.eval ξ) (B.derivative.eval ξ) (G.eval ξ) (E.eval ξ) P +
  polarEval (A.eval ξ) (B.eval ξ) (G.derivative.eval ξ) (E.derivative.eval ξ) P

theorem tangent_origin : tangent ξ A B G E (origin a₀ b₀ c₀ d₀) = 0 := by
  simp [tangent,polarEval,origin]
  ring

private theorem tangent_sum (u v : k) (P Q : Bi k) :
    tangent ξ A B G E (C u * P + C v * Q) =
      u * tangent ξ A B G E P + v * tangent ξ A B G E Q := by
  simp only [tangent,polarEval,map_add,map_mul,eval_C]
  ring

theorem tangent_par {P L : Bi k} (h : tangent ξ A B G E L = 0)
    (hp : Par a₀ b₀ c₀ d₀ L P) : tangent ξ A B G E P = 0 := by
  obtain ⟨u,v,e⟩ := hp
  rw [e,tangent_sum,h,tangent_origin,mul_zero,mul_zero,add_zero]

variable [Infinite k]

theorem Meets.first_iff (hm : Meets ξ A B G E D) (hd : First.Sized 170 1 1 D)
    (r : k) (j : ℕ) :
    Vanish a₀ b₀ c₀ d₀ (Euler.Simple.pick (drift ξ r D) 1 j) ↔ tangent ξ A B G E (Euler.Simple.pick (drift ξ r D) 0 j) = 0 := by
  rw [vanish_iff _ _ _ _ (pick_bound (drift_sized ξ r hd).2 _ _)]
  have h := hm.first r j
  rw [eq_neg_of_add_eq_zero_left h,neg_eq_zero]
  rfl

theorem Meets.second_iff (hm : Meets ξ A B G E D) (hd : First.Sized 170 1 1 D)
    (r : k) (j : ℕ) (hz : Euler.Simple.pick (drift ξ r D) 0 j = 0) :
    Vanish a₀ b₀ c₀ d₀ (Euler.Simple.pick (drift ξ r D) 2 j) ↔ tangent ξ A B G E (Euler.Simple.pick (drift ξ r D) 1 j) = 0 := by
  rw [vanish_iff _ _ _ _ (pick_bound (drift_sized ξ r hd).2 _ _)]
  have h := hm.second r j hz
  rw [eq_neg_of_add_eq_zero_left h,neg_eq_zero]
  rfl

theorem Meets.flat (hm : Meets ξ A B G E D) (hd : First.Sized 170 1 1 D)
    (r : k) (hD : Euler.Simple.pick (drift ξ r D) 0 0 = 0) (h : Multiple (Euler.Simple.pick (drift ξ r D) 1 0) (origin a₀ b₀ c₀ d₀)) :
    Vanish a₀ b₀ c₀ d₀ (Euler.Simple.pick (drift ξ r D) 2 0) := by
  obtain ⟨u,hu⟩ := h
  apply (hm.second_iff hd r 0 hD).mpr
  exact tangent_par tangent_origin ⟨u,0,by rw [hu,map_zero,zero_mul,add_zero]⟩

theorem Meets.secant (hm : Meets ξ A B G E D) (hn : Meets ξ A B G E N)
    (hd : First.Sized 170 1 1 D) (hf : First.Sized 170 1 1 N)
    (ha : Live ξ A B) (hb : Live ξ G E) (r : k)
    (hD : Euler.Simple.pick (drift ξ r D) 0 0 = 0) (hY : Euler.Simple.pick (drift ξ r D) 0 1 = 0)
    (hN : Euler.Simple.pick (drift ξ r N) 0 0 = 0) (hX : Euler.Simple.pick (drift ξ r N) 1 0 = 0)
    (hL : Euler.Simple.pick (drift ξ r N) 0 1 = Euler.Simple.pick (drift ξ r D) 1 0)
    (hv : ¬ Multiple (Euler.Simple.pick (drift ξ r D) 1 0) (origin a₀ b₀ c₀ d₀) →
      Vanish a₀ b₀ c₀ d₀ (Euler.Simple.pick (drift ξ r D) 2 0))
    (hp : ¬ Multiple (Euler.Simple.pick (drift ξ r D) 1 0) (origin a₀ b₀ c₀ d₀) →
      ¬ Multiple (Euler.Simple.pick (drift ξ r D) 0 2) (Euler.Simple.pick (drift ξ r D) 1 0) →
      Par a₀ b₀ c₀ d₀ (Euler.Simple.pick (drift ξ r D) 1 0) (Euler.Simple.pick (drift ξ r D) 0 2) ∧
      Par a₀ b₀ c₀ d₀ (Euler.Simple.pick (drift ξ r D) 1 0) (Euler.Simple.pick (drift ξ r D) 1 1) ∧
      Par a₀ b₀ c₀ d₀ (Euler.Simple.pick (drift ξ r D) 1 0) (Euler.Simple.pick (drift ξ r N) 0 2)) :
    Secant (drift ξ r D) (drift ξ r N) a₀ b₀ c₀ d₀ := by
  have h20 : Vanish a₀ b₀ c₀ d₀ (Euler.Simple.pick (drift ξ r D) 2 0) := by
    by_cases h : Multiple (Euler.Simple.pick (drift ξ r D) 1 0) (origin a₀ b₀ c₀ d₀)
    · exact hm.flat hd r hD h
    · exact hv h
  have ht := (hm.second_iff hd r 0 hD).mp h20
  refine ⟨ha,hb,hm.leading hd r 0 hD,?_,fun j _ _ => hm.pure hd r j,?_⟩
  · intro i j hij
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact ⟨hm.pure hd r j,hn.pure hf r j⟩
    · rw [show j=1 by omega]
      exact ⟨hm.leading hd r 1 hY,(hn.first_iff hf r 1).mpr (by rw [hL]; exact ht)⟩
    · rw [show j=0 by omega]
      refine ⟨h20,(hn.second_iff hf r 0 hN).mpr ?_⟩
      simp [hX,tangent,polarEval]
  · intro h h'
    have hs := hp h h'
    exact ⟨(hm.first_iff hd r 2).mpr (tangent_par ht hs.1),hn.pure hf r 3,hs⟩

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
open TrivSqZeroExt
local notation "TK" => TrivSqZeroExt K K
variable {m : Form k →+* K} {x v : K} {i : Fin 4}
variable {A B R S : Form k}
variable {L : (Form k)[X]}
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem pack_mirror (σ : k →+* k) (m : Form k →+* K) (hi : Function.Injective m)
    (τ : K →+* K) (hτ : ∀ a, τ (m (c₀ a))=m (c₀ (σ a)))
    (hξ : τ (m (y₀ 0))=m (y₀ 0)) (hy : τ (m (y₀ 1))=m (y₀ 1))
    (ht : τ (m (y₀ 2))=m (y₀ 3))
    (hz : (pack 2 P).coeff 3=0) : (pack 3 (MvPolynomial.map σ P)).coeff 3=0 := by
  have h₁ : (mapRingHom τ).comp ((mapRingHom m).comp (pack 2)) =
      ((mapRingHom m).comp (pack 3)).comp (MvPolynomial.map σ) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [pack,hτ]
    intro a; fin_cases a <;> simp [pack,hξ,hy,ht]
  have h₂ : ((pack 2 P).map m).map τ=(pack 3 (MvPolynomial.map σ P)).map m :=
    DFunLike.congr_fun h₁ P
  apply hi
  rw [← coeff_map,←h₂,coeff_map,coeff_map,hz,map_zero,map_zero]

theorem calm [CharP k 2130706433] [Infinite k]
    (h : FormalFlow P Q H) (hw : MvPolynomial.weightedTotalDegree Fin.val H ≤ 7)
    (hP : degreeOf 2 P≤3) (hQ : degreeOf 2 Q=0) (hq : Q≠0)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hcut : OneCut σ (physicalF σ P Q) (physicalG σ P Q H))
    (hc : Carrier (physicalF σ P Q) (physicalG σ P Q H) L)
    {T : Type} [CommRing T] [IsDomain T] {φ : Form k →+* T} {u : T}
    (hn : (physicalF σ P Q).map φ≠0) (hf : ((physicalF σ P Q).map φ).eval u=0)
    (hg : ((physicalG σ P Q H).map φ).eval u≠0)
    (hdeg : degreeOf 1 (pair L).2 ≤ 170)
    (hp : (pack 2 P).coeff 3=0) : Separated (pair L).2 := by
  obtain ⟨E,hE,hI,hC,m,τ,x,hi,hfrac,hτ,hξ,hy,ht,-,hm,hf',hg',hd,he⟩ := hc.generic σ hn hf hg
  have hs := divide_simple hf' hg' (hcut E m hi τ hτ hξ hy ht x hm hf' hg')
  have hS : degreeOf 2 (MvPolynomial.map σ Q)=0 := by rw [mapped_width,hQ]
  have hR : degreeOf 2 (MvPolynomial.map σ P)≤3 := by rw [mapped_width];exact hP
  have ht' : MvPolynomial.map σ Q≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hq
  obtain ⟨h₁,h₂⟩ := wind_both h (h.conjugate σ hσ ha) hw hP hR hQ hS hq ht' m hi hc hm hf' hg' hs
  have hb : (pair L).2 ≠ 0 := fun e => hd (by rw [e,map_zero])
  have hJ := port_ne m hi x 2 (.inl rfl) hq hQ
  have hK := port_ne m hi x 3 (.inr rfl) ht' hS
  rw [port_free _ _ _ hQ] at hJ
  rw [port_free _ _ _ hS] at hK
  have hv := pack_mirror σ m hi τ hτ hξ hy ht hp
  exact separate (u:=(pack 2 P).coeff) (v:=(pack 3 (MvPolynomial.map σ P)).coeff)
    (A:=(pair L).1) (pair_relPrime hc.prime hc.linear) hb hdeg
    ((map_ne_zero_iff m hi).mp hJ) ((map_ne_zero_iff m hi).mp hK)
    (loom_avoid Q 2 3 Dp Dp Dp)
    (loom_avoid _ 3 2 Dp Dp Dp) hp hv h₁ h₂

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
section
set_option linter.all false
open Polynomial LocalRow
open MvPolynomial (pderiv degreeOf)
section
variable {k K : Type} [Field k] [Field K]
    {m : Form k →+* K} {i j : Fin 4} {d e : K →+ K}
    {F D : Form k} {U : K[X]}
variable [CharP K 2130706433] {d₂ d₃ : K →+ K} {V : K[X]}
set_option maxHeartbeats 1150000
set_option maxRecDepth 11000
theorem balance_slope (hu : U.natDegree=1) (hv : V.natDegree=1)
    (h₂ : Positive m 2 F D U) (h₃ : Positive m 3 F D V)
    (hd₂ : Sense m 2 d₂) (hd₃ : Sense m 3 d₃)
    (hc : ∀ x:K,d₂ (d₃ x)=d₃ (d₂ x)) (hV : m F+ratio V*m D≠0)
    {G:Form k} (hdecomp : ∃ α β:K,d₂ α=0 ∧ d₃ β=0 ∧
      m G=α*(m F+ratio U*m D)+β*(m F+ratio V*m D)) :
    ∃ γ a:K,d₂ γ=0 ∧ d₂ a=0 ∧
      d₃ (m F+ratio V*m D)=γ*(m F+ratio V*m D) ∧
      d₃ (m G)-γ*m G=a*(m F+ratio U*m D) := by
  obtain ⟨α,β,ha,hb,hg⟩ := hdecomp
  obtain ⟨l,hl,he⟩ := cross_rate hu h₂ hd₂ hd₃ Dp Dp
    Dp Dp Dp hc
  obtain ⟨b,hb',he'⟩ := cross_rate hv h₃ hd₃ hd₂ Dp Dp
    Dp Dp Dp (fun x => (hc x).symm)
  let γ := d₃ (m F+ratio V*m D)/(m F+ratio V*m D)
  have hγ : d₂ γ=0 := swap_rate hd₃ hd₂ (fun x => (hc x).symm) hV hb' he'
  have hγ' : d₃ (m F+ratio V*m D)=γ*(m F+ratio V*m D) := (div_mul_cancel₀ _ hV).symm
  refine ⟨γ,d₃ α+α*l-γ*α,hγ,?_,hγ',?_⟩
  · rw [map_sub,map_add,hd₂.prod,hd₂.prod,hc,ha,hl,hγ,map_zero]
    ring
  rw [hg,map_add,hd₃.prod,hd₃.prod,he,hγ',hb]
  ring

theorem kill_slope (hF : First.Sized 170 359 359 F) (hD : First.Sized 170 359 359 D)
    {G : Form k} (hG : First.Sized 170 359 359 G)
    (hu : U.natDegree=1) (hv : V.natDegree=1)
    (h₂ : Positive m 2 F D U) (h₃ : Positive m 3 F D V)
    (hd₂ : Sense m 2 d₂) (hd₃ : Sense m 3 d₃)
    (hc : ∀ x:K,d₂ (d₃ x)=d₃ (d₂ x)) (hV : m F+ratio V*m D≠0)
    (hdecomp : ∃ α β:K,d₂ α=0 ∧ d₃ β=0 ∧
      m G=α*(m F+ratio U*m D)+β*(m F+ratio V*m D))
    {s t p q:k} {v w:K} (cv:Still m v) (cw:Still m w)
    (hs : m (pin 2 t F)+ratio U*m (pin 2 t D)=v*(m (pin 2 s F)+ratio U*m (pin 2 s D)))
    (ht : m (pin 3 q F)+ratio V*m (pin 3 q D)=w*(m (pin 3 p F)+ratio V*m (pin 3 p D))) :
    mix m s t p q v w G = 0 := by
  obtain ⟨γ,a,hγ,ha,hγ',he⟩ := balance_slope hu hv h₂ h₃ hd₂ hd₃ hc hV hdecomp
  have hru := ratio_fixed hu h₂ hd₂ Dp Dp
  have hrv := ratio_fixed hv h₃ hd₃ Dp Dp
  have h₁ : 1*m (pderiv 3 G)+(-γ)*m G=a*m F+(a*ratio U)*m D := by
    rw [hd₃.apply] at he
    linear_combination he
  have h₁' (x:k) : d₃ (m (pin 2 x G))-γ*m (pin 2 x G)=
      a*(m (pin 2 x F)+ratio U*m (pin 2 x D)) := by
    have hh := pin_four hd₂ hd₂.one (show d₂ (-γ)=0 by rw [map_neg,hγ,neg_zero])
      ha (show d₂ (a*ratio U)=0 by rw [hd₂.prod,ha,hru];ring)
      ((pd_width ..).trans hG.2.1) hG.2.1 hF.2.1 hD.2.1 h₁ x
    rw [hd₃.apply,dpin (by decide : (3:Fin 4)≠2)]
    linear_combination hh
  let «Z» := m (pin 2 t G)-v*m (pin 2 s G)
  have hz : d₃ «Z»=γ*«Z» := by
    unfold «Z»
    rw [map_sub,hd₃.prod,cv 3 Dp _ hd₃]
    linear_combination h₁' t - v * h₁' s + a * hs
  let r := «Z»/(m F+ratio V*m D)
  have hr : d₃ r=0 := same_rate hd₃ hV hz hγ'
  have h₂' : 1*m (pin 2 t G)+(-v)*m (pin 2 s G)=r*m F+(r*ratio V)*m D := by
    have h : r*(m F+ratio V*m D)=«Z» := div_mul_cancel₀ _ hV
    unfold «Z» at h
    linear_combination -h
  have hh (x:k) : degreeOf 3 (pin 2 x G) ≤ 359 := (pin_width _ _ _ _).trans hG.2.2
  have h₃' := pin_four hd₃ hd₃.one (show d₃ (-v)=0 by rw [map_neg,cv 3 Dp _ hd₃,neg_zero])
    hr (show d₃ (r*ratio V)=0 by rw [hd₃.prod,hr,hrv];ring)
    (hh t) (hh s) hF.2.2 hD.2.2 h₂'
  unfold mix cell
  linear_combination h₃' q - w * h₃' p + r * ht
end
section
variable {k K : Type} [Field k] [Field K]
variable {m : Form k →+* K}
local notation "con" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
private theorem generic_four [Infinite k] {A B E G:Form k} {a b:K}
    (h : ∀ x:k,m (pin 2 x A)+a*m (pin 2 x B)=b*(m (pin 2 x E)+a*m (pin 2 x G))) :
    m A+a*m B=b*(m E+a*m G) := by
  have hh : row m 2 A+C a*row m 2 B=C b*(row m 2 E+C a*row m 2 G) := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (m.comp con).injective).mono
    rintro _ ⟨x,rfl⟩
    simpa only [Set.mem_setOf_eq,eval_add,eval_mul,eval_C,RingHom.comp_apply,pin_row] using h x
  have he := congrArg (eval (m (MvPolynomial.X 2))) hh
  simpa only [eval_add,eval_mul,eval_C,eval_row] using he

private theorem cross_swap_cell (x y : k) (F : Form k) :
    pin 2 x (pin 3 y F) = cell x y F := by
  suffices (pin 2 x).comp (pin 3 y) = (pin 3 y).comp (pin 2 x) from
    DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a; simp [pin]
  · intro i; fin_cases i <;> simp [pin]

private theorem cross_shifted [CharP K 2130706433] {d : K →+ K} (hd : Sense m 1 d)
    {s t p q : k} {v w : K} (hv : Still m v) (hw : Still m w)
    {F : Form k} (hF : First.Sized 170 359 359 F)
    (he : mix m s t p q v w F = 0) : Shifted m s t p q v w F := by
  have heq := sub_eq_zero.mp he
  have hv₁ := hv 1 Dp d hd
  have hw₁ := hw 1 Dp d hd
  have hb (a b : k) : degreeOf 1 (cell a b F) ≤ 359 := by
    exact (pin_width 3 1 b (pin 2 a F)).trans
      ((pin_width 2 1 a F).trans (hF.1.trans Dp))
  have hw' := pin_four hd hd.one (show d (v*w)=0 by rw [hd.prod,hv₁,hw₁];ring)
    hv₁ hw₁ (hb t q) (hb s p) (hb s q) (hb t p) (by rw [one_mul];exact heq)
  intro y
  simpa only [one_mul] using hw' y

theorem cross_three [Infinite k] [CharP K 2130706433] (hm : Function.Injective m)
    (hfrac : ∀ b : K, ∃ p q : Form k, m q ≠ 0 ∧ b=m p/m q)
    {F D : Form k} (hF : First.Sized 170 359 359 F) (hD : First.Sized 170 359 359 D)
    {U V : K[X]} (hu : U.natDegree=1) (hv : V.natDegree=1) (hne : ratio U ≠ ratio V)
    (h₂ : Positive m 2 F D U) (h₃ : Positive m 3 F D V)
    {P Q R S : k[X]} (hp : BasisPair P Q) (hq : Q≠0) (hr : BasisPair R S) (hs : S≠0)
    {d₀ d₂ d₃:K →+ K} (hd₀ : Sense m 0 d₀) (hd₂ : Sense m 2 d₂) (hd₃ : Sense m 3 d₃)
    (hc : ∀ x:K,d₂ (d₃ x)=d₃ (d₂ x)) (hV : m F+ratio V*m D≠0)
    (hdecomp : ∃ α β:K,d₂ α=0 ∧ d₃ β=0 ∧
      m (pderiv 0 D)=α*(m F+ratio U*m D)+β*(m F+ratio V*m D))
    (haxis : ∃ (s t:k) (v:K), Spots P Q s t ∧ Still m v ∧ d₀ v≠0 ∧
      m (pin 2 t F)+ratio U*m (pin 2 t D)=v*(m (pin 2 s F)+ratio U*m (pin 2 s D))) :
    ∃ (s t p q : k) (v w : K), Spots P Q s t ∧ Spots R S p q ∧ d₀ v≠0 ∧
      Shifted m s t p q v w F ∧ Shifted m s t p q v w D ∧
      Shifted m s t p q v w (pderiv 0 D) := by
  obtain ⟨d₁,h₁⟩ := sense_exists hm hfrac 1
  obtain ⟨s,t,v,hst,cv,hdv,hst'⟩ := haxis
  have hr₀ := ratio_fixed hu h₂ hd₃ Dp Dp
  have hr₁ := cv 3 Dp _ hd₃
  have hbase : 1*m (pin 2 t F)+ratio U*m (pin 2 t D)=
      v*m (pin 2 s F)+(v*ratio U)*m (pin 2 s D) := by linear_combination hst'
  have hv' := pin_four hd₃ hd₃.one hr₀ hr₁
    (show d₃ (v*ratio U)=0 by rw [hd₃.prod,hr₀,hr₁];ring)
    ((pin_width 2 3 t F).trans hF.2.2) ((pin_width 2 3 t D).trans hD.2.2)
    ((pin_width 2 3 s F).trans hF.2.2) ((pin_width 2 3 s D).trans hD.2.2) hbase
  obtain ⟨p,q,w,hpq,cw,hw'⟩ := axis hv h₃ (j:=2) Dp Dp
    Dp hd₂ hF.2.1 hD.2.1 hr hs
  have hA : mix m s t p q v w F + ratio U * mix m s t p q v w D = 0 := by
    unfold mix cell
    linear_combination hv' q - w * hv' p
  have hB : mix m s t p q v w F + ratio V * mix m s t p q v w D = 0 := by
    simp only [cross_swap_cell] at hw'
    unfold mix
    linear_combination hw' t - v * hw' s
  have hd : mix m s t p q v w D = 0 := by
    apply (mul_eq_zero.mp (show (ratio U - ratio V) * mix m s t p q v w D = 0 by
      linear_combination hA - hB)).resolve_left (sub_ne_zero.mpr hne)
  rw [hd,mul_zero,add_zero] at hA
  have hg : First.Sized 170 359 359 (pderiv 0 D) :=
    ⟨(pd_width ..).trans hD.1,(pd_width ..).trans hD.2.1,(pd_width ..).trans hD.2.2⟩
  have hk := kill_slope hF hD hg hu hv h₂ h₃ hd₂ hd₃ hc hV hdecomp cv cw hst'
    (generic_four hw')
  exact ⟨s,t,p,q,v,w,hst,hpq,hdv,cross_shifted h₁ cv cw hF hA,
    cross_shifted h₁ cv cw hD hd,cross_shifted h₁ cv cw hg hk⟩

end
end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial
open MvPolynomial (pderiv pderiv_mul)
variable {k K : Type} [Field k] [Field K]
variable {m : Form k →+* K} {v w : K} {s t p q ξ : k} {F D : Form k}
variable {d₀ : K →+ K} {a b c d : k[X]}
set_option maxHeartbeats 500000
set_option maxRecDepth 7500
private theorem path_fixed (s t y : k) (P : Form k) :
    (First.sample s t (C y) P).derivative = First.sample s t (C y) (pderiv 0 P) := by
  have hx (l : Fin 4) : (First.sample s t (C y) (MvPolynomial.X l)).derivative =
      First.sample s t (C y) (pderiv 0 (MvPolynomial.X l)) := by
    fin_cases l <;> simp [First.sample]
  induction P using MvPolynomial.induction_on with
  | C c => simp [First.sample]
  | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  | mul_X _ l h₁ => rw [map_mul,derivative_mul,h₁,hx,pderiv_mul,map_add,map_mul,map_mul]

private theorem active_num (hd₀ : Sense m 0 d₀) (hv : d₀ v ≠ 0) {x y : Form k}
    (hy : m y ≠ 0) (he : v = m x / m y) :
    y * pderiv 0 x - x * pderiv 0 y ≠ 0 := by
  intro hz
  have h : v * m y = m x := (eq_div_iff hy).mp he
  have hk := hd₀.prod v (m y)
  rw [h,hd₀.apply,hd₀.apply] at hk
  have hz' := congrArg m hz
  simp only [map_sub,map_mul,map_zero] at hz'
  apply mul_ne_zero (mul_ne_zero hv hy) hy
  linear_combination hz' - m y * hk - m (pderiv 0 y) * h

theorem clear_motion [Infinite k] (hm : Function.Injective m)
    (hfrac : ∀ z : K, ∃ x y : Form k, m y ≠ 0 ∧ z = m x / m y)
    (hd₀ : Sense m 0 d₀) (hv : d₀ v ≠ 0)
    (hf : Shifted m s t p q v w F) (hd : Shifted m s t p q v w D)
    (hx : Shifted m s t p q v w (pderiv 0 D)) :
    ∃ a b c d : k[X], a ≠ 0 ∧ c ≠ 0 ∧ a*b.derivative - b*a.derivative ≠ 0 ∧
      Square s t p q a b c d F ∧ Square s t p q a b c d D ∧
      Square s t p q a b c d (pderiv 0 D) := by
  obtain ⟨b,a,ha,he⟩ := hfrac v
  obtain ⟨d,c,hc,hf'⟩ := hfrac w
  obtain ⟨x,h₁,h₂⟩ := select
    (mul_ne_zero (show a≠0 from fun e => ha (by rw [e,map_zero]))
      (show c≠0 from fun e => hc (by rw [e,map_zero]))) (active_num hd₀ hv ha he)
  rw [map_mul,mul_ne_zero_iff] at h₁
  rw [map_sub,map_mul,map_mul,←path_fixed,←path_fixed] at h₂
  let σ := First.sample (x 2) (x 3) (C (x 1))
  exact ⟨σ a,σ b,σ c,σ d,h₁.1,h₁.2,h₂,clear_one hm ha hc he hf' hf x,
    clear_one hm ha hc he hf' hd x,clear_one hm ha hc he hf' hx x⟩

theorem center_motion (ξ : k) (ha : a ≠ 0) (hc : c ≠ 0)
    (hv : a*b.derivative - b*a.derivative ≠ 0)
    (hf : Square s t p q a b c d F) (hd : Square s t p q a b c d D)
    (hx : Square s t p q a b c d (pderiv 0 D)) :
    ∃ a b c d : k[X], Live ξ a b ∧ Live ξ c d ∧ a*b.derivative - b*a.derivative ≠ 0 ∧
      Square s t p q a b c d F ∧ Square s t p q a b c d D ∧
      Square s t p q a b c d (pderiv 0 D) := by
  obtain ⟨g,a',b',hg,rfl,rfl,hl⟩ := strip_aux ξ _ a b ha le_rfl
  obtain ⟨h,c',d',hh,rfl,rfl,hl'⟩ := strip_aux ξ _ c d hc le_rfl
  refine ⟨a',b',c',d',hl,hl',?_,cancel hg hh hf,cancel hg hh hd,cancel hg hh hx⟩
  intro e
  apply hv
  rw [derivative_mul,derivative_mul]
  linear_combination g^2 * e


def gridVal (s t p q : k) (a b c d : k[X]) (D : Form k) («Y» : k[X]) :=
  a*c*First.sample t q «Y» D + b*d*First.sample s p «Y» D -
    (b*c*First.sample s q «Y» D + a*d*First.sample t p «Y» D)

def Along (s t p q : k) (a b c d e f g h : k[X]) (D : Form k) : Prop :=
  ∀ y : k, gridVal s t p q e f c d D (C y) + gridVal s t p q a b g h D (C y) = 0

theorem along_deriv (hd : Square s t p q a b c d D)
    (hx : Square s t p q a b c d (pderiv 0 D)) :
    Along s t p q a b c d a.derivative b.derivative c.derivative d.derivative D := by
  intro y
  have e := congrArg derivative (hd (C y))
  simp only [derivative_add,derivative_mul,path_fixed] at e
  unfold gridVal
  linear_combination e - hx (C y)

private theorem factor_pair (hl : Live ξ a b) {e f : k[X]}
    (hz : a.eval ξ * f.eval ξ - b.eval ξ * e.eval ξ = 0) :
    ∃ u : k, ∃ x y : k[X], e = C u*a+(«X»-C ξ)*x ∧ f = C u*b+(«X»-C ξ)*y := by
  have h : ∃ u : k, e.eval ξ = u*a.eval ξ ∧ f.eval ξ = u*b.eval ξ := by
    rcases hl with h|h
    · exact ⟨e.eval ξ/a.eval ξ,(div_mul_cancel₀ _ h).symm,by field_simp;linear_combination hz⟩
    · exact ⟨f.eval ξ/b.eval ξ,by field_simp;linear_combination -hz,(div_mul_cancel₀ _ h).symm⟩
  obtain ⟨u,hu,hv⟩ := h
  obtain ⟨x,hx⟩ := (show «X»-C ξ ∣ e-C u*a from dvd_iff_isRoot.mpr
    (by rw [IsRoot,eval_sub,eval_mul,eval_C,hu,sub_self]))
  obtain ⟨y,hy⟩ := (show «X»-C ξ ∣ f-C u*b from dvd_iff_isRoot.mpr
    (by rw [IsRoot,eval_sub,eval_mul,eval_C,hv,sub_self]))
  exact ⟨u,x,y,by linear_combination hx,by linear_combination hy⟩

theorem along_reduce (ha : Live ξ a b) (hc : Live ξ c d) (hd : Square s t p q a b c d D)
    (n : ℕ) (e f g h : k[X]) (he : a*f-b*e ≠ 0) (hn : (a*f-b*e).natDegree ≤ n)
    (ht : Along s t p q a b c d e f g h D) :
    ∃ e f g h : k[X],
      (a.eval ξ*f.eval ξ-b.eval ξ*e.eval ξ ≠ 0 ∨ c.eval ξ*h.eval ξ-d.eval ξ*g.eval ξ ≠ 0) ∧
      Along s t p q a b c d e f g h D := by
  induction n using Nat.strong_induction_on generalizing e f g h with
  | ind n ih =>
    by_cases hv : a.eval ξ*f.eval ξ-b.eval ξ*e.eval ξ ≠ 0 ∨
        c.eval ξ*h.eval ξ-d.eval ξ*g.eval ξ ≠ 0
    · exact ⟨e,f,g,h,hv,ht⟩
    push Not at hv
    obtain ⟨u,i,j,rfl,rfl⟩ := factor_pair ha hv.1
    obtain ⟨v,l,m,rfl,rfl⟩ := factor_pair hc hv.2
    have heq : a*(C u*b+(«X»-C ξ)*j)-b*(C u*a+(«X»-C ξ)*i) = («X»-C ξ)*(a*j-b*i) := by ring
    rw [heq] at he hn
    have hj := (mul_ne_zero_iff.mp he).2
    rw [natDegree_mul (X_sub_C_ne_zero ξ) hj,natDegree_X_sub_C] at hn
    refine ih _ (show (a*j-b*i).natDegree < n by omega) i j l m hj le_rfl ?_
    intro y
    have ht' := ht y
    apply mul_left_cancel₀ (X_sub_C_ne_zero ξ)
    rw [mul_zero]
    unfold gridVal at ht' ⊢
    linear_combination ht' - (C u+C v) * hd (C y)

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
end
noncomputable section
namespace Aster71.Plane.Cubic.Angle
set_option linter.all false
open MvPolynomial
open Grid (Bi)
open QuadTaylor.Singular.Fine.Arrow.Meet (Vanish polarEval)
variable {k : Type} [Field k] {a b c d e f g h : k} {P L : Bi k}
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
namespace Turn

theorem directional (t : Turn a b c d) {x y z : k}
    (he : P=C x*origin a b c d+C y*t.B+C z*t.C₀) :
    polarEval e f c d P+polarEval a b g h P = -(y*(c*h-d*g)+z*(a*f-b*e)) := by
  rw [he]
  simp [polarEval,origin,B,C₀]
  linear_combination -(z*(a*f-b*e))*t.snd - (y*(c*h-d*g))*t.fst

private theorem pair_ratio (r s p q u v : k) (hrs : r≠0 ∨ s≠0) (hu : u≠0 ∨ v≠0)
    (he : r*u+s*v=0) (hf : p*u+q*v=0) : ∃t:k,p=t*r ∧ q=t*s := by
  have heq : p*s=q*r := by
    rcases hu with h₁|h₂
    · apply mul_right_cancel₀ h₁
      linear_combination s*hf-q*he
    · apply mul_right_cancel₀ h₂
      linear_combination p*he-r*hf
  rcases hrs with hr|hs
  · refine ⟨p/r,(div_mul_cancel₀ p hr).symm,?_⟩
    apply mul_right_cancel₀ hr
    rw [mul_right_comm (p/r),div_mul_cancel₀ _ hr,heq]
  · refine ⟨q/s,?_,(div_mul_cancel₀ q hs).symm⟩
    apply mul_right_cancel₀ hs
    rw [mul_right_comm (q/s),div_mul_cancel₀ _ hs,heq]

end Turn

theorem par_of_axis (a b c d e f g h:k) {P L:Bi k}
    (ha:a≠0∨b≠0) (hc:c≠0∨d≠0) (hneq:a*f-b*e≠0∨ c*h-d*g≠0)
    (hv:Vanish a b c d L) (hp:Vanish a b c d P)
    (hl:polarEval e f c d L+polarEval a b g h L=0)
    (ht:polarEval e f c d P+polarEval a b g h P=0)
    (hn:¬Multiple L (origin a b c d)) : Par a b c d L P := by
  obtain ⟨t⟩ := turn ha hc
  obtain ⟨x,y,z,hL⟩ := t.vanish hv
  obtain ⟨w,p,q,hP⟩ := t.vanish hp
  rw [t.directional hL,neg_eq_zero] at hl
  rw [t.directional hP,neg_eq_zero] at ht
  have hyz : y≠0∨z≠0 := by
    by_contra! h₀
    exact hn ⟨x,by simpa [h₀.1,h₀.2] using hL⟩
  obtain ⟨r,rfl,rfl⟩ := Turn.pair_ratio _ _ _ _ _ _ hyz hneq.symm hl ht
  refine ⟨r,w-r*x,?_⟩
  rw [hP,hL,map_mul,map_mul,map_sub,map_mul]
  ring

end Aster71.Plane.Cubic.Angle
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
set_option backward.isDefEq.respectTransparency false
open Polynomial Cubic.Angle Euler.Simple
open MvPolynomial (pderiv)
variable {k K : Type} [Field k] [Field K]
variable {m : Form k →+* K} {v w : K} {s t p q ξ : k} {F D H N : Form k}
variable {d₀ : K →+ K} {a b c d e f g h P Q R S : k[X]}
set_option maxHeartbeats 750000
set_option maxRecDepth 7500
def Distinct (ξ : k) (a b c d e f g h : k[X]) : Prop :=
  a.eval ξ*f.eval ξ-b.eval ξ*e.eval ξ ≠ 0 ∨ c.eval ξ*h.eval ξ-d.eval ξ*g.eval ξ ≠ 0

private theorem resp_det (hs : Spots P Q s t)
    (ha : a.eval ξ*f.eval ξ-b.eval ξ*e.eval ξ ≠ 0) :
    (resp P s t a b).eval ξ * (resp Q s t e f).eval ξ -
    (resp Q s t a b).eval ξ * (resp P s t e f).eval ξ ≠ 0 := by
  simp only [resp,eval_sub,eval_mul,eval_C]
  intro hz
  exact mul_ne_zero ha (sub_ne_zero.mpr hs.det) (by linear_combination hz)

private theorem transfer_raw (hs : Spots P Q s t) (hp : Spots R S p q)
    (hh : First.Sized 170 1 1 H) (hi : BilinearAt ξ P Q R S D H)
    (a b c d «Y» : k[X]) :
    («X»-C ξ)^132400 ∣ gridVal s t p q a b c d D «Y» -
      polar (resp P s t a b) (resp Q s t a b) (resp R p q c d) (resp S p q c d) H «Y» := by
  have ha := dvd_mul_of_dvd_right (tested hh hi hs.right hp.right «Y») (a*c)
  have hb := dvd_mul_of_dvd_right (tested hh hi hs.left hp.left «Y») (b*d)
  have hc := dvd_mul_of_dvd_right (tested hh hi hs.left hp.right «Y») (b*c)
  have hd := dvd_mul_of_dvd_right (tested hh hi hs.right hp.left «Y») (a*d)
  have hw := dvd_sub (dvd_add ha hb) (dvd_add hc hd)
  unfold resp gridVal
  rw [polar_mix]
  convert hw using 1
  ring

private theorem transfer_motion (hs : Spots P Q s t) (hp : Spots R S p q)
    (hh : First.Sized 170 1 1 H) (hi : BilinearAt ξ P Q R S D H)
    (ht : Along s t p q a b c d e f g h D) :
    Transverse ξ (resp P s t a b) (resp Q s t a b) (resp R p q c d) (resp S p q c d)
      (resp P s t e f) (resp Q s t e f) (resp R p q g h) (resp S p q g h) H := by
  intro y
  have hw := dvd_add (transfer_raw hs hp hh hi e f c d (C y))
    (transfer_raw hs hp hh hi a b g h (C y))
  rw [←dvd_neg]
  convert hw using 1
  linear_combination -(ht y)

theorem transfer_axis (hs : Spots P Q s t) (hp : Spots R S p q)
    (hh : First.Sized 170 1 1 H) (hi : BilinearAt ξ P Q R S D H)
    (hz : Distinct ξ a b c d e f g h) (ht : Along s t p q a b c d e f g h D) :
    ∃ i j l o : k[X],
      Distinct ξ (resp P s t a b) (resp Q s t a b) (resp R p q c d) (resp S p q c d) i j l o ∧
      Transverse ξ (resp P s t a b) (resp Q s t a b) (resp R p q c d) (resp S p q c d) i j l o H := by
  refine ⟨resp P s t e f,resp Q s t e f,resp R p q g h,resp S p q g h,
    Or.imp (resp_det hs) (resp_det hp) hz,?_⟩
  exact transfer_motion hs hp hh hi ht

private theorem resp_deriv (P : k[X]) (s t : k) (a b : k[X]) :
    (resp P s t a b).derivative = resp P s t a.derivative b.derivative := by
  simp [resp,derivative_mul]

structure Track (ξ : k) (a b c d : k[X]) (N H : Form k) : Prop where
  left : Live ξ a b
  right : Live ξ c d
  num : Meets ξ a b c d N
  den : Meets ξ a b c d H
  vel : Transverse ξ a b c d a.derivative b.derivative c.derivative d.derivative H
  axis : ∃ e f g h : k[X], Distinct ξ a b c d e f g h ∧ Transverse ξ a b c d e f g h H

theorem track [Infinite k] (hm : Function.Injective m)
    (hfrac : ∀ z : K, ∃ x y : Form k, m y ≠ 0 ∧ z = m x / m y)
    (hd₀ : Sense m 0 d₀)
    (hs : Spots P Q s t) (hp : Spots R S p q) (hv : d₀ v ≠ 0)
    (hf : Shifted m s t p q v w F) (hd : Shifted m s t p q v w D)
    (hx : Shifted m s t p q v w (pderiv 0 D))
    (hn : First.Sized 170 1 1 N) (hh : First.Sized 170 1 1 H)
    (hfi : BilinearAt ξ P Q R S F N) (hdi : BilinearAt ξ P Q R S D H) :
    ∃ a b c d : k[X], Track ξ a b c d N H := by
  obtain ⟨a,b,c,d,ha,hc,hv',h₁,h₂,h₃⟩ := clear_motion hm hfrac hd₀ hv hf hd hx
  obtain ⟨a,b,c,d,ha,hc,hv',h₁,h₂,h₃⟩ := center_motion ξ ha hc hv' h₁ h₂ h₃
  have ht := along_deriv h₂ h₃
  obtain ⟨e,f,g,h,he,ht'⟩ := along_reduce ha hc h₂ _ _ _ _ _ hv' le_rfl ht
  refine ⟨_,_,_,_,resp_live hs ha,resp_live hp hc,transfer hs hp hn hfi h₁,
    transfer hs hp hh hdi h₂,?_,transfer_axis hs hp hh hdi he ht'⟩
  rw [resp_deriv,resp_deriv,resp_deriv,resp_deriv]
  exact transfer_motion hs hp hh hdi ht

variable [Infinite k]
local notation "a₀" => a.eval ξ
local notation "b₀" => b.eval ξ
local notation "c₀" => c.eval ξ
local notation "d₀₀" => d.eval ξ

theorem Track.line (ht : Track ξ a b c d N H) (hh : First.Sized 170 1 1 H)
    (r : k) (hD : Euler.Simple.pick (drift ξ r H) 0 0 = 0) :
    Vanish a₀ b₀ c₀ d₀₀ (Euler.Simple.pick (drift ξ r H) 2 0) :=
  (ht.den.second_iff hh r 0 hD).mpr (ht.vel.leading r 0 hD)

theorem Track.par (ht : Track ξ a b c d N H) (hh : First.Sized 170 1 1 H)
    (r : k) (hD : Euler.Simple.pick (drift ξ r H) 0 0 = 0) (hY : Euler.Simple.pick (drift ξ r H) 0 1 = 0)
    (hl : ¬ Multiple (Euler.Simple.pick (drift ξ r H) 1 0) (origin a₀ b₀ c₀ d₀₀)) :
    Par a₀ b₀ c₀ d₀₀ (Euler.Simple.pick (drift ξ r H) 1 0) (Euler.Simple.pick (drift ξ r H) 0 2) ∧
    Par a₀ b₀ c₀ d₀₀ (Euler.Simple.pick (drift ξ r H) 1 0) (Euler.Simple.pick (drift ξ r H) 1 1) := by
  obtain ⟨e,f,g,h,hne,hg⟩ := ht.axis
  have hL := ht.den.leading hh r 0 hD
  exact ⟨par_of_axis _ _ _ _ _ _ _ _ ht.left ht.right hne hL (ht.den.pure hh r 2)
      (hg.leading r 0 hD) (hg.pure r 2) hl,
    par_of_axis _ _ _ _ _ _ _ _ ht.left ht.right hne hL (ht.den.leading hh r 1 hY)
      (hg.leading r 0 hD) (hg.leading r 1 hY) hl⟩


theorem Track.secant (ht : Track ξ a b c d N H)
    (hh : First.Sized 170 1 1 H) (hn : First.Sized 170 1 1 N) (r : k)
    (hD : Euler.Simple.pick (drift ξ r H) 0 0 = 0) (hY : Euler.Simple.pick (drift ξ r H) 0 1 = 0)
    (hN : Euler.Simple.pick (drift ξ r N) 0 0 = 0) (hX : Euler.Simple.pick (drift ξ r N) 1 0 = 0)
    (hL : Euler.Simple.pick (drift ξ r N) 0 1 = Euler.Simple.pick (drift ξ r H) 1 0)
    (hpar : ¬ Multiple (Euler.Simple.pick (drift ξ r H) 1 0) (origin a₀ b₀ c₀ d₀₀) →
      ¬ Multiple (Euler.Simple.pick (drift ξ r H) 0 2) (Euler.Simple.pick (drift ξ r H) 1 0) →
      Par a₀ b₀ c₀ d₀₀ (Euler.Simple.pick (drift ξ r H) 1 0) (Euler.Simple.pick (drift ξ r N) 0 2)) :
    Secant (drift ξ r H) (drift ξ r N) a₀ b₀ c₀ d₀₀ := by
  refine ht.den.secant ht.num hh hn ht.left ht.right r hD hY hN hX hL
    (fun _ => ht.line hh r hD) ?_
  intro h h'
  obtain ⟨hs,hs'⟩ := ht.par hh r hD hY h
  exact ⟨hs,hs',hpar h h'⟩

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Meet
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial FormalFlow Arrow
open MvPolynomial (degreeOf)
variable {k K : Type} [Field k] [Field K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {m : Form k →+* K} {i j : Fin 4} {P Q R S : Form k} {L F G : (Form k)[X]}
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
theorem tested (hm : Function.Injective m) (h : Carrier F G L)
    (hf : F≠0) (hg : ¬L∣G) {x : K} (hx : (L.map m).eval x=0) :
    F.map m≠0 ∧ (F.map m).eval x=0 ∧ (G.map m).eval x≠0 := by
  refine ⟨(map_ne_zero_iff (mapRingHom m) (map_injective m hm)).mpr hf,?_,?_⟩
  · obtain ⟨A,hA⟩ := h.sliced
    rw [hA,Polynomial.map_mul,eval_mul,hx,zero_mul]
  letI : NormalizedGCDMonoid (Form k) := Classical.choice inferInstance
  let E := FractionRing (Form k)
  let ψ : E →+* K := IsFractionRing.lift hm
  let f := algebraMap (Form k) E
  have he : ψ.comp f=m := RingHom.ext (fun a => IsFractionRing.lift_algebraMap hm a)
  have hr := h.prime.isPrimitive (h.linear ▸ one_ne_zero)
  have hl : Irreducible (L.map f) := (hr.irreducible_iff_irreducible_map_fraction_map (K:=E)).mp h.prime
  have hc : IsCoprime (L.map m) (G.map m) := by
    rw [←he,←Polynomial.map_map,←Polynomial.map_map]
    exact IsCoprime.map (hl.coprime_iff_not_dvd.mpr fun e =>
      hg (hr.dvd_of_fraction_map_dvd_fraction_map e)) (mapRingHom ψ)
  intro hz
  obtain ⟨a,b,hab⟩ := hc
  have hh := congrArg (eval x) hab
  rw [eval_add,eval_mul,eval_mul,hx,hz,mul_zero,mul_zero,zero_add,eval_one] at hh
  exact zero_ne_one hh

theorem test_at (hm : Function.Injective m) (h : Carrier F G L)
    (hf : F≠0) (hg : ¬L∣G) (hs : StrongCut F G) (i : Fin 4) :
    let f := retrace m i
    let x := rootAt m i L
    f (pair L).2≠0 ∧ F.map f≠0 ∧ (F.map f).eval x=0 ∧ (G.map f).eval x≠0 ∧
      F.map f∣(Polynomial.X-C x)*G.map f := by
  intro f x
  have hi : Function.Injective f := retrace_injective hm i
  have hn : f (pair L).2≠0 := (map_ne_zero_iff f hi).mpr (by
    change L.coeff 1≠0;rw [←h.linear,coeff_natDegree];exact leadingCoeff_ne_zero.mpr h.prime.ne_zero)
  obtain ⟨h₁,h₂,h₃⟩ := tested hi h hf hg (rootAt_eval h.linear hn)
  exact ⟨hn,h₁,h₂,h₃,hs _ f hi x h₁ h₂ h₃⟩

theorem mapped_side (m : Form k →+* K) (hi : i=2 ∨ i=3) (hj : j≠i) (P : Form k) :
    column j (retrace m i) P = μ (column j m P) := by
  suffices column j (retrace m i)=(μ).comp (column j m) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a;simp [column,pack,retrace,Arrow.row,RatFunc.algebraMap_C]
  intro u
  rcases hi with rfl|rfl <;> fin_cases u <;>
    simp [column,pack,retrace,Arrow.row,hj,RatFunc.algebraMap_C]

theorem mapped_disc {H : MvPolynomial (Fin 4) (Polynomial k)}
    (m : Form k →+* K) (hi : i=2 ∨ i=3) (hj : j≠i) :
    let c := column 3 (retrace m i)
    let p := column 3 m
    c (discQuad H)=μ (p (discQuad H)) ∧ c (discLin H)=μ (p (discLin H)) ∧
      c (discConst H)=μ (p (discConst H)) ∧ c (det H)=μ (p (det H)) := by
  intro c p
  have e (x y : ℕ) : c (part H x y)=μ (p (part H x y)) := by
    dsimp only [c,p]
    rw [←column_free j _ (part_free ..),mapped_side m hi hj,column_free j _ (part_free ..)]
  simp only [det,discQuad,discLin,discConst,map_pow,map_mul,map_sub,map_ofNat,e,and_self]

theorem unscale_cut {x : K} {D V W U T : K[X]} (hd : IsUnit D)
    (hn : D*(V-W)≠0) (hf : (D*(V-W)).eval x=0) (hg : (D^2*(U+T)).eval x≠0)
    (h : D*(V-W) ∣ (Polynomial.X-C x)*(D^2*(U+T))) :
    V≠W ∧ (V-W).eval x=0 ∧ (U+T).eval x≠0 ∧ V-W ∣ (Polynomial.X-C x)*(U+T) := by
  rw [eval_mul] at hf hg
  refine ⟨sub_ne_zero.mp (right_ne_zero_of_mul hn),
    (mul_eq_zero.mp hf).resolve_left ((hd.map (evalRingHom x)).ne_zero),
    right_ne_zero_of_mul hg,?_⟩
  apply (hd.pow 2).dvd_mul_right.mp
  have hh := dvd_trans (dvd_mul_left (V-W) D) h
  convert hh using 1
  ring

end
section
open Polynomial
section
variable {K : Type} [Field K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {U : Polynomial (RatFunc K)} {T A B : K[X]} {l x : RatFunc K}
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
def Measured (U : Polynomial (RatFunc K)) :=
  ∃ f : Polynomial (RatFunc K) → RatFunc K,
    (∀ P Q,f (P+Q)=f P+f Q) ∧ (∀ P z, f (P*C z)=f P*z) ∧
    (∀ D : K[X], ∃ c : K, f (μ D)=cc c) ∧ (∃ c : K, f U=cc c) ∧ f U≠0

def Pinned (U : Polynomial (RatFunc K)) (T : K[X]) :=
  Measured U ∧ Measured (U+μ T)

theorem measured_coeff {n : ℕ} {z : K} (he : U.coeff n=cc z) (hn : U.coeff n≠0) :
    Measured U :=
  ⟨fun P => P.coeff n,fun _ _ => coeff_add ..,fun _ _ => coeff_mul_C ..,
      fun D => ⟨D.coeff n,coeff_map ..⟩,⟨z,he⟩,hn⟩

private theorem pin_both [CharP K 2130706433] (f : Polynomial (RatFunc K) → RatFunc K)
    (hf : ∀ P Q,f (P+Q)=f P+f Q) (hg : ∀ P z, f (P*C z)=f P*z)
    (hm : ∀ D : K[X], ∃ c : K, f (μ D)=cc c)
    (he : f U=f (μ T)) (hn : f U≠0) : Pinned U T := by
  obtain ⟨z,hz⟩ := hm T
  refine ⟨⟨f,hf,hg,hm,⟨z,he.trans hz⟩,hn⟩,f,hf,hg,hm,⟨z+z,?_⟩,?_⟩
  · rw [hf,he,hz,map_add]
  rw [hf,←he,←two_mul,←map_ofNat cc 2]
  exact mul_ne_zero ((map_ne_zero_iff _ (cc).injective).mpr two_ne) hn

theorem pin_coeff [CharP K 2130706433] (n : ℕ) (he : U.coeff n=cc (T.coeff n)) (hn : T.coeff n≠0) :
    Pinned U T := by
  apply pin_both (fun P => P.coeff n) (fun _ _ => coeff_add ..) (fun _ _ => coeff_mul_C ..)
    (fun D => ⟨D.coeff n,coeff_map ..⟩) (he.trans (coeff_map ..).symm)
  change U.coeff n≠0;rw [he];exact (map_ne_zero_iff _ (cc).injective).mpr hn

theorem pin_eval [CharP K 2130706433] (z : K) (he : U.eval (cc z)=cc (T.eval z)) (hn : T.eval z≠0) :
    Pinned U T := by
  apply pin_both (eval (cc z)) (fun _ _ => eval_add) (fun P t => by rw [eval_mul,eval_C])
    (fun D => ⟨D.eval z,eval_map_apply ..⟩) (he.trans (eval_map_apply ..).symm)
  rw [he];exact (map_ne_zero_iff _ (cc).injective).mpr hn

theorem Pinned.fixed (h : Pinned U T) (hu : U=μ A*C l) : ∃ D : K[X], U=μ D := by
  obtain ⟨f,-,hf,hm,⟨t,ht⟩,hn⟩ := h.1
  obtain ⟨a,ha⟩ := hm A
  have ha' : cc a≠0 := by
    rw [hu,hf,ha] at hn
    exact left_ne_zero_of_mul hn
  rw [hu,hf,ha] at ht
  have hl : l=cc (t/a) := by rw [map_div₀,eq_div_iff ha',mul_comm,ht]
  exact ⟨A*C (t/a),by rw [hu,hl,map_mul,show μ (C (t/a))=C (cc (t/a)) from map_C ..]⟩

private theorem solve_pair {p q : RatFunc K} {a b c : K} (hb : b≠0)
    (h : cc a*p+cc b*q=cc c) (hs : U+μ T=μ A*C p+μ B*C q) :
    ∃ (D R : K[X]) (t : RatFunc K), U=μ D*C t+μ R := by
  have he : q=cc (c/b)-cc (a/b)*p := by
    rw [map_div₀,map_div₀,div_mul_eq_mul_div,←sub_div,eq_div_iff ((map_ne_zero_iff _ (cc).injective).mpr hb)]
    linear_combination h
  refine ⟨A-B*C (a/b),B*C (c/b)-T,p,?_⟩
  have hm (z : K) : μ (C z)=C (cc z) := map_C ..
  rw [he,map_sub,map_mul] at hs
  rw [map_sub,map_sub,map_mul,map_mul,hm,hm]
  linear_combination hs

theorem Pinned.affine [CharP K 2130706433] (h : Pinned U T)
    {p q : RatFunc K} (hs : U+μ T=μ A*C p+μ B*C q) :
    ∃ (D R : K[X]) (t : RatFunc K), U=μ D*C t+μ R := by
  obtain ⟨f,hf,ht,hm,⟨c,hc⟩,hn⟩ := h.2
  obtain ⟨a,ha⟩ := hm A
  obtain ⟨b,hb⟩ := hm B
  rw [hs,hf,ht,ht,ha,hb] at hc hn
  by_cases hb' : b=0
  · have ha' : a≠0 := by
      intro ha'
      rw [ha',hb',map_zero,zero_mul,zero_mul,add_zero] at hn
      contradiction
    rw [add_comm] at hc
    exact solve_pair ha' hc (hs.trans (add_comm ..))
  exact solve_pair hb' hc hs

end
section
variable {K : Type} [Field K] [CharP K 2130706433] [IsAlgClosed K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {U F G : Polynomial (RatFunc K)} {T A B b : K[X]} {l x : RatFunc K}
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
theorem variable_part (hb : b≠0) (hF : F≠0) (hw : F.natDegree≤2) (he : F.eval x=0)
    (hg : G.eval x≠0) (h : G∣μ b*F) :
    ∃ (A B : K[X]) (p q : RatFunc K), G=μ A*C p+μ B*C q := by
  classical
  obtain ⟨«Z»,hZ⟩ := dvd_iff_isRoot.mpr he
  have hzn : «Z»≠0 := right_ne_zero_of_mul (hZ ▸ hF)
  rw [hZ,natDegree_mul (X_sub_C_ne_zero _) hzn,natDegree_X_sub_C] at hw
  have hcop : IsCoprime G («X»-C x) := ((irreducible_of_degree_eq_one
    (degree_X_sub_C x)).coprime_iff_not_dvd.mpr fun h' => hg (dvd_iff_isRoot.mp h')).symm
  rw [hZ,mul_left_comm] at h
  obtain ⟨D,E,hd,he',hde⟩ := exists_dvd_and_dvd_of_dvd_mul (hcop.dvd_of_dvd_mul_left h)
  obtain ⟨V,hv⟩ := hd
  obtain ⟨R,t,_,_,hr⟩ := divide_constant cc hb hv.symm
  have h₁ : E.natDegree≤1 := (natDegree_le_of_dvd he' hzn).trans (by omega)
  refine ⟨R*«X»,R,t*E.coeff 1,t*E.coeff 0,?_⟩
  conv_lhs => rw [hde,hr,eq_X_add_C_of_natDegree_le_one h₁]
  change _=(R*«X»).map cc*C _+R.map cc*C _
  rw [Polynomial.map_mul,map_X,map_mul,map_mul]
  ring

theorem no_fixed (hx : ¬IsAlgebraic K x) (he : U.eval x=(μ T).eval x) (hn : U≠μ T)
    (h : U=μ A*C l+μ B) : A≠0 ∧ ¬IsAlgebraic K l := by
  constructor
  · intro hz
    exact hn (fixed_at hx he ⟨B,by rw [h,hz,map_zero,zero_mul,zero_add]⟩)
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨t,ht⟩
  apply hn
  apply fixed_at hx he
  exact ⟨A*C t+B,by rw [h,ht,map_add,map_mul,show μ (C t)=C (cc t) from map_C ..]⟩

theorem pencil (hb : b≠0) (hF : F≠0) (hw : F.natDegree≤2) (he : F.eval x=0)
    (hg : (U+μ T).eval x≠0) (h : U+μ T∣μ b*F)
    (hx : ¬IsAlgebraic K x) (hu : U.eval x=(μ T).eval x) (hn : U≠μ T)
    (hp : Pinned U T ∨ ∃ H : K[X], H≠0 ∧ F∣(«X»-C x)*μ H) :
    ∃ (A B : K[X]) (t : RatFunc K), U=μ A*C t+μ B ∧ A≠0 ∧ ¬IsAlgebraic K t ∧ ¬Linked B A := by
  rcases hp with hp|⟨H,hh,hdiv⟩
  · obtain ⟨D,R,p,q,h₀⟩ := variable_part hb hF hw he hg h
    obtain ⟨A,B,t,h₁⟩ := hp.affine h₀
    obtain ⟨ha,ht⟩ := no_fixed hx hu hn h₁
    refine ⟨A,B,t,h₁,ha,ht,?_⟩
    intro hl
    obtain ⟨r,hr⟩ := hl.scale ha
    apply hn
    apply fixed_at hx hu
    apply hp.fixed (A:=A) (l:=t+cc r)
    rw [h₁,hr,map_mul,show μ (C r)=C (cc r) from map_C ..,map_add];ring
  have hcop : IsCoprime (U+μ T) («X»-C x) := ((irreducible_of_degree_eq_one
    (degree_X_sub_C x)).coprime_iff_not_dvd.mpr fun h' => hg (dvd_iff_isRoot.mp h')).symm
  have h₁ := dvd_trans h (mul_dvd_mul_left (μ b) hdiv)
  rw [mul_left_comm,←map_mul] at h₁
  obtain ⟨V,hv⟩ := hcop.dvd_of_dvd_mul_left h₁
  obtain ⟨A,t,ha,_,ht⟩ := divide_constant cc (mul_ne_zero hb hh) hv.symm
  have h₂ : U=μ A*C t+μ (-T) := by rw [map_neg,←sub_eq_add_neg];exact eq_sub_of_add_eq ht
  obtain ⟨_,ht'⟩ := no_fixed hx hu hn h₂
  refine ⟨A,-T,t,h₂,ha,ht',?_⟩
  intro hl
  obtain ⟨z,hz⟩ := hl.scale ha
  have heq := congrArg (eval x) ht
  rw [eval_add,hu,←two_mul,eval_mul,eval_C] at heq
  have hT : T=C (-z)*A := by rw [map_neg,neg_mul,←hz,neg_neg]
  change 2*(μ T).eval x=(μ A).eval x*t at heq
  rw [hT,map_mul,show μ (C (-z))=C (cc (-z)) from map_C ..,eval_mul,eval_C,←mul_assoc,mul_comm] at heq
  have hv' := mul_left_cancel₀ (away hx ha) heq
  apply ht'
  rw [←hv',←map_ofNat cc 2,←map_mul,←RatFunc.algebraMap_eq_C]
  exact isAlgebraic_algebraMap _

end
end
section
open Polynomial FormalFlow Arrow
section
open MvPolynomial (degreeOf weightedTotalDegree)
section
variable {k K : Type} [Field k] [Field K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {m : Form k →+* K} {i j : Fin 4} {P Q R S : Form k}
variable {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem primal (hm : Function.Injective m)
    (hw : weightedTotalDegree Fin.val H≤7) (hh : degreeOf 3 H=2)
    (h : Prime H) (he : part H 2 1=0) (hc : part H 3 0=0)
    (hE : (term m H 0 2).natDegree=1)
    (hA : term m H 0 2∣term m H 1 1) (hB : term m H 0 2∣term m H 0 1)
    (hP : term m H 0 2∣term m H 2 0) (hQ : term m H 0 2∣term m H 1 0)
    (hR : term m H 0 2∣term m H 0 0) : False := by
  let L := FractionRing (Form k)
  let f := algebraMap (Form k) L
  let ψ : L →+* K := IsFractionRing.lift hm
  have hψ : ψ.comp f=m := RingHom.ext (fun a => IsFractionRing.lift_algebraMap hm a)
  have hi : Function.Injective f := IsFractionRing.injective ..
  have reflect (x y : ℕ) (hu : term m H 0 2∣term m H x y) :
      term f H 0 2∣term f H x y := by
    apply (map_dvd_map' ψ).mp
    simp only [term,column,RingHom.comp_apply,coe_mapRingHom,Polynomial.map_map,hψ]
    exact hu
  have hn : (term f H 0 2).natDegree=1 := by
    unfold term at hE ⊢
    rw [column_width hm] at hE
    rw [column_width hi,hE]
  exact primitive (K:=L) hw hh h he hc hn (reflect _ _ hA) (reflect _ _ hB)
    (reflect _ _ hP) (reflect _ _ hQ) (reflect _ _ hR)

theorem mirrored {W T J : K[X]} (hi : i=2 ∨ i=3) (hj : j≠i)
    (h : Side m j R S H W J T) :
    Side (retrace m i) j R S H (μ W) (μ J) (μ T) := by
  have ht (u v : ℕ) : term (retrace m i) H u v=μ (term m H u v) := by
    unfold term
    rw [←column_free j _ (part_free ..),mapped_side m hi hj,column_free j _ (part_free ..)]
  refine ⟨?_,?_,natDegree_map_le.trans h.width,natDegree_map_le.trans h.widthJ,?_,?_⟩
  · rw [mapped_side m hi hj,mapped_side m hi hj,h.slope,map_mul]
  · rw [mapped_side m hi hj,mapped_side m hi hj,h.value,map_mul,map_pow]
  · simpa only [map_mul,map_ofNat,map_add,map_pow,map_zero,ht] using congrArg μ h.equation
  · simpa only [map_mul,map_ofNat,map_add,ht] using congrArg μ h.trace

theorem fixed_factor {F : Polynomial (RatFunc K)} {x : RatFunc K}
    (hn : F≠0) (he : F.eval x=0) (hx : ¬IsAlgebraic K x)
    {D : K[X]} (hd : D≠0) (ht : μ D∣F) (hw : F.natDegree≤1+D.natDegree) :
    F∣(Polynomial.X-C x)*μ D := by
  have hp : IsCoprime (Polynomial.X-C x) (μ D) :=
    (irreducible_of_degree_eq_one (degree_X_sub_C x)).coprime_iff_not_dvd.mpr
      (fun e => away hx hd (dvd_iff_isRoot.mp e))
  have hdiv := hp.mul_dvd (dvd_iff_isRoot.mpr he) ht
  apply (associated_of_dvd_of_natDegree_le hdiv hn ?_).symm.dvd
  rw [natDegree_mul (X_sub_C_ne_zero _) ((map_ne_zero_iff μ (map_injective cc (cc).injective)).mpr hd),
      natDegree_X_sub_C]
  change F.natDegree≤1+(D.map cc).natDegree
  rw [natDegree_map_eq_of_injective (cc).injective]
  exact hw

theorem linear_pin [CharP K 2130706433] {E A B P Q R V W U T J M : K[X]}
    (he : E.natDegree=1) (ha : A^2-4*E*P=0)
    (hU : U=2*E*J+A*V+B) (hT : T=2*E*M+A*W+B)
    (hv : E*J^2+(A*V+B)*J+(P*V^2+Q*V+R)=0)
    (hw : E*M^2+(A*W+B)*M+(P*W^2+Q*W+R)=0)
    (hp : E∣A → E∣B → E∣P → E∣Q → E∣R → False) :
    E∣V-W ∨ (∀ z : K, E.eval z=0 → U.eval z=T.eval z ∧ T.eval z≠0) := by
  have hn : E≠0 := fun e => by rw [e,natDegree_zero] at he;omega
  have hi : Irreducible E := irreducible_of_degree_eq_one (by rw [degree_eq_natDegree hn,he];rfl)
  have hA := hi.prime.dvd_of_dvd_pow (show E∣A^2 by
    rw [sub_eq_zero.mp ha];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  have hP : E∣P := by
    have h₄ : IsUnit (4:K[X]) := by
      rw [←map_ofNat C 4];exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr four_ne)
    apply (mul_dvd_mul_iff_left hn).mp
    apply h₄.dvd_mul_left.mp
    rw [←mul_assoc,←pow_two,←sub_eq_zero.mp ha]
    exact pow_dvd_pow_of_dvd hA 2
  by_cases hB : E∣B
  · left
    have tail {V J : K[X]} (h : E*J^2+(A*V+B)*J+(P*V^2+Q*V+R)=0) : E∣Q*V+R := by
      rw [show Q*V+R = -(E*J^2+(A*V+B)*J+P*V^2) by linear_combination h]
      exact dvd_neg.mpr (dvd_add (dvd_add (dvd_mul_right ..)
        (dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left hA V) hB) J)) (dvd_mul_of_dvd_left hP _))
    have hv' := tail hv
    have hw' := tail hw
    have hu : E∣Q*(V-W) := by rw [show Q*(V-W)=(Q*V+R)-(Q*W+R) by ring];exact dvd_sub hv' hw'
    exact (hi.prime.dvd_mul.mp hu).resolve_left fun hQ =>
      hp hA hB hP hQ ((dvd_add_right (dvd_mul_of_dvd_left hQ V)).mp hv')
  right
  intro z hz
  obtain ⟨C₁,h₁⟩ := hA
  have hb : B.eval z≠0 := by
    intro e;apply hB
    have hh := associated_of_dvd_of_natDegree_le (dvd_iff_isRoot.mpr hz) hn
      (by rw [he,natDegree_X_sub_C])
    exact dvd_trans hh.symm.dvd (dvd_iff_isRoot.mpr e)
  simp only [hU,hT,h₁,eval_add,eval_mul,hz,mul_zero,zero_mul,zero_add,and_self,true_and,hb]
  exact hb

end
section
variable {k K : Type} [Field k] [Field K] [CharP K 2130706433]
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
theorem constant_pin {E A B P Q R V W U T J M : K[X]}
    (he : E.natDegree=0) (hn : E≠0) (ha : A^2-4*E*P=0)
    (hU : U=2*E*J+A*V+B) (hT : T=2*E*M+A*W+B)
    (hv : E*J^2+(A*V+B)*J+(P*V^2+Q*V+R)=0)
    (hw : E*M^2+(A*W+B)*M+(P*W^2+Q*W+R)=0)
    (hP : P.natDegree≤3) (hB : B.natDegree≤4)
    (hv' : V.natDegree≤2) (hw' : W.natDegree≤2)
    (hj : J.natDegree≤3) (hm : M.natDegree≤3) (hf : (V-W).natDegree=2)
    (hp : A.natDegree≤1 → B.natDegree≤3 → P.natDegree≤2 → Q.natDegree≤4 → R.natDegree≤6 → False) :
    U.coeff 4=T.coeff 4 ∧ T.coeff 4≠0 := by
  have h₄ : 4*E≠0 := mul_ne_zero four_poly hn
  have hA : A.natDegree≤1 := by
    have hh : (A^2).natDegree≤3 := by
      rw [sub_eq_zero.mp ha]
      apply (natDegree_mul_le ..).trans
      rw [four_width,he,zero_add];exact hP
    rw [natDegree_pow] at hh
    omega
  have hP' : P.natDegree≤2 := by
    apply small_of_mul h₄
    rw [←sub_eq_zero.mp ha,natDegree_pow];omega
  have htop {J V : K[X]} (hJ : J.natDegree≤3) (hV : V.natDegree≤2) :
      (2*E*J+A*V+B).coeff 4=B.coeff 4 := by
    have hn' : (2*E*J+A*V).natDegree<4 := by
      apply lt_of_le_of_lt (natDegree_add_le ..)
      refine max_lt ((natDegree_mul_le ..).trans_lt ?_) ((natDegree_mul_le ..).trans_lt ?_)
      · rw [two_width,he];omega
      omega
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt hn',zero_add]
  rw [hU,hT,htop hj hv',htop hm hw']
  refine ⟨rfl,?_⟩
  intro hzero
  have hb : B.natDegree≤3 := by
    by_contra! hz
    have ht : B.natDegree=4 := by omega
    rw [←ht,coeff_natDegree,leadingCoeff_eq_zero] at hzero
    rw [hzero,natDegree_zero] at ht
    contradiction
  have tail {J V : K[X]} (hJ : J.natDegree≤3) (hV : V.natDegree≤2)
      (h : E*J^2+(A*V+B)*J+(P*V^2+Q*V+R)=0) : (Q*V+R).natDegree≤6 := by
    rw [show Q*V+R = -(E*J^2+(A*V+B)*J+P*V^2) by linear_combination h,natDegree_neg]
    refine (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le
      ((natDegree_mul_le ..).trans ?_) ((natDegree_mul_le ..).trans ?_))) ((natDegree_mul_le ..).trans ?_))
    · rw [natDegree_pow];omega
    · have := (natDegree_add_le (A*V) B).trans (max_le ((natDegree_mul_le ..).trans
        (Nat.add_le_add hA hV)) hb)
      omega
    rw [natDegree_pow];omega
  have ht := tail hj hv' hv
  have hQ : Q.natDegree≤4 := by
    by_cases hz : Q=0
    · simp [hz]
    have hfn : V-W≠0 := fun e => by rw [e,natDegree_zero] at hf;omega
    have hd' := (natDegree_sub_le ..).trans (max_le ht (tail hm hw' hw))
    rw [add_sub_add_right_eq_sub,←mul_sub,natDegree_mul hz hfn,hf] at hd'
    omega
  apply hp hA hb hP' hQ
  rw [show R=Q*V+R-Q*V by ring]
  exact (natDegree_sub_le ..).trans (max_le ht ((natDegree_mul_le ..).trans (Nat.add_le_add hQ hv')))

local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {m : Form k →+* K} {i j : Fin 4} {P Q R S : Form k}
variable {H : MvPolynomial (Fin 4) (Polynomial k)}

theorem pin_or_factor (hm : Function.Injective m) (hi : i=2 ∨ i=3) (hj : j≠i)
    (hw : weightedTotalDegree Fin.val H=7) (hh : degreeOf 3 H=2)
    (h : Prime H) (he : part H 2 1=0) (hc : part H 3 0=0) (ha : discQuad H=0)
    {V U J : Polynomial (RatFunc K)} {W T M : K[X]} {x : RatFunc K}
    (p : Side (retrace m i) i P Q H V J U) (q : Side m j R S H W M T)
    (hn : V≠μ W) (hf : (V-μ W).eval x=0) (hx : ¬IsAlgebraic K x) :
    Pinned U T ∨ ∃ D : K[X], D≠0 ∧ V-μ W∣(Polynomial.X-C x)*μ D := by
  letI : CharP (RatFunc K) 2130706433 := charP_of_injective_ringHom (cc).injective _
  let f := retrace m i
  have hi' : Function.Injective f := retrace_injective hm i
  have q' := mirrored hi hj q
  have hF := (natDegree_sub_le ..).trans (max_le p.width q'.width)
  by_cases h₂ : (V-μ W).natDegree=2
  case neg =>
    right
    refine ⟨1,one_ne_zero,fixed_factor (sub_ne_zero.mpr hn) hf hx one_ne_zero ?_ ?_⟩
    · rw [map_one];exact one_dvd _
    rw [natDegree_one];omega
  have hz : term f H 1 1^2-4*term f H 0 2*term f H 2 0=0 := by
    have ht := congrArg (column 3 f) ha
    simpa only [discQuad,term,map_mul,map_pow,map_ofNat,map_sub,map_zero] using ht
  have hE := term_cap f hw.le (by decide : 7≤1+2*0+3*2)
  have hen : term f H 0 2≠0 := (map_ne_zero_iff _ (column_injective hi')).mpr (part_ne hw.le hh)
  rcases Nat.eq_zero_or_pos (term f H 0 2).natDegree with h₀|h₀
  · have hP := term_cap f hw.le (by decide : 7≤3+2*2+3*0)
    have hB := term_cap f hw.le (by decide : 7≤4+2*0+3*1)
    have hp (hA : (term f H 1 1).natDegree≤1) (hb : (term f H 0 1).natDegree≤3)
        (hP' : (term f H 2 0).natDegree≤2) (hQ' : (term f H 1 0).natDegree≤4)
        (hR : (term f H 0 0).natDegree≤6) : False := by
      simp only [term,column_width hi'] at h₀ hA hb hP' hQ' hR
      have := weight_small hw.le he hc h₀ hA hb hP' hQ' hR
      omega
    obtain ⟨hu,ht⟩ := constant_pin h₀ hen hz p.trace q'.trace p.equation q'.equation hP hB
      p.width q'.width p.widthJ q'.widthJ h₂ hp
    left
    exact pin_coeff 4 (hu.trans (coeff_map ..)) (fun e => ht (by rw [coe_mapRingHom,coeff_map,e,map_zero]))
  have h₁ : (term f H 0 2).natDegree=1 := by omega
  have hν : term f H 0 2=μ (term m H 0 2) := by
    unfold term f
    rw [←column_free j _ (part_free ..),mapped_side m hi hj,column_free j _ (part_free ..)]
  have hδ : (term m H 0 2).natDegree=1 := by
    rw [hν,coe_mapRingHom,natDegree_map_eq_of_injective (cc).injective] at h₁
    exact h₁
  rcases linear_pin h₁ hz p.trace q'.trace p.equation q'.equation
      (primal hi' hw.le hh h he hc h₁) with hd|hp
  · right
    have hne : term m H 0 2≠0 := fun e => by rw [e,natDegree_zero] at hδ;omega
    rw [hν] at hd
    exact ⟨_,hne,fixed_factor (sub_ne_zero.mpr hn) hf hx hne hd (by rw [hδ];exact hF)⟩
  obtain ⟨z,hz'⟩ := exists_root_of_natDegree_eq_one hδ
  obtain ⟨hu,ht⟩ := hp (cc z) (by rw [hν,coe_mapRingHom,eval_map_apply,hz'.eq_zero,map_zero])
  left
  exact pin_eval z (hu.trans (eval_map_apply ..))
    (fun e => ht (by rw [coe_mapRingHom,eval_map_apply,e,map_zero]))

end
end
section
open MvPolynomial (degreeOf)
variable {k K : Type} [Field k] [Field K] [CharP K 2130706433]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "ip" => (algebraMap K[X] (RatFunc K))
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "μ" => (mapRingHom cc)
variable {m : Form k →+* K} {i : Fin 4} {P Q : Form k} {L : (Form k)[X]}
variable {A B a b E F : K[X]} {l : RatFunc K} {V : Polynomial (RatFunc K)}
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
private theorem eval_square {v : K} (ha : a.eval v≠0)
    (h : μ a*V=μ b+μ A*C l+μ B*C l^2) :
    V.eval (cc v)=cc (b.eval v/a.eval v)+
      cc (A.eval v/a.eval v)*l+cc (B.eval v/a.eval v)*l^2 := by
  have h₁ := congrArg (eval (cc v)) h
  simp only [coe_mapRingHom,eval_add,eval_mul,eval_C,eval_map_apply,eval_pow] at h₁
  have hn := (map_ne_zero_iff _ (cc).injective).mpr ha
  simp only [map_div₀,map_mul,map_ofNat,map_neg]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,←add_div,eq_div_iff hn]
  linear_combination h₁

theorem project_square [Infinite k] (hm : Function.Injective m) (hi : i=2 ∨ i=3)
    (hL : Irreducible L) (hd : L.natDegree=1) (hn : retrace m i (pair L).2≠0)
    (hw : three_space m i P Q) (hq : degreeOf 2 Q=0)
    (hQ : column i (retrace m i) Q≠0)
    (hP : column i (retrace m i) P=column i (retrace m i) Q*V)
    (ha : a≠0) (hab : ¬Linked A B) (hl : ¬IsAlgebraic K l)
    (h : μ a*V=μ b+μ A*C l+μ B*C l^2)
    (hE : E.natDegree≤1) (hF : F.natDegree≤1)
    (hE' : (μ E).eval (rootAt m i L)≠0)
    (he : l*(μ E).eval (rootAt m i L)=(μ F).eval (rootAt m i L)) :
    RowStable m i (pair L).1 (pair L).2 := by
  let r := Arrow.row m i (pair L).1
  let s := Arrow.row m i (pair L).2
  have hs : ip s≠0 := hn
  have h₁ : ip (lift_line E r s)≠0 := by
    rw [←lift_bounded hs hE];exact mul_ne_zero hE' hs
  have h₂ : l*ip (lift_line E r s)=ip (lift_line F r s) := by
    rw [←lift_bounded hs hE,←lift_bounded hs hF,←mul_assoc]
    exact congrArg (·*ip s) he
  have hΩ (t : k) : (column i (retrace m i) Q).eval (cc (m (c₀ t))) =
      ip (Arrow.row m i (loom i 0 Q)) := by
    rw [←column_row m hi,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
      ((column_bound (retrace m i) i Q).trans_eq hq)),eval_C,eval_C]
  have hn' : ip (Arrow.row m i (loom i 0 Q))≠0 := by
    rw [←hΩ 0]
    have ht := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
      ((column_bound (retrace m i) i Q).trans_eq hq))
    rw [ht,eval_C]
    exact C_ne_zero.mp (ht ▸ hQ)
  let φ := m.comp c₀
  have hr (t : k) (ht : a.eval (φ t)≠0) :
      ip (Arrow.row m i (loom i t P))=ip (Arrow.row m i (loom i 0 Q))*
       (cc (b.eval (φ t)/a.eval (φ t))+cc (A.eval (φ t)/a.eval (φ t))*l+
          cc (B.eval (φ t)/a.eval (φ t))*l^2) := by
    rw [←column_row m hi,hP,eval_mul,hΩ,←eval_square ht h];rfl
  obtain ⟨v,w,hv,hw',hvw⟩ := inspect_safe φ hab ha
  have hu : A.eval (φ v)/(a.eval (φ v))*(B.eval (φ w)/(a.eval (φ w))) ≠
      A.eval (φ w)/(a.eval (φ w))*(B.eval (φ v)/(a.eval (φ v))) := by
    rw [div_mul_div_comm,div_mul_div_comm,mul_comm (a.eval (φ w)) (a.eval (φ v))]
    exact fun e => hvw ((div_left_inj' (mul_ne_zero hv hw')).mp e)
  obtain ⟨W,hfin,hk,hW⟩ := hw
  exact row_project_square hm (row_coprime hL hd m hm i).symm hl h₁ h₂ (lift_mem E r s) (lift_mem F r s)
    hn' (hr v hv) (hr w hw') hu hk (hW Q (by simp) 0) (hW P (by simp) v) (hW P (by simp) w)

end
end
section
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433] [IsAlgClosed K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {U V : Polynomial (RatFunc K)} {T W b c : K[X]} {x : RatFunc K}
set_option maxHeartbeats 1350000
set_option maxRecDepth 15000
theorem parabola (hb : b≠0) (h₁ : U^2=μ b*V+μ c) (h₂ : T^2=b*W+c)
    (hf : V-μ W∣(«X»-C x)*(U+μ T)) (he : (V-μ W).eval x=0)
    (hg : (U+μ T).eval x≠0) (hx : ¬IsAlgebraic K x) (hn : V≠μ W)
    (hw : (V-μ W).natDegree≤2)
    (hp : Pinned U T ∨ ∃ H : K[X], H≠0 ∧ V-μ W∣(«X»-C x)*μ H) :
    ∃ (D A B E F : K[X]) (l : RatFunc K),
      ¬Linked A B ∧ ¬IsAlgebraic K l ∧
      μ b*V=μ D+μ A*C l+μ B*C l^2 ∧ E.natDegree≤1 ∧ F.natDegree≤1 ∧
      (μ E).eval x≠0 ∧ l*(μ E).eval x=(μ F).eval x := by
  letI : CharP (RatFunc K) 2130706433 := charP_of_injective_ringHom (cc).injective _
  have heq : (U-μ T)*(U+μ T)=μ b*(V-μ W) := by
    have h₂' : (μ T)^2=μ b*μ W+μ c := by rw [←map_pow,h₂,map_add,map_mul]
    linear_combination h₁-h₂'
  have hU : U.eval x=(μ T).eval x := by
    have ht := congrArg (eval x) heq
    rw [eval_mul,eval_mul,he,mul_zero] at ht
    have h := (mul_eq_zero.mp ht).resolve_right hg
    rw [eval_sub] at h; exact sub_eq_zero.mp h
  have ht : T≠0 := by
    intro hz;apply hg;rw [eval_add,hU,hz,map_zero,eval_zero,add_zero]
  have hn' : U≠μ T := by
    intro e
    apply mul_ne_zero ((map_ne_zero_iff μ (map_injective cc (cc).injective)).mpr hb) (sub_ne_zero.mpr hn)
    rw [←heq,e,sub_self,zero_mul]
  obtain ⟨A,B,l,h,ha,hl,hab⟩ := pencil hb (sub_ne_zero.mpr hn) hw he hg
    (by rw [←heq];exact dvd_mul_left ..) hx hU hn' hp
  have hd : U-μ T∣(«X»-C x)*μ (2*b*T) := by
    obtain ⟨q,hq⟩ := hf
    refine ⟨(U+μ T)*q-(«X»-C x)*μ b,?_⟩
    rw [map_mul,map_mul,map_ofNat]
    linear_combination -q*heq+μ b*hq
  have hR : U-μ T=A.map cc*C l-(T-B).map cc := by
    change _=μ A*C l-μ (T-B)
    rw [h,map_sub];ring
  rw [hR] at hd
  have hval : (A.map cc*C l-(T-B).map cc).eval x=0 := by rw [←hR,eval_sub,hU,sub_self]
  obtain ⟨E,F,hE,hF,hE',he'⟩ := moving_line hl hx ha
    (mul_ne_zero (mul_ne_zero two_poly hb) ht) hd hval
  refine ⟨B^2-c,2*(B*A),A^2,E,F,l,?_,hl,?_,hE,hF,hE',he'⟩
  · rw [←map_ofNat (C : K →+* _) 2,linked_scale two_ne]
    intro hlk
    obtain ⟨z,hz⟩ := hlk.scale (pow_ne_zero 2 ha)
    rw [pow_two,←mul_assoc] at hz
    apply hab
    rw [mul_right_cancel₀ ha hz]
    apply linked_const
  · rw [show μ b*V=U^2-μ c by linear_combination -h₁,h]
    simp only [map_sub,map_mul,map_ofNat,map_pow];ring

end
section
open Polynomial FormalFlow Arrow
open MvPolynomial (degreeOf weightedTotalDegree)
variable {k K : Type} [Field k] [Field K]
local notation "cc" => (RatFunc.C : K →+* RatFunc K)
local notation "μ" => (mapRingHom cc)
variable {m : Form k →+* K} {i j : Fin 4} {P Q R S : Form k} {L : (Form k)[X]}
variable {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem injective_axis (hm : Function.Injective m) (hi : i=2 ∨ i=3) :
    Function.Injective (column i m) := by
  rcases hi with rfl|rfl
  · exact left_injective hm
  exact column_injective hm

theorem unit_axis (hn : column i m Q≠0) (hq : degreeOf 2 Q=0) : IsUnit (column i m Q) := by
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((column_bound m i Q).trans_eq hq))
  rw [he]
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp (he ▸ hn)))

def edge (i j : Fin 4) (P Q R S : Form k) := pack i P*pack j S-pack j R*pack i Q
def traceSum (i j : Fin 4) (P Q R S : Form k) (H : MvPolynomial (Fin 4) (Polynomial k)) :=
  pack i (echo H P Q)*pack j S^2 + pack j (echo H R S)*pack i Q^2

theorem clear_axis (hi : i=2 ∨ i=3) (hj : j≠i)
    {V U J : Polynomial (RatFunc K)} {W T M : K[X]}
    (p : Side (retrace m i) i P Q H V J U) (q : Side m j R S H W M T) :
    let f := retrace m i
    let D := column i f Q*column j f S
    (edge i j P Q R S).map f=D*(V-μ W) ∧
      (traceSum i j P Q R S H).map f=D^2*(U+μ T) := by
  intro f D
  constructor
  · simp only [edge,Polynomial.map_sub,Polynomial.map_mul]
    change column i f P*column j f S-column j f R*column i f Q=D*(V-μ W)
    unfold D f
    rw [p.slope,mapped_side m hi hj,mapped_side m hi hj,q.slope,map_mul]
    ring
  · simp only [traceSum,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
    change column i f (echo H P Q)*column j f S^2+column j f (echo H R S)*column i f Q^2=D^2*(U+μ T)
    unfold D f
    rw [p.value,mapped_side m hi hj,mapped_side m hi hj,q.value,map_mul,map_pow]
    ring

variable [Infinite k] [CharP k 2130706433] [CharP K 2130706433] [IsAlgClosed K]

theorem axis (hm : Function.Injective m) (hi : i=2 ∨ i=3) (hj : j=2 ∨ j=3) (hji : j≠i)
    (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hwt : discQuad H=0 → weightedTotalDegree Fin.val H=7) (hh : degreeOf 3 H=2) (hp₀ : Prime H)
    (hd : det H≠0) {r : K[X]} (hr : r^2=column 3 m (discQuad H))
    (h : FormalFlow P Q H) (h' : FormalFlow R S H)
    (hq : degreeOf 2 Q=0) (hs : degreeOf 2 S=0)
    (hp : degreeOf 2 P≤2) (hr' : degreeOf 2 R≤2) (hQ : Q≠0) (hS : S≠0)
    (hspace : three_space m i P Q) (hpar : parallel i P Q H → parallel j R S H)
    (hL : Carrier (edge i j P Q R S) (traceSum i j P Q R S H) L)
    (hf : edge i j P Q R S≠0) (hg : ¬L∣traceSum i j P Q R S H)
    (hcut : StrongCut (edge i j P Q R S) (traceSum i j P Q R S H)) :
    RowStable m i (pair L).1 (pair L).2 := by
  let f := retrace m i
  let x := rootAt m i L
  letI : CharP (RatFunc K) 2130706433 := charP_of_injective_ringHom (cc).injective _
  have hfi := retrace_injective hm i
  obtain ⟨hn,h₁,h₂,h₃,h₄⟩ := test_at hm hL hf hg hcut i
  by_cases hx : IsAlgebraic K x
  · exact fixed_row hm hL.prime hL.linear hn hx
  have hnQ : column i f Q≠0 := (map_ne_zero_iff _ (injective_axis hfi hi)).mpr hQ
  have hnS : column j f S≠0 := (map_ne_zero_iff _ (injective_axis hfi hj)).mpr hS
  have hmS : column j m S≠0 := (map_ne_zero_iff _ (injective_axis hm hj)).mpr hS
  obtain ⟨V,J,U,p⟩ := solve f i h hw he hc hp hq hnQ
  obtain ⟨W,M,T,q⟩ := solve m j h' hw he hc hr' hs hmS
  obtain ⟨hF,hG⟩ := clear_axis hi hji p q
  rw [hF] at h₁ h₂ h₄
  rw [hG] at h₃ h₄
  obtain ⟨hne,hval,hgood,hdvd⟩ := unscale_cut ((unit_axis hnQ hq).mul (unit_axis hnS hs)) h₁ h₂ h₃ h₄
  obtain ⟨e₁,e₂,e₃,e₄⟩ := mapped_disc (H:=H) m hi hji
  have hd' := (map_ne_zero_iff _ (column_injective hm)).mpr hd
  rw [det,map_sub,map_pow,map_mul,map_mul,map_ofNat] at hd'
  have hcon := p.conic
  unfold f at hcon
  rw [e₁,e₂,e₃] at hcon
  by_cases ha : discQuad H=0
  · have ht := q.conic
    rw [ha,map_zero,map_zero,zero_mul,zero_add] at hcon
    rw [ha,map_zero,zero_mul,zero_add] at ht
    rw [ha,map_zero,mul_zero,zero_mul,sub_zero] at hd'
    have hb : column 3 m (discLin H)≠0 := fun e => hd' (by rw [e,zero_pow (by decide : 2≠0)])
    have hpin := pin_or_factor hm hi hji (hwt ha) hh hp₀ he hc ha p q hne hval hx
    have hwidth := (natDegree_sub_le ..).trans (max_le p.width (mirrored hi hji q).width)
    obtain ⟨D,A,B,E,F,l,hab,hl,hv,hE,hF',hE',he'⟩ := parabola hb hcon ht hdvd hval hgood hx hne
      hwidth hpin
    exact project_square hm hi hL.prime hL.linear hn hspace hq hnQ p.slope hb hab hl hv hE hF' hE' he'
  have hn' := (map_ne_zero_iff _ (column_injective hm)).mpr ha
  have hor := (parallel_column (H:=H) hfi hq hnQ p.slope).mpr
  have hto := (parallel_column (H:=H) hm hs hmS q.slope).mp
  rw [e₁,e₂,e₄] at hor
  simp only [det,map_sub,map_pow,map_mul,map_ofNat] at hor hto
  obtain ⟨A,B,E,F,l,hab,hl,hv,hE,hF',hE',he'⟩ := hyperbola hn' hd' hr hcon q.conic
    hdvd hval hgood hx hne (by
      intro hp'
      apply hto
      apply hpar
      apply hor
      simpa only [map_sub,map_pow,map_mul,map_ofNat] using hp')
  exact project hm hi hL.prime hL.linear hn hspace hq hnQ p.slope hn' hab hl hv hE hF' hE' he'

end
section
open Polynomial FormalFlow Arrow Vertical
open MvPolynomial (degreeOf weightedTotalDegree)
variable {k K : Type} [Field k] [Field K] [Infinite k] [CharP k 2130706433]
variable {P Q R S : Form k} {L F G : (Form k)[X]}
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {m : Form k →+* K}
local notation "Y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1550000
set_option maxRecDepth 15000
theorem square_at [IsAlgClosed K] (hm : Function.Injective m)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hc : part H 3 0=0) (hQ : Q≠0) (hq : degreeOf 2 Q=0)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q) :
    ∃ r : K[X], r^2=column 3 m (discQuad H) := by
  let ι := m.comp c₀
  have h₁ : MvPolynomial.eval₂Hom ι ![m (Y₀ 0),m (Y₀ 1),m (Y₀ 2),m (Y₀ 3)] = m := by
    apply MvPolynomial.ringHom_ext
    · intro a;simp [ι]
    intro j;fin_cases j <;> simp
  have h₂ : column 3 m=curve ι (m (Y₀ 0)) (m (Y₀ 1)) 0 (m (Y₀ 3)) := by
    apply MvPolynomial.ringHom_ext
    · intro a;simp [column,pack,curve,ι]
    intro j;fin_cases j <;> simp [column,pack,curve]
  obtain ⟨u,w,hu⟩ := Label.variation hvar
  rw [h₂]
  exact velocity_square ι _ _ (m (Y₀ 2)) _ u w h hw he hc hQ hq
    (by rw [h₁];exact (map_ne_zero_iff m hm).mpr hu)

theorem reverse_carrier (h : Carrier F G L) : Carrier (-F) G L := by
  refine ⟨h.prime,h.linear,dvd_neg.mpr h.sliced,?_⟩
  intro T _ _ φ u hn hf hg
  rw [Polynomial.map_neg] at hn hf
  rw [eval_neg] at hf
  exact h.test φ u (neg_ne_zero.mp hn) (neg_eq_zero.mp hf) hg

theorem reverse_cut (h : StrongCut F G) : StrongCut (-F) G := by
  intro T _ φ u x hn hf hg
  rw [Polynomial.map_neg] at hn hf ⊢
  rw [eval_neg] at hf
  exact neg_dvd.mpr (h T φ u x (neg_ne_zero.mp hn) (neg_eq_zero.mp hf) hg)

theorem both [CharP K 2130706433] [IsAlgClosed K] (hm : Function.Injective m)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0) (hwt : discQuad H=0 → weightedTotalDegree Fin.val H=7)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hspace : three_space m 2 P Q)
    (hspace' : three_space m 3 (MvPolynomial.map σ P) (MvPolynomial.map σ Q))
    (hL : Carrier (physicalF σ P Q) (physicalG σ P Q H) L)
    (hf : physicalF σ P Q≠0) (hg : ¬L∣physicalG σ P Q H)
    (hcut : StrongCut (physicalF σ P Q) (physicalG σ P Q H)) :
    RowStable m 2 (pair L).1 (pair L).2 ∧ RowStable m 3 (pair L).1 (pair L).2 := by
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have h' : FormalFlow R S H := h.conjugate σ hσ has
  have hs : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hq
  have hr : degreeOf 2 R≤2 := (mapped_width σ 2 P).le.trans hp
  have hS : S≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ
  have hd : det H≠0 := by
    by_cases hz : echo H P Q≠0
    · exact disc_ne h hw hh hprime he hc hQ hq hz
    by_cases hy : echo H R S≠0
    · exact disc_ne h' hw hh hprime he hc hS hs hy
    apply False.elim
    apply hg
    change L∣traceSum 2 3 P Q R S H
    simp [traceSum,not_ne_iff.mp hz,not_ne_iff.mp hy]
  obtain ⟨r,hr₀⟩ := square_at hm h hw he hc hQ hq hvar
  have ht := parallel_conjugate (P:=P) (Q:=Q) σ has
  constructor
  · exact axis hm (.inl rfl) (.inr rfl) Dp hw he hc hwt hh hprime hd hr₀ h h' hq hs hp hr hQ hS
      hspace ht.mp hL hf hg hcut
  have hF : edge 3 2 R S P Q= -physicalF σ P Q := neg_sub .. |>.symm
  have hG : traceSum 3 2 R S P Q H=physicalG σ P Q H := add_comm ..
  apply axis hm (.inr rfl) (.inl rfl) Dp hw he hc hwt hh hprime hd hr₀ h' h hs hq hr hp hS hQ
    hspace' ht.mpr
  · rw [hF,hG];exact reverse_carrier hL
  · rw [hF];exact neg_ne_zero.mpr hf
  · rw [hG];exact hg
  · rw [hF,hG];exact reverse_cut hcut

end
section
open Polynomial FormalFlow Arrow
open MvPolynomial (degreeOf weightedTotalDegree)
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
theorem balance (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H=7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hp : degreeOf 2 P≤2) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (py : degreeOf 1 P≤85) (qy : degreeOf 1 Q≤85)
    (pz : degreeOf 3 P≤359) (qz : degreeOf 3 Q≤359)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q) (hspace : Quad.Compressed P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    {T : Type} [CommRing T] [IsDomain T] {φ : Form k →+* T} {u : T}
    (hn : (physicalF σ P Q).map φ≠0) (hf : ((physicalF σ P Q).map φ).eval u=0)
    (hg : ((physicalG σ P Q H).map φ).eval u≠0) :
    ∃ L, Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧ StablePair (pair L).1 (pair L).2 := by
  have hp' : degreeOf 3 P<2130706433 := by omega
  have hq' : degreeOf 3 Q<2130706433 := by omega
  have hcut := strong_cut h hw hh hprime he hc hQ hq hp hvar hp' hq' σ hσ has
  obtain ⟨L,hL⟩ := (Shore.full_cut h hw hh hprime he hc hQ hq hp hvar hp' hq' σ hσ has).light hn hf hg
  have hF : physicalF σ P Q≠0 := by intro e;rw [e,Polynomial.map_zero] at hn;contradiction
  have hG : ¬L∣physicalG σ P Q H := by
    rintro ⟨D,hD⟩
    apply hg
    rw [hD,Polynomial.map_mul,eval_mul,hL.test φ u hn hf hg,zero_mul]
  let E := FractionRing (Form k)
  let K := AlgebraicClosure E
  let m := (algebraMap E K).comp (algebraMap (Form k) E)
  have hm : Function.Injective m := (algebraMap E K).injective.comp (IsFractionRing.injective ..)
  letI : CharP K 2130706433 := charP_of_injective_ringHom
    (show Function.Injective (m.comp MvPolynomial.C) from hm.comp (MvPolynomial.C_injective _ _)) _
  obtain ⟨h₁,h₂⟩ := both hm h hw.le hh hprime he hc (fun _ => hw) hp hq hQ hvar σ hσ has
    (loom_space hspace m 2 (.inl rfl)) (loom_space_map hspace σ hσ m 3 (.inr rfl)) hL hF hG hcut
  obtain ⟨hu,hv⟩ := raw_dimensions σ py qy pz qz hL hF
  exact ⟨L,hL,two_axes_full hm hu hv h₁ h₂⟩

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore
end
noncomputable section
namespace Aster71.Plane.Cubic.Angle.Pole
set_option linter.all false
variable {R : Type} [CommRing R]
set_option maxHeartbeats 800000
def both (a : R) : R × R := (a,a)

def wedge (x y : R × R) : R := x.1*y.2-x.2*y.1

def sweep (v u Nv Nu Jv Ju : R) : R :=
  3*Nv*Ju-3*Nu*Jv-(v-u)*Jv*Ju

structure Frame (R : Type) where
  f : R × R
  d : R × R
  fx : R × R
  fy : R × R
  dx : R × R
  dy : R × R

namespace Frame
variable (p : Frame R)

def delta : R := wedge p.d p.f
def delX : R := wedge p.dx p.f + wedge p.d p.fx
def delY : R := wedge p.dy p.f + wedge p.d p.fy

def axis (v : R) := p.f - both v * p.d
def top (v : R) := p.fx + both v * (p.fy-p.dx) - both (v^2) * p.dy
def slope (v : R) := p.fy-p.dx-both (2*v) * p.dy
def num (v : R) := wedge (p.top v) (p.axis v)
def jet (v : R) : R :=
  wedge (p.slope v) (p.axis v) - wedge (p.top v) p.d - p.delX - v*p.delY
def test (v u : R) := sweep v u (p.num v) (p.num u) (p.jet v) (p.jet u)

def rescale (τ : R) : Frame R :=
  ⟨both τ*p.f,p.d,both (τ^4)*p.fx,both (τ^3)*p.fy,both (τ^3)*p.dx,both (τ^2)*p.dy⟩

end Frame

def third (g₀ g₁ g₂ g₃ d₀ d₁ d₂ d₃ : R) : R :=
  g₀*d₁*d₂*d₃ - 3*g₁*d₀*d₂*d₃ + 3*g₂*d₀*d₁*d₃ - g₃*d₀*d₁*d₂

def check (p q r s : Frame R) (v u : R) : R :=
  third (p.test v u) (q.test v u) (r.test v u) (s.test v u)
    p.delta q.delta r.delta s.delta

end Aster71.Plane.Cubic.Angle.Pole
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "Fr4" => MvPolynomial (Fin 4) k
local notation "xc" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ip" => (algebraMap K[X] L)
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
section
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

open Aster71.Plane.Cubic.Angle.Pole
variable {p:Frame (Polynomial K)} {φ:Polynomial K→+*RatFunc K}

private def numer (p:Frame (Polynomial K)) : Polynomial (Polynomial K) :=
  (C p.fx.1+«X»*(C p.fy.1-C p.dx.1)-«X»^2*C p.dy.1)*(C p.f.2-«X»*C p.d.2) -
  (C p.fx.2+«X»*(C p.fy.2-C p.dx.2)-«X»^2*C p.dy.2)*(C p.f.1-«X»*C p.d.1)

private theorem numer_val (p:Frame (Polynomial K)) (v:K[X]) :
    (numer p).eval v = p.num v := by
  simp only [numer,Frame.num,Frame.axis,Frame.top,Cubic.Angle.Pole.wedge,both,eval_sub,eval_add,
    eval_mul,eval_pow,eval_X,eval_C,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.fst_mul,Prod.snd_mul]

private theorem numer_diff (p:Frame (Polynomial K)) (v:K[X]) :
    (numer p).derivative.eval v=p.jet v+p.delX+v*p.delY := by
  simp only [numer,Frame.jet,Frame.slope,Frame.axis,Frame.top,Cubic.Angle.Pole.wedge,both,
    derivative_sub,derivative_add,derivative_mul,derivative_pow,derivative_C,derivative_X,
    eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_zero,eval_neg,eval_ofNat,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul]
  norm_num
  ring

theorem Model.sweep_slope [Infinite k] (h : Model m P Q H z e A B D w)
    (hφ : ∀ x:K,φ (C x)=cc x)
    (hvel : ∀ a:k, φ p.delta * vel m a P Q = φ (p.num (C (ι₁ a))))
    (a:k) :
    φ p.delta * vel m a (pderiv 2 P) Q =
      φ (p.jet (C (ι₁ a)) + p.delX + C (ι₁ a)*p.delY) := by
  have he : (numer p).map φ = C (φ p.delta)*C (den₁⁻¹)*generic ι₁ ξ₁ γ₁ P := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective ((cc).injective.comp (ι₁).injective)).mono
    rintro _ ⟨x,rfl⟩
    simp only [Set.mem_setOf_eq,Function.comp_apply]
    rw [←hφ,eval_map_apply,numer_val,←hvel,hφ,eval_mul,eval_mul,eval_C,eval_C,gen_eval,
      vel,view_const x h.hQ,div_eq_inv_mul,mul_assoc]
    all_goals rfl
  have hh := congrArg (fun R:Polynomial L => R.derivative.eval (cc (ι₁ a))) he
  simp only [derivative_map,derivative_mul,derivative_C,gen_deriv,zero_mul,mul_zero,zero_add,add_zero,
    eval_mul,eval_C,gen_eval] at hh
  rw [←hφ,eval_map_apply,numer_diff,mul_assoc] at hh
  rw [vel,view_const a h.hQ,div_eq_inv_mul]
  exact hh.symm

end Positive
end
section
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

open Aster71.Plane.Cubic.Angle.Pole
variable {p:Frame (Polynomial K)} {φ:Polynomial K→+*RatFunc K}

structure FieldFrame (p:Frame (Polynomial K)) (d₀ d₁ : K→+K) : Prop where
  fx : p.fx=(act d₀ p.f.1,act d₀ p.f.2)
  fy : p.fy=(act d₁ p.f.1,act d₁ p.f.2)
  dx : p.dx=(act d₀ p.d.1,act d₀ p.d.2)
  dy : p.dy=(act d₁ p.d.1,act d₁ p.d.2)

theorem Model.sweep_jet [Infinite k] (h : Model m P Q H z e A B D w)
    (hφ : ∀ x:K,φ (C x)=cc x)
    (hvel : ∀ a:k, φ p.delta * vel m a P Q = φ (p.num (C (ι₁ a))))
    {d₀ d₁ : K→+K} {f₀ f₁ : RatFunc K→+RatFunc K}
    (h₀ : Sense m 0 d₀) (h₁ : Sense m 1 d₁)
    (hf₀ : Shift d₀ f₀) (hf₁ : Shift d₁ f₁)
    (hx : ∀ R:K[X], f₀ (φ R)=φ (act d₀ R))
    (hy : ∀ R:K[X], f₁ (φ R)=φ (act d₁ R))
    (hs : FieldFrame p d₀ d₁) (a:k) :
    ∃ «Z»:K[X], (φ p.delta)^2 * jet m a P Q=φ «Z» ∧
      p.delta ∣ «Z»-p.num (C (ι₁ a))*p.jet (C (ι₁ a)) := by
  have hdx : act d₀ p.delta=p.delX := by
    simp only [Frame.delta,Frame.delX,Cubic.Angle.Pole.wedge,hs.fx,hs.dx,map_sub,h₀.act_mul]
    ring
  have hdy : act d₁ p.delta=p.delY := by
    simp only [Frame.delta,Frame.delY,Cubic.Angle.Pole.wedge,hs.fy,hs.dy,map_sub,h₁.act_mul]
    ring
  let v := C (ι₁ a)
  let N := p.num v
  let «Z» := p.delta*(act d₀ N+v*act d₁ N)+N*p.jet v
  refine ⟨«Z»,?_,⟨act d₀ N+v*act d₁ N,add_sub_cancel_right ..⟩⟩
  have hv : φ p.delta*vel m a P Q=φ N := hvel a
  have h₀' := congrArg f₀ hv
  have h₁' := congrArg f₁ hv
  rw [hf₀.prod,hx,hx,hdx] at h₀'
  rw [hf₁.prod,hy,hy,hdy] at h₁'
  have hd := h.sweep_slope hφ hvel a
  rw [map_add,map_add,map_mul,hφ] at hd
  have hq : view m a Q≠0 := by rw [view_const a h.hQ];exact h.hq
  rw [jet_rule h₀ h₁ hf₀ hf₁ a P h.hQ hq]
  simp only [«Z»,map_add,map_mul,show φ v=cc (ι₁ a) from hφ _]
  change _ = _ + _ * φ (p.jet (C (ι₁ a)))
  linear_combination (φ p.delta)*h₀' + (φ p.delta)*cc (ι₁ a)*h₁' +
    (φ p.delta)*vel m a P Q*hd + φ (p.jet (C (ι₁ a)))*hv

end Positive
end
end
section
open Polynomial FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
open Aster71.Plane.Cubic.Angle.Pole
open LocalRow
variable {m : Form k →+* K} {A B : Form k} {c d : k}
local notation "ip" => (algebraMap K[X] (RatFunc K))
set_option maxHeartbeats 450000
set_option maxRecDepth 22000
def cells (A : Form k) (c d : k) : Form k × Form k := (pin 3 c A, pin 3 d A)

def panel {R : Type} [CommRing R] (φ : Form k →+* R) (A B : Form k) (c d : k) :
    Frame R :=
  let col := fun D => (φ (pin 3 c D),φ (pin 3 d D))
  ⟨col A,col B,col (pderiv 0 A),col (pderiv 1 A),col (pderiv 0 B),col (pderiv 1 B)⟩

def frame (m : Form k →+* K) (A B : Form k) (c d : k) : Frame K[X] :=
    panel (row m 2) A B c d






end
section
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
open Aster71.Plane.Cubic.Angle.Pole
open LocalRow
variable {m : Form k →+* K} {A B : Form k} {c d : k}
local notation "ip" => (algebraMap K[X] (RatFunc K))
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
section
end
section
end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cubic.Angle.Pole
set_option linter.all false
variable {R S : Type} [CommRing R] [CommRing S]
set_option maxHeartbeats 650000
structure Change (R : Type) where
  a : R
  b : R
  c : R
  d : R

namespace Change
variable (m : Change R)
def det := m.a*m.d-m.b*m.c
def act (v : R × R) := (m.a*v.1+m.b*v.2,m.c*v.1+m.d*v.2)


theorem act_sub (x y : R×R) : m.act (x-y)=m.act x-m.act y := by
  apply Prod.ext <;> simp [act] <;> ring
theorem act_mul (a : R) (x : R×R) : m.act (both a*x)=both a*m.act x := by
  apply Prod.ext <;> simp [act,both] <;> ring
end Change

namespace Frame
variable (p : Frame R) (m : Change R)
def move : Frame R := ⟨m.act p.f,m.act p.d,m.act p.fx,m.act p.fy,m.act p.dx,m.act p.dy⟩

theorem slope_move (v : R) : (p.move m).slope v=m.act (p.slope v) := by
  simp only [move,slope,Change.act_sub,Change.act_mul]

def mapPair (φ : R →+* S) (v : R×R) : S×S := (φ v.1,φ v.2)
def map (φ : R →+* S) : Frame S :=
  ⟨mapPair φ p.f,mapPair φ p.d,mapPair φ p.fx,mapPair φ p.fy,mapPair φ p.dx,mapPair φ p.dy⟩

variable (φ : R →+* S)
theorem delta_map : (p.map φ).delta=φ p.delta := by
  simp only [map,delta,wedge,mapPair,map_sub,map_mul]
theorem num_map (v : R) : (p.map φ).num (φ v)=φ (p.num v) := by
  simp [num,map,top,axis,wedge,mapPair,both]
theorem jet_map (v : R) : (p.map φ).jet (φ v)=φ (p.jet v) := by
  simp [jet,map,top,axis,slope,delX,delY,wedge,mapPair,both,map_ofNat]
theorem test_map (v u : R) : (p.map φ).test (φ v) (φ u)=φ (p.test v u) := by
  simp only [test,num_map,jet_map,sweep,map_sub,map_mul,map_ofNat]

def scale (c : R) := p.move ⟨c,0,0,c⟩

def plane (a x : R) : Frame R :=
  ⟨(x,1+x),(a,1+a),(0,0),(2*x,1+2*x),(0,1),(2*a,2*a)⟩

theorem delta_plane (a x : R) : (plane a x).delta=a-x := by
  simp only [plane,delta,wedge];ring
theorem num_plane (a x v : R) : (plane a x).num v=2*v*(x-v*a)*(1-v) := by
  simp [plane,num,wedge,top,axis,both];ring
theorem jet_plane (a x v : R) :
    (plane a x).jet v=3*x-2*v*x-7*v*a+6*v^2*a := by
  simp [plane,jet,wedge,top,slope,axis,delX,delY,both];ring
theorem test_plane (a x : R) : (plane a x).test 2 0=3*x*(4*a-10*x) := by
  simp only [test,num_plane,jet_plane,sweep];ring
end Frame




open Frame in
theorem check_plane (a e : R) :
    check (plane a 0) (plane a e) (plane a (e*2)) (plane a (e*3)) 2 0=108*a^2*e^3 := by
  simp only [check,delta_plane,test_plane,third];ring
end Aster71.Plane.Cubic.Angle.Pole
end
namespace Aster71.Plane.Cubic.Angle.Pole
section Ring

variable {R : Type*} [CommRing R]

private theorem unit_coprime {a p : R} (ha : IsUnit a) : IsCoprime p a := by
  rcases ha with ⟨u,rfl⟩
  exact ⟨0,↑u⁻¹,by simp⟩

private theorem coprime_congr {p a b : R} (h : IsCoprime p b) (he : p ∣ a - b) :
    IsCoprime p a := by
  obtain ⟨x,y,hxy⟩ := h
  obtain ⟨d,hd⟩ := he
  refine ⟨x-y*d,y,?_⟩
  linear_combination hxy + y*hd

private theorem residues {P Q c d a b N : R}
    (hN : N = c*(d*P*Q+a*P^2+b*Q^2)) :
    (P ∣ N-c*b*Q^2) ∧ (Q ∣ N-c*a*P^2) := by
  refine ⟨⟨c*(d*Q+a*P),?_⟩,⟨c*(d*P+b*Q),?_⟩⟩ <;> rw [hN] <;> ring

private theorem numerator_coprime {P Q c d a b N : R} (hpq : IsCoprime P Q)
    (hc : IsUnit c) (ha : IsUnit a) (hb : IsUnit b)
    (hN : N = c*(d*P*Q+a*P^2+b*Q^2)) : IsCoprime P N ∧ IsCoprime Q N := by
  obtain ⟨hP,hQ⟩ := residues hN
  have hp : IsCoprime P (Q^2) := by simpa only [pow_two] using hpq.mul_right hpq
  have hq : IsCoprime Q (P^2) := by simpa only [pow_two] using hpq.symm.mul_right hpq.symm
  exact ⟨coprime_congr ((unit_coprime (hc.mul hb)).mul_right hp) hP,
    coprime_congr ((unit_coprime (hc.mul ha)).mul_right hq) hQ⟩

/-- Clear the spectral expansion at both poles. Here `Z` is the cleared acceleration
derivative and `α` is the nonzero scalar `v - ρ`. -/
theorem two_poles_of_expansion {P Q c d a b N J «Z» U δ α : R}
    (hpq : IsCoprime P Q) (hc : IsUnit c) (ha : IsUnit a) (hb : IsUnit b) (hα : IsUnit α)
    (hδ : δ = c*P*Q) (hN : N = c*(d*P*Q+a*P^2+b*Q^2))
    (hZ : α*«Z» = δ*U+3*c^2*b^2*Q^4) (hJ : δ ∣ «Z»-N*J) :
    (Q ∣ J) ∧ (P ∣ α*J-3*N) := by
  obtain ⟨hPN,hQN⟩ := numerator_coprime hpq hc ha hb hN
  have hPδ : P ∣ δ := ⟨c*Q,by rw [hδ]; ring⟩
  have hQδ : Q ∣ δ := ⟨c*P,by rw [hδ]; ring⟩
  have hQαZ : Q ∣ α*«Z» := ⟨c*P*U+3*c^2*b^2*Q^3,by rw [hZ,hδ]; ring⟩
  have hQZ := (unit_coprime hα).dvd_of_dvd_mul_left hQαZ
  have hQJ : Q ∣ N*J := by
    have h := dvd_sub hQZ (hQδ.trans hJ)
    rwa [sub_sub_cancel] at h
  refine ⟨hQN.dvd_of_dvd_mul_left hQJ, hPN.dvd_of_dvd_mul_left ?_⟩
  obtain ⟨t,ht⟩ := (residues hN).1
  have hPZ : P ∣ α*«Z»-3*N^2 := by
    refine ⟨c*Q*U-3*t*(N+c*b*Q^2),?_⟩
    rw [hZ,hδ]
    linear_combination -3*(N+c*b*Q^2)*ht
  have h := dvd_sub hPZ ((hPδ.trans hJ).mul_left α)
  convert h using 1
  ring

/-- Combine the positive- and negative-pole congruences at two velocities. -/
theorem sweep_dvd_of_poles {P Q δ v u ρ Nv Nu Jv Ju : R}
    (hδ : Associated δ (P*Q)) (hpq : IsCoprime P Q)
    (hQv : Q ∣ Jv) (hQu : Q ∣ Ju)
    (hPv : P ∣ (v-ρ)*Jv-3*Nv) (hPu : P ∣ (u-ρ)*Ju-3*Nu) :
    δ ∣ 3*Nv*Ju-3*Nu*Jv-(v-u)*Jv*Ju := by
  apply hδ.dvd.trans
  apply hpq.mul_dvd
  · rw [show 3*Nv*Ju-3*Nu*Jv-(v-u)*Jv*Ju =
      Jv*((u-ρ)*Ju-3*Nu)-Ju*((v-ρ)*Jv-3*Nv) by ring]
    exact dvd_sub (hPu.mul_left Jv) (hPv.mul_left Ju)
  · rw [show 3*Nv*Ju-3*Nu*Jv-(v-u)*Jv*Ju =
      (3*Nv)*Ju-(3*Nu+(v-u)*Ju)*Jv by ring]
    exact dvd_sub (hQu.mul_left _) (hQv.mul_left _)

theorem associated_poles {P Q c δ : R} (hc : IsUnit c) (hδ : δ = c*P*Q) :
    Associated δ (P*Q) := by
  rcases hc with ⟨u,rfl⟩
  refine ⟨u⁻¹,?_⟩
  rw [hδ]
  calc
    _ = (↑u * ↑u⁻¹ : R) * (P*Q) := by ring
    _ = P*Q := by simp

end Ring

section Polynomial

open Polynomial

variable {K : Type*} [Field K]

/-- Two genuine finite poles exhaust a nonzero denominator of degree at most two. -/
theorem factor_denominator {P Q δ N : K[X]} {d a b : K}
    (hpq : IsCoprime P Q) (hp : P.natDegree = 1) (hq : Q.natDegree = 1)
    (hδ : δ ≠ 0) (hdegree : δ.natDegree ≤ 2) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : N*(P*Q) = δ*(C d*P*Q+C a*P^2+C b*Q^2)) :
    ∃ c : K, c ≠ 0 ∧ δ = C c*P*Q := by
  let M := C d*P*Q+C a*P^2+C b*Q^2
  have hM : M = 1*(C d*P*Q+C a*P^2+C b*Q^2) := by simp [M]
  obtain ⟨hPM,hQM⟩ := numerator_coprime hpq isUnit_one
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)) (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb)) hM
  have hh : N*(P*Q) = δ*M := he
  have hPd : P ∣ δ := hPM.dvd_of_dvd_mul_right (hh ▸ ⟨N*Q,by ring⟩)
  have hQd : Q ∣ δ := hQM.dvd_of_dvd_mul_right (hh ▸ ⟨N*P,by ring⟩)
  obtain ⟨U,hU⟩ := hpq.mul_dvd hPd hQd
  have hPQ : P*Q ≠ 0 := fun hz => hδ (by rw [hU,hz,zero_mul])
  have hU₀ : U ≠ 0 := fun hz => hδ (by rw [hU,hz,mul_zero])
  have hPD := natDegree_mul (left_ne_zero_of_mul hPQ) (right_ne_zero_of_mul hPQ)
  rw [hp,hq] at hPD
  rw [hU,natDegree_mul hPQ hU₀,hPD] at hdegree
  have hC := eq_C_of_natDegree_eq_zero (show U.natDegree = 0 by omega)
  refine ⟨U.coeff 0,fun hh => hU₀ (by rw [hC,hh,map_zero]),?_⟩
  rw [hU,hC,coeff_C_zero]
  ring

end Polynomial

section Specialize

open Polynomial

variable {k K : Type} [Field k] [Infinite k] [Field K]

private theorem eq_zero_of_speed_values (ι : k →+* K) {f : K[X]}
    (h : ∀ x : k, f.eval (ι x) = 0) : f = 0 := by
  apply eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective ι.injective).mono
  rintro _ ⟨x,rfl⟩
  exact h x

private theorem eq_zero_of_avoiding (ι : k →+* K) {E f : K[X]} (hE : E ≠ 0)
    (h : ∀ x : k, E.eval (ι x) ≠ 0 → f.eval (ι x) = 0) : f = 0 := by
  have hef : E*f = 0 := by
    apply eq_zero_of_speed_values ι
    intro x
    rw [eval_mul]
    by_cases hx : E.eval (ι x) = 0
    · rw [hx,zero_mul]
    · rw [h x hx,mul_zero]
  exact (mul_eq_zero.mp hef).resolve_left hE

private theorem dvd_every_speed (ι : k →+* K) {P E : K[X]}
    (hp : P.natDegree = 1) (hE : E ≠ 0) {f : K → K[X]}
    (hf : ∀ s : K, ∃ g : K[X], ∀ v : K, (f v).eval s = g.eval v)
    (h : ∀ x : k, E.eval (ι x) ≠ 0 → P ∣ f (ι x)) :
    ∀ v : K, P ∣ f v := by
  obtain ⟨a,ha,b,hp'⟩ := natDegree_eq_one.mp hp
  let s := -b / a
  have hs : a*s = -b := by
    dsimp [s]
    field_simp
  have hsplit : P = C a*(«X»-C s) := by
    rw [← hp',mul_sub,← map_mul,hs,map_neg,sub_neg_eq_add]
  have hroot : P.eval s = 0 := by simp [hsplit]
  obtain ⟨g,hg⟩ := hf s
  have hg₀ : g = 0 := eq_zero_of_avoiding ι hE fun x hx => by
    rw [← hg]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (h x hx) hroot
  intro v
  rw [hsplit,(isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)).mul_left_dvd]
  apply dvd_iff_isRoot.mpr
  change (f v).eval s = 0
  rw [hg,hg₀,eval_zero]

private theorem map_eval_C (p : Frame K) (v : K) :
    (p.map (C : K →+* K[X])).map (evalRingHom v) = p := by
  cases p
  simp [Frame.map,Frame.mapPair]

private theorem num_jet_eval (p : Frame K[X]) (s : K) :
    ∃ n j : K[X], ∀ v : K, (p.num (C v)).eval s = n.eval v ∧
      (p.jet (C v)).eval s = j.eval v := by
  let q := p.map (evalRingHom s)
  let r := q.map (C : K →+* K[X])
  refine ⟨r.num «X»,r.jet «X»,fun v => ?_⟩
  have hr : r.map (evalRingHom v) = q := map_eval_C q v
  have hn := r.num_map (evalRingHom v) «X»
  have hj := r.jet_map (evalRingHom v) «X»
  rw [hr] at hn hj
  constructor
  · calc
      (p.num (C v)).eval s = q.num v := by
        simpa [q] using (p.num_map (evalRingHom s) (C v)).symm
      _ = (r.num «X»).eval v := by simpa using hn
  · calc
      (p.jet (C v)).eval s = q.jet v := by
        simpa [q] using (p.jet_map (evalRingHom s) (C v)).symm
      _ = (r.jet «X»).eval v := by simpa using hj

/-- Read off the denominator using one velocity at which both pole coefficients are nonzero. -/
theorem factor_denominator_of_family (p : Frame K[X]) (ι : k →+* K)
    {P Q A B D : K[X]}
    (hpq : IsCoprime P Q) (hp : P.natDegree = 1) (hq : Q.natDegree = 1)
    (hδ : p.delta ≠ 0) (hdegree : p.delta.natDegree ≤ 2) (hA : A ≠ 0) (hB : B ≠ 0)
    (he : ∀ x : k, let v := ι x
      p.num (C v)*(P*Q) = p.delta*(C (D.eval v)*P*Q+C (A.eval v)*P^2+C (B.eval v)*Q^2)) :
    ∃ c : K, c ≠ 0 ∧ p.delta = C c*P*Q := by
  obtain ⟨x,hx⟩ : ∃ x : k, (A*B).eval (ι x) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hA hB (eq_zero_of_speed_values ι h)
  rw [eval_mul] at hx
  exact factor_denominator hpq hp hq hδ hdegree
    (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx) (he x)

/-- The pole calculation at velocities from the base field extends to all coefficient-field
velocities, including zeros of individual spectral coefficients. -/
theorem sweep_all_of_expansion (p : Frame K[X]) (ι : k →+* K)
    {P Q A B D : K[X]} {c ρ : K}
    (hpq : IsCoprime P Q) (hp : P.natDegree = 1) (hq : Q.natDegree = 1)
    (hc : c ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hδ : p.delta = C c*P*Q)
    (hex : ∀ x : k, let v := ι x
      let N := p.num (C v)
      let J := p.jet (C v)
      let a := C (A.eval v)
      let b := C (B.eval v)
      let d := C (D.eval v)
      N = C c*(d*P*Q+a*P^2+b*Q^2) ∧
        ∃ «Z» U : K[X], (C v-C ρ)*«Z» = p.delta*U+3*(C c)^2*b^2*Q^4 ∧
          p.delta ∣ «Z»-N*J) :
    ∀ v u : K, p.delta ∣ p.test (C v) (C u) := by
  let E := A*B*(«X»-C ρ)
  have hE : E ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) (X_sub_C_ne_zero ρ)
  have hcu : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hgood (x : k) (hx : E.eval (ι x) ≠ 0) :
      (Q ∣ p.jet (C (ι x))) ∧
        (P ∣ (C (ι x)-C ρ)*p.jet (C (ι x))-3*p.num (C (ι x))) := by
    have hx' : A.eval (ι x)*B.eval (ι x)*(ι x-ρ) ≠ 0 := by simpa [E] using hx
    have hab := left_ne_zero_of_mul hx'
    have hau : IsUnit (C (A.eval (ι x))) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hab))
    have hbu : IsUnit (C (B.eval (ι x))) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hab))
    have hα : IsUnit (C (ι x)-C ρ) := by
      rw [← map_sub]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hx'))
    obtain ⟨hn,«Z»,U,hZ,hJ⟩ := hex x
    exact two_poles_of_expansion hpq hcu hau hbu hα hδ hn hZ hJ
  have hQ : ∀ v : K, Q ∣ p.jet (C v) := by
    apply dvd_every_speed ι hq hE
    · intro s
      obtain ⟨_,j,hj⟩ := num_jet_eval p s
      exact ⟨j,fun v => (hj v).2⟩
    · exact fun x hx => (hgood x hx).1
  have hP : ∀ v : K, P ∣ (C v-C ρ)*p.jet (C v)-3*p.num (C v) := by
    apply dvd_every_speed ι hp hE
    · intro s
      obtain ⟨n,j,hj⟩ := num_jet_eval p s
      refine ⟨(«X»-C ρ)*j-3*n,fun v => ?_⟩
      simp only [eval_sub,eval_mul,eval_C,eval_X,eval_ofNat,(hj v).1,(hj v).2]
    · exact fun x hx => (hgood x hx).2
  intro v u
  exact sweep_dvd_of_poles (associated_poles hcu hδ) hpq (hQ v) (hQ u) (hP v) (hP u)

end Specialize
end Aster71.Plane.Cubic.Angle.Pole
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "Fr4" => MvPolynomial (Fin 4) k
local notation "xc" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ip" => (algebraMap K[X] L)
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
section
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

open Aster71.Plane.Cubic.Angle.Pole
variable {p:Frame (Polynomial K)} {φ:Polynomial K→+*RatFunc K}

private theorem spin_aux {T₀ : Type} [Field T₀]
    {e E p q w ℓ κ A B V W α : T₀}
    (he : e≠0) (hE : 3*E = -e*α)
    (h : e^3*(2*E*W+(e*V^2+p*V+q)) =
      (e^2*V-w)*(A*ℓ-B*κ)) :
    2*α*W = 3*(V^2+p/e*V+q/e-(V-w/e^2)*(A/e^2*ℓ-B/e^2*κ)) := by
  field_simp
  linear_combination -3*h + 2*e^3*W*hE

theorem Model.spin (h : Model m P Q H z e A B D w)
    (a:k) {ρ:K} (hE : 3*(c₁).E.eval (ι₁ a) = -e*(ι₁ a-ρ)) :
    let v := vel m a P Q
    2*cc (ι₁ a-ρ)*jet m a P Q = 3*(v^2+cc ((c₁).p.eval (ι₁ a)/e)*v+
      cc ((c₁).q.eval (ι₁ a)/e) -
      (v-cc (w.eval (ι₁ a)/e^2))*
      (cc (A.eval (ι₁ a)/e^2)*z-cc (B.eval (ι₁ a)/e^2)*z⁻¹)) := by
  intro v
  simp only [map_div₀,map_pow]
  apply spin_aux (E:=cc ((c₁).E.eval (ι₁ a))) ((map_ne_zero_iff cc (cc).injective).mpr h.he)
  · simpa only [map_mul,map_neg,map_ofNat] using congrArg cc hE
  have hh := congrArg (eval (cc (ι₁ a))) h.hY
  simp only [goldY,goldN,Coef.map,coe_mapRingHom,h.hc,Polynomial.map_C,eval_mul,eval_add,
    eval_sub,eval_ofNat,eval_pow,eval_C,gen_eval,eval_map_apply] at hh
  unfold v jet vel
  rw [view_const a h.hQ,div_eq_inv_mul,div_eq_inv_mul,←inv_pow]
  exact hh

theorem double_aux {T₀ : Type} [Field T₀]
    {V W a b d p q w z α δ c P Q N «Z» : T₀}
    (h₂ : (2:T₀)≠0)
    (hv : V=d+a*z+b*z⁻¹)
    (hw : 2*α*W=3*(V^2+p*V+q-(V-w)*(a*z-b*z⁻¹)))
    (hδ : δ=c*P*Q)
    (hp : δ*z=c*P^2) (hq : δ*z⁻¹=c*Q^2)
    (hN : δ*V=N) (hZ : δ^2*W=«Z») :
    α*«Z»=δ*(3/2*((d+p)*N+2*c*(d*b*Q^2+a*b*P*Q)+
      w*c*(a*P^2-b*Q^2)+q*δ))+3*c^2*b^2*Q^4 := by
  have he : N=c*(d*P*Q+a*P^2+b*Q^2) := by
    linear_combination -hN + δ*hv + a*hp + b*hq + d*hδ
  have ht : 2*α*«Z»=3*(N^2+p*δ*N+q*δ^2-(N-w*δ)*(a*(c*P^2)-b*(c*Q^2))) := by
    rw [←hZ,←hN,←hp,←hq]
    linear_combination δ^2*hw
  rw [he,hδ] at ht ⊢
  field_simp
  linear_combination ht

end Positive
end
section
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

theorem Model.negative [CharP K 2130706433] [Infinite k]
    (h : Model m P Q H z e A B D w) (hB : B ≠ 0)
    {d₀ d₁ : K→+K} {f₀ f₁ : RatFunc K→+RatFunc K}
    (h₀ : Sense m 0 d₀) (h₁ : Sense m 1 d₁)
    (hf₀ : Shift d₀ f₀) (hf₁ : Shift d₁ f₁)
    {r s t r' s' t' : K}
    (h₀' : Speed z (f₀ z) r s t) (h₁' : Speed z (f₁ z) r' s' t') :
    (c₁).E * (B.derivative - C (e^2) * (C t + «X»*C t')) = -C e * B := by
  apply mul_left_cancel₀ hB
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (ι₁).injective).mono
  rintro _ ⟨x,rfl⟩
  have hq : view m x Q≠0 := by rw [view_const x h.hQ];exact h.hq
  obtain ⟨y,hy⟩ := jet_lead (inv_ne_zero h.nonzero) (h.line x).flip (h.slope x).flip hf₀ hf₁
     (h₀'.flip hf₀ h.nonzero) (h₁'.flip hf₁ h.nonzero)
     (jet_rule h₀ h₁ hf₀ hf₁ x P h.hQ hq)
  have hc := h.charge_low x hy
  simp only [Set.mem_setOf_eq,eval_mul,eval_add,eval_C,eval_X,eval_sub,eval_neg]
  have he := h.he
  field_simp at hc
  linear_combination hc

theorem third_order {E B : K[X]} {a b : K}
    (hE : E.natDegree ≤ 1) (hB : B.natDegree=3)
    (hg : E * (B.derivative - C (e^2) * (C a + «X»*C b)) = -C e * B) :
    3 * E.coeff 1 + e = 0 := by
  have hn : B.coeff 3 ≠ 0 := by
    rw [←hB,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro he;rw [he,natDegree_zero] at hB;contradiction)
  have he := congrArg (fun p:K[X] => p.coeff 3) hg
  rw [eq_X_add_C_of_natDegree_le_one hE] at he
  have h₄ : B.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_sub,
    coeff_derivative,coeff_mul_C,coeff_C,coeff_X,neg_mul,coeff_neg] at he
  norm_num [h₄] at he
  apply mul_right_cancel₀ hn
  linear_combination he

end Positive
end
section
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

open Aster71.Plane.Cubic.Angle.Pole
variable {p:Frame (Polynomial K)} {φ:Polynomial K→+*RatFunc K}

variable {R S : K[X]}

theorem clear_num {a b d : K} {v : RatFunc K} {δ N : K[X]}
    (hi : Function.Injective φ) (hφ : ∀ x:K,φ (C x)=cc x)
    (hv : φ δ*v=φ N) (hl : Line z v a d b)
    (hz : z≠0) (he : z*φ S=φ R) :
    N*(R*S)=δ*(C d*R*S+C a*R^2+C b*S^2) := by
  apply hi
  have hz' : z⁻¹*φ R=φ S := by rw [←he,inv_mul_cancel_left₀ hz]
  simp only [map_add,map_mul,map_pow,hφ,←hv]
  unfold Line at hl
  rw [hl]
  linear_combination φ δ*cc a*φ R*he + φ δ*cc b*φ S*hz'

theorem Model.num_cross (h : Model m P Q H z e A B D w)
    (hi : Function.Injective φ) (hφ : ∀ x:K,φ (C x)=cc x)
    (hvel : ∀ a:k, φ p.delta * vel m a P Q = φ (p.num (C (ι₁ a))))
    (he : z*φ S=φ R) (a:k) :
    let v:=ι₁ a
    p.num (C v)*(R*S)=p.delta*(C ((C (e^2)⁻¹*D).eval v)*R*S+
      C ((C (e^2)⁻¹*A).eval v)*R^2+C ((C (e^2)⁻¹*B).eval v)*S^2) := by
  simp only [eval_mul,eval_C]
  simpa only [div_eq_inv_mul] using clear_num hi hφ (hvel a) (h.line a) h.nonzero he

theorem Model.equations [Infinite k] [CharP K 2130706433] (h : Model m P Q H z e A B D w)
    (hi : Function.Injective φ) (hφ : ∀ x:K,φ (C x)=cc x)
    (hvel : ∀ a:k, φ p.delta * vel m a P Q = φ (p.num (C (ι₁ a))))
    {d₀ d₁ : K→+K} {f₀ f₁ : RatFunc K→+RatFunc K}
    (h₀ : Sense m 0 d₀) (h₁ : Sense m 1 d₁)
    (hf₀ : Shift d₀ f₀) (hf₁ : Shift d₁ f₁)
    (hx : ∀ T:K[X], f₀ (φ T)=φ (act d₀ T))
    (hy : ∀ T:K[X], f₁ (φ T)=φ (act d₁ T))
    (hs : FieldFrame p d₀ d₁)
    (he : z*φ S=φ R) (hr : R≠0) (ht : S≠0)
    {c ρ:K} (hδ : p.delta=C c*R*S)
    (hE : ∀ a:k,3*(c₁).E.eval (ι₁ a) = -e*(ι₁ a-ρ)) (a:k) :
    let v:=ι₁ a
    let N:=p.num (C v)
    let J:=p.jet (C v)
    let g:=C ((C (e^2)⁻¹*A).eval v)
    let b:=C ((C (e^2)⁻¹*B).eval v)
    let d:=C ((C (e^2)⁻¹*D).eval v)
    N=C c*(d*R*S+g*R^2+b*S^2) ∧
    ∃ «Z» U:K[X], (C v-C ρ)*«Z»=p.delta*U+3*(C c)^2*b^2*S^4 ∧ p.delta ∣ «Z»-N*J := by
  intro v N J g b d
  have hn : N=C c*(d*R*S+g*R^2+b*S^2) := by
    apply mul_right_cancel₀ (mul_ne_zero hr ht)
    rw [show N*(R*S)=p.delta*(d*R*S+g*R^2+b*S^2) from h.num_cross hi hφ hvel he a,hδ]
    ring
  obtain ⟨«Z»,hz,hj⟩ := h.sweep_jet hφ hvel h₀ h₁ hf₀ hf₁ hx hy hs a
  let u := C ((c₁).p.eval v/e)
  let r := C ((c₁).q.eval v/e)
  let t := C (w.eval v/e^2)
  let U := C (3/2:K)*((d+u)*N+2*C c*(d*b*S^2+g*b*R*S)+
       t*C c*(g*R^2-b*S^2)+r*p.delta)
  refine ⟨hn,«Z»,U,?_,hj⟩
  apply hi
  have h₂ : (2:K) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp Dp)
  have h₂' : (2:L) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero_iff cc (cc).injective).mpr h₂
  have hd : φ p.delta=cc c*φ R*φ S := by rw [hδ,map_mul,map_mul,hφ]
  have hp : φ p.delta*z=cc c*φ R^2 := by rw [hd,mul_assoc, mul_comm (φ S),he,pow_two,mul_assoc]
  have hq : φ p.delta*z⁻¹=cc c*φ S^2 := by rw [hd,←he];field_simp [h.nonzero]
  have h₃ := double_aux h₂' (h.line a) (h.spin a (hE a)) hd hp hq (hvel a) hz
  simp only [U,u,r,t,g,d,b,N,v,map_add,map_mul,map_pow,map_sub,map_ofNat,hφ,eval_mul,eval_C,
    map_div₀,div_eq_inv_mul,map_inv₀] at h₃ ⊢
  exact h₃

end Positive
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Polynomial
section
variable {K L : Type} [Field K] [Field L]
set_option maxHeartbeats 1550000
set_option maxRecDepth 16000
theorem normalize_num (κ : K[X] →+* L) {q : K[X]} (hq : κ q≠0) («Z» : (K[X])[X]) :
    C (κ q)*normalizeRow κ q «Z»=«Z».map κ := by
  dsimp only [normalizeRow]
  rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hq,map_one,one_mul]

theorem square_normalize (κ : K[X] →+* L) {q d A : K[X]} {P «Z» : (K[X])[X]}
    (hq : κ q≠0) (hZ : «Z»^2=d.map C*P*C q+A.map C*(C q)^2) :
    (normalizeRow κ q «Z»)^2=(d.map (κ.comp C))*normalizeRow κ q P+
      A.map (κ.comp C) := by
  have hr := congrArg (mapRingHom κ) hZ
  simp only [coe_mapRingHom,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_add,map_C,map_map] at hr
  have hP := normalize_num κ hq P
  have hz := normalize_num κ hq «Z»
  rw [←hP,←hz,mul_pow] at hr
  apply mul_left_cancel₀ (pow_ne_zero 2 (C_ne_zero.mpr hq))
  linear_combination hr

variable [CharP K 2130706433]

theorem cubic_label_pencil {q d A B : K[X]} {P «Z» : (K[X])[X]} {u w : K}
    (hq : q≠0) (hd : d≠0) (hd₂ : d.natDegree≤2) (hz₂ : «Z».natDegree≤2)
    (hu : q.eval u≠0) (hw : q.eval w≠0)
    (hZ : «Z»^2=d.map C*P*C q+A.map C*(C q)^2)
    (hB : logVelocity (d.map C) «Z»=B.map C*C q)
    (hne : normalizeRow (evalRingHom w) q «Z»≠normalizeRow (evalRingHom u) q «Z») :
    let ψ := algebraMap K[X] (RatFunc K)
    ∃ (D S N₀ : K[X]) (c : K) (l : RatFunc K),
      D≠0 ∧ c≠0 ∧ d=C c*D^2 ∧ ¬IsAlgebraic K l ∧
      normalizeRow ψ q «Z»=(D.map RatFunc.C)*(S.map RatFunc.C+C l) ∧
      normalizeRow ψ q P=N₀.map RatFunc.C+C l*(C (2/c)*S).map RatFunc.C+
        C (l^2/(RatFunc.C c)) := by
  let ψ := algebraMap K[X] (RatFunc K)
  let U := normalizeRow (evalRingHom u) q «Z»
  let W := normalizeRow (evalRingHom w) q «Z»
  let D := W-U
  let N₀ := normalizeRow (evalRingHom u) q P
  let N₁ := normalizeRow (evalRingHom w) q P
  have hD : D≠0 := sub_ne_zero.mpr hne
  obtain ⟨c,l,hc,hd',hl⟩ := cubic_affine_root hq hd hd₂ hz₂ hu hw hB hne
  have hφ : ψ.comp C=(RatFunc.C : K →+* RatFunc K) := by
    ext t
    exact RatFunc.algebraMap_C _
  have hI (s : K) : (evalRingHom s).comp (C : K →+* K[X])=RingHom.id K := by
    ext t
    simp
  have h₀ : U^2=C c*D^2*N₀+A := by
    have h := square_normalize (evalRingHom u) hu hZ
    simpa only [U,N₀,hI,Polynomial.map_id,hd'] using h
  have h₁ : (U+D)^2=C c*D^2*N₁+A := by
    have h := square_normalize (evalRingHom w) hw hZ
    have he : U+D=W := by dsimp only [D];ring
    simpa only [he,W,N₁,hI,Polynomial.map_id,hd'] using h
  have hp := square_normalize ψ (RatFunc.algebraMap_ne_zero hq) hZ
  rw [hφ,hd'] at hp
  obtain ⟨S,hS,hN⟩ := affine_acceleration RatFunc.C hc hD h₀ h₁ hl hp
  have hℓ : ¬IsAlgebraic K l := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨a,ha⟩
    let X₀ := U+C a*D
    have hval : normalizeRow ψ q «Z»=X₀.map RatFunc.C := by
      simpa only [ha,X₀,Polynomial.map_add,Polynomial.map_mul,map_C] using hl
    have hraw : «Z»=C q*X₀.map C := by
      apply map_injective ψ (RatFunc.algebraMap_injective K)
      rw [Polynomial.map_mul,map_C,map_map,hφ,←hval,normalize_num ψ (RatFunc.algebraMap_ne_zero hq)]
    have hsame (s : K) (hs : q.eval s≠0) :
        normalizeRow (evalRingHom s) q «Z»=X₀ := by
      have hn := normalize_num (evalRingHom s) hs «Z»
      conv at hn => rhs; rw [hraw,Polynomial.map_mul,map_C,map_map,hI,map_id]
      exact mul_left_cancel₀ (C_ne_zero.mpr hs) hn
    exact hne ((hsame w hw).trans (hsame u hu).symm)
  refine ⟨D,S,N₀,c,l,hD,hc,hd',hℓ,?_,hN⟩
  change normalizeRow ψ q «Z»=U.map RatFunc.C+C l*D.map RatFunc.C at hl
  change normalizeRow ψ q «Z»=_
  rw [hl,hS,Polynomial.map_mul]
  ring

end
section
variable {K : Type} [Field K] [CharP K 2130706433]
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
theorem square_scale_conjugate (τ : K →+* K) {D d : K[X]} {c δ : K}
    (hD : D≠0) (hc : c≠0) (hd : d=C c*D^2) (hs : d.map τ=C δ^2*d) :
    ∃ a : K, a≠0 ∧ D.map τ=C a*D := by
  have hc' : C (τ c)≠0 := C_ne_zero.mpr ((map_ne_zero_iff τ τ.injective).mpr hc)
  have hmap : D.map τ≠0 := (map_ne_zero_iff (mapRingHom τ) (map_injective _ τ.injective)).mpr hD
  have he : C (τ c)*(D.map τ)^2=C δ^2*C c*D^2 := by
    rw [hd,Polynomial.map_mul,Polynomial.map_pow,map_C,←mul_assoc] at hs
    exact hs
  have hp : D^2∣(D.map τ)^2 := by
    refine ⟨C (τ c)⁻¹*C δ^2*C c,?_⟩
    apply mul_left_cancel₀ hc'
    rw [he]
    have hm : C (τ c)*C (τ c)⁻¹=(1:K[X]) := by
      rw [←map_mul,mul_inv_cancel₀ ((map_ne_zero_iff τ τ.injective).mpr hc),map_one]
    linear_combination -(D^2*C δ^2*C c)*(hm)
  obtain ⟨R,hR⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp hp
  have hRn : R≠0 := right_ne_zero_of_mul (hR ▸ hmap)
  have hdeg := natDegree_map_le (f:=τ) (p:=D)
  rw [hR,natDegree_mul hD hRn] at hdeg
  let a := R.coeff 0
  have hRc : R=C a := eq_C_of_natDegree_eq_zero (by omega)
  exact ⟨a,fun e => hRn (hRc.trans (by rw [e,map_zero])),by rw [hR,hRc,mul_comm]⟩

private theorem stable_signed_coefficient (τ : K →+* K) {δ a x : K} (hδ : δ≠0)
    (ha : τ a=δ*a) (hx : x=a ∨ x= -a) : δ⁻¹*τ x=x := by
  rcases hx with rfl|rfl
  · rw [ha,←mul_assoc,inv_mul_cancel₀ hδ,one_mul]
  · rw [map_neg,ha,mul_neg,←mul_assoc,inv_mul_cancel₀ hδ,one_mul]

theorem cubic_top_conjugate (τ : K →+* K) {δ : K} {d a b c R N «Z» A : K[X]}
    (hδ : δ≠0) (hd : d.natDegree≤1) (ha : a.natDegree≤4) (hb : b.natDegree≤6)
    (hc : c.natDegree≤8) (hN : N.natDegree≤2) (hA : A.natDegree≤2)
    (ha₃ : (a-A^2).natDegree≤3) (hAτ : A.map τ=C δ*A)
    (hr : d*R^3+a*R^2+b*R+c=0) (hr' : 3*d*R^2+2*a*R+b=0)
    (hz : «Z»^2=d*N+a+2*d*R) :
    (C δ⁻¹*«Z».map τ).coeff 2=«Z».coeff 2 := by
  have hR := cubic_second_root_width_low hd ha hb hc hr hr'
  have hZ : «Z».natDegree≤2 :=
    cubic_root_factor_width (Q:=1) (hd.trans Dp) ha (hR.trans Dp) hN
      (by simp) (by simpa only [one_pow,mul_one,add_assoc] using hz)
  have hOne : (1:K[X]).coeff 0=1 := by simp
  have hs : «Z».coeff 2=A.coeff 2 ∨ «Z».coeff 2= -A.coeff 2 := by
    simpa only [hOne,mul_one] using
      cubic_sign_top (Q:=1) hd hR hN (by simp) hZ hA ha₃
        (by simpa only [one_pow,mul_one,add_assoc,mul_assoc] using hz)
  have ha := congrArg (fun f : K[X] => f.coeff 2) hAτ
  simp only [coeff_map,coeff_C_mul] at ha
  rw [coeff_C_mul,coeff_map]
  exact stable_signed_coefficient τ hδ ha hs

theorem degree_sub_of_top {P Q : K[X]} (hp : P.natDegree≤2) (hq : Q.natDegree≤2)
    (he : P.coeff 2=Q.coeff 2) : (P-Q).natDegree≤1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  by_cases hh : n=2
  · rw [hh,coeff_sub,he,sub_self]
  · have h₂ : 2 < n := by omega
    simp only [coeff_sub,coeff_eq_zero_of_natDegree_lt (hp.trans_lt h₂),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt h₂),sub_self]

theorem cubic_fiber_conjugate (τ : K →+* K)
    {c δ u : K} {D S «Z» N d a b f R A : K[X]}
    (hc : c≠0) (hδ : δ≠0) (hD : D≠0) (hscale : d=C c*D^2) (hd : d.natDegree≤2)
    (hdτ : d.map τ=C δ^2*d) (hZ : «Z»=D*(S+C u)) (hZn : «Z».natDegree≤2)
    (ha : a.natDegree≤4) (hb : b.natDegree≤6) (hf : f.natDegree≤8)
    (hN : N.natDegree≤2) (hA : A.natDegree≤2)
    (hsmall : D.natDegree=0 → (a-A^2).natDegree≤3) (hAτ : A.map τ=C δ*A)
    (hr : d*R^3+a*R^2+b*R+f=0) (hr' : 3*d*R^2+2*a*R+b=0)
    (hz : «Z»^2=d*N+a+2*d*R) :
    ∃ T : K[X], C δ⁻¹*«Z».map τ=D*T ∧ (T-S).natDegree≤1 ∧
      (S.natDegree=0 → T.natDegree=0) := by
  obtain ⟨z,_,hDτ⟩ := square_scale_conjugate τ hD hc hscale hdτ
  let T := C (δ⁻¹*z)*(S.map τ+C (τ u))
  have he : C δ⁻¹*«Z».map τ=D*T := by
    rw [hZ,Polynomial.map_mul,hDτ,Polynomial.map_add,map_C]
    simp only [T,map_mul]
    ring
  have hD₁ : D.natDegree≤1 := by
    rw [hscale,natDegree_mul (C_ne_zero.mpr hc) (pow_ne_zero 2 hD),natDegree_C,natDegree_pow,zero_add] at hd
    omega
  have hV : (S+C u).natDegree≤2-D.natDegree := by
    by_cases hzero : S+C u=0
    · rw [hzero,natDegree_zero]
      exact Nat.zero_le _
    rw [hZ,natDegree_mul hD hzero] at hZn
    omega
  have hS : S.natDegree≤2-D.natDegree := by
    have hh : S=(S+C u)-C u := by ring
    rw [hh]
    exact (natDegree_sub_le ..).trans (max_le hV (by simp))
  have hT : T.natDegree≤S.natDegree := (natDegree_C_mul_le ..).trans
    ((natDegree_add_le ..).trans (max_le natDegree_map_le (by simp)))
  refine ⟨T,he,?_,fun h => Nat.eq_zero_of_le_zero (hT.trans_eq h)⟩
  by_cases hD₀ : D.natDegree=0
  · have hd₀ : d.natDegree=0 := by
      rw [hscale,natDegree_mul (C_ne_zero.mpr hc) (pow_ne_zero 2 hD),natDegree_C,natDegree_pow,hD₀]
    have ht := cubic_top_conjugate τ hδ (show d.natDegree≤1 by rw [hd₀];decide)
      ha hb hf hN hA (hsmall hD₀) hAτ hr hr' hz
    let beta := D.coeff 0
    have hD' : D=C beta := eq_C_of_natDegree_eq_zero hD₀
    have hβ : beta≠0 := fun e => hD (hD'.trans (by rw [e,map_zero]))
    rw [he,hZ,hD'] at ht
    have ht' : beta*T.coeff 2=beta*S.coeff 2 := by
      simpa only [coeff_C_mul,coeff_add,coeff_C,if_neg (by decide : (2:ℕ)≠0),add_zero] using ht
    exact degree_sub_of_top (hT.trans (hS.trans (Nat.sub_le ..))) (hS.trans (Nat.sub_le ..))
      (mul_left_cancel₀ hβ ht')
  · have hS₁ : S.natDegree≤1 := by omega
    exact (natDegree_sub_le ..).trans (max_le (hT.trans hS₁) hS₁)

end
section
variable {K : Type} [Field K] [Infinite K]
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
private theorem choose_evaluation {F : (RatFunc K)[X]} (hF : F≠0) :
    ∃ u : K, F.eval (RatFunc.C u)≠0 := by
  by_contra! h
  apply hF
  apply eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective (RatFunc.C (K:=K)).injective).mono
  rintro _ ⟨u,rfl⟩
  exact h u

theorem cubic_sample_pair {q d A : K[X]} {P «Z» : (K[X])[X]}
    (hq : q≠0) (hd : d≠0)
    (hZ : «Z»^2=d.map C*P*C q+A.map C*(C q)^2)
    (hvar : ∃ u w : K, (strandOfRows K P).eval (RatFunc.C u)*RatFunc.C (q.eval w)-
      (strandOfRows K P).eval (RatFunc.C w)*RatFunc.C (q.eval u)≠0) :
    ∃ u w : K, q.eval u≠0 ∧ q.eval w≠0 ∧
      normalizeRow (evalRingHom w) q «Z»≠normalizeRow (evalRingHom u) q «Z» := by
  let ψ := algebraMap K[X] (RatFunc K)
  let ι : K →+* RatFunc K := RatFunc.C
  let f := strandOfRows K P
  let g := q.map ι
  have hg (s : K) : g.eval (ι s)=ι (q.eval s) := by dsimp only [g]; rw [eval_map,eval₂_hom]
  have hg₀ : g≠0 := (map_ne_zero_iff (mapRingHom ι) (map_injective _ ι.injective)).mpr hq
  obtain ⟨u,hu⟩ := choose_evaluation hg₀
  let T := f*C (g.eval (ι u)) - g*C (f.eval (ι u))
  have hTe (s : K) : T.eval (ι s)=f.eval (ι s)*g.eval (ι u)-g.eval (ι s)*f.eval (ι u) := by
    simp only [T,eval_sub,eval_mul,eval_C]
  have hT : T≠0 := by
    intro hz
    obtain ⟨s,t,hw⟩ := hvar
    rw [←hg,←hg] at hw
    apply hw
    have ha := hTe s
    have hb := hTe t
    rw [hz,eval_zero] at ha hb
    change f.eval (ι s)*g.eval (ι t)-f.eval (ι t)*g.eval (ι s)=0
    apply mul_left_cancel₀ hu
    linear_combination -g.eval (ι t)*ha+g.eval (ι s)*hb
  obtain ⟨w,hw⟩ := choose_evaluation (mul_ne_zero hg₀ hT)
  rw [eval_mul] at hw
  have hqw (s : K) (h : g.eval (ι s)≠0) : q.eval s≠0 := by
    intro e
    apply h
    rw [hg,e,map_zero]
  have hu' := hqw u hu
  have hw' := hqw w (left_ne_zero_of_mul hw)
  refine ⟨u,w,hu',hw',?_⟩
  intro hsame
  have hI (s : K) : (evalRingHom s).comp (C : K →+* K[X])=RingHom.id K := by
    ext z
    simp
  have hNu := square_normalize (evalRingHom u) hu' hZ
  have hNw := square_normalize (evalRingHom w) hw' hZ
  simp only [hI,Polynomial.map_id,hsame] at hNu hNw
  have hN : normalizeRow (evalRingHom u) q P=normalizeRow (evalRingHom w) q P := by
    apply mul_left_cancel₀ hd
    exact add_right_cancel (hNu.symm.trans hNw)
  have hp (s : K) (hs : q.eval s≠0) :
      f.eval (ι s)=ι (q.eval s)*ψ (normalizeRow (evalRingHom s) q P) := by
    change (strandOfRows K P).eval (RatFunc.C s)=_
    rw [strandOfRows_eval]
    change ψ ((P.map (evalRingHom s)))=_
    rw [←normalize_num (evalRingHom s) hs P,map_mul,RatFunc.algebraMap_C]
    rfl
  apply right_ne_zero_of_mul hw
  rw [hTe,hp w hw',hp u hu',hg,hg,hN]
  ring

end
end
section
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "cc" => RatFunc.C (K:=K)
local notation "ip" => algebraMap K[X] (RatFunc K)
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000
theorem generic_doubleCurve (ι : k →+* K) (ξ y : K) (P : Form k) :
    generic ι ξ y P=(doubleCurve ι ξ y P).map ip := by
  suffices generic ι ξ y=(mapRingHom ip).comp (doubleCurve ι ξ y) from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [generic,curve,doubleCurve,RatFunc.algebraMap_C]
  intro i
  fin_cases i <;> simp [generic,curve,doubleCurve,RatFunc.algebraMap_C,RatFunc.algebraMap_X]

theorem doubleCurve_strand (ι : k →+* K) (ξ y v : K) (P : Form k) :
    (doubleCurve ι ξ y P).eval (C v)=Label.strand ι ξ y v P := by
  suffices (evalRingHom (C v)).comp (doubleCurve ι ξ y)=Label.strand ι ξ y v from
    DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [doubleCurve,Label.strand]
  intro i
  fin_cases i <;> simp [doubleCurve,Label.strand]

namespace Arrow
variable {m : Form k →+* K} {P Q : Form k} {i : Fin 4}
local notation "ι₁" => (m.comp c₀)
local notation "ξ₁" => (m (y₀ 0))
local notation "γ₁" => (m (y₀ 1))
local notation "cv" => doubleCurve ι₁ ξ₁ γ₁

theorem normalized_quadratic_rows (hi : i=2 ∨ i=3) {q D A : K[X]} {b : K} {l : RatFunc K}
    (hq : q≠0) (hQ : cv Q=C q)
    (hP : normalizeRow ip q (cv P) = D.map cc + C l*A.map cc + C (cc b*l^2)) :
    ip (row m i (loom i 0 Q))≠0 ∧
    ∀ z : k, ip (row m i (loom i z P)) =
      ip (row m i (loom i 0 Q))*(cc (D.eval (ι₁ z))+cc (A.eval (ι₁ z))*l+cc b*l^2) := by
  have hq₀ : Label.strand ι₁ ξ₁ γ₁ 0 Q=q := by
    rw [←doubleCurve_strand, hQ,eval_C]
  have hql : row m i (loom i 0 Q)=q := by rw [loom_line i hi,map_zero,hq₀]
  have hq' := RatFunc.algebraMap_ne_zero hq
  refine ⟨by rwa [hql],?_⟩
  intro z
  rw [loom_line i hi,hql]
  let v := ι₁ z
  have hv := congrArg (eval (cc v)) hP
  have hNorm := congrArg (eval (cc v)) (normalize_num ip hq' (cv P))
  simp only [eval_mul,eval_add,eval_C,eval_map_apply] at hv
  rw [eval_mul,eval_C,←generic_doubleCurve,gen_eval] at hNorm
  rw [←hNorm,hv]
  ring

end Arrow
end
section
open Polynomial FormalFlow
open MvPolynomial (degreeOf pderiv)
variable {k : Type} [Field k]
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000
theorem velocity_cancel {P Q : Form k} (hQ : Q≠0) (hqd : degreeOf 2 Q=0) :
    ∃ G P' Q', P=G*P' ∧ Q=G*Q' ∧ degreeOf 2 G=0 ∧ degreeOf 2 Q'=0 ∧
      degreeOf 3 Q'≤degreeOf 3 Q ∧ IsRelPrime P' Q' := by
  letI : NormalizedGCDMonoid (Form k) := Classical.choice inferInstance
  obtain ⟨P',Q',hP,hQ',hc⟩ := extract_gcd P Q
  let G := gcd P Q
  have hGQ : G*Q'≠0 := hQ' ▸ hQ
  have hG := left_ne_zero_of_mul hGQ
  have hQ'₀ := right_ne_zero_of_mul hGQ
  have hd := hqd
  rw [hQ',MvPolynomial.degreeOf_mul_eq hG hQ'₀] at hd
  refine ⟨G,P',Q',hP,hQ',by omega,by omega,?_,gcd_isUnit_iff_isRelPrime.mp hc⟩
  rw [hQ',MvPolynomial.degreeOf_mul_eq hG hQ'₀]
  exact Nat.le_add_left ..

theorem echo_factor {H : MvPolynomial (Fin 4) (Polynomial k)} {G P Q : Form k}
    (hG : degreeOf 2 G=0) : echo H (G*P) (G*Q)=G^2*echo H P Q := by
  have hG' : pderiv 2 G=0 := MvPolynomial.pderiv_eq_zero_of_notMem_vars fun e =>
    MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp e hG
  have hSide (T : Form k) : Rank.side (G*T)=Rank.side G*T+G*Rank.side T := by
    simp only [Rank.side,MvPolynomial.pderiv_mul]
    ring
  simp only [echo,pulse,hSide,MvPolynomial.pderiv_mul,hG',zero_mul,zero_add]
  ring

variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]

theorem cubic_cancel_chart {G P Q «Y» «Z» P' Q' Y' R d ξ : A}
    (hG : G≠0) (hp : P=G*P') (hq : Q=G*Q') (hy : «Y»=G^2*Y')
    (hY : «Y»=(P-Q*R)*«Z») (hZ : «Z»^2=d*P*Q+ξ*Q^2) :
    ∃ Z', «Z»=G*Z' ∧ Y'=(P'-Q'*R)*Z' ∧ Z'^2=d*P'*Q'+ξ*Q'^2 := by
  have hGG : G^2∣«Z»^2 := by
    refine ⟨d*P'*Q'+ξ*Q'^2,?_⟩
    rw [hZ,hp,hq]
    ring
  obtain ⟨Z',hZ'⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp hGG
  refine ⟨Z',hZ',mul_left_cancel₀ (pow_ne_zero 2 hG) ?_,
    mul_left_cancel₀ (pow_ne_zero 2 hG) ?_⟩
  · rw [hp,hq,hy,hZ'] at hY
    linear_combination hY
  · rw [hp,hq,hZ'] at hZ
    linear_combination hZ

variable {B : Type} [CommRing B]

theorem logVelocity_mul_constant {d «Z» G : B[X]} (hG : G.derivative=0) :
    logVelocity d (G*«Z»)=G*logVelocity d «Z» := by
  simp only [logVelocity,derivative_mul,hG,zero_mul,zero_add]
  ring

end
section
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf)
variable {k K : Type} [Field k] [Field K] [CharP k 2130706433] [CharP K 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
theorem cubic_log_pullback (m : Form k →+* K) (hm : Function.Injective m) (s : K)
    (hzero : part H 2 1=0) (hqd : degreeOf 2 Q=0) (hqz : degreeOf 3 Q≤359)
    {d a R : K[X]} {«Z» : (K[X])[X]} (hd : d≠0) :
    let cv := curve (m.comp c₀) (m (y₀ 0)) (m (y₀ 1)) 0 s
    let L := doubleCurve (m.comp c₀) (m (y₀ 0)) (m (y₀ 1))
    cv (part H 0 2)≠0 → cv Q≠0 →
    L (echo H P Q)=(L P-L Q*R.map C)*«Z» →
    «Z»^2=d.map C*L P*L Q+(a+2*d*R).map C*(L Q)^2 →
    ∃ B : K[X], logVelocity (d.map C) «Z»=B.map C*L Q := by
  let ι := m.comp c₀
  let ξ := m (y₀ 0)
  let y := m (y₀ 1)
  let cv := curve ι ξ y 0 s
  let L := doubleCurve ι ξ y
  change cv (part H 0 2)≠0 → cv Q≠0 → _
  intro hE hq hY hZ
  have hQ : Q≠0 := fun he => hq (by rw [he,map_zero])
  obtain ⟨G,P',Q',hp,hq₀,hGd,hQ'd,hQ'z,hc⟩ := velocity_cancel (P:=P) hQ hqd
  have hcv : cv Q=cv G*cv Q' := by rw [hq₀,map_mul]
  have hq' : cv Q'≠0 := right_ne_zero_of_mul (hcv ▸ hq)
  have hG : L G≠0 := by
    intro hz
    have h₀ := doubleCurve_label ι ξ y s G
    change (L G).map (evalRingHom s)=cv G at h₀
    rw [hz,Polynomial.map_zero] at h₀
    exact hq (by rw [hcv,←h₀,zero_mul])
  have hLP : L P=L G*L P' := by rw [hp,map_mul]
  have hLQ : L Q=L G*L Q' := by rw [hq₀,map_mul]
  have hLE : L (echo H P Q)=(L G)^2*L (echo H P' Q') := by
    rw [hp,hq₀,echo_factor hGd,map_mul,map_pow]
  obtain ⟨Z',hGZ,hY',hZ'⟩ := cubic_cancel_chart hG hLP hLQ hLE hY hZ
  have hqz' := hQ'z.trans hqz
  obtain ⟨b,hb⟩ := cubic_log_constant hm hc hzero hQ'd hqz' s hE hq' hd hY' hZ'
  let q' := (L Q').coeff 0
  have hQform : L Q'=C q' :=
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((doubleCurve_width ..).trans hQ'd.le))
  have hql : q'.eval s≠0 := by
    intro he
    have h₀ := doubleCurve_label ι ξ y s Q'
    change (L Q').map (evalRingHom s)=cv Q' at h₀
    rw [hQform,map_C] at h₀
    change C (q'.eval s)=cv Q' at h₀
    rw [he,map_zero] at h₀
    exact hq' h₀.symm
  have hb' : strandOfRows K (logVelocity (d.map C) Z')=C b*strandOfRows K (L Q') := by
    simpa only [logVelocity,derivative_map] using hb
  rw [hQform] at hb'
  obtain ⟨B,hB⟩ := strandOfRows_descend hql hb'
  have hG' : (L G).derivative=0 := by
    rw [eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero ((doubleCurve_width ..).trans hGd.le)),derivative_C]
  refine ⟨B,?_⟩
  rw [hGZ,logVelocity_mul_constant hG',hB,←hQform,hLQ]
  ring

end
section
open Polynomial FormalFlow Vertical
open MvPolynomial (degreeOf eval₂Hom weightedTotalDegree)
variable {k K : Type} [Field k] [Field K] [CharP k 2130706433] [CharP K 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
theorem cubic_widths (ι : k →+* K) (ξ y s : K) (hw : weightedTotalDegree Fin.val H≤7) :
    let cv := curve ι ξ y 0 s
    (cv (discLead H)).natDegree≤2 ∧ (cv (discQuad H)).natDegree≤4 ∧
    (cv (discLin H)).natDegree≤6 ∧ (cv (discConst H)).natDegree≤8 := by
  let cv := curve ι ξ y 0 s
  have hwidth (i j n : ℕ) (h : 7≤n+2*i+3*j) : (cv (part H i j)).natDegree≤n :=
    (curve_width ..).trans (term_width hw h)
  have he := hwidth 0 2 1 Dp
  have ht := hwidth 3 0 1 Dp
  have ha := hwidth 1 1 2 Dp
  have hb := hwidth 0 1 4 Dp
  have hc₂ := hwidth 2 0 3 Dp
  have hc₁ := hwidth 1 0 5 Dp
  have hc₀ := hwidth 0 0 7 Dp
  have he4 : ((4:K[X])*cv (part H 0 2)).natDegree≤1 := (natDegree_mul_le ..).trans (by simpa using he)
  have ha2 : ((2:K[X])*cv (part H 1 1)).natDegree≤2 := (natDegree_mul_le ..).trans (by simpa using ha)
  have hneg : ((-4:K[X])*cv (part H 0 2)).natDegree≤1 := (natDegree_mul_le ..).trans (by simpa using he)
  dsimp only [cv] at he ht ha hb hc₂ hc₁ hc₀ he4 ha2 hneg
  refine ⟨?_,?_,?_,?_⟩
  · simp only [discLead,map_mul,map_neg,map_ofNat]
    exact (natDegree_mul_le ..).trans (by omega)
  · simp only [discQuad,map_mul,map_sub,map_pow,map_ofNat]
    exact (natDegree_sub_le ..).trans (max_le (by rw [natDegree_pow];omega)
      ((natDegree_mul_le ..).trans (by omega)))
  · simp only [discLin,map_mul,map_sub,map_ofNat]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_mul_le ..).trans (by omega))
      ((natDegree_mul_le ..).trans (by omega)))
  · simp only [discConst,map_mul,map_sub,map_pow,map_ofNat]
    exact (natDegree_sub_le ..).trans (max_le (by rw [natDegree_pow];omega)
      ((natDegree_mul_le ..).trans (by omega)))

theorem cubic_chart_atlas [Infinite K] (m : Form k →+* K) (hm : Function.Injective m)
    (v s : K) (u w : k) (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hqd : degreeOf 2 Q=0) (hQ : Q≠0)
    (hp₂ : degreeOf 2 P≤2) (hpz : degreeOf 3 P≤359) (hqz : degreeOf 3 Q≤359)
    (hvar : eval₂Hom (m.comp c₀) ![m (y₀ 0),m (y₀ 1),v,s]
      (Label.fixed u P*Label.fixed w Q-Label.fixed w P*Label.fixed u Q)≠0) :
    let ι := m.comp c₀
    let ξ := m (y₀ 0)
    let y := m (y₀ 1)
    let cv := curve ι ξ y 0 s
    let L := doubleCurve ι ξ y
    let d := cv (discLead H)
    let a := cv (discQuad H)
    let b := cv (discLin H)
    let c := cv (discConst H)
    let ψ := algebraMap K[X] (RatFunc K)
    cv (part H 0 2)≠0 → cv Q≠0 → cv (echo H P Q)≠0 → cv (part H 3 0)≠0 →
    ∃ (R : K[X]) («Z» : (K[X])[X]) (q D S N₀ : K[X]) (α : K) (l : RatFunc K),
      d≠0 ∧ L Q=C q ∧ q≠0 ∧ «Z».natDegree≤2 ∧
      d*R^3+a*R^2+b*R+c=0 ∧ 3*d*R^2+2*a*R+b=0 ∧
      L (echo H P Q)=(L P-L Q*R.map C)*«Z» ∧
      «Z»^2=d.map C*L P*L Q+(a+2*d*R).map C*(L Q)^2 ∧
      D≠0 ∧ α≠0 ∧ d=C α*D^2 ∧ ¬IsAlgebraic K l ∧
      normalizeRow ψ q «Z»=(D.map RatFunc.C)*(S.map RatFunc.C+C l) ∧
      normalizeRow ψ q (L P)=N₀.map RatFunc.C+C l*(C (2/α)*S).map RatFunc.C+
        C (l^2/RatFunc.C α) := by
  let ι := m.comp c₀
  let ξ := m (y₀ 0)
  let y := m (y₀ 1)
  let cv := curve ι ξ y 0 s
  let L := doubleCurve ι ξ y
  let d := cv (discLead H)
  let a := cv (discQuad H)
  let b := cv (discLin H)
  let c := cv (discConst H)
  let ψ := algebraMap K[X] (RatFunc K)
  change cv (part H 0 2)≠0 → cv Q≠0 → cv (echo H P Q)≠0 → cv (part H 3 0)≠0 → _
  intro hE hq hJ hT
  have hd : d≠0 := by
    have h4 : (-4:K[X])≠0 := by
      rw [neg_ne_zero,show (4:K[X])=C (4:K) from (map_natCast C 4).symm]
      exact C_ne_zero.mpr (by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp Dp))
    simpa only [d,discLead,map_mul,map_neg,map_ofNat] using mul_ne_zero (mul_ne_zero h4 hE) hT
  obtain ⟨R,«Z»,hr,hr',hY,hZ⟩ :=
    cubic_chart_factor ι ξ y v s u w h hw he hqd hQ hpz hqz hvar hE hT hq hJ
  obtain ⟨hd₂,ha₄,hb₆,hc₈⟩ := cubic_widths (H:=H) ι ξ y s hw
  have hDR := cubic_second_root_width hd₂ ha₄ hb₆ hc₈ hr hr'
  have hQ₀ : (L Q).natDegree=0 :=
    Nat.eq_zero_of_le_zero ((doubleCurve_width ..).trans hqd.le)
  have hZ₂ : «Z».natDegree≤2 := by
    have hDRm : ((d*R).map C : (K[X])[X]).natDegree≤4 := natDegree_map_le.trans hDR
    rw [Polynomial.map_mul] at hDRm
    apply cubic_root_factor_width (d:=d.map C) (a:=a.map C) (R:=R.map C) (P:=L P) (Q:=L Q)
      (natDegree_map_le.trans hd₂) (natDegree_map_le.trans ha₄) hDRm
      ((doubleCurve_width ..).trans hp₂) hQ₀
    change «Z»^2=d.map C*L P*L Q+(a+2*d*R).map C*(L Q)^2 at hZ
    simpa only [←coe_mapRingHom,map_add,map_mul,map_ofNat] using hZ
  let q := (L Q).coeff 0
  have hq₀ : L Q=C q := eq_C_of_natDegree_eq_zero hQ₀
  have hq' : q≠0 := by
    intro hz
    have he := doubleCurve_label ι ξ y s Q
    change (L Q).map (evalRingHom s)=cv Q at he
    rw [hq₀,hz,map_zero,Polynomial.map_zero] at he
    exact hq he.symm
  obtain ⟨B,hB⟩ := cubic_log_pullback m hm s he hqd hqz hd hE hq hY hZ
  have heval (v : K) : (strandOfRows K (C q)).eval (RatFunc.C v)=RatFunc.C (q.eval v) := by
    rw [strandOfRows_eval]
    simp [onLabel,RatFunc.algebraMap_C]
  have hvar' := strand_var (P:=P) (Q:=Q) ι ξ y 0 v s u w hvar
  have hv : (strandOfRows K (L P)).eval (RatFunc.C (ι u))*(strandOfRows K (L Q)).eval (RatFunc.C (ι w))-
      (strandOfRows K (L P)).eval (RatFunc.C (ι w))*(strandOfRows K (L Q)).eval (RatFunc.C (ι u))≠0 := by
    simpa only [L,strandOfRows_curve] using hvar'
  rw [hq₀,heval,heval] at hv
  change «Z»^2=d.map C*L P*L Q+(a+2*d*R).map C*(L Q)^2 at hZ
  change logVelocity (d.map C) «Z»=B.map C*L Q at hB
  have hZ' := hZ
  rw [hq₀] at hZ' hB
  obtain ⟨z,w',hz,hw',hneq⟩ := cubic_sample_pair hq' hd hZ' ⟨ι u,ι w,hv⟩
  obtain ⟨D,S,N₀,α,l,hD,hα,hscale,hl,hParam,hN⟩ :=
    cubic_label_pencil hq' hd hd₂ hZ₂ hz hw' hZ' hB hneq
  exact ⟨R,«Z»,q,D,S,N₀,α,l,hd,hq₀,hq',hZ₂,hr,hr',hY,hZ,hD,hα,hscale,hl,hParam,hN⟩

end
section
open Polynomial
section
variable {K : Type} [Field K]
local notation "cc" => RatFunc.C (K:=K)
local notation "ip" => algebraMap K[X] (RatFunc K)
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000
theorem cubic_raw_fiber {q D S : K[X]} {«Z» : (K[X])[X]} {l : RatFunc K}
    (hq : q≠0) (hD : D≠0)
    (hz : normalizeRow ip q «Z»=(D.map cc)*(S.map cc+C l)) :
    ∃ J : K[X], «Z»=(D*S).map C*C q+(D.map C)*C J ∧ ip J=ip q*l := by
  have hq' := RatFunc.algebraMap_ne_zero hq
  have hnorm := normalize_num ip hq' «Z»
  have hmap : «Z».map ip=(D*S).map cc*C (ip q)+D.map cc*C (ip q*l) := by
    rw [←hnorm,hz,Polynomial.map_mul,map_mul]
    ring
  let n := D.natDegree
  let a := D.coeff n
  have ha : a≠0 := leadingCoeff_ne_zero.mpr hD
  let J := C a⁻¹ * («Z».coeff n - C ((D*S).coeff n)*q)
  have hc := congrArg (fun s : (RatFunc K)[X] => s.coeff n) hmap
  simp only [coeff_map,coeff_add,coeff_mul_C] at hc
  have hJ : ip J=ip q*l := by
    apply mul_left_cancel₀ ((map_ne_zero_iff cc (RatFunc.C (K:=K)).injective).mpr ha)
    simp only [J,map_mul,map_sub,RatFunc.algebraMap_C,map_inv₀]
    rw [←mul_assoc,mul_inv_cancel₀ ((map_ne_zero_iff cc (RatFunc.C (K:=K)).injective).mpr ha),one_mul]
    change _ = cc (D.coeff n)*_
    linear_combination hc
  have hι : (ip).comp (C : K →+* K[X])=cc := by ext x; exact RatFunc.algebraMap_C _
  refine ⟨J,map_injective ip (RatFunc.algebraMap_injective K) ?_,hJ⟩
  rw [hmap]
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,map_map,hι,hJ]

theorem cubic_specialize_fiber {q D S : K[X]} {«Z» : (K[X])[X]} {s : K} {l : RatFunc K}
    (hq : q≠0) (hD : D≠0) (hs : q.eval s≠0)
    (hz : normalizeRow ip q «Z»=(D.map cc)*(S.map cc+C l)) :
    ∃ a : K, normalizeRow (evalRingHom s) q «Z»=D*(S+C a) := by
  obtain ⟨J,hJ,-⟩ := cubic_raw_fiber hq hD hz
  let a := J.eval s/q.eval s
  have h : C (q.eval s)*C a=C (J.eval s) := by
    rw [←map_mul,mul_comm]
    exact congrArg C (div_mul_cancel₀ _ hs)
  have hi : (evalRingHom s).comp (C : K →+* K[X])=RingHom.id K := by ext x;simp
  have hn := normalize_num (evalRingHom s) hs «Z»
  conv at hn =>
    rhs
    rw [hJ]
    simp only [Polynomial.map_add,Polynomial.map_mul,map_C,map_map,hi,Polynomial.map_id]
  change C (q.eval s)*normalizeRow (evalRingHom s) q «Z» =
    D*S*C (q.eval s)+D*C (J.eval s) at hn
  refine ⟨a,mul_left_cancel₀ (C_ne_zero.mpr hs) ?_⟩
  rw [←h] at hn
  linear_combination hn

end
section
variable {K L : Type} [Field K] [Field L]
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
theorem factor_normalize (κ : K[X] →+* L) {q R : K[X]} {P «Z» «Y» : (K[X])[X]}
    (hq : κ q≠0) (hY : «Y»=(P-C q*R.map C)*«Z») :
    normalizeRow κ (q^2) «Y»=(normalizeRow κ q P-R.map (κ.comp C))*normalizeRow κ q «Z» := by
  have hP := normalize_num κ hq P
  have hZ := normalize_num κ hq «Z»
  have hN := normalize_num κ (by rw [map_pow];exact pow_ne_zero 2 hq) «Y»
  have hh := congrArg (mapRingHom κ) hY
  simp only [coe_mapRingHom,Polynomial.map_mul,Polynomial.map_sub,map_C,map_map] at hh
  rw [←hP,←hZ,←hN,map_pow,map_pow] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 (C_ne_zero.mpr hq))
  linear_combination hh

theorem normalization_conjugate (τ : K →+* K) {δ : K} {R d a N «Y» «Z» : K[X]}
    (hδ : δ≠0) (hR : R.map τ=R) (hd : d.map τ=C δ^2*d) (ha : a.map τ=C δ^2*a)
    (hY : «Y»=(N-R)*«Z») (hZ : «Z»^2=d*N+a) :
    let Z' := C δ⁻¹*«Z».map τ
    (C δ⁻¹*«Y».map τ=(N.map τ-R)*Z') ∧ Z'^2=d*N.map τ+a := by
  let Z' := C δ⁻¹*«Z».map τ
  have hC : C δ*Z'=«Z».map τ := by
    dsimp only [Z']
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hδ,map_one,one_mul]
  refine ⟨?_,?_⟩
  · rw [hY,Polynomial.map_mul,Polynomial.map_sub,hR]
    ring
  · have hh := congrArg (mapRingHom τ) hZ
    simp only [map_mul,map_add,map_pow,coe_mapRingHom,hd,ha] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 (C_ne_zero.mpr hδ))
    rw [←mul_pow,hC]
    linear_combination hh

theorem nonconstant_of_cross (ι : K →+* L) {D S T : K[X]}
    {N N' «Z» Z' d a : L[X]} {l x : L} {α : K}
    (hD : D≠0) (hα : α≠0) (hd : d=(C α*D^2).map ι)
    (hZ₀ : «Z»=D.map ι*(S.map ι+C l)) (hZ₁ : Z'=D.map ι*T.map ι)
    (hZ : «Z»^2=d*N+a) (hZ' : Z'^2=d*N'+a) (hS : S.natDegree=0 → T.natDegree=0)
    (hmeet : N.eval x=N'.eval x) (hne : N-N'≠0) : 0<S.natDegree := by
  by_contra! hz
  have hs : S.natDegree=0 := Nat.eq_zero_of_le_zero hz
  let u := ι (S.coeff 0)+l
  let v := ι (T.coeff 0)
  have hu : «Z»=D.map ι*C u := by
    dsimp only [u]
    rw [hZ₀,eq_C_of_natDegree_eq_zero hs,map_C,map_add,coeff_C_zero]
  have hv : Z'=D.map ι*C v := by
    dsimp only [v]
    rw [hZ₁,eq_C_of_natDegree_eq_zero (hS hs),map_C,coeff_C_zero]
  have hD' : D.map ι≠0 := (map_ne_zero_iff (mapRingHom ι) (map_injective _ ι.injective)).mpr hD
  have hα' : ι α≠0 := (map_ne_zero_iff ι ι.injective).mpr hα
  have h0 : C (ι α)*(N-N')=(C u)^2-(C v)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hD')
    rw [hu,hd,Polynomial.map_mul,Polynomial.map_pow,map_C] at hZ
    rw [hv,hd,Polynomial.map_mul,Polynomial.map_pow,map_C] at hZ'
    linear_combination hZ'-hZ
  have he : C (ι α)*(N-N')=C (u^2-v^2) := by
    simpa only [map_sub,map_pow] using h0
  have ht := congrArg (eval x) he
  simp only [eval_mul,eval_C,eval_sub,hmeet,sub_self,mul_zero] at ht
  rw [←ht,map_zero] at he
  exact hne ((mul_eq_zero.mp he).resolve_left (C_ne_zero.mpr hα'))

end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
theorem cubic_parameter_at (ι : K →+* L) {N N' «Y» Y' «Z» Z' d a R : L[X]}
    {D S T : K[X]} {x l : L}
    (hZ₀ : «Z»=(D.map ι)*(S.map ι+C l)) (hZ₁ : Z'=(D.map ι)*(T.map ι))
    (hZ : «Z»^2=d*N+a) (hZ' : Z'^2=d*N'+a)
    (hY : «Y»=(N-R)*«Z») (hY' : Y'=(N'-R)*Z')
    (hx : N.eval x=N'.eval x) (hu : («Y»+Y').eval x≠0) :
    l=((T-S).map ι).eval x := by
  have h₁ := congrArg (eval x) hZ
  have h₂ := congrArg (eval x) hZ'
  simp only [eval_pow,eval_add,eval_mul,hx] at h₁ h₂
  have hz : «Z».eval x=Z'.eval x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h₁.trans h₂.symm) with he|he
    · exact he
    exfalso
    apply hu
    rw [hY,hY',eval_add,eval_mul,eval_mul,eval_sub,eval_sub,hx,he]
    ring
  rw [hZ₀,hZ₁,eval_mul,eval_mul,eval_add,eval_C] at hz
  have hD : (D.map ι).eval x≠0 := by
    intro he
    apply hu
    simp only [hY,hY',hZ₀,hZ₁,eval_add,eval_mul,he,zero_mul,mul_zero,add_zero]
  have he := mul_left_cancel₀ hD hz
  rw [Polynomial.map_sub,eval_sub]
  exact eq_sub_of_add_eq' he

theorem linear_parameter_pair {a b U : K[X]} {l : RatFunc K}
    (hb : algebraMap K[X] (RatFunc K) b≠0) (hU : U.natDegree≤1)
    (h : l=(U.map RatFunc.C).eval (algebraMap K[X] (RatFunc K) a /
      algebraMap K[X] (RatFunc K) b)) :
    ∃ s ∈ Submodule.span K ({a,b}:Set K[X]),
      l*algebraMap K[X] (RatFunc K) b=algebraMap K[X] (RatFunc K) s := by
  let ψ := algebraMap K[X] (RatFunc K)
  let c := U.coeff 1
  let d := U.coeff 0
  refine ⟨c • a+d • b,Submodule.mem_span_pair.mpr ⟨c,d,rfl⟩,?_⟩
  have he : U=C c*«X»+C d := eq_X_add_C_of_natDegree_le_one hU
  rw [h,he,Polynomial.map_add,Polynomial.map_mul,map_C,map_X,map_C,eval_add,eval_mul,eval_C,eval_X,eval_C]
  simp only [smul_eq_C_mul,map_add,map_mul,RatFunc.algebraMap_C]
  have hx : ψ a / ψ b * ψ b=ψ a := div_mul_cancel₀ _ hb
  rw [add_mul,mul_assoc,hx]

end
end
end
end Aster71.Plane.QuadTaylor.Singular.Fine
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Vertical FormalFlow
section
variable {k K : Type} [Field k] [Field K]
local notation "cc" => RatFunc.C (K:=K)
local notation "ip" => algebraMap K[X] (RatFunc K)
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
variable {m : Form k →+* K} {i : Fin 4} {F L : (Form k)[X]} {P Q : Form k}
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
private theorem Landing.pow' {s : K} {z : RatFunc K} {u : K}
    (h : Landing s z u) (n : ℕ) : Landing s (z^n) (u^n) := by
  induction n with
  | zero => simpa only [pow_zero,map_one] using Landing.const s (1:K)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Landing.retrace_eval {x : RatFunc K} {u : K}
    (hx : Landing (m (y₀ i)) x u) (F : (Form k)[X]) :
    Landing (m (y₀ i)) ((F.map (retrace m i)).eval x) ((F.map m).eval u) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.map_add,eval_add] using hp.add hq
  | monomial n a =>
    have he : Landing (m (y₀ i)) ((retrace m i) a) (m a) := by
      simpa only [retrace,RingHom.comp_apply,row_eval] using
        Landing.poly (m (y₀ i)) (row m i a)
    simpa only [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,
      eval_mul,eval_pow,eval_C,eval_X] using he.mul (hx.pow' n)

theorem cubic_row_flight [Infinite k] (hm : Function.Injective m) (hi : i=2 ∨ i=3)
    (hpr : Irreducible L) (hL : L.natDegree=1) (hw : three_space m i P Q)
    (hb : retrace m i (pair L).2≠0) {q D₀ A₀ D S T : K[X]} {b : K} {l : RatFunc K}
    (hq : q≠0)
    (hQ : doubleCurve (m.comp c₀) (m (y₀ 0)) (m (y₀ 1)) Q=C q)
    (hN : normalizeRow ip q (doubleCurve (m.comp c₀) (m (y₀ 0)) (m (y₀ 1)) P)=
      D₀.map cc+C l*A₀.map cc+C (cc b*l^2))
    (hA : 0<A₀.natDegree) (hb' : b≠0) (hl : ¬IsAlgebraic K l)
    {N N' «Y» Y' «Z» Z' d a R : (RatFunc K)[X]}
    (hZ₀ : «Z»=D.map cc*(S.map cc+C l)) (hZ₁ : Z'=D.map cc*T.map cc)
    (hZ : «Z»^2=d*N+a) (hZ' : Z'^2=d*N'+a)
    (hY : «Y»=(N-R)*«Z») (hY' : Y'=(N'-R)*Z')
    (hT : (T-S).natDegree≤1)
    (hx : N.eval (rootAt m i L)=N'.eval (rootAt m i L))
    (hu : («Y»+Y').eval (rootAt m i L)≠0) :
    RowStable m i (pair L).1 (pair L).2 := by
  let r := row m i (pair L).2
  have hr : ip r≠0 := hb
  have hparam := cubic_parameter_at cc hZ₀ hZ₁ hZ hZ' hY hY' hx hu
  obtain ⟨s,hs,hrel⟩ := linear_parameter_pair (a:=row m i (pair L).1) hr hT hparam
  obtain ⟨hR,hP⟩ := normalized_quadratic_rows hi hq hQ hN
  exact row_square_polynomial hm hi hpr hL hw hR hA hb' hP hl hr hrel
    (Submodule.subset_span (by simp [r])) hs

end
section
open MvPolynomial (degreeOf eval₂Hom weightedTotalDegree pderiv)
variable {k K : Type} [Field k] [Field K] [Infinite k] [Infinite K]
  [CharP k 2130706433] [CharP K 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "ip" => algebraMap (Polynomial K) (RatFunc K)
local notation "cc" => RatFunc.C (K:=K)
set_option maxHeartbeats 3600000
set_option maxRecDepth 22000
private theorem independent_axis (m : Form k →+* K) (hm : Function.Injective m) {i j : Fin 4}
    (hi : (i=2 ∧ j=3) ∨ (i=3 ∧ j=2)) {A : Form k} (hA : A≠0) :
    eval₂Hom (m.comp c₀) ![m (y₀ 0),m (y₀ 1),m (y₀ j),m (y₀ i)] A≠0 := by
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact independent m hm hA
  have he : eval₂Hom (m.comp c₀) ![m (y₀ 0),m (y₀ 1),m (y₀ 2),m (y₀ 3)]=m := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    intro i
    rw [MvPolynomial.eval₂Hom_X']
    fin_cases i <;> rfl
  rw [he]
  exact (map_ne_zero_iff m hm).mpr hA

theorem cubic_directional (m : Form k →+* K) (hm : Function.Injective m)
    {i j : Fin 4} (hij : (i=2 ∧ j=3) ∨ (i=3 ∧ j=2))
    (σ : k →+* k) (τ : K →+* K)
    (hτ : ∀ a, τ (m (c₀ a))=m (c₀ (σ a)))
    (hξ : τ (m (y₀ 0))=m (y₀ 0)) (hy : τ (m (y₀ 1))=m (y₀ 1))
    (ht : τ (m (y₀ i))=m (y₀ j))
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hE : part H 0 2≠0) (hT : part H 3 0≠0)
    (hQ : Q≠0) (hqd : degreeOf 2 Q=0) (hp₂ : degreeOf 2 P≤2)
    (hpz : degreeOf 3 P≤359) (hqz : degreeOf 3 Q≤359)
    (hVar : ∃ u w : k, Label.fixed u P*Label.fixed w Q-Label.fixed w P*Label.fixed u Q≠0)
    (hspace : three_space m i P Q)
    {J : (Form k)[X]} (hJ : Irreducible J) (hJ₁ : J.natDegree=1)
    {x : K} (hn : m (pair J).2≠0) (hx : m (pair J).1=m (pair J).2*x) :
    let P' := MvPolynomial.map σ P
    let Q' := MvPolynomial.map σ Q
    let F := pack i P*pack j Q'-pack j P'*pack i Q
    let G := pack i (echo H P Q)*(pack j Q')^2 + pack j (echo H P' Q')*(pack i Q)^2
    F≠0 → J∣F → (G.map m).eval x≠0 → RowStable m i (pair J).1 (pair J).2 := by
  let ι := m.comp c₀
  let ξ := m (y₀ 0)
  let y := m (y₀ 1)
  let s := m (y₀ i)
  let t := m (y₀ j)
  let cv := curve ι ξ y 0 s
  let cv' := curve ι ξ y 0 t
  let L := doubleCurve ι ξ y
  let P' := MvPolynomial.map σ P
  let Q' := MvPolynomial.map σ Q
  let F := pack i P*pack j Q'-pack j P'*pack i Q
  let G := pack i (echo H P Q)*(pack j Q')^2+pack j (echo H P' Q')*(pack i Q)^2
  change F≠0 → J∣F → (G.map m).eval x≠0 → _
  intro hF hdiv hG
  have hi : i=2 ∨ i=3 := hij.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hj : j≠i := by rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨δ,hδ₀,hδ⟩ := associated_parts σ ha
  let η := ι δ
  have hη : η≠0 := (map_ne_zero_iff ι ι.injective).mpr hδ₀
  have hcv (A : Form k) (hn : A≠0) : cv A≠0 := by
    intro hz
    apply independent_axis m hm hij hn
    have h₀ : (cv A).eval t=0 := by rw [hz,eval_zero]
    change (curve ι ξ y 0 s A).eval t=0 at h₀
    simpa only [curve_eval,add_zero] using h₀
  have hEn := hcv _ hE
  have hTn := hcv _ hT
  have hqn := hcv _ hQ
  have hjn : echo H P Q≠0 := by
    intro hz
    have hJ' := echo_conjugate (H:=H) (P:=P) (Q:=Q) σ δ hδ
    rw [hz,map_zero,eq_comm,mul_eq_zero] at hJ'
    have hJ' := hJ'.resolve_left (MvPolynomial.C_ne_zero.mpr hδ₀)
    apply hG
    simp only [G,P',Q',hz,hJ',map_zero,zero_mul,zero_add,Polynomial.map_zero,eval_zero]
  obtain ⟨u,w,hW⟩ := hVar
  obtain ⟨R,«Z»,q,D,S,N₀,α,l,hd,hqC,hq,hZ₂,hr,hr',hY,hZ,hD,hα,hscale,hl,hZline,hNline⟩ :=
    cubic_chart_atlas m hm t s u w h hw he hqd hQ hp₂ hpz hqz (independent_axis m hm hij hW)
      hEn hqn (hcv _ hjn) hTn
  let d := cv (discLead H)
  let a := cv (discQuad H)
  let b := cv (discLin H)
  let c := cv (discConst H)
  let E := cv (part H 0 2)
  let A := cv (part H 1 1)
  let U := a+2*d*R
  change L Q=C q at hqC
  change d≠0 at hd
  change d=C α*D^2 at hscale
  have hq_s : q.eval s≠0 := by
    intro hz
    have h₀ := doubleCurve_label ι ξ y s Q
    change (L Q).map (evalRingHom s)=cv Q at h₀
    rw [hqC,map_C] at h₀
    change C (q.eval s)=cv Q at h₀
    rw [hz,map_zero] at h₀
    exact hqn h₀.symm
  let κ := evalRingHom s
  let q₀ := q.eval s
  let N_s := normalizeRow κ q (L P)
  let Y_s := normalizeRow κ (q^2) (L (echo H P Q))
  let Z_s := normalizeRow κ q «Z»
  let N_r := N_s.map τ
  let Y_r := C η⁻¹*Y_s.map τ
  let Z_r := C η⁻¹*Z_s.map τ
  let N_g := normalizeRow ip q (L P)
  let Y_g := normalizeRow ip (q^2) (L (echo H P Q))
  let Z_g := normalizeRow ip q «Z»
  have hId : κ.comp (C : K →+* K[X])=RingHom.id K := by ext z;simp [κ]
  have hIp : (ip).comp (C : K →+* K[X])=cc := by ext z;exact RatFunc.algebraMap_C _
  have hz' : «Z»^2=d.map C*L P*C q+U.map C*(C q)^2 := by
    change «Z»^2=d.map C*L P*L Q+U.map C*(L Q)^2 at hZ
    simpa only [hqC] using hZ
  have hy' : L (echo H P Q)=(L P-C q*R.map C)*«Z» := by
    change L (echo H P Q)=(L P-L Q*R.map C)*«Z» at hY
    simpa only [hqC] using hY
  have hZ_s : Z_s^2=d*N_s+U := by simpa only [hId,Polynomial.map_id] using square_normalize κ hq_s hz'
  have hY_s : Y_s=(N_s-R)*Z_s := by simpa only [hId,Polynomial.map_id] using factor_normalize κ hq_s hy'
  have hZ_g : Z_g^2=d.map cc*N_g+U.map cc := by
    simpa only [hIp] using square_normalize ip (RatFunc.algebraMap_ne_zero hq) hz'
  have hY_g : Y_g=(N_g-R.map cc)*Z_g := by
    simpa only [hIp] using factor_normalize ip (RatFunc.algebraMap_ne_zero hq) hy'
  obtain ⟨hds,has,hbs,hcs⟩ := curve_disc_conjugate ι ξ y s σ τ δ hτ hξ hy hδ
  have hRs := cubic_double_stable τ hη hd hds has hbs hcs hr hr'
  have hUs : U.map τ=C η^2*U := by
    change (mapRingHom τ) (a+2*d*R)=C η^2*(a+2*d*R)
    change d.map τ=C η^2*d at hds
    change a.map τ=C η^2*a at has
    simp only [map_add,map_mul,map_ofNat,coe_mapRingHom,hds,has,hRs]
    ring
  obtain ⟨hY_r,hZ_r⟩ := normalization_conjugate τ hη hRs hds hUs hY_s hZ_s
  change Y_r=(N_r-R)*Z_r at hY_r
  change Z_r^2=d*N_r+U at hZ_r
  obtain ⟨u₀,hZ₀⟩ := cubic_specialize_fiber hq hD hq_s hZline
  change Z_s=D*(S+C u₀) at hZ₀
  have ha₂ : A.natDegree≤2 :=
    (curve_width ..).trans (term_width hw (by decide : 7≤2+2*1+3*1))
  have hAs := curve_piece_conjugate ι ξ y s σ τ δ hτ hξ hy hδ 1 1
  obtain ⟨hd₂,ha₄,hb₆,hc₈⟩ := cubic_widths (H:=H) ι ξ y s hw
  have hn₂ : N_s.natDegree≤2 := (normalizeRow_width ..).trans ((doubleCurve_width ..).trans hp₂)
  have hz₂ : Z_s.natDegree≤2 := (normalizeRow_width ..).trans hZ₂
  have hsmall (hD₀ : D.natDegree=0) : (a-A^2).natDegree≤3 := by
    have hdz : d.natDegree=0 := by rw [hscale,natDegree_mul (C_ne_zero.mpr hα) (pow_ne_zero 2 hD),natDegree_C,natDegree_pow,hD₀]
    have hde : d=((-4:K[X])*E)*cv (part H 3 0) := by simp only [d,E,discLead,map_mul,map_neg,map_ofNat]
    have h4e := left_ne_zero_of_mul (hde ▸ hd)
    have h4 := left_ne_zero_of_mul h4e
    rw [hde,natDegree_mul h4e hTn,natDegree_mul h4 hEn,natDegree_neg,natDegree_ofNat] at hdz
    have hE₀ : E.natDegree=0 := by
      simp only [zero_add] at hdz
      exact (Nat.add_eq_zero_iff.mp hdz).1
    have hE4 : ((4:K[X])*E).natDegree=0 :=
      Nat.eq_zero_of_le_zero ((natDegree_mul_le ..).trans (by rw [natDegree_ofNat,hE₀]))
    have ha3 : (cv (part H 2 0)).natDegree≤3 :=
      (curve_width ..).trans (term_width hw (by decide : 7≤3+2*2+3*0))
    have hEq : a-A^2= -(4*E*cv (part H 2 0)) := by
      simp only [a,A,E,discQuad,map_mul,map_sub,map_pow,map_ofNat]
      ring
    rw [hEq,natDegree_neg]
    exact (natDegree_mul_le ..).trans (by rw [hE4,zero_add]; exact ha3)
  have hZ_s' : Z_s^2=d*N_s+a+2*d*R := by
    simpa only [U,add_assoc] using hZ_s
  obtain ⟨T,hT₀,hTS,hTc⟩ :=
    cubic_fiber_conjugate (d:=d) (a:=a) (b:=b) (f:=c) (A:=A) τ hα hη hD hscale
      hd₂ hds hZ₀ hz₂ ha₄ hb₆ hc₈ hn₂ ha₂ hsmall hAs hr hr' hZ_s'
  have ht' : τ s=t := ht
  have hQs : cv Q=C q₀ := by
    have hh := doubleCurve_label ι ξ y s Q
    change (L Q).map κ=cv Q at hh
    rw [hqC,map_C] at hh
    exact hh.symm
  have hQr : cv' Q'=C (τ q₀) := by
    change curve ι ξ y 0 t (MvPolynomial.map σ Q)=_
    rw [←ht',←curve_conjugate ι ξ y s σ τ hτ hξ hy Q]
    change (cv Q).map τ=_
    rw [hQs,map_C]
  have hPs : C q₀*N_s=cv P := by
    exact (normalize_num κ hq_s (L P)).trans (doubleCurve_label ι ξ y s P)
  have hPr : C (τ q₀)*N_r=cv' P' := by
    dsimp only [N_r]
    rw [←map_C,←Polynomial.map_mul,hPs,curve_conjugate ι ξ y s σ τ hτ hξ hy,ht']
  have hYs : C q₀^2*Y_s=cv (echo H P Q) := by
    have hk : κ (q^2)≠0 := by rw [map_pow];exact pow_ne_zero 2 hq_s
    have hh := normalize_num κ hk (L (echo H P Q))
    rw [map_pow,map_pow] at hh
    exact hh.trans (doubleCurve_label ι ξ y s _)
  have hYr : C (τ q₀)^2*Y_r=cv' (echo H P' Q') := by
    have hh := curve_conjugate ι ξ y s σ τ hτ hξ hy (echo H P Q)
    rw [echo_conjugate σ δ hδ,map_mul,ht',←hYs,Polynomial.map_mul,Polynomial.map_pow,map_C] at hh
    have hconst : cv' (c₀ δ)=C η := by simp [cv',curve,η]
    rw [hconst] at hh
    dsimp only [Y_r]
    rw [show C (τ q₀)^2*(C η⁻¹*Y_s.map τ)=C η⁻¹*(C (τ q₀)^2*Y_s.map τ) by ring,
      hh,←mul_assoc,←map_mul,inv_mul_cancel₀ hη,map_one,one_mul]
  have hPg : C (ip q)*N_g = generic ι ξ y P :=
    (normalize_num ip (RatFunc.algebraMap_ne_zero hq) (L P)).trans (generic_doubleCurve ι ξ y P).symm
  have hQg : generic ι ξ y Q = C (ip q) := by rw [generic_doubleCurve];change (L Q).map ip=_;rw [hqC,map_C]
  have hYg : C (ip q)^2*Y_g=generic ι ξ y (echo H P Q) := by
    have hk : (ip) (q^2)≠0 := by rw [map_pow];exact pow_ne_zero 2 (RatFunc.algebraMap_ne_zero hq)
    have hh := normalize_num ip hk (L (echo H P Q))
    rw [map_pow,map_pow] at hh
    exact hh.trans (generic_doubleCurve ι ξ y _).symm
  let B := ip q * cc (τ q₀)
  have hB : B≠0 := mul_ne_zero (RatFunc.algebraMap_ne_zero hq)
    ((map_ne_zero_iff cc (RatFunc.C (K:=K)).injective).mpr ((map_ne_zero_iff τ τ.injective).mpr hq_s))
  have hFmap : F.map (retrace m i)=C B*(N_g-N_r.map cc) := by
    simp only [F,Polynomial.map_sub,Polynomial.map_mul,retrace_here m i hi,retrace_there m i j hi hj]
    change generic ι ξ y P*(cv' Q').map cc-(cv' P').map cc*generic ι ξ y Q=_
    rw [hQg,←hPg,hQr,←hPr]
    simp only [Polynomial.map_mul,map_C,B,map_mul]
    ring
  have hGmap : G.map (retrace m i)=C B^2*(Y_g+Y_r.map cc) := by
    simp only [G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,retrace_here m i hi,retrace_there m i j hi hj]
    change generic ι ξ y (echo H P Q)*((cv' Q').map cc)^2+
      ((cv' (echo H P' Q')).map cc)*(generic ι ξ y Q)^2=_
    rw [hQg,←hYg,hQr,←hYr]
    simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,B,map_mul]
    ring
  obtain ⟨hx',hn'⟩ := follow hn hx i
  let «X» := rootAt m i J
  have hF₀ : (F.map (retrace m i)).eval «X»=0 := by
    obtain ⟨U,hU⟩ := hdiv
    rw [hU,Polynomial.map_mul,eval_mul,rootAt_eval hJ₁ hn',zero_mul]
  have hX : N_g.eval «X»=(N_r.map cc).eval «X» := by
    rw [hFmap,eval_mul,eval_C,eval_sub] at hF₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp hF₀).resolve_left hB)
  have hG' : (Y_g+Y_r.map cc).eval «X»≠0 := by
    have hh := (hx'.retrace_eval G).nz hG
    intro hz
    apply hh
    change (G.map (retrace m i)).eval «X»=0
    rw [hGmap,eval_mul,hz,mul_zero]
  have hm' : Function.Injective (retrace m i) := (RatFunc.algebraMap_injective K).comp (by
    intro a b hh
    apply hm
    rw [←row_eval m i a,←row_eval m i b,hh])
  have hF' : N_g-N_r.map cc≠0 := by
    intro hz
    apply (map_ne_zero_iff (mapRingHom (retrace m i)) (map_injective _ hm')).mpr hF
    change F.map (retrace m i)=0
    rw [hFmap,hz,mul_zero]
  have hZr : (Z_r.map cc)^2=d.map cc*N_r.map cc+U.map cc := by
    simpa only [map_pow,map_mul,map_add,coe_mapRingHom] using congrArg (mapRingHom cc) hZ_r
  have hYr' : Y_r.map cc=(N_r.map cc-R.map cc)*(Z_r.map cc) := by
    simpa only [map_sub,map_mul,coe_mapRingHom] using congrArg (mapRingHom cc) hY_r
  have hZTr : Z_r.map cc=D.map cc*T.map cc := by
    rw [show Z_r=D*T from hT₀,Polynomial.map_mul]
  have hscale' : d.map cc=(C α*D^2).map cc := congrArg (mapRingHom cc) hscale
  have hS₀ := nonconstant_of_cross cc hD hα hscale' hZline hZTr hZ_g hZr hTc hX hF'
  let A₀ := C (2/α)*S
  let b₀ := α⁻¹
  have ha₀ : 0<A₀.natDegree := by
    have hSn : S≠0 := fun e => hS₀.not_ge (by rw [e,natDegree_zero])
    have h₂ : (2:K)≠0 := by simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp Dp)
    dsimp only [A₀]
    rw [natDegree_mul (C_ne_zero.mpr (div_ne_zero h₂ hα)) hSn,natDegree_C,zero_add]
    exact hS₀
  have hN' : N_g=N₀.map cc+C l*A₀.map cc+C (cc b₀*l^2) := by
    change normalizeRow ip q (L P)=_
    rw [hNline]
    simp only [A₀,b₀,div_eq_mul_inv,map_inv₀]
    rw [mul_comm (l^2)]
  exact cubic_row_flight hm hi hJ hJ₁ hspace hn' hq hqC hN' ha₀ (inv_ne_zero hα) hl
    hZline hZTr hZ_g hZr hY_g hYr' hTS hX hG'

end
section
open MvPolynomial (degreeOf weightedTotalDegree pderiv)
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
  {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1600000
set_option maxRecDepth 17000
private theorem fixed_map (σ : k →+* k) (z : k) (F : Form k) :
    Label.fixed (σ z) (MvPolynomial.map σ F)=MvPolynomial.map σ (Label.fixed z F) := by
  suffices (Label.fixed (σ z)).comp (MvPolynomial.map σ)=
      (MvPolynomial.map σ).comp (Label.fixed z) from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [Label.fixed]
  intro i
  fin_cases i <;> simp [Label.fixed]

/-- A cubic discriminant with vanishing squared-slope mixed term gives a
carrier whose coefficients both have two-dimensional label row spaces. -/
theorem cubic_balance (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (he : part H 2 1=0) (hE : part H 0 2≠0) (hT : part H 3 0≠0)
    (hQ : Q≠0) (hqd : degreeOf 2 Q=0) (hp₂ : degreeOf 2 P≤2)
    (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (hpz : degreeOf 3 P≤359) (hqz : degreeOf 3 Q≤359)
    (hprep : Aster71.Plane.Quad.Dense.Prepared P Q) (hcomp : Quad.Compressed P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433=z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    {T : Type} [CommRing T] [IsDomain T] {φ : Form k →+* T} {u : T}
    (hn : (physicalF σ P Q).map φ≠0) (hf : ((physicalF σ P Q).map φ).eval u=0)
    (hg : ((physicalG σ P Q H).map φ).eval u≠0) :
    ∃ L, Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧ StablePair (pair L).1 (pair L).2 := by
  obtain ⟨L,c⟩ := (cubic_one_cut h hw he hE hT hQ hqd hp₂ hpz hqz hprep σ ha).light hn hf hg
  have hF : physicalF σ P Q≠0 := fun hz => hn (by rw [hz,Polynomial.map_zero])
  have hG : ¬L ∣ physicalG σ P Q H := by
    rintro ⟨R,hR⟩
    exact hg (by rw [hR,Polynomial.map_mul,eval_mul,c.test φ u hn hf hg,zero_mul])
  let E := FractionRing (Form k)
  let m := algebraMap (Form k) E
  have hm : Function.Injective m := IsFractionRing.injective ..
  have hEm : Function.Injective (m.comp c₀) := hm.comp (MvPolynomial.C_injective _ _)
  letI : Infinite E := Infinite.of_injective (m.comp c₀) hEm
  letI : CharP E 2130706433 := charP_of_injective_ringHom hEm _
  obtain ⟨x,_,_,hGx,hd,hx⟩ := c.witness (E:=E) hF hG
  obtain ⟨τ,hτ,hξ,hy,ht,_⟩ := frac_twist (E:=E) σ
  have hvar := Label.variation hprep
  have h₂ : RowStable m 2 (pair L).1 (pair L).2 :=
    cubic_directional m hm (i:=2) (j:=3) (.inl ⟨rfl,rfl⟩) σ τ hτ hξ hy ht ha
      h hw he hE hT hQ hqd hp₂ hpz hqz hvar (loom_space hcomp m 2 (.inl rfl))
      c.prime c.linear hd hx hF c.sliced hGx
  let e := RingEquiv.ofBijective σ
    (show Function.Bijective σ from ⟨σ.injective,fun z => ⟨z^2130706433,by rw [map_pow,hσ]⟩⟩)
  let κ := e.symm.toRingHom
  have hκ (z : k) : κ (σ z)=z := e.symm_apply_apply z
  have hback (R : Form k) : MvPolynomial.map κ (MvPolynomial.map σ R)=R := by
    suffices (MvPolynomial.map (σ:=Fin 4) κ).comp (MvPolynomial.map σ)=RingHom.id _ from
      DFunLike.congr_fun this R
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hκ]
    intro i
    simp
  have hvar' : ∃ u w : k,
      Label.fixed u (MvPolynomial.map σ P)*Label.fixed w (MvPolynomial.map σ Q)-
        Label.fixed w (MvPolynomial.map σ P)*Label.fixed u (MvPolynomial.map σ Q)≠0 := by
    obtain ⟨v,w,hvw⟩ := hvar
    refine ⟨σ v,σ w,?_⟩
    simpa only [fixed_map,map_mul,map_sub] using
      (map_ne_zero_iff (MvPolynomial.map σ) (MvPolynomial.map_injective σ σ.injective)).mpr hvw
  have hF' : pack 3 (MvPolynomial.map σ P)*pack 2 (MvPolynomial.map κ (MvPolynomial.map σ Q))-
      pack 2 (MvPolynomial.map κ (MvPolynomial.map σ P))*pack 3 (MvPolynomial.map σ Q)=
        -physicalF σ P Q := by
    rw [hback,hback,physicalF,offset,neg_sub]
  have hG' : pack 3 (echo H (MvPolynomial.map σ P) (MvPolynomial.map σ Q))*
      (pack 2 (MvPolynomial.map κ (MvPolynomial.map σ Q)))^2+
      pack 2 (echo H (MvPolynomial.map κ (MvPolynomial.map σ P))
        (MvPolynomial.map κ (MvPolynomial.map σ Q)))*(pack 3 (MvPolynomial.map σ Q))^2=
        physicalG σ P Q H := by
    simp only [hback,physicalG,twin,add_comm]
  obtain ⟨υ,hυ,hξ',hy',_,hs⟩ := frac_twist (E:=E) κ
  have h₃ : RowStable m 3 (pair L).1 (pair L).2 := by
    apply cubic_directional m hm (i:=3) (j:=2) (.inr ⟨rfl,rfl⟩) κ υ hυ hξ' hy' hs
      (reverse_associated σ κ hκ ha) (h.stable σ κ hκ ha) hw he hE hT
      ((map_ne_zero_iff (MvPolynomial.map σ) (MvPolynomial.map_injective σ σ.injective)).mpr hQ)
      (by rw [mapped_width,hqd]) ((mapped_width σ 2 P).le.trans hp₂)
      ((mapped_width σ 3 P).le.trans hpz) ((mapped_width σ 3 Q).le.trans hqz)
      hvar' (loom_space_map hcomp σ hσ m 3 (.inr rfl)) c.prime c.linear hd hx
    · rwa [hF',neg_ne_zero]
    · obtain ⟨R,hR⟩ := c.sliced
      refine ⟨-R,?_⟩
      rw [hF',hR]
      ring
    · rwa [hG']
  obtain ⟨h₁,h₄⟩ := raw_dimensions σ hPy hQy hpz hqz c hF
  exact ⟨L,c,two_axes_full hm h₁ h₄ h₂ h₃⟩

/-- The cubic case supplies both the surviving regular labels and the common
certificate required by the two-axis payment theorem. -/
theorem cubic_stable_carrier (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hzero : part H 2 1=0) (hT : part H 3 0≠0)
    (hp : degreeOf 2 P<2130706433) (hq : degreeOf 2 Q=0) (hQ : Q≠0)
    (hPy : degreeOf 1 P≤85) (hQy : degreeOf 1 Q≤85)
    (hPz : degreeOf 3 P≤359) (hQz : degreeOf 3 Q≤359)
    (hprep : Aster71.Plane.Quad.Dense.Prepared P Q) (hcomp : Quad.Compressed P Q)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433=z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (Λ : Finset k) (g : k → Polynomial k) (hl : 66000000000000<Λ.card)
    (hg : Set.InjOn g ↑Λ) (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (he : ∀ z∈Λ, sample z (g z) Q * (g z).derivative.derivative = sample z (g z) P)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H)≠0) :
    ∃ Γ ⊆ Λ, Λ.card ≤ Γ.card+66000000000000 ∧
      ∃ L, Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧ StablePair (pair L).1 (pair L).2 ∧
        ∀ z∈Γ, Solves (g z) z (σ z) (pair L) := by
  by_cases hP₂ : degreeOf 2 P≤2
  · obtain ⟨Γ,hΓ,hc,hpts⟩ :=
      shallow_regular h hw hP₂ hq hQ hPy hQy hPz hQz hprep σ hσ ha Λ g hg hfix he hn
    obtain ⟨w,hw'⟩ := Finset.card_pos.mp (show 0<Γ.card by omega)
    obtain ⟨_,hwF,hwC,hwG,_⟩ := hpts w hw'
    obtain ⟨L,hL,hS⟩ := cubic_balance h hw hzero (part_ne hw hH) hT hQ hq hP₂
      hPy hQy hPz hQz hprep hcomp σ hσ ha hwF hwC hwG
    refine ⟨Γ,hΓ,hc,L,hL,hS,?_⟩
    intro z hz
    obtain ⟨_,hzF,hzC,hzG,_⟩ := hpts z hz
    let ι := algebraMap (Polynomial k) (RatFunc k)
    let φ := ι.comp (run (g z) z (σ z))
    obtain ⟨hN,hV⟩ := hL.screen φ (ι (g z).derivative) hzF hzC hzG
    constructor
    · intro hzero'
      apply hN
      rw [RingHom.comp_apply,hzero',map_zero]
    · apply RatFunc.algebraMap_injective k
      rw [map_mul]
      exact hV
  have hlow := FormalFlow.cubic_elimination h hw hH hzero (by omega) hp hq hQ
    hPy hQy hPz hQz hprep σ hσ ha Λ g hg hfix he hn
  exact (hl.not_ge hlow).elim

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Swell
open Finset Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open Plane.QuadTaylor Plane.QuadTaylor.FormalFlow Plane.QuadTaylor.Singular.Fine
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
open scoped Classical
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
  {fam : Family} {ρ : K →+* k} {D : Polynomial k} {S : Axis k}
  {Λ : Finset k} {g : k → Polynomial k} {P Q : Plane.QuadTaylor.Form k}
  {H : MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
private theorem pack_quadratic (hP : degreeOf 2 P≤2) : (Plane.QuadTaylor.Singular.Fine.pack 2 P).coeff 3=0 := by
  let E := FractionRing (Plane.QuadTaylor.Form k)
  let m := algebraMap (Plane.QuadTaylor.Form k) E
  have hm : Function.Injective m := IsFractionRing.injective ..
  have hd : ((Plane.QuadTaylor.Singular.Fine.pack 2 P).map m).natDegree≤2 := by
    rw [Arrow.generic_curve]
    exact (Plane.QuadTaylor.Singular.Vertical.curve_width ..).trans hP
  rw [Polynomial.natDegree_map_eq_of_injective hm] at hd
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt Dp)

/-- A first-order cut and stable common carrier at a regular physical witness. -/
def ConicCarrier (σ : k →+* k) (P Q : Plane.QuadTaylor.Form k)
    (H : MvPolynomial (Fin 4) (Polynomial k)) : Prop :=
  ∀ {φ : Plane.QuadTaylor.Form k →+* RatFunc k} {x : RatFunc k},
    (physicalF σ P Q).map φ≠0 → ((physicalF σ P Q).map φ).eval x=0 →
      ((physicalG σ P Q H).map φ).eval x≠0 →
      Arrow.OneCut σ (physicalF σ P Q) (physicalG σ P Q H) ∧
        ∃ L, Arrow.Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧
          Arrow.StablePair (Arrow.pair L).1 (Arrow.pair L).2

theorem FamilyFlow.conic_at_weight_seven (hf : FamilyFlow ρ fam D S Λ g P Q)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H=7)
    (hH : degreeOf 3 H=2) (hprime : Prime H) (hzero : part H 2 1=0)
    (hq : degreeOf 2 Q=0)
    (σ : k →+* k) (hσ : ∀ z, σ z ^ 2130706433=z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hc : part H 3 0=0) (hP₂ : degreeOf 2 P≤2) : ConicCarrier σ P Q H := by
  intro φ x hF hx hG
  obtain ⟨hPy,_,hPz⟩ := hf.pair.2.1 P (by simp)
  obtain ⟨hQy,_,hQz⟩ := hf.pair.2.1 Q (by simp)
  exact ⟨Shore.full_cut h hw hH hprime hzero hc hf.pair.1 hq hP₂ hf.prepared
    (hPz.trans_lt Dp) (hQz.trans_lt Dp) σ hσ ha,
    Shore.balance h hw hH hprime hzero hc hP₂ hq hf.pair.1 hPy hQy hPz hQz
      hf.prepared hf.compressed σ hσ ha hF hx hG⟩

theorem FamilyFlow.inactive_degree (hf : FamilyFlow ρ fam D S Λ g P Q)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hzero : part H 2 1=0) (hq : degreeOf 2 Q=0)
    (σ : k →+* k) (hσ : ∀ z, σ z ^ 2130706433=z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H)≠0) : degreeOf 2 P≤2 := by
  by_contra! hp
  obtain ⟨hPy,hPv,hPz⟩ := hf.pair.2.1 P (by simp)
  obtain ⟨hQy,_,hQz⟩ := hf.pair.2.1 Q (by simp)
  have hlow := cubic_elimination h hw hH hzero (by omega) (hPv.trans_lt Dp) hq
    hf.pair.1 hPy hQy hPz hQz hf.prepared σ hσ ha Λ g hf.injective hfix hf.eq hn
  have hm := hf.many
  omega

/-- A common stable first-order relation and separated denominator in the absence of the mixed term. -/
theorem FamilyFlow.inactive_line_with_conic (hf : FamilyFlow ρ fam D S Λ g P Q)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hH : degreeOf 3 H=2) (hzero : part H 2 1=0)
    (hq : degreeOf 2 Q=0)
    (σ : k →+* k) (hσ : ∀ z, σ z ^ 2130706433=z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H)≠0)
    (hconic : part H 3 0=0 → degreeOf 2 P≤2 → ConicCarrier σ P Q H) :
    ∃ Γ ⊆ Λ, Λ.card ≤ Γ.card+66000000000000 ∧
      Arrow.OneCut σ (physicalF σ P Q) (physicalG σ P Q H) ∧
      (∃ z∈Γ,
        let ι := algebraMap (Polynomial k) (RatFunc k)
        let φ := ι.comp (Plane.QuadTaylor.Singular.Fine.run (g z) z (σ z))
        let x := ι (g z).derivative
        (physicalF σ P Q).map φ≠0 ∧ ((physicalF σ P Q).map φ).eval x=0 ∧
          ((physicalG σ P Q H).map φ).eval x≠0) ∧
      ∃ L : Polynomial (Plane.QuadTaylor.Form k),
        Arrow.Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧
        Arrow.StablePair (Arrow.pair L).1 (Arrow.pair L).2 ∧
        Arrow.Separated (Arrow.pair L).2 ∧
        ∀ z∈Γ, Solves (g z) z (σ z) (Arrow.pair L) := by
  obtain ⟨hPy,_,hPz⟩ := hf.pair.2.1 P (by simp)
  obtain ⟨hQy,_,hQz⟩ := hf.pair.2.1 Q (by simp)
  have hm := hf.many
  have hcard : 66000000000000<Λ.card := by omega
  have hP₂ := hf.inactive_degree h hw hH hzero hq σ hσ ha hfix hn
  obtain ⟨Γ,hΓ,hcΓ,hpts⟩ := shallow_regular h hw hP₂ hq hf.pair.1 hPy hQy
    hPz hQz hf.prepared σ hσ ha Λ g hf.injective hfix hf.eq hn
  obtain ⟨w,hwΓ⟩ := Finset.card_pos.mp (show 0<Γ.card by omega)
  obtain ⟨_,hwF,hwC,hwG,_⟩ := hpts w hwΓ
  have hE := part_ne hw hH
  obtain ⟨hcut,L,hL,hS⟩ : Arrow.OneCut σ (physicalF σ P Q) (physicalG σ P Q H) ∧
      ∃ L, Arrow.Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧
        Arrow.StablePair (Arrow.pair L).1 (Arrow.pair L).2 := by
    by_cases hc : part H 3 0=0
    · exact hconic hc hP₂ hwF hwC hwG
    exact ⟨Arrow.cubic_one_cut h hw hzero hE hc hf.pair.1 hq hP₂ hPz hQz hf.prepared σ ha,
      Arrow.cubic_balance h hw hzero hE hc hf.pair.1 hq hP₂
        hPy hQy hPz hQz hf.prepared hf.compressed σ hσ ha hwF hwC hwG⟩
  have hF : physicalF σ P Q≠0 := fun e => hwF (by rw [e,Polynomial.map_zero])
  have hB : degreeOf 1 (Arrow.pair L).2≤170 :=
    (Arrow.raw_dimensions σ hPy hQy hPz hQz hL hF).2.1
  have hsep := Arrow.calm h hw (hP₂.trans Dp) hq hf.pair.1
    σ hσ ha hcut hL hwF hwC hwG hB (pack_quadratic hP₂)
  refine ⟨Γ,hΓ,hcΓ,hcut,⟨w,hwΓ,hwF,hwC,hwG⟩,L,hL,hS,hsep,?_⟩
  intro z hz
  obtain ⟨_,hzF,hzC,hzG,_⟩ := hpts z hz
  let ι := algebraMap (Polynomial k) (RatFunc k)
  let φ := ι.comp (Plane.QuadTaylor.Singular.Fine.run (g z) z (σ z))
  obtain ⟨hN,hV⟩ := hL.screen φ (ι (g z).derivative) hzF hzC hzG
  constructor
  · intro hden
    apply hN
    rw [RingHom.comp_apply,hden,map_zero]
  · apply RatFunc.algebraMap_injective k
    rw [map_mul]
    exact hV

/-- A weight-seven law with zero mixed term yields a common first-order
relation. Its two label row spaces have dimension at most two, and its
denominator has separated dependence on the dependent variable. -/
theorem FamilyFlow.inactive_line (hf : FamilyFlow ρ fam D S Λ g P Q)
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H=7)
    (hH : degreeOf 3 H=2) (hprime : Prime H) (hzero : part H 2 1=0)
    (hq : degreeOf 2 Q=0)
    (σ : k →+* k) (hσ : ∀ z, σ z ^ 2130706433=z)
    (ha : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (hfix : ∀ z∈Λ, (g z).map σ=g z)
    (hn : ∀ z∈Λ, MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
          (g z).derivative.derivative.derivative] (pderiv 3 H)≠0) :
    ∃ Γ ⊆ Λ, Λ.card ≤ Γ.card+66000000000000 ∧
      Arrow.OneCut σ (physicalF σ P Q) (physicalG σ P Q H) ∧
      (∃ z∈Γ,
        let ι := algebraMap (Polynomial k) (RatFunc k)
        let φ := ι.comp (Plane.QuadTaylor.Singular.Fine.run (g z) z (σ z))
        let x := ι (g z).derivative
        (physicalF σ P Q).map φ≠0 ∧ ((physicalF σ P Q).map φ).eval x=0 ∧
          ((physicalG σ P Q H).map φ).eval x≠0) ∧
      ∃ L : Polynomial (Plane.QuadTaylor.Form k),
        Arrow.Carrier (physicalF σ P Q) (physicalG σ P Q H) L ∧
        Arrow.StablePair (Arrow.pair L).1 (Arrow.pair L).2 ∧
        Arrow.Separated (Arrow.pair L).2 ∧
        ∀ z∈Γ, Solves (g z) z (σ z) (Arrow.pair L) :=
  hf.inactive_line_with_conic h hw.le hH hzero hq σ hσ ha hfix hn
    (hf.conic_at_weight_seven h hw hH hprime hzero hq σ hσ ha)

end Aster71.Swell
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "Fr4" => MvPolynomial (Fin 4) k
local notation "xc" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ip" => (algebraMap K[X] L)
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

open Aster71.Plane.Cubic.Angle.Pole
variable {p:Frame (Polynomial K)} {φ:Polynomial K→+*RatFunc K}

theorem Model.center [CharP K 2130706433] [Infinite k]
    (h : Model m P Q H z e A B D w) (hB : B.natDegree=3) (hE : (c₁).E.natDegree≤1)
    {d₀ d₁ : K→+K} {f₀ f₁ : RatFunc K→+RatFunc K}
    (h₀ : Sense m 0 d₀) (h₁ : Sense m 1 d₁)
    (hf₀ : Shift d₀ f₀) (hf₁ : Shift d₁ f₁)
    {r s t r' s' t' : K}
    (h₀' : Speed z (f₀ z) r s t) (h₁' : Speed z (f₁ z) r' s' t') :
    ∃ ρ:K, ∀ a:k,3*(c₁).E.eval (ι₁ a) = -e*(ι₁ a-ρ) := by
  have hb : B≠0 := by intro he;rw [he,natDegree_zero] at hB;contradiction
  have hg := third_order hE hB (h.negative hb h₀ h₁ hf₀ hf₁ h₀' h₁')
  refine ⟨3*(c₁).E.coeff 0/e,?_⟩
  intro a
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hE]
  rw [eval_add,eval_mul,eval_C,eval_X,eval_C]
  have he := h.he
  field_simp
  linear_combination (ι₁ a)*hg

theorem param {R S : K[X]} {f:RatFunc K→+RatFunc K}
    (hd : Sense m j d) (hf : Shift d f) (hs : S≠0)
    (hR : act d R=0) (hS : act d S=0) :
    let φ := eval₂RingHom cc (ip R/ip S)
    ∀ T:K[X], f (φ T)=φ (act d T) := by
  intro φ T
  have hc (a:K) : φ (C a)=cc a := by simp [φ]
  have hh : f (φ «X»)=0 := by
    rw [show φ «X»=ip R/ip S by simp [φ],hf.quot (RatFunc.algebraMap_ne_zero hs),hf.poly,hf.poly,hR,hS]
    simp
  induction T using Polynomial.induction_on with
  | C a => rw [hc,hf.const,act_C,hc]
  | add A B ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | monomial n a ih =>
    have hz : act d «X»=0 := by
      ext i
      rw [act_coeff,coeff_X,coeff_zero]
      split <;> simp [hd.one]
    rw [pow_succ,←mul_assoc,map_mul,hf.prod,hh,ih,hd.act_mul _ «X»,hz,mul_zero,add_zero,
      mul_zero,add_zero,map_mul φ]

theorem lines {i:Fin 4} {F G:Form k} {U V R S:K[X]} {a b:k}
    (hs : S≠0)
    (hF : row m i F=R*C (m (LocalRow.pin i a F))+S*C (m (LocalRow.pin i b F)))
    (hG : row m i G=R*C (m (LocalRow.pin i a G))+S*C (m (LocalRow.pin i b G)))
    (hu : (beam m i F G U).eval (ι₁ a)≠0)
    (hv : (beam m i F G V).eval (ι₁ a)≠0)
    (hz : ¬IsAlgebraic K z)
    (he : z*ip (beam m i F G U)=ip (beam m i F G V)) :
    let φ := eval₂RingHom cc (ip R/ip S)
    ∃ M N:K[X], M.natDegree=1 ∧ N.natDegree=1 ∧ IsCoprime M N ∧ z*φ N=φ M := by
  intro φ
  let line (W:K[X]) := C ((beam m i F G W).eval (ι₁ a))*«X»+C ((beam m i F G W).eval (ι₁ b))
  have hdeg (W:K[X]) (hn:(beam m i F G W).eval (ι₁ a)≠0) : (line W).natDegree=1 := by
    rw [show line W=_ from rfl,natDegree_add_eq_left_of_natDegree_lt,
      natDegree_C_mul hn,natDegree_X]
    rw [natDegree_C,natDegree_C_mul hn,natDegree_X];decide
  have hline (W:K[X]) : ip (beam m i F G W)=φ (line W)*ip S := by
    have hbase : beam m i F G W = C ((beam m i F G W).eval (ι₁ a))*R+
        C ((beam m i F G W).eval (ι₁ b))*S := by
      simp only [beam,lift_line,eval_add,eval_mul,eval_C,RingHom.comp_apply,LocalRow.pin_row,
        map_add,map_mul]
      rw [hF,hG]
      ring
    conv_lhs => rw [hbase]
    simp [line,φ,RatFunc.algebraMap_C]
    have hs' := RatFunc.algebraMap_ne_zero hs
    field_simp <;> ring
  have hg : z*φ (line U)=φ (line V) := by
    rw [hline,hline,←mul_assoc] at he
    exact mul_right_cancel₀ (RatFunc.algebraMap_ne_zero hs) he
  have h₁ := hdeg U hu
  have h₂ := hdeg V hv
  refine ⟨line V,line U,h₂,h₁,?_,hg⟩
  have hn : line U≠0 := by intro e;rw [e,natDegree_zero] at h₁;contradiction
  apply IsCoprime.symm
  apply (irreducible_of_degree_eq_one (show (line U).degree=1 by
    rw [degree_eq_natDegree hn,h₁];rfl)).coprime_iff_not_dvd.mpr
  intro h
  obtain ⟨c,hc⟩ := scaled_of_dvd hn h (h₂.trans h₁.symm).le
  have hh : φ (line U)≠0 := by
    intro ht
    have hh := hline U
    rw [ht,zero_mul] at hh
    exact hu (by rw [(map_eq_zero_iff ip (RatFunc.algebraMap_injective K)).mp hh,eval_zero])
  rw [hc,map_mul] at hg
  have hy : z=cc c := by
    have := mul_right_cancel₀ hh hg
    simpa [φ] using this
  apply hz
  rw [hy,←RatFunc.algebraMap_eq_C]
  exact isAlgebraic_algebraMap c

end Positive
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
set_option maxHeartbeats 1850000
set_option maxRecDepth 22000

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
local notation "Fr4" => MvPolynomial (Fin 4) k
local notation "xc" => MvPolynomial.C (σ:=Fin 4) (R:=k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "L" => RatFunc K
local notation "cc" => (RatFunc.C : K →+* L)
local notation "ip" => (algebraMap K[X] L)
namespace Positive

variable {m : MvPolynomial (Fin 4) k →+* K} {j : Fin 4} {d : K→+K}
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
local notation "ι₁" => (m.comp xc)
local notation "ξ₁" => (m (xx 0))
local notation "γ₁" => (m (xx 1))
local notation "c₁" => (coef H (curve ι₁ ξ₁ γ₁ 0 0))
local notation "den₁" => (ip (Label.strand ι₁ ξ₁ γ₁ 0 Q))

variable {z : RatFunc K} {e : K} {A B D w : K[X]}

open Aster71.Plane.Cubic.Angle.Pole
variable {p:Frame (Polynomial K)} {φ:Polynomial K→+*RatFunc K}

def Witness (m:Form k →+* K) (P Q:Form k) (H:MvPolynomial (Fin 4) (Polynomial k))
    (i:Fin 4) (F G:Form k) (U V:K[X]) : Prop :=
  ∃ (z:RatFunc K) (e:K) (A B D w:K[X]), Model m P Q H z e A B D w ∧ B.natDegree=3 ∧
       z*ip (beam m i F G U)=ip (beam m i F G V)

theorem Witness.result [Infinite k] [CharP K 2130706433]
    {i : Fin 4} {F G:Form k} {U V R S:K[X]} {a b:k}
    (h : Witness m P Q H i F G U V)
    (hE : (c₁).E.natDegree≤1)
    (hu : U.natDegree=1) (hv : V.natDegree=1) (hn : ¬∃ v:K,V=C v*U)
    (hrow : ∀ j, j ≠ i →
      row m i (pderiv j F) ∈ Submodule.span K {row m i F,row m i G} ∧
      row m i (pderiv j G) ∈ Submodule.span K {row m i F,row m i G})
    (hF : row m i F=R*C (m (LocalRow.pin i a F))+S*C (m (LocalRow.pin i b F)))
    (hG : row m i G=R*C (m (LocalRow.pin i a G))+S*C (m (LocalRow.pin i b G)))
    (hu' : (beam m i F G U).eval (ι₁ a)≠0)
    (hv' : (beam m i F G V).eval (ι₁ a)≠0)
    {d₀ d₁ : K→+K} (h₀ : Sense m 0 d₀) (h₁ : Sense m 1 d₁)
    (h₀' : act d₀ R=0 ∧ act d₀ S=0) (h₁' : act d₁ R=0 ∧ act d₁ S=0)
    (hs : S≠0) (hi : Function.Injective (eval₂RingHom cc (ip R/ip S)))
    (hf : FieldFrame p d₀ d₁)
    (hδ : p.delta≠0) (hd : p.delta.natDegree≤2)
    (hvel : let φ:=eval₂RingHom cc (ip R/ip S)
      ∀ x:k, φ p.delta * vel m x P Q = φ (p.num (C (ι₁ x)))) :
    p.delta.natDegree=2 ∧ ∀ v u : K, p.delta ∣ p.test (C v) (C u) := by
  obtain ⟨z,e,A,B,D,w,h,hB,he⟩ := h
  have hr : ip (beam m i F G U)≠0 := by
    intro hx
    exact hu' (by rw [(map_eq_zero_iff ip (RatFunc.algebraMap_injective K)).mp hx,eval_zero])
  have speed_at (j : Fin 4) (d:K→+K) (hd : Sense m j d) :
      ∃ (f:RatFunc K→+RatFunc K) (r s t:K),Shift d f ∧ Speed z (f z) r s t := by
    obtain ⟨f,hf⟩ := hd.shift
    have hg : act d (row m i F) ∈ Submodule.span K {row m i F,row m i G} ∧
        act d (row m i G) ∈ Submodule.span K {row m i F,row m i G} := by
      by_cases hji : j=i
      · subst j
        rw [hd.act_self,hd.act_self]
        exact ⟨zero_mem _,zero_mem _⟩
      rw [hd.act_row hji,hd.act_row hji]
      exact hrow j hji
    obtain ⟨r,s,t,hg',-⟩ := speed hu hv hn hd hf hg.1 hg.2 hr he
    exact ⟨f,r,s,t,hf,hg'⟩
  obtain ⟨f₀,r,s,t,hf₀,hg₀⟩ := speed_at 0 d₀ h₀
  obtain ⟨f₁,r',s',t',hf₁,hg₁⟩ := speed_at 1 d₁ h₁
  obtain ⟨ρ,hρ⟩ := h.center hB hE h₀ h₁ hf₀ hf₁ hg₀ hg₁
  obtain ⟨M,N,hM,hN,hMN,hz⟩ := lines hs hF hG hu' hv' h.hz he
  have hφ (x:K) : eval₂RingHom cc (ip R/ip S) (C x)=cc x := by simp
  have hscale : C (e^2)⁻¹≠0 := C_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ h.he))
  have hA₀ := mul_ne_zero hscale h.Ane
  have hB₀ := mul_ne_zero hscale (show B≠0 by intro hx;rw [hx,natDegree_zero] at hB;contradiction)
  obtain ⟨c,hc,hc'⟩ := factor_denominator_of_family p ι₁ hMN hM hN hδ hd hA₀ hB₀
    (h.num_cross hi hφ hvel hz)
  have hM₀ : M≠0 := by intro hx;rw [hx,natDegree_zero] at hM;contradiction
  have hN₀ : N≠0 := by intro hx;rw [hx,natDegree_zero] at hN;contradiction
  constructor
  · rw [hc',natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) hM₀) hN₀,natDegree_C_mul hc,hM,hN]
  exact sweep_all_of_expansion p ι₁ hMN hM hN hc hA₀ hB₀ hc'
    (h.equations hi hφ hvel h₀ h₁ hf₀ hf₁ (param h₀ hf₀ hs h₀'.1 h₀'.2)
      (param h₁ hf₁ hs h₁'.1 h₁'.2) hf hz hM₀ hN₀ hc' hρ)

end Positive
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
