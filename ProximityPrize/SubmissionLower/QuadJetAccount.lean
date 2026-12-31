import ProximityPrize.SubmissionLower.QuadFreezeBudget
import ProximityPrize.SubmissionLower.QuadFreezeExact
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadLoomSmallCenter
import ProximityPrize.SubmissionLower.QuadJetAltitude
import Mathlib.Algebra.MvPolynomial.Funext
import ProximityPrize.SubmissionLower.QuadPivotLead
import ProximityPrize.SubmissionLower.QuadLoomImage
import ProximityPrize.SubmissionLower.QuadShoreJetMotive
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Lagrange
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
section
open Polynomial Finset FreezeTwo
open MvPolynomial (degreeOf)
open scoped Classical
open Euler.Simple (applyTo)
variable {k α : Type} [Field k] [Infinite k]
variable {Γ : Finset k} {I : Finset α} {g : k → k[X]} {site value : α → k}
variable {F F₀ : Fin 3 → Form k} {ξ : k} {U V R W : k[X]} {σ : k →+* k}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
private theorem segment (F : Form k) (h : First.Sized 170 1 1 F)
    (e : Fin 3) :
    ∃ p : FreezeTwo.Col → k[X], ∀ (g : k[X]) (s t : k),
      ∑ i, p i * FreezeTwo.mon g s t i = applyTo g s t F * g.derivative^e.val := by
  have atom (m : Fin 4 →₀ ℕ) (hm : m ∈ F.support) :
      ∃ p : FreezeTwo.Col → k[X], ∀ (g : k[X]) (s t : k),
        ∑ i, p i * FreezeTwo.mon g s t i =
          applyTo g s t (MvPolynomial.monomial m (F.coeff m)) * g.derivative^e.val := by
    have h₁ := (MvPolynomial.monomial_le_degreeOf 1 hm).trans h.1
    have h₂ := (MvPolynomial.monomial_le_degreeOf 2 hm).trans h.2.1
    have h₃ := (MvPolynomial.monomial_le_degreeOf 3 hm).trans h.2.2
    let j : FreezeTwo.Col := (⟨m 1,by omega⟩, e, ⟨m 2,by omega⟩, ⟨m 3,by omega⟩)
    let c := C (F.coeff m) * «X»^(m 0)
    refine ⟨fun i => if i=j then c else 0, ?_⟩
    intro g s t
    rw [Finset.sum_eq_single j]
    · simp [FreezeTwo.mon,c,j,applyTo,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,
        Fin.prod_univ_four,mul_pow]
      <;> ring
    · intro i _ hi
      simp [hi]
    · simp
  choose! p hp using atom
  refine ⟨fun i => ∑ m ∈ F.support, p m i, ?_⟩
  intro g s t
  conv_rhs => rw [MvPolynomial.as_sum F,map_sum,Finset.sum_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m hm => hp m hm g s t

private theorem seed_sum_two (hF : ∀ b, First.Sized 170 1 1 (F₀ b)) :
    ∃ P : FreezeTwo.Col → k[X], ∀ (q : k[X]) (s t : k),
      ∑ i,P i * FreezeTwo.mon q s t i =
        ∑ b, applyTo q s t (F₀ b) * q.derivative^b.val := by
  choose P hP using fun b => segment (F₀ b) (hF b) b
  refine ⟨fun i => ∑ b,P b i,fun q s t => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => hP b q s t

private theorem nonzero_seed_two {P : FreezeTwo.Col → k[X]}
    (hp : ∀ (q : k[X]) (s t : k), ∑ i,P i * FreezeTwo.mon q s t i =
      ∑ b, applyTo q s t (F₀ b) * q.derivative^b.val)
    (hF : ∃ (b : Fin 3) (y s t : k), MvPolynomial.eval ![ξ,y,s,t] (F₀ b) ≠ 0) :
    ∃ i,(P i).eval ξ ≠ 0 := by
  obtain ⟨b,y,s,t,hb⟩ := hF
  by_contra! h
  have zero : (∑ i : Fin 3, C (MvPolynomial.eval ![ξ,y,s,t] (F₀ i)) * «X»^i.val : k[X])=0 := by
    apply Polynomial.funext
    intro v
    let q := C y + C v*(«X»-C ξ)
    have hq : q.eval ξ=y := by simp [q]
    have hq' : q.derivative.eval ξ=v := by
      simp [q,derivative_mul,derivative_sub,derivative_add]
    have he := congrArg (Polynomial.eval ξ) (hp q s t)
    rw [eval_finsetSum,eval_finsetSum] at he
    simp only [eval_mul,h,zero_mul,sum_const_zero,eval_pow,hq'] at he
    have he' (i : Fin 3) : (applyTo q s t (F₀ i)).eval ξ =
        MvPolynomial.eval ![ξ,y,s,t] (F₀ i) := by
      rw [show (applyTo q s t (F₀ i)).eval ξ = (First.sample s t q (F₀ i)).eval ξ from rfl,
        sample_full,hq]
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero,he'] using he.symm
  have e := congrArg (fun p : k[X] => p.coeff b.val) zero
  rw [finsetSum_coeff,sum_eq_single b,coeff_C_mul_X_pow,coeff_zero,if_pos rfl] at e
  · exact hb e
  · intro c _ hc
    rw [coeff_C_mul_X_pow,if_neg (fun h => hc (Fin.ext h.symm))]
  · simp

private theorem solves_two_full
    (hF : ∀ b, BilinearFull ξ U V R W (F b) (F₀ b))
    {q : k[X]} {s t : k} (hu : U.eval s ≠ 0) (hr : R.eval t ≠ 0)
    (hsolves : ∑ b, First.sample s t q (F b)*q.derivative^b.val = 0) :
    («X»-C ξ)^2130706433 ∣
      ∑ b, applyTo q (tag U V s) (tag R W t) (gate V W (F₀ b)) * q.derivative^b.val := by
  simp only [gate_eval]
  let c := U.eval s * R.eval t
  have hc : c≠0 := mul_ne_zero hu hr
  have he := dvd_sum (s:=Finset.univ) fun b _ => dvd_mul_of_dvd_left
    (hF b s t q hu hr) (q.derivative^b.val)
  change («X»-C ξ)^2130706433 ∣ ∑ b,
    (First.sample s t q (F b) - C c *
      First.sample (V.eval s/U.eval s) (W.eval t/R.eval t) q (F₀ b)) *
      q.derivative^b.val at he
  simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,hsolves,zero_sub] at he
  have he := dvd_mul_of_dvd_right (dvd_neg.mp he) (C c⁻¹)
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at he

/-- Freeze the two label coordinates in a quadratic equation for the first
derivative, then replace the congruence by a nonzero exact equation. -/
theorem freeze_two_exact
    (hN : I.card≤262144)
    (hA : ∀ z∈Γ,178305 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hd : ∀ z∈Γ,(g z).natDegree≤132162)
    (hf : ∀ b, First.Sized 170 1 1 (F₀ b))
    (hfull : ∀ b, BilinearFull ξ U V R W (F b) (F₀ b))
    (he : ∀ z∈Γ, ∑ b, First.sample z (σ z) (g z) (F b)*(g z).derivative^b.val=0)
    (hreg : ∃ (b : Fin 3) (y z w : k), U.eval z≠0 ∧ R.eval w≠0 ∧
      MvPolynomial.eval ![ξ,y,z,w] (F b)≠0)
    (hu : ∀ z∈Γ,U.eval z≠0) (hr : ∀ z∈Γ,R.eval (σ z)≠0) :
    let S := tag U V
    let T := fun z => tag R W (σ z)
    ∃ G : Fin 3 → Form k, (∃ b,G b≠0) ∧ (∀ b,First.Sized 171 1 1 (G b)) ∧
      ∀ z∈Γ, ∑ b, applyTo (g z) (S z) (T z) (G b)*(g z).derivative^b.val = 0 := by
  intro S T
  obtain ⟨P,hP⟩ := seed_sum_two (fun b => gate_narrow V W (hf b))
  have hnonzero : ∃ (b : Fin 3) (y s t : k),
      MvPolynomial.eval ![ξ,y,s,t] (gate V W (F₀ b))≠0 := by
    obtain ⟨b,y,z,w,hU,hR,hn⟩ := hreg
    refine ⟨b,y,tag U V z,tag R W w,?_⟩
    have h := (hfull b).regular (g:=C y) hU hR (by simpa [sample_full] using hn)
    change (First.sample (tag U V z) (tag R W w) (C y) (gate V W (F₀ b))).eval ξ ≠ 0 at h
    simpa only [sample_full,eval_C] using h
  have hval := nonzero_seed_two hP hnonzero
  obtain ⟨Q,hQ,hsol⟩ := FreezeTwo.freeze Γ I g S T site value hN hs hA hd ξ P hval
    (fun z hz => by
      rw [hP]
      exact solves_two_full hfull (hu z hz) (hr z hz) (he z hz))
  obtain ⟨G,hG,hbox,hEq⟩ := recover hQ hsol
  exact ⟨G,hG,fun b => ⟨(hbox b).2,(hbox b).1⟩,hEq⟩

end
section
set_option linter.all false
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
section
variable {L D : Form k} {F : Polynomial (Form k)} {q : k[X]} {s t : k}
local notation "ιp" => (algebraMap (Polynomial k) (RatFunc k))
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
def curveThree (A B L : Form k) : Fin 3 → Form k := ![A,B,L]

theorem triple_at (ht : Shore.Triple F A B L D) (hd : F.natDegree=2)
    (hn : F.map ((ιp).comp (run q s t))≠0)
    (he : (F.map ((ιp).comp (run q s t))).eval (ιp q.derivative)=0) :
    (∃ b : Fin 3, First.sample s t q (curveThree A B L b) ≠ 0) ∧
    ∑ b : Fin 3, First.sample s t q (curveThree A B L b)*q.derivative^b.val=0 := by
  let m := run q s t
  have hh := as_sum_range_C_mul_X_pow' F (show F.natDegree<3 by omega)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,
    zero_add,mul_one,ht.base,ht.middle,ht.top] at hh
  change F.map ((ιp).comp m)≠0 at hn
  change (F.map ((ιp).comp m)).eval (ιp q.derivative)=0 at he
  rw [hh] at hn he
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,RingHom.comp_apply,map_mul] at hn he
  have hd' : m D≠0 := by
    intro e
    simp [e] at hn
  refine ⟨?_,?_⟩
  · by_contra! h
    have h₁ : m A=0 := h 0
    have h₂ : m B=0 := h 1
    have h₃ : m L=0 := h 2
    simp [h₁,h₂,h₃] at hn
  rw [Fin.sum_univ_three,add_assoc]
  change m A*q.derivative^0+(m B*q.derivative^1+m L*q.derivative^2)=0
  apply mul_left_cancel₀ hd'
  rw [mul_zero,pow_zero,mul_one,pow_one,mul_add,mul_add,←mul_assoc,←mul_assoc,←add_assoc]
  apply IsFractionRing.injective k[X] (RatFunc k)
  simpa only [map_zero,map_add,map_mul,map_pow,eval_add,eval_mul,eval_pow,eval_X,eval_C] using he

variable {α : Type} {Γ : Finset k} {g : k → k[X]} {σ : k →+* k}
    {I : Finset α} {site value : α → k}

def ThinCurve (Γ : Finset k) (g : k → k[X]) (S T : k → k) : Prop :=
  ∀ Δ ⊆ Γ, ∀ J : Form k, J≠0 → First.Sized 171 1 1 J →
    (∀ z∈Δ,applyTo (g z) (S z) (T z) J=0) → Δ.card≤1100000000000000

def curveLaw (Γ : Finset k) (g : k → k[X]) (S T : k → k) (G : Fin 3 → Form k) : Prop :=
  (∃ b,G b≠0) ∧ (∀ b, First.Sized 171 1 1 (G b)) ∧
    ∀ z∈Γ, ∑ b, applyTo (g z) (S z) (T z) (G b)*(g z).derivative^b.val=0

end
section
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {σ : k →+* k}
    {I : Finset α} {site value : α → k} {L : Form k}
open Cubic.Grid.Arc
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem freeze_curve_origin [Infinite k] [CharP k 2130706433]
    (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (h : Shore.StableTriple A B L)
    (hl : 46930000000000000 ≤ Γ.card)
    (hN : I.card≤262144)
    (hA : ∀ z∈Γ,178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hs : Set.InjOn site ↑I) (hg : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree≤132162)
    (he : ∀ z∈Γ,(∃ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)≠0) ∧
      ∑ b : Fin 3, First.sample z (σ z) (g z) (curveThree A B L b)*(g z).derivative^b.val=0) :
    ∃ Δ ⊆ Γ, 46920000000000000 ≤ Δ.card ∧ ∃ S T : k → k, ThinCurve Δ g S T ∧
      (∃ G, curveLaw Δ g S T G) ∧
      ∃ (U V R W : k[X]) (ξ:k) (H:Fin 3 → Form k),
        BasisPair U V ∧ BasisPair R W ∧
        (∀ j, Cubic.Grid.Arc.Short (H j)) ∧ (∀ i∈I,site i≠ξ) ∧
        (∀z∈Δ,Witness ξ (g z) (S z) (T z) (conic H)) ∧
        ∀ (z w:k),U.eval z≠0 → R.eval w≠0 → ∀ (yq:k[X]) (j:Fin 3),
        ((Polynomial.X:Polynomial k)-Polynomial.C ξ)^2130706433 ∣ applyTo yq z w (curveThree A B L j)-
          C (U.eval z * R.eval w)*applyTo yq (tag U V z) (tag R W w) (H j) := by
  let F := curveThree A B L
  obtain ⟨ξ,ho,hξ⟩ := good_origin I site Γ g (fun z => applyTo (g z) z (σ z) ∘ F) he
  obtain ⟨U,V,R,W,hU,hR,hfull⟩ := h ξ
  have hf (j : Fin 3) := hfull (F j) (by fin_cases j <;> simp [F,curveThree])
  choose F₀ h₀ hstep using hf
  obtain ⟨Λ,hΛ,h₁,hu⟩ := physical_prune Γ Function.injective_id hU.1
  obtain ⟨Δ,hΔ,h₂,hr⟩ := physical_prune Λ σ.injective hR.1
  have ht := hΔ.trans hΛ
  have hc : 46920000000000000 ≤ Δ.card := by
    have := hU.2.1
    have := hR.2.1
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<Δ.card by omega)
  have ha (z : k) (hz : z∈Δ) : U.eval z≠0 := hu z (hΔ hz)
  obtain ⟨b,hb⟩ := (hξ z (ht hz)).1
  have hreg : MvPolynomial.eval ![ξ,(g z).eval ξ,z,σ z] (F b)≠0 := by
    rw [←sample_full]
    exact hb
  refine ⟨Δ,ht,hc,tag U V,fun z => tag R W (σ z),?_,?_,?_⟩
  · intro Ω hΩ J hJ hj hv
    have hm := hΩ.trans ht
    exact Cubic.Grid.Vanish.algebraic (S:=tag U V) (T:=fun z => tag R W (σ z)) hN
      (fun z hz => le_trans (by decide : 178304≤178305) (hA z (hm hz))) hs
      (hg.mono (fun _ hz => hm hz)) (fun z hz => hd z (hm hz)) hσ hU hR
      (fun z hz => ha z (hΩ hz)) (fun z hz => hr z (hΩ hz))
      (fun _ _ => rfl) (fun _ _ => rfl) J hJ hj.1 hj.2 hv
  · exact freeze_two_exact (F:=F) (value:=value) (σ:=σ) hN (fun z hz => hA z (ht hz))
      hs (fun z hz => hd z (ht hz)) h₀ hstep (fun z hz => (he z (ht hz)).2)
      ⟨b,(g z).eval ξ,z,σ z,ha z hz,hr z hz,hreg⟩ ha hr

  let H := fun j => gate V W (F₀ j)
  have hwidth (j) : Cubic.Grid.Arc.Short (H j) := by
    have hk := gate_narrow V W (h₀ j)
    exact ⟨hk.1.trans Dp,hk.2⟩
  have hh (u v:k) (hu:U.eval u≠0) (hv:R.eval v≠0) (yq:k[X]) (j:Fin 3) :
      ((Polynomial.X:Polynomial k)-Polynomial.C ξ)^2130706433 ∣ applyTo yq u v (F j) -
        C (U.eval u * R.eval v)*applyTo yq (tag U V u) (tag R W v) (H j) := by
    rw [show H j=gate V W (F₀ j) from rfl,gate_eval]
    exact hstep j u v yq hu hv
  refine ⟨U,V,R,W,ξ,H,hU,hR,hwidth,ho,?_,hh⟩
  intro u hu
  exact ((hξ u (ht hu)).2).witness hwidth (mul_ne_zero (ha u hu) (hr u hu))
    (hh u (σ u) (ha u hu) (hr u hu) (g u))

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
set_option linter.all false
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
section
variable [Infinite k] {ξ:k} {A:Four k} {S₁ S₂:Set k}
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
theorem apply_xy (A:Four k) (x y s t:k) :
    (applyTo (pc y) s t A).eval x = MvPolynomial.eval ![x,y,s,t] A := by
  have h : (Polynomial.evalRingHom x).comp (applyTo (pc y) s t) =
      MvPolynomial.eval ![x,y,s,t] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [applyTo]
    intro i;fin_cases i <;> simp [applyTo]
  exact DFunLike.congr_fun h A

theorem slice_one (h₁:S₁.Infinite) (h₂:S₂.Infinite)
    (h : ∀ y z w : k,z∈S₁ → w∈S₂ → MvPolynomial.eval ![ξ,y,z,w] A = 0) :
    «X» 0 - C ξ ∣ A := by
  let e : Four k →+* Four k := MvPolynomial.eval₂Hom C ![C ξ, «X» 1, «X» 2, «X» 3]
  have he (P : Four k) : «X» 0 - C ξ ∣ P - e P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [e]
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      have hx : «X» 0 - C ξ ∣ «X» i - e («X» i) := by
        fin_cases i <;> simp [e]
      rw [map_mul, show p * «X» i - e p * e («X» i) =
          (p - e p) * «X» i + e p * («X» i - e («X» i)) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)
  have hz : e A = 0 := by
    apply MvPolynomial.funext_set ![Set.univ,Set.univ,S₁,S₂]
    · intro i
      fin_cases i
      · exact Set.infinite_univ
      · exact Set.infinite_univ
      · exact h₁
      · exact h₂
    intro v hv
    have hv' : (MvPolynomial.eval v).comp e = MvPolynomial.eval ![ξ,v 1,v 2,v 3] := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [e]
      intro i; fin_cases i <;> simp [e]
    rw [map_zero, ← RingHom.comp_apply, hv']
    exact h _ _ _ (hv 2 (Set.mem_univ _)) (hv 3 (Set.mem_univ _))
  simpa [hz] using he A

theorem slice_many (h₁:S₁.Infinite) (h₂:S₂.Infinite) (n:ℕ)
    (h : ∀ y z w : k,z∈S₁ → w∈S₂ → (px-pc ξ)^n ∣ applyTo (pc y) z w A) :
    («X» 0 - C ξ)^n ∣ A := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    have hd : «X» 0-C ξ∣A := by
      apply slice_one h₁ h₂
      intro y z w hz hw
      rw [←apply_xy]
      exact Polynomial.dvd_iff_isRoot.mp
        ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans (h y z w hz hw))
    obtain ⟨B,hB⟩ := hd
    rw [hB,pow_succ']
    apply mul_dvd_mul_left _ (ih ?_)
    intro y z w hz hw
    have he := h y z w hz hw
    rw [hB,map_mul,show applyTo (pc y) z w («X» 0-C ξ)=px-pc ξ by simp [applyTo],
      pow_succ'] at he
    exact (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero _)).mp he

theorem apply_many {n:ℕ} (h:(«X» 0-C ξ)^n ∣ A) (y z w:k) :
    (px-pc ξ)^n ∣ applyTo (pc y) z w A := by
  simpa [applyTo] using map_dvd (applyTo (pc y) z w) h

end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
section
namespace Tag
structure Axis (k:Type) [Field k] where
  U : Polynomial k
  V : Polynomial k
  tag : k → k
  active : U≠0
  ratio : ∀ z, U.eval z≠0 → V.eval z=U.eval z*tag z
  sparse : ∀ c:k, V-pc c*U ≠ 0

variable {i j : Fin 4} {A:Four k}

def Domain (a : Axis k) := {z:k | a.U.eval z ≠ 0}
theorem Axis.domain [Infinite k] (a : Axis k) : (Domain a).Infinite :=
  (Polynomial.finite_setOfPred_isRoot a.active).infinite_compl

theorem Axis.dense [Infinite k] (a : Axis k) : (a.tag '' (Domain a)).Infinite := by
  intro hf
  have hh (c:k) : {z:k | (a.V-pc c*a.U).IsRoot z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (a.sparse c)
  apply a.domain
  refine (hf.biUnion (fun c _ => hh c)).subset ?_
  intro z hz
  refine Set.mem_iUnion.mpr ⟨a.tag z,Set.mem_iUnion.mpr ⟨Set.mem_image_of_mem a.tag hz,?_⟩⟩
  change (a.V-pc (a.tag z)*a.U).eval z=0
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,a.ratio z hz,mul_comm,sub_self]

def slot (i:Fin 4) (z:k) : Four k →+* Four k :=
  MvPolynomial.eval₂Hom C (fun l => if l=i then C z else «X» l)
def weight (i:Fin 4) (p:Polynomial k) : Four k := p.eval₂ C («X» i)
def twist (a:Axis k) (i:Fin 4) (A:Four k) : Four k :=
  weight i a.U * slot i 0 A + weight i a.V * (slot i 1 A - slot i 0 A)

theorem slot_degree (z:k) (A:Four k) :
    (slot i z A).degreeOf j ≤ if j=i then 0 else A.degreeOf j := by
  conv_lhs => rw [A.as_sum,map_sum]
  refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun e he => ?_)
  rw [slot,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow]
  apply (MvPolynomial.degreeOf_C_mul_le ..).trans
  apply (MvPolynomial.degreeOf_prod_le ..).trans
  refine le_trans (Finset.sum_le_sum (fun l _ => MvPolynomial.degreeOf_pow_le ..)) ?_
  rw [Finset.sum_eq_single j]
  · by_cases h : j=i
    · simp [h]
    simpa [MvPolynomial.degreeOf_X,h] using MvPolynomial.monomial_le_degreeOf j he
  · intro l _ hl
    by_cases h : l=i <;> simp [h,MvPolynomial.degreeOf_X,Ne.symm hl,
      show l=i → j≠i from fun e => e ▸ Ne.symm hl]
  · simp

theorem weight_zero (h:j≠i) (p:Polynomial k) :
    degreeOf j (weight i p)=0 := by
  apply Nat.eq_zero_of_le_zero
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [weight,Polynomial.eval₂_add]
    exact (degreeOf_add_le ..).trans (max_le hp hq)
  | monomial n c =>
    rw [weight,Polynomial.eval₂_monomial]
    apply (degreeOf_C_mul_le ..).trans
    apply (degreeOf_pow_le ..).trans
    simp [degreeOf_X,h]

theorem twist_degree (a:Axis k) (h:j≠i) (A:Four k) :
    degreeOf j (twist a i A)≤degreeOf j A := by
  have he (z:k) := (slot_degree (i:=i) (j:=j) z A).trans_eq (if_neg h)
  have hp (p:Polynomial k) (B:Four k) : degreeOf j (weight i p * B) ≤ degreeOf j B := by
    simpa [weight_zero h] using degreeOf_mul_le j (weight i p) B
  exact (degreeOf_add_le ..).trans (max_le ((hp ..).trans (he _))
    ((hp ..).trans ((degreeOf_sub_le ..).trans (max_le (he _) (he _)))))

theorem eval_slot (f:Fin 4→k) (z:k) (A:Four k) :
    MvPolynomial.eval f (slot i z A) = MvPolynomial.eval (Function.update f i z) A := by
  suffices (MvPolynomial.eval f).comp (slot i z) = MvPolynomial.eval (Function.update f i z) from
    DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro b; simp [slot]
  intro l
  by_cases h:l=i <;> simp [slot,h]

end Tag
end
section
namespace Tag
variable {i j : Fin 4} {A:Four k}

theorem eval_weight (p:Polynomial k) (f:Fin 4→k) :
    MvPolynomial.eval f (weight i p) = p.eval (f i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [weight,Polynomial.eval₂_add,map_add,Polynomial.eval_add] at *
    rw [hp,hq]
  | monomial n c => simp [weight,Polynomial.eval₂_monomial]

theorem eval_interp (f:Fin 4→k) (z:k) (h:degreeOf i A≤1) :
    MvPolynomial.eval (Function.update f i z) A =
      MvPolynomial.eval (Function.update f i 0) A +
      z*(MvPolynomial.eval (Function.update f i 1) A-MvPolynomial.eval (Function.update f i 0) A) := by
  conv_lhs => rw [A.as_sum,map_sum]
  conv_rhs => rw [A.as_sum,map_sum,map_sum,←sum_sub_distrib,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have hv (w:k) :
      MvPolynomial.eval (Function.update f i w) (monomial m (A.coeff m)) =
      A.coeff m * (w^m i * ∏ j∈univ.erase i, (f j)^m j) := by
    rw [eval_monomial,Finsupp.prod_pow,←mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 2
    exact prod_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
  have hh := (monomial_le_degreeOf i hm).trans h
  rcases (show m i=0 ∨ m i=1 by omega) with hx|hx <;> simp only [hv,hx] <;> ring

theorem eval_twist (a:Axis k) (f:Fin 4→k) (h:degreeOf i A≤1) (hu:f i∈Domain a) :
    MvPolynomial.eval f (twist a i A)=
    a.U.eval (f i)*MvPolynomial.eval (Function.update f i (a.tag (f i))) A := by
  rw [twist,map_add,map_mul,map_mul,map_sub,eval_slot,eval_slot,eval_weight,eval_weight,
    a.ratio _ hu,eval_interp f (a.tag (f i)) h]
  ring

def pull (a b:Axis k) (P:Four k) := twist a 2 (twist b 3 P)

theorem pull_degree (a b:Axis k) (hi:i≠2) (hj:i≠3) (P:Four k) :
    degreeOf i (pull a b P) ≤ degreeOf i P :=
  (twist_degree a hi _).trans (twist_degree b hj _)

theorem eval_pull {a b:Axis k} (ha:Short A) (x y:k) {s t:k}
    (hu:s∈Domain a) (hv:t∈Domain b) :
    MvPolynomial.eval ![x,y,s,t] (pull a b A)=
      a.U.eval s*b.U.eval t*MvPolynomial.eval ![x,y,a.tag s,b.tag t] A := by
  have he : Function.update ![x,y,s,t] (2:Fin 4) (a.tag s) = ![x,y,a.tag s,t] := by
    funext i;fin_cases i <;> rfl
  have hf : Function.update ![x,y,a.tag s,t] (3:Fin 4) (b.tag t) = ![x,y,a.tag s,b.tag t] := by
    funext i;fin_cases i <;> rfl
  rw [pull,eval_twist a _ ((twist_degree b (by decide : (2:Fin 4)≠3) _).trans ha.2.1) hu]
  change a.U.eval s * MvPolynomial.eval (Function.update ![x,y,s,t] (2:Fin 4) (a.tag s)) _=_
  rw [he,eval_twist b _ ha.2.2 hv, mul_assoc]
  change _ * (_ * MvPolynomial.eval (Function.update ![x,y,a.tag s,t] (3:Fin 4) (b.tag t)) _)=_
  rw [hf]
  rfl

theorem apply_pull [Infinite k] {a b:Axis k} (ha:Short A) (y:k) {s t:k}
    (hu:s∈Domain a) (hv:t∈Domain b) :
    applyTo (pc y) s t (pull a b A) =
      pc (a.U.eval s*b.U.eval t)*applyTo (pc y) (a.tag s) (b.tag t) A := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_mul,Polynomial.eval_C,apply_xy,apply_xy,eval_pull ha _ _ hu hv]

end Tag
end
section
namespace Tag
variable [Infinite k] {a b:Axis k} {A B D L:Four k} {ξ:k} {n:ℕ}

theorem pull_many (hA:Short A) (h:(«X» 0-C ξ)^n ∣ pull a b A) : («X» 0-C ξ)^n∣A := by
  apply slice_many a.dense b.dense
  rintro y _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
  have he := apply_many h y s t
  rw [apply_pull hA y hs ht] at he
  have hn : IsUnit (pc (a.U.eval s*b.U.eval t)) :=
    (isUnit_iff_ne_zero.mpr (mul_ne_zero hs ht)).map pc
  exact hn.dvd_mul_left.mp he

theorem pull_cross (hA:Short A) (hB:Short B) (hD:Short D) (hL:Short L)
    (a b:Axis k) (h:(«X» 0-C ξ)^n∣A*B-D*L) :
    («X» 0-C ξ)^n ∣ pull a b A*pull a b B - pull a b D*pull a b L := by
  apply slice_many a.domain b.domain
  intro y s t hs ht
  have he := apply_many h y (a.tag s) (b.tag t)
  rw [map_sub,map_mul,map_mul,apply_pull hA y hs ht,apply_pull hB y hs ht,
    apply_pull hD y hs ht,apply_pull hL y hs ht]
  convert dvd_mul_of_dvd_right he (pc (a.U.eval s*b.U.eval t)^2) using 1
  simp only [map_sub,map_mul]
  ring

theorem pull_trans {M N P Q U V:Four k}
    (h:(«X» 0-C ξ)^297353216 ∣ M*P-N*Q)
    (hp:(«X» 0-C ξ)^2130706433 ∣ U-P)
    (hq:(«X» 0-C ξ)^2130706433 ∣ V-Q) :
    («X» 0-C ξ)^297353216 ∣ M*U-N*V := by
  have h₀ := pow_dvd_pow («X» 0-C ξ:Four k) (by decide : 297353216≤2130706433)
  convert dvd_add h (dvd_sub (dvd_mul_of_dvd_right (h₀.trans hp) M)
    (dvd_mul_of_dvd_right (h₀.trans hq) N)) using 1
  ring

def echo (a b:Axis k) (F:Poly k) (j:ℕ) := pull a b (rate F j)

structure MatchUp (ξ:k) (a b:Axis k) (F:Poly k) (A B L:Four k) : Prop where
  bound : ∀ i, degreeOf 0 (echo a b F i)≤3000000
  live : ¬(«X» 0-C ξ)^3000001 ∣ L
  lower : («X» 0-C ξ)^297353216∣echo a b F 2*A-echo a b F 0*L
  upper : («X» 0-C ξ)^297353216∣echo a b F 2*B-echo a b F 1*L

variable [CharP k 2130706433]
theorem calibrate (h:Scene Γ g S T I site value F)
    (hd:weightedTotalDegree total F≤16) {H:Fin 3→Four k}
    (hh:∀j,Short (H j)) (ho:∀i∈I,site i≠ξ)
    (he:∀z∈Γ,Witness ξ (g z) (S z) (T z) (conic H))
    (hp:∀s t:k,s∈Domain a → t∈Domain b → ∀ (y:Polynomial k) (j:Fin 3),
      (px-pc ξ)^2130706433 ∣ applyTo y s t (![A,B,L] j) -
        pc (a.U.eval s*b.U.eval t)*applyTo y (a.tag s) (b.tag t) (H j)) :
    MatchUp ξ a b F A B L := by
  obtain ⟨hl,hb,ha⟩ := h.align_all hd (conic_size hh) ho he
  rw [show rate (conic H) 2 = H 2 from conic_rate H 2] at hl
  have hv (j:Fin 3) :
      («X» 0-C ξ)^2130706433 ∣ ![A,B,L] j - pull a b (H j) := by
    apply slice_many a.domain b.domain
    intro y s t hs ht
    rw [map_sub,apply_pull (hh j) y hs ht]
    exact hp s t hs ht (pc y) j
  have hc (j:Fin 3) (hj:(«X» 0-C ξ)^297353216∣residue F (conic H) j.val) :
      («X» 0-C ξ)^297353216∣echo a b F 2* ![A,B,L] j-echo a b F j.val*L := by
    rw [residue,conic_rate,show rate (conic H) 2 = H 2 from conic_rate H 2,mul_comm (H 2)] at hj
    exact pull_trans (pull_cross (h.bounds.short _) (hh _) (h.bounds.short _) (hh _) a b hj)
      (hv j) (hv 2)
  refine ⟨fun i => (pull_degree a b Dp Dp _).trans (h.rate_x hd i),?_,
    hc 0 ha,hc 1 hb⟩
  intro hL
  apply hl
  apply pull_many (a:=a) (b:=b) (hh 2)
  have hx : («X» 0-C ξ)^2130706433 ∣ L-pull a b (H 2) := hv 2
  simpa only [sub_sub_cancel] using dvd_sub hL ((pow_dvd_pow _
    (by decide : 3000001≤2130706433)).trans hx)

end Tag
end
section
namespace Tag
variable {i j : Fin 4} {P Q A B L: Four k} {a b:Axis k} {ξ:k}

def Fixed (P:Four k) := degreeOf 2 P=0 ∧ degreeOf 3 P=0

theorem part_cap (P:Four k) (i j:Fin 4) :
    degreeOf i (pderiv j P) ≤ degreeOf i P-(if i=j then 1 else 0) := by
  apply degreeOf_le_iff.mpr
  intro m hm
  have hv : m + Finsupp.single j 1 ∈ P.support := by
    by_contra h
    exact mem_support_iff.mp hm (by rw [coeff_pderiv,notMem_support_iff.mp h]; simp)
  have hh := monomial_le_degreeOf i hv
  simp only [Finsupp.add_apply,Finsupp.single_apply,eq_comm (a:=j)] at hh
  split <;> split_ifs at hh <;> omega

theorem Fixed.still (h:Fixed P) (hi:i=2 ∨ i=3) : pderiv i P=0 := by
  have he : degreeOf i P=0 := hi.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)
  apply MvPolynomial.ext
  intro m
  have hz : P.coeff (m+Finsupp.single i 1)=0 := by
    by_contra hn
    have hh := monomial_le_degreeOf i (mem_support_iff.mpr hn)
    simp [he] at hh
  simp [coeff_pderiv,hz]

theorem Fixed.apply (h:Fixed P) (y s t u v:k) : applyTo (pc y) s t P=applyTo (pc y) u v P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun m hm => ?_
  have h₂ := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans h.1.le)
  have h₃ := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans h.2.le)
  simp [applyTo,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,h₂,h₃]

theorem fixed_pull_cross [Infinite k] (hp:Fixed P) (hq:Fixed Q)
    (ha:Short A) (hb:Short B) {n:ℕ}
    (h:(«X» 0-C ξ)^n∣pull a b A*P-pull a b B*Q) :
    («X» 0-C ξ)^n ∣ A*P-B*Q := by
  apply slice_many a.dense b.dense
  rintro y _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
  have he := apply_many h y s t
  rw [map_sub,map_mul,map_mul,apply_pull ha y hs ht,apply_pull hb y hs ht,
    hp.apply y s t (a.tag s) (b.tag t),hq.apply y s t (a.tag s) (b.tag t),
    mul_assoc,mul_assoc,←mul_sub] at he
  have hn : IsUnit (pc (a.U.eval s*b.U.eval t)) :=
    (isUnit_iff_ne_zero.mpr (mul_ne_zero hs ht)).map pc
  rw [map_sub,map_mul,map_mul]
  exact hn.dvd_mul_left.mp he

theorem MatchUp.central [Infinite k] [CharP k 2130706433] {J:Four k}
    (h:MatchUp ξ a b F A B L) (hf:Surface F)
    (hb:B=J*P) (hl:L=J*Q) (hp:Fixed P) (hq:Fixed Q) :
    («X» 0-C ξ)^148676608 ∣ rate F 2*P-rate F 1*Q ∧
    ¬(«X» 0-C ξ)^3000001 ∣ Q := by
  have hn := h.live
  rw [hl] at hn
  refine ⟨fixed_pull_cross (a:=a) (b:=b) hp hq (hf.short _) (hf.short _) ?_,
    fun x => hn (dvd_mul_of_dvd_right x _)⟩
  have hh : («X» 0-C ξ)^297353216 ∣ J*(echo a b F 2*P-echo a b F 1*Q) := by
    convert h.upper using 1
    rw [hb,hl]
    ring
  exact (Match.disjoin (mark_scale ξ).prime 297353216 hh).resolve_left
    (fun he => hn (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide :
      3000001 ≤ 297353216/2)).trans he) _))

end Tag
end
section
namespace Tag
variable [CharP k 2130706433] {i j : Fin 4} {P Q A B L: Four k} {a b:Axis k} {ξ:k}

theorem mark_zero {n:ℕ} (h:(«X» 0-C ξ)^n ∣ P) (hp:degreeOf 0 P<n) : P=0 := by
  by_contra hn
  have hm := mark_scale ξ
  have hx := hm.cancel hn (x:=1) (by rw [mul_one];exact h)
  exact hm.prime.not_unit (isUnit_of_dvd_one
    ((dvd_pow_self _ (by omega : n-degreeOf 0 P≠0)).trans hx))

theorem mark_diff {n:ℕ} (hi:i≠0) (h:(«X» 0-C ξ)^n∣P) :
    («X» 0-C ξ)^n ∣ pderiv i P := by
  obtain ⟨M,rfl⟩ := h
  rw [pderiv_mul]
  have he : pderiv i ((«X» 0-C ξ)^n:Four k)=0 := by
    rw [Derivation.leibniz_pow]
    simp [pderiv_X,hi,Ne.symm hi]
  rw [he,zero_mul,zero_add]
  exact dvd_mul_right ..

theorem fixed_ident (hp:Fixed P) (hq:Fixed Q) (hi:i=2 ∨ i=3)
    (hn:¬(«X» 0-C ξ)^3000001∣Q)
    (he:(«X» 0-C ξ)^148676608 ∣ A*P-B*Q) (ha:degreeOf 0 A≤3000000) (hb:degreeOf 0 B≤3000000) :
    pderiv i A*B = A*pderiv i B := by
  have hh := mark_diff (i:=i) (by rcases hi with rfl|rfl <;> decide) he
  rw [map_sub,pderiv_mul,pderiv_mul,hp.still hi,hq.still hi,mul_zero,mul_zero] at hh
  have ht : («X» 0-C ξ)^148676608 ∣ Q*(pderiv i A*B - A*pderiv i B) := by
    convert dvd_sub (dvd_mul_of_dvd_right hh A) (dvd_mul_of_dvd_right he (pderiv i A)) using 1
    ring
  have hx := (Match.disjoin (mark_scale ξ).prime 148676608 ht).resolve_left
    (fun h => hn ((pow_dvd_pow _ (by decide : 3000001≤148676608/2)).trans h))
  apply sub_eq_zero.mp
  apply mark_zero hx
  apply (degreeOf_sub_le ..).trans_lt
  apply max_lt
  · exact (degreeOf_mul_le ..).trans_lt (by have := part_cap A 0 i;omega)
  exact (degreeOf_mul_le ..).trans_lt (by have := part_cap B 0 i;omega)

theorem MatchUp.slope [Infinite k] {J:Four k}
    (h:MatchUp ξ a b F A B L) (hf:Scene Γ g S T I site value F)
    (hd:weightedTotalDegree total F≤16)
    (hb:B=J*P) (hl:L=J*Q) (hp:Fixed P) (hq:Fixed Q) (hi:i=2 ∨ i=3) :
    pderiv i (rate F 2)*rate F 1 = rate F 2*pderiv i (rate F 1) := by
  obtain ⟨hh,hn⟩ := h.central hf.bounds hb hl hp hq
  exact fixed_ident hp hq hi hn hh (hf.rate_x hd 2) (hf.rate_x hd 1)

end Tag
end
section
namespace Tag
variable {i j : Fin 4} {A B L M:Four k} {ξ:k} {n:ℕ}

def wr (i:Fin 4) (A L:Four k) := L*pderiv i A-A*pderiv i L
def curl (i j:Fin 4) (A:Four k) := wr i (pderiv j A) A
def affine (i j:Fin 4) (A L:Four k) :=
  L^2*curl i j (wr i A L)-2*curl i j L*(wr i A L)^2

theorem curl_mul (i j:Fin 4) (A B:Four k) :
    curl i j (A*B)=A^2*curl i j B+B^2*curl i j A := by
  simp only [curl,wr,pderiv_mul,map_add]
  ring

theorem curl_sq (i j:Fin 4) (A B:Four k) :
    curl i j (A^2*B)=A^4*curl i j B+2*A^2*curl i j A*B^2 := by
  rw [curl_mul i j,pow_two A,curl_mul]
  ring

theorem mark_lower {P:Four k} (i:Fin 4) (h:(«X» 0-C ξ)^(n+1)∣P) :
    («X» 0-C ξ)^n ∣ pderiv i P := by
  obtain ⟨Q,rfl⟩ := h
  rw [pderiv_mul,Derivation.leibniz_pow,Nat.add_sub_cancel,nsmul_eq_mul,pow_succ]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)

theorem wr_dvd [CharP k 2130706433] (hi:i≠0)
    (h:(«X» 0-C ξ)^n ∣ M*A-B*L) :
    («X» 0-C ξ)^n ∣ M^2*wr i A L-L^2*wr i B M := by
  have ht := mark_diff hi h
  convert dvd_sub (dvd_mul_of_dvd_right ht (M*L))
    (dvd_mul_of_dvd_right h (L*pderiv i M+M*pderiv i L)) using 1
  simp only [wr,map_sub,pderiv_mul]
  ring

theorem curl_dvd [CharP k 2130706433] (hi:i≠0) (j:Fin 4)
    (h:(«X» 0-C ξ)^(n+1) ∣ A-B) :
    («X» 0-C ξ)^n ∣ curl i j A-curl i j B := by
  have hp := mark_lower j h
  have hq := mark_diff hi hp
  have hr := (pow_dvd_pow _ (Nat.le_succ n)).trans h
  have hs := mark_diff hi hr
  convert dvd_sub (dvd_add (dvd_mul_of_dvd_right hq A) (dvd_mul_of_dvd_left hr (pderiv i (pderiv j B))))
    (dvd_add (dvd_mul_of_dvd_right hs (pderiv j A)) (dvd_mul_of_dvd_left hp (pderiv i B))) using 1
  simp only [curl,wr,map_sub]
  ring

theorem transport_dvd [CharP k 2130706433] (hi:i≠0)
    (he : affine i j A L = 0) (h:(«X» 0-C ξ)^(n+1) ∣ M*A-B*L) :
    («X» 0-C ξ)^n ∣ L^6*affine i j B M := by
  have hv := wr_dvd hi h
  have hu := curl_dvd hi j hv
  have hw := (pow_dvd_pow _ (Nat.le_succ n)).trans hv
  have hd := dvd_mul_of_dvd_right hw
    (2*(M^2*curl i j L + L^2*curl i j M)*(M^2*wr i A L+L^2*wr i B M))
  have hz := dvd_mul_of_dvd_right hu (M^2*L^2)
  convert dvd_sub hd hz using 1
  rw [curl_sq,curl_sq]
  unfold affine at he ⊢
  linear_combination M^6*he

end Tag
end
section
namespace Tag
variable {i j:Fin 4} {A B L M:Four k} {a b:Axis k} {ξ:k} {n:ℕ}

theorem drop {R:Type} [CommRing R] [IsDomain R] {u v p:R} (hp:Prime p) (m n:ℕ)
    (h:p^(m+n) ∣ u*v) (hu:¬p^m∣u) : p^n∣v := by
  induction m generalizing u with
  | zero => exact False.elim (hu (by simp))
  | succ m ih =>
    by_cases ha : p∣u
    · obtain ⟨u,rfl⟩ := ha
      rw [Nat.succ_add,pow_succ',mul_assoc] at h
      exact ih ((mul_dvd_mul_iff_left hp.ne_zero).mp h)
        (fun he => hu (by rw [pow_succ']; exact mul_dvd_mul_left _ he))
    exact hp.pow_dvd_of_dvd_mul_left n ha
      (dvd_trans (pow_dvd_pow _ (by omega : n≤m+1+n)) h)

theorem drop_mul {R:Type} [CommRing R] [IsDomain R] {u v p:R} (hp:Prime p) (m n j:ℕ)
    (h:p^(m*j+n) ∣ u^j*v) (hu:¬p^m∣u) : p^n∣v := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.mul_succ,add_comm (m*j),add_assoc,pow_succ',mul_assoc] at h
    exact ih (drop hp _ _ h hu)

theorem wr_bound (i:Fin 4) (A L:Four k) :
    degreeOf 0 (wr i A L) ≤ degreeOf 0 A + degreeOf 0 L := by
  apply (degreeOf_sub_le ..).trans
  apply max_le
  · apply (degreeOf_mul_le ..).trans
    have := part_cap A 0 i
    omega
  apply (degreeOf_mul_le ..).trans
  have := part_cap L 0 i
  omega

theorem curl_bound (i j:Fin 4) (A:Four k) :
    degreeOf 0 (curl i j A) ≤ 2*degreeOf 0 A := by
  apply (wr_bound ..).trans
  have := part_cap A 0 j
  omega

theorem affine_bound (i j:Fin 4) (A L:Four k) :
    degreeOf 0 (affine i j A L) ≤ 2*degreeOf 0 A+4*degreeOf 0 L := by
  apply (degreeOf_sub_le ..).trans
  have hw := wr_bound i A L
  apply max_le
  · apply (degreeOf_mul_le ..).trans
    exact (Nat.add_le_add (degreeOf_pow_le ..) (curl_bound ..)).trans (by omega)
  have ht : degreeOf 0 (2:Four k)=0 := by
    rw [show (2:Four k)=C 2 from (map_ofNat C 2).symm,degreeOf_C]
  apply (degreeOf_mul_le ..).trans
  exact (Nat.add_le_add ((degreeOf_mul_le ..).trans (Nat.add_le_add ht.le (curl_bound ..)))
    (degreeOf_pow_le ..)).trans (by omega)

theorem MatchUp.flat [CharP k 2130706433]
    (h:MatchUp ξ a b F A B L) (hi:i=2 ∨ i=3)
    (he:affine i j A L=0) : affine i j (echo a b F 0) (echo a b F 2)=0 := by
  have hh := transport_dvd (n:=297353215) (by rcases hi with rfl|rfl <;> decide) he h.lower
  have hd := drop_mul (mark_scale ξ).prime 3000001 279353209 6 hh h.live
  apply mark_zero hd
  apply (affine_bound ..).trans_lt
  have := h.bound 0
  have := h.bound 2
  omega

end Tag
end
section
namespace Tag
variable {i j:Fin 4} {A B:Four k} {a:Axis k}

theorem part_slot (h:j≠i) (z:k) (A:Four k) :
    pderiv j (slot i z A)=slot i z (pderiv j A) := by
  have hx (m:Fin 4) : pderiv j (slot i z («X» m))=slot i z (pderiv j («X» m)) := by
    by_cases ht:m=i
    · subst m;simp [pderiv_X,slot,h,Ne.symm h]
    by_cases hm:m=j <;> simp [pderiv_X,slot,ht,Pi.single_apply,hm,h]
  induction A using MvPolynomial.induction_on with
  | C c => simp [slot]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P u hp => rw [map_mul,pderiv_mul,hp,hx,pderiv_mul,map_add,map_mul,map_mul]

theorem frozen_part (h:degreeOf i A=0) : pderiv i A=0 := by
  apply MvPolynomial.ext
  intro m
  have hz : A.coeff (m+Finsupp.single i 1)=0 := by
    by_contra hn
    have hh := monomial_le_degreeOf i (mem_support_iff.mpr hn)
    simp [h] at hh
  simp [coeff_pderiv,hz]

theorem part_slot_eq (z:k) (A:Four k) : pderiv i (slot i z A)=0 :=
  frozen_part (Nat.eq_zero_of_le_zero ((slot_degree z A).trans_eq (if_pos rfl)))

theorem part_other (p:Polynomial k) (h:j≠i) : pderiv j (weight i p)=0 :=
  frozen_part (weight_zero h p)

theorem part_twist (h:j≠i) (a:Axis k) (A:Four k) :
    pderiv j (twist a i A)=twist a i (pderiv j A) := by
  simp only [twist,pderiv_mul,map_add,map_sub,part_slot h,part_other _ h,zero_mul,zero_add]

theorem part_weight (p:Polynomial k) : pderiv i (weight i p)=weight i p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [weight,Polynomial.eval₂_add,map_add] at *
    rw [hp,hq]
  | monomial n c =>
    rw [weight,Polynomial.eval₂_monomial,pderiv_mul,pderiv_C,zero_mul,zero_add,
      Derivation.leibniz_pow,nsmul_eq_mul,pderiv_X_self,smul_eq_mul,mul_one,weight,
      Polynomial.derivative_monomial,Polynomial.eval₂_monomial,map_mul,map_natCast]
    ring

def Light (a:Axis k) := a.U.natDegree≤360 ∧ a.V.natDegree≤360
def twistWr (a:Axis k) (i:Fin 4) := wr i (weight i a.V) (weight i a.U)
theorem Light.nonzero [Infinite k] [CharP k 2130706433] (h:Light a) (i:Fin 4) :
    twistWr a i≠0 := by
  intro he
  rw [twistWr,wr,part_weight,part_weight] at he
  have hh : a.V.derivative*a.U=a.V*a.U.derivative := by
    apply Polynomial.funext
    intro z
    have ht := congrArg (MvPolynomial.eval (fun _:Fin 4 => z)) he
    rw [map_sub,map_mul,map_mul,eval_weight,eval_weight,eval_weight,eval_weight,
      map_zero,sub_eq_zero] at ht
    rw [Polynomial.eval_mul,Polynomial.eval_mul,mul_comm]
    exact ht
  obtain ⟨c,hc⟩ := QuadTaylor.Singular.Fine.proportional_of_wronskian a.active
    (h.2.trans_lt Dp) (h.1.trans_lt Dp) hh
  exact a.sparse c (sub_eq_zero.mpr hc)

theorem twistWr_part (h:j≠i) (a:Axis k) : pderiv j (twistWr a i)=0 := by
  simp only [twistWr,wr,part_weight,pderiv_mul,map_sub,part_other _ h,zero_mul,mul_zero,
    add_zero,sub_self]

end Tag
end
section
namespace Tag
variable {i j l:Fin 4} {A B:Four k} {a b:Axis k}

theorem affine_eq [Infinite k] (h:degreeOf i A≤1) :
    A = slot i 0 A+«X» i*(slot i 1 A-slot i 0 A) := by
  apply MvPolynomial.funext
  intro f
  rw [map_add,map_mul,eval_X,map_sub,eval_slot,eval_slot,←eval_interp f (f i) h]
  simp

theorem wr_affine [Infinite k] (ha:degreeOf i A≤1) (hb:degreeOf i B≤1) :
    wr i A B=slot i 0 B*slot i 1 A-slot i 0 A*slot i 1 B := by
  conv_lhs => rw [affine_eq ha,affine_eq hb]
  simp only [wr,pderiv_mul,map_add,map_sub,part_slot_eq,pderiv_X_self]
  ring

theorem wr_twist [Infinite k] (a:Axis k) (ha:degreeOf i A≤1) (hb:degreeOf i B≤1) :
    wr i (twist a i A) (twist a i B) = twistWr a i * wr i A B := by
  rw [wr_affine ha hb]
  simp only [twist,twistWr,wr,pderiv_mul,map_add,map_sub,part_slot_eq]
  ring

theorem twist_curl [Infinite k] (a:Axis k) (h:j≠i)
    (ha:degreeOf i A≤1) (hb:degreeOf i B≤1) :
    curl i j (wr i (twist a i A) (twist a i B))=0 := by
  have hp : pderiv i (wr i A B)=0 := by
    rw [wr_affine ha hb]
    simp only [map_sub,pderiv_mul,part_slot_eq,zero_mul,mul_zero,add_zero,sub_zero]
  have h₁ : curl i j (wr i A B)=0 := by
    rw [curl,wr,pderiv_comm i j,hp,map_zero,mul_zero,mul_zero,sub_zero]
  have h₂ : curl i j (twistWr a i)=0 := by
    rw [curl,wr,twistWr_part h,map_zero,mul_zero,zero_mul,sub_zero]
  rw [wr_twist a ha hb,curl_mul,h₁,h₂,mul_zero,mul_zero,add_zero]

theorem twist_subset [Infinite k] (h:j≠i) (a:Axis k)
    (ha:degreeOf i A≤1) (hb:degreeOf i B≤1) (he:wr j (twist a i A) (twist a i B)=0) :
    wr j A B=0 := by
  apply MvPolynomial.funext_set (fun l:Fin 4 => if l=i then a.tag '' Domain a else Set.univ)
  · intro l; split
    · exact a.dense
    exact Set.infinite_univ
  intro v hv
  have hh : v i∈a.tag '' Domain a := by simpa using hv i (Set.mem_univ _)
  obtain ⟨z,hz,hzv⟩ := hh
  let f := Function.update v i z
  have hf : f i∈Domain a := by simpa [f] using hz
  have hx : Function.update f i (a.tag (f i))=v := by simp [f,hzv]
  have he₁ : degreeOf i (pderiv j A)≤1 := (part_cap ..).trans (by omega)
  have he₂ : degreeOf i (pderiv j B)≤1 := (part_cap ..).trans (by omega)
  unfold wr at he ⊢
  rw [part_twist h,part_twist h] at he
  apply_fun MvPolynomial.eval f at he
  simp only [map_mul,map_sub,map_zero,eval_twist a f ha hf,eval_twist a f hb hf,
    eval_twist a f he₁ hf,eval_twist a f he₂ hf,hx] at he
  rw [map_zero]
  apply mul_left_cancel₀ (pow_ne_zero 2 (show a.U.eval (f i)≠0 from hf))
  simp only [map_mul,map_sub]
  linear_combination he

end Tag
end
section
namespace Tag
variable [Infinite k] [CharP k 2130706433]
variable {i j l:Fin 4} {A B:Four k} {a b:Axis k}

theorem swap_pull (a b:Axis k) (ha:Short A) :
    pull a b A=twist b 3 (twist a 2 A) := by
  apply MvPolynomial.funext_set ![Set.univ,Set.univ,Domain a,Domain b]
  · intro i
    fin_cases i
    · exact Set.infinite_univ
    · exact Set.infinite_univ
    · exact a.domain
    exact b.domain
  intro v hv
  have hu : v 2∈Domain a := hv 2 (Set.mem_univ _)
  have ht : v 3∈Domain b := hv 3 (Set.mem_univ _)
  have e₁ := (twist_degree b (by decide : (2:Fin 4)≠3) A).trans ha.2.1
  have e₂ := (twist_degree a (by decide : (3:Fin 4)≠2) A).trans ha.2.2
  rw [pull,eval_twist a v e₁ hu,eval_twist b v e₂ ht,
    eval_twist b _ ha.2.2 (by simpa using ht),
    eval_twist a _ ha.2.1 (by simpa using hu)]
  simp only [Function.update_of_ne (by decide : (3:Fin 4)≠2),
    Function.update_of_ne (by decide : (2:Fin 4)≠3)]
  rw [Function.update_comm (by decide : (2:Fin 4)≠3)]
  ring

theorem reflect (hij:j≠i) (hil:i≠l) (hjl:j≠l) (hl:Light a) (b:Axis k)
    (ha:degreeOf i A≤1) (ha':degreeOf l A≤1) (hb:degreeOf i B≤1) (hb':degreeOf l B≤1)
    (hn:wr i A B≠0)
    (he:affine i j (twist a i (twist b l A)) (twist a i (twist b l B))=0) :
    curl i j B=0 := by
  have h₁ := (twist_degree b hil A).trans ha
  have h₂ := (twist_degree b hil B).trans hb
  have ht : (2:Four k)≠0 := by
    have hv : (2:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
    rw [show (2:Four k)=C (2:k) by simp [map_ofNat]]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr hv
  rw [affine,twist_curl a hij h₁ h₂,mul_zero,zero_sub,neg_eq_zero,wr_twist a h₁ h₂] at he
  have hh := mul_ne_zero (hl.nonzero i) (mt (twist_subset hil b ha' hb') hn)
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hh))).resolve_left ht
  have h₃ : degreeOf i (pderiv j (twist b l B))≤1 := (part_cap ..).trans (by omega)
  have h₄ : degreeOf l (pderiv j B)≤1 := (part_cap ..).trans (by omega)
  rw [curl,part_twist hij,wr_twist a h₃ h₂,part_twist hjl] at hc
  exact twist_subset hil b h₄ hb' ((mul_eq_zero.mp hc).resolve_left (hl.nonzero i))

theorem reflect_both (hi:i=2 ∨ i=3) (hj:j=0 ∨ j=1)
    (ha:Light a) (hb:Light b) (hA:Short A) (hB:Short B)
    (hn:wr i A B≠0) (he:affine i j (pull a b A) (pull a b B)=0) :
    curl i j B=0 := by
  have h₂:j≠2 := by rcases hj with rfl|rfl <;> decide
  have h₃:j≠3 := by rcases hj with rfl|rfl <;> decide
  rcases hi with rfl|rfl
  · exact reflect h₂ (by decide : (2:Fin 4)≠3) h₃ ha b hA.2.1 hA.2.2 hB.2.1 hB.2.2 hn he
  rw [swap_pull a b hA,swap_pull a b hB] at he
  exact reflect h₃ (by decide : (3:Fin 4)≠2) h₂ hb a hA.2.2 hA.2.1 hB.2.2 hB.2.1 hn he

end Tag
end
section
namespace Tag
variable {i:Fin 4}

theorem part_embed (hi:i=2 ∨ i=3) (A:Four k) :
    pderiv i (embed k A)=embed k (pderiv i A) := by
  have hx (j:Fin 4) : pderiv i (embed k («X» j))=embed k (pderiv i («X» j)) := by
    rcases hi with rfl|rfl <;> fin_cases j <;> simp [embed,pderiv_X,Pi.single_apply]
  induction A using MvPolynomial.induction_on with
  | C c => simp [embed]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P u hp => rw [map_mul,pderiv_mul,hp,hx,pderiv_mul,map_add,map_mul,map_mul]

theorem part_live (hd:degreeOf i F=1) : pderiv i F≠0 := by
  have hF:F≠0 := by intro h; simp [h] at hd
  obtain ⟨m,hm,ht⟩ := exists_mem_eq_sup F.support (support_nonempty.mpr hF) (fun m => m i)
  rw [←degreeOf_eq_sup,hd] at ht
  let e:=m-Finsupp.single i 1
  have he : e+Finsupp.single i 1=m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr ht.le)
  have hb:e i=0 := by
    have hh := congrArg (fun u:Fin 4→₀ ℕ => u i) he
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hh
    omega
  intro h
  have hc : (pderiv i F).coeff e=0 := by rw [h];rfl
  rw [coeff_pderiv,he,hb] at hc
  exact mem_support_iff.mp hm (by simpa using hc)

theorem cross_deriv (h:Surface F) (hi:i=2 ∨ i=3)
    (h₁:wr i (rate F 1) (rate F 2)=0) (h₀:wr i (rate F 0) (rate F 2)=0) :
    embed k (rate F 2)*pderiv i F = embed k (pderiv i (rate F 2))*F := by
  have hx : pderiv i («X» 1:Poly k)=0 := by
    rcases hi with rfl|rfl <;> simp [pderiv_X,Pi.single_apply]
  have he₁ := congrArg (embed k) (sub_eq_zero.mp h₁)
  have he₀ := congrArg (embed k) (sub_eq_zero.mp h₀)
  simp only [map_mul] at he₁ he₀
  have hp := congrArg (pderiv i) h.rate_eq
  rw [hp]
  conv_rhs => rhs;rw [h.rate_eq]
  simp only [pow_two,map_add,pderiv_mul,part_embed hi,hx,mul_zero,zero_mul,add_zero]
  linear_combination «X» 1*he₁ + he₀

theorem bottom_live [CharP k 2130706433] (h:Scene Γ g S T I site value F)
    (hi:i=2 ∨ i=3) (h₁:wr i (rate F 1) (rate F 2)=0) :
    wr i (rate F 0) (rate F 2)≠0 := by
  intro h₀
  have hd : degreeOf i F=1 := hi.elim (fun e=>e.symm ▸ h.first) (fun e=>e.symm ▸ h.second)
  have he := cross_deriv h.bounds hi h₁ h₀
  have hn : embed k (rate F 2)≠0 := by
    intro hz
    have hh := forward_embed (rate F 2)
    rw [hz,map_zero] at hh
    exact h.rate_ne (Polynomial.C_eq_zero.mp hh.symm)
  have ht := (h.prime.dvd_or_dvd (he.symm ▸ dvd_mul_left F (embed k (pderiv i (rate F 2)))))
  rcases ht with ha|ha
  · have hu := degree_dvd ha hn 1
    have hl := (degree_embed (rate F 2) 1)
    exact (by have : degreeOf 1 (embed k (rate F 2))≤0 := hl;have := h.velocity;omega)
  have hu := degree_dvd ha (part_live hd) i
  have hh := part_bound F i i
  simp [hd] at hh hu
  omega

end Tag
end
section
namespace Tag
variable {k : Type} [Field k] [CharP k 2130706433]
variable {P Q D A B : Four k} {i : Fin 4}

private theorem fix_axis (h : degreeOf i P<2130706433) (hd : P∣pderiv i P) :
    degreeOf i P=0 := by
  by_contra! hn
  have hP : P≠0 := by rintro rfl;simp at hn
  have hp : 0<degreeOf i P := Nat.pos_of_ne_zero hn
  have hz : pderiv i P=0 := by
    by_contra hh
    exact (show degreeOf i (pderiv i P)<degreeOf i P by have := part_cap P i i;simp at this;omega).not_ge (by
      obtain ⟨R,hR⟩ := hd
      have hR' : R≠0 := right_ne_zero_of_mul (hR ▸ hh)
      rw [hR,degreeOf_mul_eq hP hR'];omega)
  obtain ⟨m,hm,ht⟩ := Finset.exists_mem_eq_sup P.support
    (support_nonempty.mpr hP) (fun m => m i)
  rw [←degreeOf_eq_sup] at ht
  let e := m-Finsupp.single i 1
  have he : e+Finsupp.single i 1=m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hm' : e i + 1 = m i := by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun u : Fin 4 →₀ ℕ => u i) he
  have hc : (m i:k)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    exact fun e => (show m i<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) e)
  have hx : (pderiv i P).coeff e=0 := by rw [hz];rfl
  rw [coeff_pderiv,he,←Nat.cast_succ,show (e i).succ=m i by omega] at hx
  exact (mul_ne_zero (mem_support_iff.mp hm) hc) hx

private theorem factor_axis (hd : D≠0) (h : degreeOf i (D*P)<2130706433) :
    degreeOf i P<2130706433 := by
  by_cases hz : P=0
  · simp [hz]
  rw [degreeOf_mul_eq hd hz] at h;omega

theorem fixed_fraction (hd : D≠0) (hr : IsRelPrime P Q)
    (hp : degreeOf i (D*P)<2130706433) (hq : degreeOf i (D*Q)<2130706433)
    (h : pderiv i (D*P)*(D*Q)=(D*P)*pderiv i (D*Q)) :
    degreeOf i P=0 ∧ degreeOf i Q=0 := by
  have hx : pderiv i P*Q=P*pderiv i Q := by
    rw [pderiv_mul,pderiv_mul] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination h
  exact ⟨fix_axis (factor_axis hd hp) (hr.dvd_of_dvd_mul_right ⟨_,hx⟩),
    fix_axis (factor_axis hd hq) (hr.symm.dvd_of_dvd_mul_left ⟨_,hx.symm.trans (mul_comm ..)⟩)⟩

def Pure (P:Four k) := degreeOf 0 P=0 ∧ degreeOf 1 P=0

structure Ribbon (P:Four k) : Prop where
  label : ∀ i:Fin 4,i=2 ∨ i=3 → degreeOf i P≤1
  time : ∀ j:Fin 4,j=0 ∨ j=1 → degreeOf j P<2130706433
  split : ∀ i j:Fin 4,i=2 ∨ i=3 → j=0 ∨ j=1 → curl i j P=0

theorem Ribbon.prime (h:Ribbon P) (hp:Prime P) : Fixed P ∨ Pure P := by
  by_cases hs:Fixed P
  · exact Or.inl hs
  have ht:∃ i:Fin 4,(i=2 ∨ i=3) ∧ degreeOf i P≠0 := by
    by_contra! hh
    exact hs ⟨hh 2 (.inl rfl),hh 3 (.inr rfl)⟩
  obtain ⟨i,hi,hn⟩ := ht
  have hh (j:Fin 4) (hj:j=0 ∨ j=1) : degreeOf j P=0 := by
    have he := sub_eq_zero.mp (h.split i j hi hj)
    have hd : P∣pderiv j P*pderiv i P := ⟨_,he.symm⟩
    exact fix_axis (h.time j hj) ((hp.dvd_or_dvd hd).resolve_right
      (fun hu => hn (fix_axis ((h.label i hi).trans_lt Dp) hu)))
  exact Or.inr ⟨hh 0 (.inl rfl),hh 1 (.inr rfl)⟩

theorem Ribbon.left (h:Ribbon (P*Q)) (hp:P≠0) (hq:Q≠0) : Ribbon P := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have := h.label i hi
    rw [degreeOf_mul_eq hp hq] at this
    omega
  · intro j hj
    have := h.time j hj
    rw [degreeOf_mul_eq hp hq] at this
    omega
  intro i j hi hj
  have ht := h.split i j hi hj
  rw [curl_mul] at ht
  by_cases he:degreeOf i P=0
  · rw [curl,wr,pderiv_comm i j,frozen_part he,map_zero,mul_zero,mul_zero,sub_zero]
  have hm := h.label i hi
  rw [degreeOf_mul_eq hp hq] at hm
  have hh:degreeOf i Q=0 := by omega
  have hz:curl i j Q=0 := by
    rw [curl,wr,pderiv_comm i j,frozen_part hh,map_zero,mul_zero,mul_zero,sub_zero]
  rw [hz,mul_zero,zero_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hq)

theorem Ribbon.right (h:Ribbon (P*Q)) (hp:P≠0) (hq:Q≠0) : Ribbon Q :=
  (show Ribbon (Q*P) by rw [mul_comm];exact h).left hq hp

theorem Fixed.mul (h:Fixed P) (g:Fixed Q) : Fixed (P*Q) :=
  ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw [h.1,g.1])),
   Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw [h.2,g.2]))⟩
theorem Pure.mul (h:Pure P) (g:Pure Q) : Pure (P*Q) :=
  ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw [h.1,g.1])),
   Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw [h.2,g.2]))⟩

theorem Ribbon.factor (h:Ribbon P) (hp:P≠0) :
    ∃ U V:Four k,P=U*V ∧ Pure U ∧ Fixed V := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hp rfl)
  | h₂ f hu =>
    have hz (i:Fin 4) : degreeOf i f=0 := by
      obtain ⟨R,hR⟩ := show f∣1 from hu.dvd
      have hr : R≠0 := right_ne_zero_of_mul (hR ▸ one_ne_zero)
      have hh := degreeOf_mul_eq (n:=i) hu.ne_zero hr
      rw [←hR,degreeOf_one] at hh
      omega
    exact ⟨f,1,(mul_one _).symm,⟨hz _,hz _⟩,by simp [Fixed]⟩
  | h₃ f p hl ht ih =>
    obtain ⟨U,V,e,hU,hV⟩ := ih (h.right ht.ne_zero hl) hl
    rcases (h.left ht.ne_zero hl).prime ht with hc|hc
    · exact ⟨U,p*V,by rw [e,mul_left_comm],hU,hc.mul hV⟩
    exact ⟨p*U,V,by rw [e,mul_assoc],hc.mul hU,hV⟩

end Tag
end
section
namespace Tag
variable [Infinite k] [CharP k 2130706433]
variable {P Q A B L J:Four k} {a b:Axis k} {ξ:k}

structure Layout (F:Poly k) : Prop where
  form : ∃ K D U V:Four k, Pure K ∧ Fixed D ∧ Fixed U ∧ Fixed V ∧ IsRelPrime U V ∧
    rate F 1=K*D*U ∧ rate F 2=K*D*V

theorem MatchUp.layout (h:MatchUp ξ a b F A B L) (hf:Scene Γ g S T I site value F)
    (hd:weightedTotalDegree total F≤16) (ha:Light a) (hb:Light b)
    (hu:B=J*P) (hv:L=J*Q) (hp:Fixed P) (hq:Fixed Q)
    (he:∀ i j:Fin 4,i=2 ∨ i=3 → j=0 ∨ j=1 → affine i j A L=0) :
    Layout F := by
  have hm (i:Fin 4) (hi:i=2 ∨ i=3) : wr i (rate F 1) (rate F 2)=0 := by
    rw [wr,←h.slope hf hd hu hv hp hq hi,mul_comm (rate F 1),sub_self]
  have hs (n:ℕ) (i:Fin 4) (hi:i=2 ∨ i=3) : degreeOf i (rate F n)≤1 := by
    rcases hi with rfl|rfl
    · exact (hf.bounds.short n).2.1
    exact (hf.bounds.short n).2.2
  have hh : Ribbon (rate F 2) := by
    refine ⟨hs 2,?_,?_⟩
    · intro j hj
      rcases hj with rfl|rfl
      · exact (hf.rate_x hd 2).trans_lt Dp
      exact (hf.bounds.short 2).1.trans_lt Dp
    intro i j hi hj
    exact reflect_both hi hj ha hb (hf.bounds.short _) (hf.bounds.short _)
      (bottom_live hf hi (hm i hi)) (h.flat hi (he i j hi hj))
  letI : GCDMonoid (Four k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨U,V,hU,hV,hr⟩ := extract_gcd (rate F 1) (rate F 2)
  let E := gcd (rate F 1) (rate F 2)
  change rate F 1=E*U at hU
  change rate F 2=E*V at hV
  have h₀ := hV ▸ hf.rate_ne
  have hE:E≠0 := left_ne_zero_of_mul h₀
  have hr' := gcd_isUnit_iff_isRelPrime.mp hr
  have hc (i:Fin 4) (hi:i=2 ∨ i=3) : degreeOf i V=0 ∧ degreeOf i U=0 := by
    refine fixed_fraction hE hr'.symm ?_ ?_ ?_
    · rw [←hV]; exact (hs 2 i hi).trans_lt Dp
    · rw [←hU]; exact (hs 1 i hi).trans_lt Dp
    rw [←hU,←hV]
    exact h.slope hf hd hu hv hp hq hi
  have h₂ := hc 2 (.inl rfl)
  have h₃ := hc 3 (.inr rfl)
  rw [hV] at hh
  obtain ⟨K,D,hKD,hK,hD⟩ := (hh.left hE (right_ne_zero_of_mul h₀)).factor hE
  exact ⟨K,D,U,V,hK,hD,⟨h₂.2,h₃.2⟩,⟨h₂.1,h₃.1⟩,hr',
    hU.trans (congrArg (·*U) hKD),hV.trans (congrArg (·*V) hKD)⟩

end Tag
end
section
namespace Tag
variable {i j:Fin 4} {A B E L M N Q:Four k} {a b:Axis k} {ξ:k} {n:ℕ}

def det (A B L:Four k) := B^2-4*A*L
def change (i j:Fin 4) (E L:Four k) := L^2*curl i j E-2*curl i j L*E^2
def flux (i:Fin 4) (A B L:Four k) :=
  2*L*change i 0 (det A B L) L - B*change i 1 (det A B L) L

theorem det_dvd (h₀:(«X» 0-C ξ)^n∣N*A-E*L) (h₁:(«X» 0-C ξ)^n∣N*B-M*L) :
    («X» 0-C ξ)^n∣N^2*det A B L-L^2*det E M N := by
  convert dvd_sub (dvd_mul_of_dvd_left h₁ (N*B+M*L))
    (dvd_mul_of_dvd_right h₀ (4*N*L)) using 1
  unfold det
  ring

theorem change_dvd [CharP k 2130706433] (hi:i≠0) (j:Fin 4)
    (he:(«X» 0-C ξ)^(n+1)∣N^2*E-L^2*Q) :
    («X» 0-C ξ)^n∣L^6*change i j Q N-N^6*change i j E L := by
  have hu := curl_dvd hi j he
  have hw := (pow_dvd_pow _ (Nat.le_succ n)).trans he
  have hd := dvd_mul_of_dvd_right hw
    (2*(N^2*curl i j L + L^2*curl i j N)*(N^2*E+L^2*Q))
  have hz := dvd_mul_of_dvd_right hu (N^2*L^2)
  convert dvd_sub hd hz using 1
  rw [curl_sq,curl_sq]
  unfold change
  ring

theorem flux_dvd [CharP k 2130706433] (hi:i≠0)
    (h₀:(«X» 0-C ξ)^(n+1)∣N*A-E*L) (h₁:(«X» 0-C ξ)^(n+1)∣N*B-M*L)
    (hh:flux i A B L=0) :
    («X» 0-C ξ)^n∣L^7*flux i E M N := by
  have hv := det_dvd h₀ h₁
  have ha := dvd_mul_of_dvd_right (change_dvd hi 0 hv) (2*N*L)
  have hb := dvd_mul_of_dvd_right (change_dvd hi 1 hv) (N*B)
  have hc := dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.le_succ n)).trans h₁)
    (L^6*change i 1 (det E M N) N)
  convert dvd_add (dvd_sub ha hb) hc using 1
  unfold flux at *
  linear_combination N^7*hh

theorem const_degree (m:ℕ) : degreeOf 0 (m:Four k)=0 := by
  rw [show (m:Four k)=C (m:k) by rw [map_natCast]]
  exact degreeOf_C ..

theorem times_degree (m:ℕ) (A:Four k) :
    degreeOf 0 ((m:Four k)*A) ≤ degreeOf 0 A :=
  (degreeOf_mul_le ..).trans (by rw [const_degree,zero_add])

theorem det_cap (ha:degreeOf 0 A≤n) (hb:degreeOf 0 B≤n) (hl:degreeOf 0 L≤n) :
    degreeOf 0 (det A B L) ≤ 2*n := by
  apply (degreeOf_sub_le ..).trans
  apply max_le
  · exact (degreeOf_pow_le ..).trans (by omega)
  have ht : degreeOf 0 (4*A) ≤ degreeOf 0 A := by simpa using times_degree 4 A
  exact (degreeOf_mul_le ..).trans (by omega)

theorem change_cap (i j:Fin 4) (he:degreeOf 0 E≤2*n) (hl:degreeOf 0 L≤n) :
    degreeOf 0 (change i j E L) ≤ 6*n := by
  apply (degreeOf_sub_le ..).trans
  have ht : degreeOf 0 (2*curl i j L)≤degreeOf 0 (curl i j L) := by simpa using times_degree 2 (curl i j L)
  apply max_le
  · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_pow_le ..) (curl_bound ..)).trans (by omega))
  exact (degreeOf_mul_le ..).trans ((Nat.add_le_add (ht.trans (curl_bound ..)) (degreeOf_pow_le ..)).trans (by omega))

theorem MatchUp.flux_zero [CharP k 2130706433]
    (h:MatchUp ξ a b F A B L) (hi:i=2 ∨ i=3) (hh:flux i A B L=0) :
    flux i (echo a b F 0) (echo a b F 1) (echo a b F 2)=0 := by
  have hx := flux_dvd (n:=297353215) (by rcases hi with rfl|rfl <;> decide) h.lower h.upper hh
  have hd := drop_mul (mark_scale ξ).prime 3000001 276353208 7 hx h.live
  apply mark_zero hd
  have hu := det_cap (h.bound 0) (h.bound 1) (h.bound 2)
  have ht : degreeOf 0 (2*echo a b F 2)≤3000000 := by
    simpa using (times_degree 2 (echo a b F 2)).trans (h.bound 2)
  apply (degreeOf_sub_le ..).trans_lt
  exact max_lt
    ((degreeOf_mul_le ..).trans_lt ((Nat.add_le_add ht
      (change_cap i 0 hu (h.bound 2))).trans_lt Dp))
    ((degreeOf_mul_le ..).trans_lt ((Nat.add_le_add (h.bound 1)
      (change_cap i 1 hu (h.bound 2))).trans_lt Dp))

end Tag
end
end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
set_option backward.isDefEq.respectTransparency false
section
open Polynomial
variable {K : Type} [Field K] [CharP K 2130706433]
variable {dx dy ds dt d : Derivation ℤ K K} {s m t a b c g j l n z : K}
variable {V W U T M α β γ A B E : K[X]}
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
section
omit [CharP K 2130706433] in
private theorem fixed_X (d : Derivation ℤ K K) : dc d «X»=0 := by
  ext i
  rw [dc_coeff,coeff_X,coeff_zero]
  split <;> simp

omit [CharP K 2130706433] in
private theorem live_radius (p : Secant ds α β V W U T M g j)
    (hw : dc ds W=0) (hm : ds m=0)
    (hF : (V-W).natDegree=2) (hp : IsCoprime (V-W) (U+T))
    (hn : s≠0) (hf : V-W=C s*((«X»-C m)^2-C t)) :
    ds t≠0 := by
  intro hz
  have hd := congrArg (dc ds) hf
  simp only [map_sub,hw,sub_zero,pow_two,Derivation.leibniz,smul_eq_mul,dc_C,
    fixed_X,hm,hz,map_zero,sub_self,mul_zero,add_zero,zero_add] at hd
  have hdv : V-W ∣ dc ds V := by
    rw [hd,hf]
    have hh : C s ∣ C (ds s) := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn)).dvd
    rw [mul_comm _ (C (ds s)),pow_two]
    exact mul_dvd_mul hh (dvd_refl _)
  have hu : V-W ∣ U := by
    apply (isUnit_C.mpr (isUnit_iff_ne_zero.mpr p.nonzero)).dvd_mul_left.mp
    rw [p.ordinate]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hdv M)
  have ht : V-W ∣ T := by
    rw [show T=U-M*(V-W) by linear_combination -p.left]
    exact dvd_sub hu (dvd_mul_left ..)
  have := natDegree_eq_zero_of_isUnit (hp.isUnit_of_dvd (dvd_add hu ht))
  omega

private theorem fixed_shape (hdx : Comm d dx) (hdy : Comm d dy) (hm : d m=0)
    (hv : dc d V=0)
    (h : V=C (dx m)+«X»*C (dy m)+C a*(«X»-C m)^2+C b*(«X»-C m)+C c) :
    d a=0 ∧ d b=0 ∧ d c=0 := by
  rw [h] at hv
  simp only [map_add,map_sub,pow_two,Derivation.leibniz,smul_eq_mul,dc_C,fixed_X,
    hdx m,hdy m,hm,map_zero,mul_zero,add_zero,zero_add,sub_self] at hv
  have h₀ := congrArg (eval m) hv
  have h₁ := congrArg (eval (m+1)) hv
  have h₂ := congrArg (eval (m-1)) hv
  simp at h₀ h₁ h₂
  refine ⟨?_,?_,h₀⟩
  · apply mul_left_cancel₀ two_ne
    linear_combination h₁+h₂-2*h₀
  · apply mul_left_cancel₀ two_ne
    linear_combination h₁-h₂

structure Radius (dx dy ds dt : Derivation ℤ K K) (V W : K[X])
    (s m t a b c : K) : Prop extends Transport dx dy V W s m t a b c where
  liveS : ds t≠0
  liveT : dt t≠0
  inertS : ds (a-s)=0 ∧ ds b=0 ∧ ds (c+s*t)=0
  inertT : dt a=0 ∧ dt b=0 ∧ dt c=0

theorem radius (h : Axes dx dy ds dt)
    (p : Secant ds α β V W U T M g j) (q : Secant dt α β W V T U M l n)
    (hsW : dc ds W=0) (htV : dc dt V=0) (hc : Center dx dy ds dt α M V W z m)
    (hV : V.natDegree≤2) (hF : (V-W).natDegree=2)
    (hp : IsCoprime (V-W) (U+T)) (hE : IsUnit E)
    (hu : U=2*E*along dx dy V V+A*V+B)
    (ht : T=2*E*along dx dy W W+A*W+B)
    (hu₂ : U^2=α*V^2+β*V+γ) (ht₂ : T^2=α*W^2+β*W+γ) :
    ∃ s t a b c, Radius dx dy ds dt V W s m t a b c := by
  obtain ⟨s,r,t,a,b,c,u⟩ := conic_transport dx dy two_ne hV hF hp hE hu ht hu₂ ht₂
  have hm : m=r := by
    have he := hc.contact
    rw [u.difference] at he
    simp only [pow_two,map_sub,derivative_mul,derivative_X,derivative_C,eval_sub,eval_add,
      eval_C,eval_mul,eval_X,eval_zero,eval_one] at he
    apply mul_left_cancel₀ (mul_ne_zero two_ne u.nonzero)
    linear_combination he
  subst r
  refine ⟨s,t,a,b,c,u,live_radius p hsW hc.staticS hF hp u.nonzero u.difference,?_,?_,
    fixed_shape h.tx h.ty hc.staticT htV u.shape⟩
  · apply live_radius (s:=-s) q htV hc.staticT (by rw [←neg_sub,natDegree_neg,hF])
      (by rw [←neg_sub,add_comm T];exact hp.neg_left) (neg_ne_zero.mpr u.nonzero)
    rw [←neg_sub,u.difference,map_neg,neg_mul]
  · apply fixed_shape h.sx h.sy hc.staticS hsW
    simp only [map_sub,map_add,map_mul]
    linear_combination -u.difference+u.shape

end
section
private theorem compatibility {u : K} (hxy : Comm dx dy) (hu : u≠0)
    (hx : dx u+m*dy u=2*b*u) (hy : dy u=2*a*u) :
    dx a+m*dy a+dy m*a=dy b := by
  have hx' := congrArg dy hx
  have hy' := congrArg dx hy
  have hz (d : Derivation ℤ K K) : d 2=0 := by rw [show (2:K)=1+1 by ring];simp
  simp only [map_add,Derivation.leibniz,smul_eq_mul,hz,hxy u] at hx' hy'
  have h₂ := congrArg dy hy
  simp only [Derivation.leibniz,smul_eq_mul,hz] at h₂
  apply mul_right_cancel₀ (mul_ne_zero two_ne hu)
  linear_combination hx'-hy'-m*h₂-2*a*hx-(dy m-2*b)*hy

private theorem axis_identity {u : K} (hxy : Comm dx dy) (hdx : Comm d dx) (hdy : Comm d dy)
    (hu : d u≠0) (hm : d m=0) (ha : d a=0) (hb : d b=0) (hc : d c=0)
    (hx : dx u+m*dy u=2*b*u) (hy : dy u=2*a*u+2*c) :
    dx a+m*dy a+dy m*a=dy b := by
  have hz : d 2=0 := by rw [show (2:K)=1+1 by ring];simp
  apply compatibility (a:=a) (b:=b) (m:=m) hxy hu
  · have h := congrArg d hx
    simp only [map_add,Derivation.leibniz,smul_eq_mul,hz,hm,hb,hdx u,hdy u] at h
    linear_combination h
  · have h := congrArg d hy
    simp only [map_add,Derivation.leibniz,smul_eq_mul,hz,ha,hc,hdy u] at h
    linear_combination h

theorem Radius.leading (p : Radius dx dy ds dt V W s m t a b c)
    (h : Axes dx dy ds dt) (hm : ds m=0) (hn : dt m=0) :
    dx s+m*dy s= -(dy m)*s := by
  have hh := axis_identity h.xy h.tx h.ty p.liveT hn p.inertT.1
    p.inertT.2.1 p.inertT.2.2 p.base p.vertical
  have h' := axis_identity h.xy h.sx h.sy p.liveS hm p.inertS.1
    p.inertS.2.1 p.inertS.2.2 p.base (by linear_combination p.vertical)
  rw [map_sub,map_sub] at h'
  linear_combination hh-h'

end
end
section
open Polynomial FormalFlow Arrow Vertical
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
variable [CharP k 2130706433] [Infinite k] [Algebra (Form k) K] [IsFractionRing (Form k) K]
local notation "μ" => (algebraMap (Form k) K)
local notation "π₃" => (column 3 μ)
local notation "π₂" => (column 2 μ)
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
private theorem unique_partial {i : Fin 4} {dx dy : Derivation ℤ K K}
    (hx : ∀ F : Form k, dx (μ F)=μ (pderiv i F))
    (hy : ∀ F : Form k, dy (μ F)=μ (pderiv i F)) :
    dx=dy := by
  ext u
  obtain ⟨A,B,hB,h⟩ := IsFractionRing.div_surjective (A:=Form k) u
  have hn : μ B≠0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
    (nonZeroDivisors.ne_zero hB)
  have hh := (hx A).trans (hy A).symm
  rw [(div_eq_iff hn).mp h,Derivation.leibniz,Derivation.leibniz,hx,hy,
    add_left_cancel_iff,smul_eq_mul,smul_eq_mul] at hh
  exact mul_left_cancel₀ hn hh

theorem physical_radius [CharP K 2130706433]
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hQ : Q≠0) (hq : degreeOf 2 Q=0) (hp : degreeOf 2 P≤2)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q)
    (hpz : degreeOf 3 P<2130706433) (hqz : degreeOf 3 Q<2130706433)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (ha : discQuad H≠0)
    (hcut : ¬StrongCut (physicalF σ P Q) (physicalG σ P Q H)) :
    ∃ (dx dy ds dt : Derivation ℤ K K) (V J U W L₁ T M : K[X]) (z m s t a b c : K),
      (∀ F : Form k, dx (μ F)=μ (pderiv 0 F)) ∧ (∀ F : Form k, dy (μ F)=μ (pderiv 1 F)) ∧
      (∀ F : Form k, ds (μ F)=μ (pderiv 2 F)) ∧ (∀ F : Form k, dt (μ F)=μ (pderiv 3 F)) ∧
      Side μ 2 P Q H V J U ∧ Side μ 3 (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H W L₁ T ∧
      (V-W).natDegree=2 ∧ IsCoprime (V-W) (U+T) ∧
      Center dx dy ds dt (π₃ (discQuad H)) M V W z m ∧ U-T=M*(V-W) ∧
      (((physicalF σ P Q).map μ).derivative.eval m=0) ∧
      Radius dx dy ds dt V W s m t a b c ∧ dx s+m*dy s= -(dy m)*s := by
  obtain ⟨dx,dy,ds,dt,V,J,U,W,L₁,T,M,z,m,hx,hy,hds,hdt,p,q,hdeg,hcop,hcenter,hM,heval⟩ :=
    physical_center (K:=K) h hw hh hprime he hc hQ hq hp hvar hpz hqz σ hσ has ha hcut
  have hsep := apart_physical σ hp hq hcut
  have hdet := apart_det h hw hh hprime he hc hq hQ σ hσ has hsep
  have hi : Function.Injective μ := IsFractionRing.injective ..
  have hq' : π₂ Q≠0 := (map_ne_zero_iff _ (left_injective hi)).mpr hQ
  let R := MvPolynomial.map σ P
  let S := MvPolynomial.map σ Q
  have hs' : π₃ S≠0 := (map_ne_zero_iff _ (column_injective hi)).mpr
    ((map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr hQ)
  have hi₃ := column_injective hi
  have hfn : V-W≠0 := by intro hz;simp [hz] at hdeg
  obtain ⟨d₁,d₂,M',g,j,l,n,hd,ht,hw₀,ht₀,hv₀,hu₀,r,r'⟩ :=
    twin_secant h hw he hc hdet hQ hvar hpz hqz σ hσ p q hfn hcop
  have hE := term_cap μ hw (by decide : 7≤1+2*0+3*2)
  have hen : term μ H 0 2≠0 := (map_ne_zero_iff _ hi₃).mpr (part_ne hw hh)
  have ha₀ : π₃ (discQuad H)=term μ H 1 1^2-4*term μ H 0 2*term μ H 2 0 := by
    simp only [term,discQuad,map_mul,map_pow,map_sub,map_ofNat]
  have hz : (term μ H 0 2).natDegree=0 := by
    by_contra hne
    have hE' : (term μ H 0 2).natDegree=1 := by omega
    obtain ⟨hA,hB,hP,hQ',hR⟩ := r.common (dc_right hd _) hE' (dc_right hd _) hw₀ ha₀
      p.trace q.trace p.equation q.equation hcop
    exact primitive (K:=K) hw hh hprime he hc hE' hA hB hP hQ' hR
  have hEz : IsUnit (term μ H 0 2) := by
    rw [eq_C_of_natDegree_eq_zero hz] at hen ⊢
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp hen))
  have hds' : d₁=ds := unique_partial hd hds
  have hdt' : d₂=dt := unique_partial ht hdt
  have hM' : M'=M := mul_right_cancel₀ hfn (r.left.symm.trans hM)
  subst d₁ d₂ M'
  have haxes : Axes dx dy ds dt :=
    ⟨partial_comm hx hy,partial_comm hd hx,partial_comm hd hy,partial_comm ht hx,partial_comm ht hy⟩
  have hσq : degreeOf 2 (MvPolynomial.map σ Q)=0 := (mapped_width σ 2 Q).trans hq
  obtain ⟨s,t,a,b,c,hrad⟩ := radius haxes r r' hw₀ hv₀ hcenter p.width hdeg hcop hEz
    (p.acceleration hx hy (.inl rfl) hq he hq')
    (q.acceleration hx hy (.inr rfl) hσq he hs') p.conic q.conic
  exact ⟨dx,dy,ds,dt,V,J,U,W,L₁,T,M,z,m,s,t,a,b,c,hx,hy,hds,hdt,p,q,hdeg,hcop,hcenter,hM,
    heval,hrad,hrad.leading haxes hcenter.staticS hcenter.staticT⟩
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Tag
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open QuadTaylor QuadTaylor.Singular.Fine.Shore.Flat MvPolynomial
variable {k K : Type} [Field k] [Field K] {A L:Form k}
variable {i j:Fin 4} {ds d:Derivation ℤ K K} {s t m c b:K}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
theorem field_line (ds d:Derivation ℤ K K) (h:Comm ds d)
    (ht:d t=b*t+c) (hb:ds b=0) (hc:ds c=0) : d (ds t)=b*ds t := by
  rw [←h,ht,map_add,Derivation.leibniz,hc,hb,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,add_zero]

theorem scalar_line (ds d:Derivation ℤ K K) (u l:K)
    (hu:u=l*(m^2-t)) (hm:ds m=0) (he:d (ds t)=b*ds t) (hb:ds b=0) :
    let w:=l*ds u-u*ds l
    l^2*(w*ds (d w)-d w*ds w)-2*(l*ds (d l)-d l*ds l)*w^2=0 := by
  dsimp only
  have hx : l*ds u-u*ds l= -(l^2*ds t) := by
    rw [hu,Derivation.leibniz,map_sub,pow_two m,Derivation.leibniz,hm]
    simp only [smul_eq_mul]
    ring
  rw [hx]
  simp only [pow_two,Derivation.leibniz,smul_eq_mul,map_add,map_neg,he,hb]
  ring

variable [Algebra (Form k) K] [IsFractionRing (Form k) K]
local notation "μ" => (algebraMap (Form k) K)

theorem raw_affine (hs:∀ F:Form k,ds (μ F)=μ (pderiv i F))
    (hd:∀ F:Form k,d (μ F)=μ (pderiv j F))
    (hm:ds m=0) (hu:μ A=μ L*(m^2-t))
    (ht:d t=b*t+c) (hb:ds b=0) (hc:ds c=0) : affine i j A L=0 := by
  have he := field_line ds d (partial_comm hs hd) ht hb hc
  have hh := scalar_line ds d (μ A) (μ L) hu hm he hb
  apply (IsFractionRing.injective (Form k) K)
  simp only [hs,hd,←map_sub,←map_mul,←map_pow] at hh
  simp only [affine,curl,wr,map_sub,map_mul,map_pow,map_ofNat,map_zero] at hh ⊢
  exact hh

theorem raw_axes {dx dy:Derivation ℤ K K} {a:K}
    (hs:∀ F:Form k,ds (μ F)=μ (pderiv i F))
    (hx:∀ F:Form k,dx (μ F)=μ (pderiv 0 F))
    (hy:∀ F:Form k,dy (μ F)=μ (pderiv 1 F))
    (hm:ds m=0) (hu:μ A=μ L*(m^2-t))
    (ht:dx t+m*dy t=2*b*t) (hv:dy t=2*a*t+2*c)
    (ha:ds a=0) (hb:ds b=0) (hc:ds c=0) (hj:j=0 ∨ j=1) :
    affine i j A L=0 := by
  have h₂ : ds 2=0 := by
    rw [show (2:K)=1+1 by ring,map_add,Derivation.map_one_eq_zero,add_zero]
  rcases hj with rfl|rfl
  · have he:dx t=(2*b-m*(2*a))*t+ -(m*(2*c)) := by
      rw [hv] at ht
      linear_combination ht
    apply raw_affine hs hx hm hu he <;>
      simp [Derivation.leibniz,h₂,ha,hb,hc,hm]
  exact raw_affine hs hy hm hu hv (by simp [Derivation.leibniz,h₂,ha])
    (by simp [Derivation.leibniz,h₂,hc])

end Aster71.Plane.Cubic.Grid.Arc.Tag
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
set_option backward.isDefEq.respectTransparency false
open Polynomial FormalFlow Arrow Vertical
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
variable [CharP k 2130706433] [Infinite k] [Algebra (Form k) K] [IsFractionRing (Form k) K]
local notation "μ" => (algebraMap (Form k) K)
local notation "π₃" => (column 3 μ)
local notation "π₂" => (column 2 μ)
open Cubic.Grid.Arc.Tag
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
private theorem fraction_zero (u s t m:K) :
    (C u*(C s*(((Polynomial.X:Polynomial K)-C m)^2-C t))).coeff 0 =
      (C u*(C s*(((Polynomial.X:Polynomial K)-C m)^2-C t))).coeff 2 * (m^2-t) := by
  have he : C u*(C s*(((Polynomial.X:Polynomial K)-C m)^2-C t)) =
      C (u*s)*(Polynomial.X:Polynomial K)^2 + C (-(u*s*m*2))*(Polynomial.X:Polynomial K) + C (u*s*(m^2-t)) := by
    simp only [map_mul,map_sub,map_neg,map_pow,map_ofNat]
    ring
  rw [he]
  simp only [coeff_add,coeff_C_mul,coeff_X,coeff_C]
  norm_num


theorem physical_affine [CharP K 2130706433]
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hQ : Q≠0) (hq : degreeOf 2 Q=0) (hp : degreeOf 2 P≤2)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q)
    (hpz : degreeOf 3 P<2130706433) (hqz : degreeOf 3 Q<2130706433)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (ha : discQuad H≠0)
    (hcut : ¬StrongCut (physicalF σ P Q) (physicalG σ P Q H))
    {A L D:Form k} (hd:D≠0)
    (h₀:(physicalF σ P Q).coeff 0=D*A) (h₂:(physicalF σ P Q).coeff 2=D*L)
    (i j:Fin 4) (hi:i=2 ∨ i=3) (hj:j=0 ∨ j=1) : Cubic.Grid.Arc.Tag.affine i j A L=0 := by
  obtain ⟨dx,dy,ds,dt,V,J,U,W,L₁,T,M,z,m,s,t,a,b,c,hx,hy,hds,hdt,p,q,_,_,hz,_,_,hr,_⟩ :=
    physical_radius (K:=K) h hw hh hprime he hc hQ hq hp hvar hpz hqz σ hσ has ha hcut
  let S := MvPolynomial.map σ Q
  let E := π₂ Q*π₃ S
  have hs : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hq
  have hE : E.natDegree=0 := Nat.eq_zero_of_le_zero ((natDegree_mul_le ..).trans
    ((Nat.add_le_add (column_bound μ 2 Q) (column_bound μ 3 S)).trans (by rw [hq,hs])))
  obtain ⟨hF,_⟩ := link p q (RingHom.id K) (m:=μ) rfl
  simp only [Polynomial.map_id] at hF
  change (physicalF σ P Q).map μ=E*(V-W) at hF
  rw [eq_C_of_natDegree_eq_zero hE,hr.difference] at hF
  have ht := fraction_zero (E.coeff 0) s t m
  rw [←hF,coeff_map,coeff_map,h₀,h₂,map_mul,map_mul,mul_assoc] at ht
  have hD : μ D≠0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr hd
  have hu := mul_left_cancel₀ hD ht
  rcases hi with rfl|rfl
  · have hv:dy t=2*(a-s)*t+2*(c+s*t) := by
      rw [hr.vertical]
      ring
    exact raw_axes hds hx hy hz.staticS hu hr.base hv
      hr.inertS.1 hr.inertS.2.1 hr.inertS.2.2 hj
  exact raw_axes hdt hx hy hz.staticT hu hr.base hr.vertical
    hr.inertT.1 hr.inertT.2.1 hr.inertT.2.2 hj

end Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Tag
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open QuadTaylor QuadTaylor.Singular.Fine.Shore.Flat MvPolynomial
variable {k K : Type} [Field k] [Field K] {A L:Form k}
variable {i j:Fin 4}
variable {dx dy ds:Derivation ℤ K K} {s t m c b:K}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
theorem change_scalar (d:Derivation ℤ K K) (l e:K) (he:e=4*l^2*t) :
    l^2*(e*ds (d e)-d e*ds e) - 2*(l*ds (d l)-d l*ds l)*e^2 =
      16*l^6*(t*ds (d t)-d t*ds t) := by
  have hc (D:Derivation ℤ K K):D 4=0 := by
    rw [show (4:K)=1+1+1+1 by ring,map_add,map_add,map_add,Derivation.map_one_eq_zero,add_zero,add_zero,add_zero]
  rw [he]
  simp only [pow_two,Derivation.leibniz,smul_eq_mul,map_add, hc,map_zero]
  ring

theorem horizontal (h:dx t+m*dy t=2*b*t) (hm:ds m=0) (hb:ds b=0) :
    (t*ds (dx t)-dx t*ds t) + m*(t*ds (dy t)-dy t*ds t)=0 := by
  have h₂ : ds 2=0 := by
    rw [show (2:K)=1+1 by ring,map_add,Derivation.map_one_eq_zero,add_zero]
  have hh := congrArg ds h
  simp only [map_add,Derivation.leibniz,smul_eq_mul,hm,hb,h₂] at hh
  linear_combination t*hh - ds t*h

variable [Algebra (Form k) K] [IsFractionRing (Form k) K]
local notation "μ" => (algebraMap (Form k) K)

theorem change_eq {E:Form k} (hs:∀ F:Form k,ds (μ F)=μ (pderiv i F))
    {d:Derivation ℤ K K} (hd:∀ F:Form k,d (μ F)=μ (pderiv j F))
    (he:μ E=4*(μ L)^2*t) :
    μ (change i j E L)=16*(μ L)^6*(t*ds (d t)-d t*ds t) := by
  have hh := change_scalar (ds:=ds) d (μ L) (μ E) he
  simp only [change,curl,wr,map_sub,map_mul,map_pow,map_ofNat,hs,hd] at hh ⊢
  exact hh

theorem raw_flux {B:Form k}
    (hs:∀ F:Form k,ds (μ F)=μ (pderiv i F))
    (hx:∀ F:Form k,dx (μ F)=μ (pderiv 0 F))
    (hy:∀ F:Form k,dy (μ F)=μ (pderiv 1 F))
    (hm:ds m=0) (hu:μ A=μ L*(m^2-t)) (hv:μ B= -2*μ L*m)
    (ht:dx t+m*dy t=2*b*t) (hb:ds b=0) : flux i A B L=0 := by
  have hd : μ (det A B L)=4*(μ L)^2*t := by
    simp only [det,map_sub,map_pow,map_mul,map_ofNat,hv,hu]
    ring
  apply (IsFractionRing.injective (Form k) K)
  unfold flux
  simp only [map_sub,map_mul,map_mul,change_eq hs hx hd,change_eq hs hy hd,hv,map_mul,map_ofNat,map_zero]
  linear_combination 32*(μ L)^7 * horizontal ht hm hb

end Aster71.Plane.Cubic.Grid.Arc.Tag
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
set_option backward.isDefEq.respectTransparency false
open Polynomial FormalFlow Arrow Vertical
open MvPolynomial (degreeOf pderiv weightedTotalDegree)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) (Polynomial k)}
variable [CharP k 2130706433] [Infinite k] [Algebra (Form k) K] [IsFractionRing (Form k) K]
local notation "μ" => (algebraMap (Form k) K)
local notation "π₃" => (column 3 μ)
local notation "π₂" => (column 2 μ)
open Cubic.Grid.Arc.Tag
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
private theorem fraction_pair (u s t m:K) :
    (C u*(C s*(((Polynomial.X:Polynomial K)-C m)^2-C t))).coeff 0 =
      (C u*(C s*(((Polynomial.X:Polynomial K)-C m)^2-C t))).coeff 2 * (m^2-t) ∧
    (C u*(C s*(((Polynomial.X:Polynomial K)-C m)^2-C t))).coeff 1 =
      -2*(C u*(C s*(((Polynomial.X:Polynomial K)-C m)^2-C t))).coeff 2*m := by
  have he : C u*(C s*(((Polynomial.X:Polynomial K)-C m)^2-C t)) =
      C (u*s)*(Polynomial.X:Polynomial K)^2 + C (-(u*s*m*2))*(Polynomial.X:Polynomial K) + C (u*s*(m^2-t)) := by
    simp only [map_mul,map_sub,map_neg,map_pow,map_ofNat]
    ring
  rw [he]
  simp only [coeff_add,coeff_C_mul,coeff_X,coeff_C]
  norm_num
  ring


theorem physical_flux [CharP K 2130706433]
    (h : FormalFlow P Q H) (hw : weightedTotalDegree Fin.val H≤7)
    (hh : degreeOf 3 H=2) (hprime : Prime H)
    (he : part H 2 1=0) (hc : part H 3 0=0)
    (hQ : Q≠0) (hq : degreeOf 2 Q=0) (hp : degreeOf 2 P≤2)
    (hvar : Aster71.Plane.Quad.Dense.Prepared P Q)
    (hpz : degreeOf 3 P<2130706433) (hqz : degreeOf 3 Q<2130706433)
    (σ : k →+* k) (hσ : ∀ z : k, σ z ^ 2130706433 = z)
    (has : Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
    (ha : discQuad H≠0)
    (hcut : ¬StrongCut (physicalF σ P Q) (physicalG σ P Q H))
    {A B L D:Form k} (hd:D≠0)
    (h₀:(physicalF σ P Q).coeff 0=D*A) (h₂:(physicalF σ P Q).coeff 2=D*L)
    (h₁:(physicalF σ P Q).coeff 1=D*B)
    (i:Fin 4) (hi:i=2 ∨ i=3) : Cubic.Grid.Arc.Tag.flux i A B L=0 := by
  obtain ⟨dx,dy,ds,dt,V,J,U,W,L₁,T,M,z,m,s,t,a,b,c,hx,hy,hds,hdt,p,q,_,_,hz,_,_,hr,_⟩ :=
    physical_radius (K:=K) h hw hh hprime he hc hQ hq hp hvar hpz hqz σ hσ has ha hcut
  let S := MvPolynomial.map σ Q
  let E := π₂ Q*π₃ S
  have hs : degreeOf 2 S=0 := (mapped_width σ 2 Q).trans hq
  have hE : E.natDegree=0 := Nat.eq_zero_of_le_zero ((natDegree_mul_le ..).trans
    ((Nat.add_le_add (column_bound μ 2 Q) (column_bound μ 3 S)).trans (by rw [hq,hs])))
  obtain ⟨hF,_⟩ := link p q (RingHom.id K) (m:=μ) rfl
  simp only [Polynomial.map_id] at hF
  change (physicalF σ P Q).map μ=E*(V-W) at hF
  rw [eq_C_of_natDegree_eq_zero hE,hr.difference] at hF
  obtain ⟨ht,hb⟩ := fraction_pair (E.coeff 0) s t m
  rw [←hF,coeff_map,coeff_map,h₀,h₂,map_mul,map_mul,mul_assoc] at ht
  have hD : μ D≠0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr hd
  have hu := mul_left_cancel₀ hD ht
  rw [←hF,coeff_map,coeff_map,h₁,h₂,map_mul,map_mul] at hb
  have hv : μ B= -2*μ L*m := by
    apply mul_left_cancel₀ hD
    linear_combination hb
  rcases hi with rfl|rfl
  · exact raw_flux hds hx hy hz.staticS hu hv hr.base hr.inertS.2.1
  exact raw_flux hdt hx hy hz.staticT hu hv hr.base hr.inertT.2.1

end Aster71.Plane.QuadTaylor.Singular.Fine.Shore.Flat
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
set_option linter.all false
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
section
namespace Tag
variable {i j:Fin 4} {A B K D U V P Q:Four k}
def centerPoly (A K D U V:Four k) := K*D*U^2 - 4*A*V
def transport (U V P:Four k) := 2*V*pderiv 0 P-U*pderiv 1 P
def invariant (U V P Q:Four k) := P*transport U V Q=transport U V P*Q

theorem center_det (A K D U V:Four k) :
    det A (K*D*U) (K*D*V)=K*D*centerPoly A K D U V := by
  unfold det centerPoly
  ring

theorem Pure.still (h:Pure K) (hj:j=0 ∨ j=1) : pderiv j K=0 :=
  frozen_part (hj.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2))

theorem Fixed.curl (h:Fixed D) (hi:i=2 ∨ i=3) (j:Fin 4) : Tag.curl i j D=0 := by
  rw [Tag.curl,wr,pderiv_comm,h.still hi,map_zero,mul_zero,mul_zero,sub_zero]

theorem pure_fixed (hi:i=2 ∨ i=3) (hj:j=0 ∨ j=1) (hk:Pure K) (hd:Fixed D) :
    curl i j (K*D)=0 := by
  have he : curl i j K=0 := by
    rw [curl,wr,hk.still hj,map_zero,mul_zero,zero_mul,sub_zero]
  rw [curl_mul,hd.curl hi,he,mul_zero,mul_zero,zero_add]

theorem reduce_flux [CharP k 2130706433] (hi:i=2 ∨ i=3) (hk:Pure K) (hd:Fixed D) (hv:Fixed V)
    (hn:K*D*V≠0) (hh:flux i A (K*D*U) (K*D*V)=0) :
    2*V*curl i 0 (centerPoly A K D U V)-U*curl i 1 (centerPoly A K D U V)=0 := by
  have hkd:=left_ne_zero_of_mul hn
  have hm:=right_ne_zero_of_mul hn
  have h₀ (j:Fin 4) (hj:j=0 ∨ j=1) :
      change i j (K*D*centerPoly A K D U V) (K*D*V) =
        (K*D*V)^2*((K*D)^2*curl i j (centerPoly A K D U V)) := by
    have he : curl i j (K*D*V)=0 := by
      rw [mul_assoc]
      exact pure_fixed hi hj hk (hd.mul hv)
    rw [change,he,curl_mul,pure_fixed hi hj hk hd]
    ring
  rw [flux,center_det,h₀ 0 (.inl rfl),h₀ 1 (.inr rfl)] at hh
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 5 hkd) (pow_ne_zero 2 hm))
  linear_combination hh

theorem changed_center (hi:i=2 ∨ i=3) (hd:Fixed D) (hu:Fixed U) (hv:Fixed V) :
    wr i (centerPoly A K D U V) K = -4*(V*wr i A K) := by
  have h₄:pderiv i (4:Four k)=0 := by
    rw [show (4:Four k)=C 4 from (map_ofNat C 4).symm,pderiv_C]
  simp only [centerPoly,wr,pow_two,pderiv_mul,map_sub,hd.still hi,hu.still hi,hv.still hi,h₄]
  ring

theorem transport_wronskian (hi:i=2 ∨ i=3) (hk:Pure K)
    (hu:Fixed U) (hv:Fixed V)
    (he : 2*V*curl i 0 P-U*curl i 1 P=0) :
    invariant U V P (wr i P K) := by
  have hx:=hk.still (.inl rfl)
  have hy:=hk.still (.inr rfl)
  have hx' : pderiv 0 (pderiv i K)=0 := by rw [pderiv_comm,hx,map_zero]
  have hy' : pderiv 1 (pderiv i K)=0 := by rw [pderiv_comm,hy,map_zero]
  unfold invariant transport
  simp only [wr,map_sub,pderiv_mul,hx,hy,hx',hy']
  rw [pderiv_comm 0 i P,pderiv_comm 1 i P]
  unfold curl wr at he
  linear_combination K*he

theorem det_invariant [CharP k 2130706433] (hi:i=2 ∨ i=3) (hk:Pure K)
    (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (hn:K*D*V≠0) (hh:flux i A (K*D*U) (K*D*V)=0) :
    invariant U V (centerPoly A K D U V) (V*wr i A K) := by
  have hx := transport_wronskian hi hk hu hv (reduce_flux hi hk hd hv hn hh)
  rw [changed_center hi hd hu hv] at hx
  have h₄ : (4:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 4).mp Dp
  have ht : (4:Four k)≠0 := by
    rw [show (4:Four k)=C 4 from (map_ofNat C 4).symm]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr h₄
  have hp (j:Fin 4):pderiv j (4:Four k)=0 := by
    rw [show (4:Four k)=C 4 from (map_ofNat C 4).symm,pderiv_C]
  unfold invariant transport at *
  simp only [pderiv_mul,map_neg,hp] at hx ⊢
  apply mul_left_cancel₀ (neg_ne_zero.mpr ht)
  linear_combination hx

end Tag
end
section
namespace Tag
variable [CharP k 2130706433] {P Q U V T R G:Four k}

theorem small_factor {P Q : Four k} (h:P∣Q) (hn:Q≠0) (j:Fin 4) :
    degreeOf j P≤degreeOf j Q := by
  obtain ⟨M,rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  omega

theorem moving_prime (h:0<degreeOf 1 P) :
    ∃ T:Four k, Prime T ∧ T∣P ∧ 0<degreeOf 1 T := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at h
  | h₂ f hu =>
    have hh := small_factor (show f∣1 from hu.dvd) one_ne_zero 1
    simp at hh
    omega
  | h₃ f p hl hp ih =>
    by_cases hx:0<degreeOf 1 p
    · exact ⟨p,hp,dvd_mul_right ..,hx⟩
    rw [degreeOf_mul_eq hp.ne_zero hl] at h
    obtain ⟨T,ht,hu,hT⟩ := ih (by omega)
    exact ⟨T,ht,dvd_mul_of_dvd_right hu _,hT⟩

private theorem static_axis {i:Fin 4} (h : degreeOf i P<2130706433) (hd : P∣pderiv i P) :
    degreeOf i P=0 := by
  by_contra! hn
  have hP : P≠0 := by rintro rfl;simp at hn
  have hp : 0<degreeOf i P := Nat.pos_of_ne_zero hn
  have hz : pderiv i P=0 := by
    by_contra hh
    exact (show degreeOf i (pderiv i P)<degreeOf i P by have := part_cap P i i;simp at this;omega).not_ge (by
      obtain ⟨R,hR⟩ := hd
      have hR' : R≠0 := right_ne_zero_of_mul (hR ▸ hh)
      rw [hR,degreeOf_mul_eq hP hR'];omega)
  obtain ⟨m,hm,ht⟩ := Finset.exists_mem_eq_sup P.support
    (support_nonempty.mpr hP) (fun m => m i)
  rw [←degreeOf_eq_sup] at ht
  let e := m-Finsupp.single i 1
  have he : e+Finsupp.single i 1=m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hm' : e i + 1 = m i := by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun u : Fin 4 →₀ ℕ => u i) he
  have hc : (m i:k)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    exact fun e => (show m i<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) e)
  have hx : (pderiv i P).coeff e=0 := by rw [hz];rfl
  rw [coeff_pderiv,he,←Nat.cast_succ,show (e i).succ=m i by omega] at hx
  exact (mul_ne_zero (mem_support_iff.mp hm) hc) hx
theorem moving_contra (ht:Prime T) (hT:0<degreeOf 1 T) (htv:T∣V)
    (he:¬T∣U) (hd:T∣G) (hn:G≠0) (hg:degreeOf 1 G<2130706433)
    (h:G∣transport U V G) : False := by
  have bound {n : ℕ} (hx : T^n∣G) : n≤degreeOf 1 G := by
    obtain ⟨R,hR⟩ := hx
    have hR' := right_ne_zero_of_mul (show T^n*R≠0 from hR ▸ hn)
    rw [hR,degreeOf_mul_eq (pow_ne_zero n ht.ne_zero) hR',degreeOf_pow_eq _ _ _ ht.ne_zero]
    exact (Nat.le_mul_of_pos_right _ hT).trans (Nat.le_add_right ..)
  have hf : FiniteMultiplicity T G := ⟨degreeOf 1 G,fun e => (Nat.lt_succ_self _).not_ge (bound e)⟩
  obtain ⟨M,hM,hne⟩ := hf.exists_eq_pow_mul_and_not_dvd
  cases hm : multiplicity T G with
  | zero => rw [hm,pow_zero,one_mul] at hM; exact (hne (hM ▸ hd)).elim
  | succ n =>
    rw [hm] at hM
    have hw : n+1≤degreeOf 1 G := bound ⟨M,hM⟩
    have hz : ((n+1:ℕ):k)≠0 := by
      rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
      exact fun e => (Nat.lt_of_le_of_lt hw hg).not_ge (Nat.le_of_dvd (Nat.succ_pos _) e)
    have hz' : IsUnit ((↑(n+1:ℕ)):Four k) := by
      rw [←map_natCast C]
      exact (isUnit_iff_ne_zero.mpr hz).map _
    obtain ⟨H,hH⟩ := h
    rw [hM,transport,pderiv_mul,pderiv_mul,pderiv_pow,pderiv_pow,Nat.add_sub_cancel] at hH
    have hx:T∣M*(↑(n+1:ℕ)*transport U V T) := by
      refine ⟨M*H-transport U V M,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero n ht.ne_zero)
      unfold transport
      linear_combination hH
    have hy := (ht.dvd_mul.mp ((ht.dvd_mul.mp hx).resolve_left hne)).resolve_left
      (fun h => ht.not_unit (isUnit_of_dvd_unit h hz'))
    have hu : T∣U*pderiv 1 T := by
      have hb := dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right htv 2) (pderiv 0 T)) hy
      simpa only [transport,sub_sub_cancel] using hb
    exact hT.ne' (static_axis ((small_factor hd hn 1).trans_lt hg)
      ((ht.dvd_mul.mp hu).resolve_left he))

theorem transported_cancel (hr:R≠0) (hu:IsRelPrime P Q)
    (h:invariant U V (R*P) (R*Q)) : Q∣transport U V Q := by
  have he : P*transport U V Q=transport U V P*Q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    unfold invariant transport at *
    simp only [pderiv_mul] at h
    linear_combination h
  exact hu.symm.dvd_of_dvd_mul_left ⟨_,he.trans (mul_comm ..)⟩

theorem invariant_scale {K D A W:Four k}
    (hk:Pure K) (hK:K≠0) (hv:V≠0) (hw:W≠0)
    (hdeg:degreeOf 1 (V*W)<2130706433)
    (hr:IsRelPrime U V)
    (h:invariant U V (centerPoly A K D U V) (V*W)) :
    ∃ G R:Four k,V=G*R ∧ G∣D ∧ degreeOf 1 R=0 := by
  letI : GCDMonoid (Four k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨P,Q,hP,hQ,hu⟩ := extract_gcd (centerPoly A K D U V) (V*W)
  let E := gcd (centerPoly A K D U V) (V*W)
  change centerPoly A K D U V=E*P at hP
  change V*W=E*Q at hQ
  have h₀:E*Q≠0 := hQ ▸ mul_ne_zero hv hw
  rw [hP,hQ] at h
  have ht := transported_cancel (left_ne_zero_of_mul h₀)
    (gcd_isUnit_iff_isRelPrime.mp hu) h
  have hdiv : V∣E*Q := hQ ▸ dvd_mul_right _ _
  obtain ⟨G,R,hG,hR,hv'⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  have hd : G∣V := ⟨R,hv'⟩
  have hf : G∣K*D*U^2 := by
    have hh : G∣centerPoly A K D U V := hG.trans ⟨P,hP⟩
    simpa only [centerPoly,sub_add_cancel] using dvd_add hh (dvd_mul_of_dvd_right hd (4*A))
  have hf' : G∣K*D := (hr.symm.of_dvd_left hd).pow_right.dvd_of_dvd_mul_right hf
  obtain ⟨R₀,D₀,hR₀,hD₀,hG'⟩ := exists_dvd_and_dvd_of_dvd_mul hf'
  refine ⟨D₀,R₀*R,by rw [hv',hG',mul_comm R₀,mul_assoc],hD₀,?_⟩
  have hm : degreeOf 1 R=0 := by
    by_contra! he
    obtain ⟨T,hT,hTR,hty⟩ := moving_prime (Nat.pos_of_ne_zero he)
    have hrV : R∣V := by rw [hv'];exact dvd_mul_left ..
    have htv := hTR.trans hrV
    have hn : ¬T∣U := fun htu => hT.not_unit (hr htu htv)
    exact moving_contra hT hty htv hn (hTR.trans hR) (right_ne_zero_of_mul h₀)
      ((small_factor (by rw [hQ];exact dvd_mul_left ..) (mul_ne_zero hv hw) 1).trans_lt hdeg) ht
  exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans
    (by rw [hm,add_zero];exact (small_factor hR₀ hK 1).trans hk.2.le))

end Tag
end
section
namespace Tag
variable [Infinite k] [CharP k 2130706433]
variable {i j:Fin 4} {A B K D U V P Q:Four k} {a b:Axis k}

theorem slot_fixed (hi:i=2 ∨ i=3) (z:k) (h:Fixed P) : slot i z P=P := by
  have hd:degreeOf i P=0 := hi.elim (fun e=>e.symm ▸ h.1) (fun e=>e.symm ▸ h.2)
  rw [P.as_sum,map_sum]
  apply sum_congr rfl
  intro m hm
  have he : m i=0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hm).trans hd.le)
  rw [slot,MvPolynomial.eval₂Hom_monomial,monomial_eq]
  congr 1
  rw [Finsupp.prod_pow,Finsupp.prod_pow]
  apply prod_congr rfl
  intro l hl
  by_cases hli:l=i
  · subst l;simp [he]
  simp [hli]

theorem fixed_twist (hi:i=2 ∨ i=3) (a:Axis k) (h:Fixed P) :
    twist a i (K*P)=twist a i K*P := by
  simp only [twist,map_mul,slot_fixed hi _ h]
  ring

theorem fixed_pull (a b:Axis k) (h:Fixed D) (hv:Fixed V) :
    pull a b (K*D*V)=pull a b K*D*V := by
  rw [pull,fixed_twist (.inr rfl) b hv,fixed_twist (.inr rfl) b h,
    fixed_twist (.inl rfl) a hv,fixed_twist (.inl rfl) a h]
  rfl

theorem Pure.pull (hk:Pure K) (a b:Axis k) : Pure (Tag.pull a b K) :=
  ⟨Nat.eq_zero_of_le_zero ((pull_degree _ _ Dp Dp _).trans hk.1.le),
    Nat.eq_zero_of_le_zero ((pull_degree _ _ Dp Dp _).trans hk.2.le)⟩

theorem pull_ne_zero (hK:K≠0) (hs:Short K) (a b:Axis k) : pull a b K≠0 := by
  intro h
  have hh := pull_many (ξ:=0) (n:=degreeOf 0 K + 1) (a:=a) (b:=b) hs
    (by rw [h]; exact dvd_zero _)
  exact hK (mark_zero hh (by omega))

theorem pull_live (ha:Light a) (b:Axis k) (hA:Short A) (hB:Short B)
    (hn:wr 2 A B≠0) : wr 2 (pull a b A) (pull a b B) ≠ 0 := by
  have ht : (2:Fin 4)≠3 := by decide
  rw [pull,pull,wr_twist a ((twist_degree b ht A).trans hA.2.1)
    ((twist_degree b ht B).trans hB.2.1)]
  exact mul_ne_zero (ha.nonzero _) (mt (twist_subset ht b hA.2.2 hB.2.2) hn)

theorem pure_width (hK:K≠0) (hn:K*D*V≠0) (hs:Short (K*D*V)) : Short K := by
  have hh : K∣K*D*V := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  exact ⟨(small_factor hh hn _).trans hs.1,(small_factor hh hn _).trans hs.2.1,
    (small_factor hh hn _).trans hs.2.2⟩

theorem scale_wr (h:Fixed D) (hv:Fixed V)
    (hn:wr 2 A (K*D*V)≠0) : wr 2 A K≠0 := by
  intro he
  apply hn
  rw [wr,pderiv_mul,pderiv_mul,h.still (.inl rfl),hv.still (.inl rfl)]
  unfold wr at he
  linear_combination D*V*he

theorem mobile_degree (hk:Pure K) (hv:degreeOf 1 V≤171) (ha:degreeOf 1 A≤171) :
    degreeOf 1 (V*wr 2 A K)<2130706433 := by
  apply (degreeOf_mul_le ..).trans_lt
  have hh:degreeOf 1 (wr 2 A K)≤171 := by
    apply (degreeOf_sub_le ..).trans
    have h₁:=part_cap A 1 2
    have h₂:=part_cap K 1 2
    have := hk.2
    exact max_le ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans (by omega))
  omega

end Tag
end
section
namespace Tag
variable [Infinite k] [CharP k 2130706433]
variable {i j:Fin 4} {A B K D U V P Q:Four k} {a b:Axis k}
def AxisPair (A:Four k) := degreeOf 2 A≤1 ∧ degreeOf 3 A≤1
theorem pull_live_pair (ha:Light a) (b:Axis k) (hA:AxisPair A) (hB:AxisPair B)
    (hn:wr 2 A B≠0) : wr 2 (pull a b A) (pull a b B) ≠ 0 := by
  have ht : (2:Fin 4)≠3 := by decide
  rw [pull,pull,wr_twist a ((twist_degree b ht A).trans hA.1)
    ((twist_degree b ht B).trans hB.1)]
  exact mul_ne_zero (ha.nonzero _) (mt (twist_subset ht b hA.2 hB.2) hn)

theorem twist_transport (a:Axis k) (hi:i=2 ∨ i=3)
    (hu:Fixed U) (hv:Fixed V) (P:Four k) :
    transport U V (twist a i P) = twist a i (transport U V P) := by
  have hx : (0:Fin 4)≠i := by rcases hi with rfl|rfl <;> decide
  have hy : (1:Fin 4)≠i := by rcases hi with rfl|rfl <;> decide
  rw [transport,part_twist hx,part_twist hy]
  simp only [transport,twist,map_sub,map_mul,map_ofNat,slot_fixed hi _ hu,slot_fixed hi _ hv]
  ring

theorem twist_center (a:Axis k) (hi:i=2 ∨ i=3) (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (A K:Four k) :
    twist a i (centerPoly A K D U V)=centerPoly (twist a i A) (twist a i K) D U V := by
  simp only [twist,centerPoly,map_sub,map_mul,map_pow,map_ofNat,
    slot_fixed hi _ hd,slot_fixed hi _ hu,slot_fixed hi _ hv]
  ring

theorem Fixed.cap (h:Fixed U) (hi:i=2 ∨ i=3) : degreeOf i U=0 :=
  hi.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)

theorem AxisPair.cap (h:AxisPair U) (hi:i=2 ∨ i=3) : degreeOf i U≤1 :=
  hi.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)

theorem AxisPair.transported (hp:AxisPair P) (hu:Fixed U) (hv:Fixed V) :
    AxisPair (transport U V P) := by
  have hh (i:Fin 4) (hi:i=2 ∨ i=3) : degreeOf i (transport U V P)≤1 := by
    have hc:degreeOf i (2:Four k)=0 := by rw [←map_ofNat C 2];exact degreeOf_C ..
    have hpi:=hp.cap hi
    have hui:=hu.cap hi
    have hvi:=hv.cap hi
    apply (degreeOf_sub_le ..).trans
    exact max_le ((degreeOf_mul_le ..).trans
      ((Nat.add_le_add (degreeOf_mul_le ..) (part_cap P i 0)).trans (by omega)))
      ((degreeOf_mul_le ..).trans ((Nat.add_le_add le_rfl (part_cap P i 1)).trans (by omega)))
  exact ⟨hh _ (.inl rfl),hh _ (.inr rfl)⟩

theorem axis_center (ha:AxisPair A) (hk:AxisPair K) (hd:Fixed D) (hu:Fixed U) (hv:Fixed V) :
    AxisPair (centerPoly A K D U V) := by
  have hh (i:Fin 4) (hi:i=2 ∨ i=3) : degreeOf i (centerPoly A K D U V)≤1 := by
    have hc:degreeOf i (4:Four k)=0 := by rw [←map_ofNat C 4];exact degreeOf_C ..
    have hai:=ha.cap hi
    have hki:=hk.cap hi
    have hdi:=hd.cap hi
    have hui:=hu.cap hi
    have hvi:=hv.cap hi
    apply (degreeOf_sub_le ..).trans
    exact max_le ((degreeOf_mul_le ..).trans
      ((Nat.add_le_add (degreeOf_mul_le ..) (degreeOf_pow_le ..)).trans (by omega)))
      ((degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_mul_le ..) le_rfl).trans (by omega)))
  exact ⟨hh _ (.inl rfl),hh _ (.inr rfl)⟩

def Central (U V P:Four k) := wr 2 (transport U V P) P=0

theorem wr_transport (hu:Fixed U) (hv:Fixed V) (P:Four k) :
    wr 2 (transport U V P) P = 2*V*curl 2 0 P-U*curl 2 1 P := by
  have hc:pderiv 2 (2:Four k)=0 := by rw [←map_ofNat C 2,pderiv_C]
  simp only [transport,wr,curl,map_sub,pderiv_mul,hc,hu.still (.inl rfl),hv.still (.inl rfl)]
  ring

theorem central_return (ha:Light a) (hA:AxisPair A) (hK:AxisPair K)
    (hk:Pure K) (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (hn:pull a b K*D*V≠0)
    (hf:flux 2 (pull a b A) (pull a b K*D*U) (pull a b K*D*V)=0) :
    Central U V (centerPoly A K D U V) := by
  have hc:=axis_center hA hK hd hu hv
  by_contra he
  apply pull_live_pair ha b (hc.transported hu hv) hc he
  rw [pull,pull,←twist_transport b (.inr rfl) hu hv,←twist_transport a (.inl rfl) hu hv,
    wr_transport hu hv,twist_center b (.inr rfl) hd hu hv,twist_center a (.inl rfl) hd hu hv]
  exact reduce_flux (.inl rfl) (hk.pull a b) hd hv hn hf

end Tag
end
section
namespace Tag
variable [Infinite k] [CharP k 2130706433]
variable {A B L:Four k} {a b:Axis k} {ξ:k}

structure Shape (F:Poly k) : Prop where
  form : ∃ K J U G R:Four k, Pure K ∧ Fixed J ∧ Fixed U ∧ Fixed G ∧ Fixed R ∧
    degreeOf 1 R=0 ∧ IsRelPrime U (G*R) ∧
    rate F 1=K*(G*J)*U ∧ rate F 2=K*(G*J)*(G*R) ∧
    Central U (G*R) (centerPoly (rate F 0) K (G*J) U (G*R))

theorem Fixed.factor [CharP k 2130706433] {P Q:Four k} (hp:Fixed P) (h:P≠0) (hd:Q∣P) :
    Fixed Q :=
  ⟨Nat.eq_zero_of_le_zero ((small_factor hd h _).trans hp.1.le),
    Nat.eq_zero_of_le_zero ((small_factor hd h _).trans hp.2.le)⟩

theorem MatchUp.shape {P Q H:Four k}
    (h:MatchUp ξ a b F A B L) (hf:Scene Γ g S T I site value F)
    (hd:weightedTotalDegree total F≤16) (ha:Light a) (hb:Light b)
    (hu:B=H*P) (hv:L=H*Q) (hp:Fixed P) (hq:Fixed Q)
    (he:∀ i j:Fin 4,i=2 ∨ i=3 → j=0 ∨ j=1 → affine i j A L=0)
    (hflux:flux 2 A B L=0) : Shape F := by
  obtain ⟨K,D,U,V,hK,hD,hU,hV,hcop,h₁,h₂⟩ := (h.layout hf hd ha hb hu hv hp hq he).form
  have hnl:K*D*V≠0 := h₂ ▸ hf.rate_ne
  have hnk := left_ne_zero_of_mul (left_ne_zero_of_mul hnl)
  have hnd := right_ne_zero_of_mul (left_ne_zero_of_mul hnl)
  have hnv := right_ne_zero_of_mul hnl
  have hh : Short (K*D*V) := by rw [←h₂]; exact hf.bounds.short 2
  have hs := pure_width hnk hnl hh
  have ht:=pull_ne_zero hnk hs a b
  have hf' := h.flux_zero (.inl rfl) hflux
  unfold echo at hf'
  rw [h₁,h₂,fixed_pull a b hD hU,fixed_pull a b hD hV] at hf'
  have hinv := det_invariant (.inl rfl) (hK.pull a b) hD hU hV
    (mul_ne_zero (mul_ne_zero ht hnd) hnv) hf'
  have hm : wr 2 (rate F 1) (rate F 2)=0 := by
    rw [wr,←h.slope hf hd hu hv hp hq (.inl rfl),mul_comm (rate F 1),sub_self]
  have hl := bottom_live hf (.inl rfl) hm
  rw [h₂] at hl
  have hw := pull_live ha b (hf.bounds.short 0) hs (scale_wr hD hV hl)
  have hv0 := (small_factor (dvd_mul_left V (K*D)) hnl 1).trans hh.1
  have ha0 := (pull_degree a b (by decide : (1:Fin 4)≠2) Dp (rate F 0)).trans
    (hf.bounds.short 0).1
  obtain ⟨G,R,hg,⟨J,hj⟩,hr⟩ := invariant_scale (hK.pull a b) ht hnv hw
    (mobile_degree (hK.pull a b) hv0 ha0) hcop hinv
  have hJ : J∣D := by rw [hj];exact dvd_mul_left ..
  have hR : R∣V := by rw [hg];exact dvd_mul_left ..
  refine ⟨K,J,U,G,R,hK,hD.factor hnd hJ,hU,hV.factor hnv ⟨R,hg⟩,
    hV.factor hnv hR,hr,?_,?_,?_,?_⟩
  · rw [←hg]; exact hcop
  · rw [←hj]; exact h₁
  · rw [←hj,←hg]; exact h₂
  · rw [←hj,←hg]
    exact central_return ha (hf.bounds.short 0).2 hs.2 hK hD hU hV
      (mul_ne_zero (mul_ne_zero ht hnd) hnv) hf'

end Tag
end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
set_option linter.all false
section
open MvPolynomial Finset Sieve Cubic.Grid.Arc
open scoped Classical
section
variable {k:Type} [Field k] {P Q F G:Poly k} {D B L d b l:ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
def Old (F:Poly k) (D B L:ℕ) := ∀u∈F.support,
  u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L

theorem old_parts (hf:Old F D B 1) (hw:degreeOf 2 F=1) :
    ∃ P Q:Poly k,F=P+Q*«X» 2 ∧ Low P D B 1 ∧ Low Q D B 1 ∧ Q≠0 := by
  let p (u:Fin 4→₀ℕ) := if u 2=0 then baseTerm (F.coeff u) u else 0
  let q (u:Fin 4→₀ℕ) := if u 2=1 then baseTerm (F.coeff u) u else 0
  let A:=∑ u∈F.support,p u
  let C₀:=∑ u∈F.support,q u
  have ha:Low A D B 1 := by
    apply low_sum
    intro u hu
    specialize hf u hu
    dsimp only [p]
    split
    · exact (baseTerm_low _ _).more hf.1 hf.2.1 hf.2.2.2
    · exact low_zero
  have hc:Low C₀ D B 1 := by
    apply low_sum
    intro u hu
    specialize hf u hu
    dsimp only [q]
    split
    · exact (baseTerm_low _ _).more hf.1 hf.2.1 hf.2.2.2
    · exact low_zero
  have hG:F=A+C₀*«X» 2 := by
    unfold A C₀
    rw [Finset.sum_mul,←Finset.sum_add_distrib]
    conv_lhs => rw [F.as_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have he:u 2≤1 := (degreeOf_le_iff.mp hw.le) _ hu
    rw [baseTerm_eq]
    rcases (by omega:u 2=0 ∨ u 2=1) with ho|ho <;> simp [p,q,ho]
  refine ⟨A,C₀,hG,ha,hc,?_⟩
  intro he
  rw [hG,he,zero_mul,add_zero,ha.free] at hw
  contradiction

theorem free_deriv (hw:degreeOf 2 F=0) : pderiv 2 F=0 := by
  have h:Low F (degreeOf 0 F+degreeOf 1 F) (degreeOf 1 F) (degreeOf 3 F) := by
    intro u hu
    exact ⟨Nat.add_le_add (monomial_le_degreeOf _ hu) (monomial_le_degreeOf _ hu),
      monomial_le_degreeOf _ hu,Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hu).trans hw.le),
      monomial_le_degreeOf _ hu⟩
  exact h.deriv

theorem motion_cap (hp:Low P D B 1) (hq:Low Q D B 1) (hd:1≤D) (hb:1≤B) :
    limited (2*D) (2*B+1) 2 (motion P Q) ∧ degreeOf 2 (motion P Q)≤1 := by
  have ht:=time_low hp hq
  have hs:=speed_low hp hq
  suffices h:∀u∈(motion P Q).support,
      (u 0+u 1+u 2≤2*D ∧ u 1+2*u 2≤2*B+1 ∧ u 3≤2) ∧ u 2≤1 from
    ⟨fun i hi => (h i hi).1,degreeOf_le_iff.mpr (fun i hi => (h i hi).2)⟩
  intro u hu
  rcases Finset.mem_union.mp (support_add hu) with ho|ho
  · specialize ht u ho
    omega
  obtain ⟨i,hi,j,hj,rfl⟩:=Finset.mem_add.mp (support_mul _ _ ho)
  rw [support_X,mem_singleton] at hj
  subst j
  specialize hs i hi
  simp [Finsupp.single_apply]
  omega

theorem marked_prime (hf:F≠0) (hv:0<degreeOf 2 F) :
    ∃P:Poly k, Prime P ∧ 0<degreeOf 2 P ∧ P∣F := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ f hu =>
    have h:=degree_dvd (show f∣1 from hu.dvd) one_ne_zero 2
    simp at h
    omega
  | h₃ f p hl hp ih =>
    by_cases h:0<degreeOf 2 p
    · exact ⟨p,hp,h,dvd_mul_right ..⟩
    rw [degreeOf_mul_eq hp.ne_zero hl] at hv
    obtain ⟨P,hP,hd,hdv⟩:=ih hl (by omega)
    exact ⟨P,hP,hd,dvd_mul_of_dvd_right hdv _⟩

theorem limits_factor (hf:F≠0) (hl:limited d b l F) (hg:G∣F) : limited d b l G := by
  obtain ⟨J,rfl⟩:=hg
  obtain ⟨hd,hb,ha⟩:=(size_iff (G*J) d b l).mp hl
  rw [weight_mul _ (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)] at hd hb
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)] at ha
  exact (size_iff G d b l).mpr ⟨by omega,by omega,by omega⟩

variable {ι:Type} {Γ:Finset ι} {g:ι→Polynomial k} {S T:ι→k}

theorem motion_prime (hp:Low P D B 1) (hq:Low Q D B 1) (hd:1≤D) (hb:1≤B)
    (hF:F=P+Q*«X» 2) (hne:Γ.Nonempty)
    (hz:∀z∈Γ,track (g z) (S z) (T z) F=0)
    (hl:∀z∈Γ,track (g z) (S z) (T z) Q≠0)
    (hs:∀z∈Γ,track (g z) (S z) (T z) (pderiv 1 F)≠0) :
    ∃G:Poly k,Prime G ∧ degreeOf 2 G=1 ∧ G∣motion P Q ∧ limited (2*D) (2*B+1) 2 G ∧
      ∀z∈Γ,see g T G z=0 := by
  obtain ⟨a,ha⟩:=hne
  obtain ⟨hc,hu⟩:=motion_cap hp hq hd hb
  have ht:0<degreeOf 2 (motion P Q) := by
    by_contra! he
    apply motion_live hp hq hF (hz a ha) (hl a ha) (hs a ha)
    rw [free_deriv (Nat.eq_zero_of_le_zero he),map_zero]
  have hn:motion P Q≠0 := by intro h;rw [h] at ht;simpa using ht
  obtain ⟨G,hG,hg,hdiv⟩:=marked_prime hn ht
  have hh:=degree_dvd hdiv hn 2
  refine ⟨G,hG,by omega,hdiv,limits_factor hn hc hdiv,?_⟩
  obtain ⟨M,hm⟩:=hdiv
  have hn':M≠0 := by intro he;rw [he,mul_zero] at hm;contradiction
  have hc':degreeOf 2 M=0 := by
    rw [hm,degreeOf_mul_eq hG.ne_zero hn'] at hu
    omega
  intro z h
  have h₁:=motion_at hp hq hF (hz z h)
  have h₂:=motion_live hp hq hF (hz z h) (hl z h) (hs z h)
  rw [hm,map_mul,mul_eq_zero] at h₁
  rw [hm,pderiv_mul,free_deriv hc',mul_zero,add_zero,map_mul] at h₂
  exact h₁.resolve_right (right_ne_zero_of_mul h₂)

end
section
variable {k ι κ:Type} [Field k] {P Q F G:Poly k}
  {D B L d b l h e:ℕ} {Γ Δ:Finset ι} {g:ι→Polynomial k} {S T:ι→k}
  {I:Finset κ} {site value:κ→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
def Allow (h D B L:ℕ) := 4*D+3*h*B+8*h*L≤148980

def Force (Γ:Finset ι) (g:ι→Polynomial k) (S T:ι→k) (h:ℕ) :=
  ∀ D B L:ℕ,Allow h D B L → ∀ F:Poly k,Low F D B L →
    (∀z∈Γ, track (g z) (S z) (T z) F=0) → F=0

def Exposed (Γ:Finset ι) (g:ι→Polynomial k) (S T:ι→k) (Q:Poly k) :=
  Γ.filter fun z => track (g z) (S z) (T z) Q ≠ 0

theorem Force.nonempty (hv:Force Γ g S T h) (ha:Allow h h b 1)
    (hq:Low Q h b 1) (hn:Q≠0) : (Exposed Γ g S T Q).Nonempty := by
  by_contra he
  apply hn
  apply hv h b 1 ha Q hq
  intro z hz
  by_contra ha
  exact he ⟨z,mem_filter.mpr ⟨hz,ha⟩⟩

theorem Force.restrict (hv:Force Γ g S T h) (hq:Low Q h b 1) (hn:Q≠0)
    (ha:Allow h (D+h) (B+b) (L+1)) (hp:Low P D B L)
    (hz:∀z∈Exposed Γ g S T Q,see g T P z=0) : P=0 := by
  apply (mul_eq_zero.mp (hv _ _ _ ha (P*Q) (hp.mul hq) ?_)).resolve_right hn
  intro z he
  rw [map_mul]
  by_cases ht:track (g z) (S z) (T z) Q=0
  · rw [ht,mul_zero]
  have h₀:=hz z (mem_filter.mpr ⟨he,ht⟩)
  unfold see at h₀
  rw [hp.equal _ _ (S z)] at h₀
  rw [h₀,zero_mul]

theorem heat_ge (hw:degreeOf 2 G=1) : 2≤weightedTotalDegree heat G := by
  by_contra! he
  have hz:degreeOf 2 G=0 := by
    apply Nat.eq_zero_of_le_zero
    refine degreeOf_le_iff.mpr fun i hi => ?_
    have hh:=le_weightedTotalDegree heat hi
    rw [heat_eq] at hh
    omega
  omega

def Scope (Γ:Finset ι) (g:ι→Polynomial k) (T:ι→k) (G:Poly k) (h b d e:ℕ) :=
  ∀ D B L:ℕ, Allow h (D+B/2*d+h) (B+B/2*(e-2)+b) (L+2*(B/2)+1) →
    Sieve.Cuts Γ g T G D B L

theorem Force.scope (hv:Force Γ g S T h) (hq:Low Q h b 1) (hn:Q≠0)
    (hp:Prime G) (hw:degreeOf 2 G=1) (hd:weightedTotalDegree total G=d)
    (he:weightedTotalDegree heat G=e) (hs:degreeOf 3 G≤2)
    (hz:∀z∈Exposed Γ g S T Q,see g T G z=0) :
    Scope (Exposed Γ g S T Q) g T G h b d e := by
  intro D B L ha
  have hb:=heat_ge hw
  rw [he] at hb
  exact cuts_low hp hw hb hd.le he.le hs hz (fun _ hh => hv.restrict hq hn ha hh)

structure Projected (Γ:Finset ι) (g:ι→Polynomial k) (S T:ι→k)
    (F P Q G:Poly k) (h b:ℕ) : Prop where
  split : F=P+Q*«X» 2
  left : Low P h b 1
  right : Low Q h b 1
  live : Q≠0
  prime : Prime G
  linear : degreeOf 2 G=1
  factor : G∣motion P Q
  size : limited (2*h) (2*b+1) 2 G
  runs : ∀z∈Exposed Γ g S T Q,see g T G z=0

theorem Force.project (hv:Force Γ g S T h) (ha:Allow h h b 1)
    (hf:Old F h b 1) (hw:degreeOf 2 F=1) (hh:1≤h) (hb:1≤b)
    (hz:∀z∈Γ,track (g z) (S z) (T z) F=0)
    (hs:∀z∈Γ,track (g z) (S z) (T z) (pderiv 1 F)≠0) :
    ∃P Q G:Poly k,Projected Γ g S T F P Q G h b := by
  obtain ⟨P,Q,hF,hp,hq,hn⟩:=old_parts hf hw
  obtain ⟨G,hG,he,hd,hc,hr⟩:=motion_prime hp hq hh hb hF (hv.nonempty ha hq hn)
    (fun z h => hz z (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
    (fun z h => hs z (mem_filter.mp h).1)
  exact ⟨P,Q,G,hF,hp,hq,hn,hG,he,hd,hc,hr⟩

theorem Projected.data [CharP k 2130706433] (p:Projected Γ g S T F P Q G h b)
    (hv:Force Γ g S T h) (hi:Set.InjOn site ↑I) {N:ℕ}
    (hl:∀z∈Γ,(g z).natDegree≤N) :
    ∃d e β:ℕ,∃μ:κ→ℕ,
      Data (Exposed Γ g S T Q) g T I site value G d e β N μ ∧
      Scope (Exposed Γ g S T Q) g T G h b d e ∧
      (∀i,μ i≤d+e) ∧ d≤2*h ∧ 2≤e ∧ e≤2*b+1 ∧ β≤2 := by
  obtain ⟨hd,he,hβ⟩:=(size_iff _ _ _ _).mp p.size
  obtain ⟨μ,hm,hq⟩:=data_of_prime p.prime p.linear rfl rfl rfl (value:=value)
    hi (fun z h => hl z (mem_filter.mp h).1) p.runs
  exact ⟨_,_,_,μ,hm,hv.scope p.right p.live p.prime p.linear rfl rfl hβ p.runs,hq,
    hd,heat_ge p.linear,he,hβ⟩

end
end
section
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
theorem dx_product (P Q:Poly k) : dx (P*Q)=dx P*Q+P*dx Q := by
  apply MvPolynomial.ext
  intro i
  simp [coeff_dx,coeff_mul,map_add,map_sum,Polynomial.derivative_mul,sum_add_distrib]

theorem drift_product (P Q:Poly k) : drift (P*Q)=drift P*Q+P*drift Q := by
  rw [drift,dx_product,pderiv_mul,drift,drift]
  ring

theorem drift_sub (P Q:Poly k) : drift (P-Q)=drift P-drift Q := by
  have hx:dx (P-Q)=dx P-dx Q := by
    apply MvPolynomial.ext
    intro i
    simp [coeff_dx,map_sub,map_sub]
  rw [drift,hx,map_sub,drift,drift]
  ring

theorem dx_embed (A:Four k) : dx (em A)=em (pderiv 0 A) := by
  have hz (i:Fin 4) : dx (MvPolynomial.X i: Poly k)=0 := by
    have he:=dx_mul_X (1: Poly k) i
    simpa [show dx (1:Poly k)=0 by rw [←map_one C,dx_C,Polynomial.derivative_one,map_zero]] using he
  have hx (i:Fin 4) : dx (em (MvPolynomial.X i))=em (pderiv 0 (MvPolynomial.X i)) := by
    fin_cases i <;> simp [Cramer.embed,pderiv_X,Pi.single_apply,dx_C,hz]
  induction A using MvPolynomial.induction_on with
  | C c => simp [Cramer.embed,dx_C]
  | add P Q hp hq => rw [map_add,dx_add,hp,hq,map_add,map_add]
  | mul_X P i hp => rw [map_mul,dx_product,hp,hx,pderiv_mul,map_add,map_mul,map_mul]

theorem vy_embed (A:Four k) : pderiv 0 (em A)=em (pderiv 1 A) := by
  have hx (i:Fin 4) : pderiv 0 (em (MvPolynomial.X i))=em (pderiv 1 (MvPolynomial.X i)) := by
    fin_cases i <;> simp [Cramer.embed,pderiv_X,Pi.single_apply]
  induction A using MvPolynomial.induction_on with
  | C c => simp [Cramer.embed]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P u hp => rw [map_mul,pderiv_mul,hp,hx,pderiv_mul,map_add,map_mul,map_mul]

theorem vv_embed (A:Four k) : pderiv 1 (em A)=0 := by
  have hx (i:Fin 4) : pderiv 1 (em (MvPolynomial.X i))=0 := by
    fin_cases i <;> simp [Cramer.embed,pderiv_X,Pi.single_apply]
  induction A using MvPolynomial.induction_on with
  | C c => simp [Cramer.embed]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P u hp => rw [map_mul,pderiv_mul,hp,hx,mul_zero,zero_mul,zero_add]

theorem drift_embed (A:Four k) : drift (em A)=em (pderiv 0 A)+MvPolynomial.X 1 * em (pderiv 1 A) := by
  rw [drift,dx_embed,vy_embed]

theorem pure_embed {A:Four k} (h:Pure A) : drift (em A)=0 := by
  rw [drift_embed,h.still (.inl rfl),h.still (.inr rfl),map_zero,mul_zero,zero_add]

theorem pure_part {A:Four k} (h:Pure A) : Pure (pderiv 2 A) := by
  have hh (i:Fin 4) (hi:i=0 ∨ i=1) : degreeOf i (pderiv 2 A)=0 := by
    have hd:degreeOf i A=0:=hi.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)
    exact Nat.eq_zero_of_le_zero ((part_cap ..).trans (by omega))
  exact ⟨hh _ (.inl rfl),hh _ (.inr rfl)⟩
end
section
variable {U V D K Zeta:Four k} {d b l:ℕ}
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
def centerLine (U V:Four k) := 2*em V*MvPolynomial.X 1+em U
def centered (D U V:Four k) := em D * centerLine U V ^ 2

theorem centered_mul (hs:Surface F) (hu:rate F 1=K*D*U) (hv:rate F 2=K*D*V) :
    4*em V*F = em K*centered D U V - em (centerPoly (rate F 0) K D U V) := by
  conv_lhs => rhs;rw [hs.rate_eq,hu,hv]
  simp only [centered,centerLine,centerPoly,map_mul,map_sub,map_pow,map_ofNat]
  ring

theorem centerLine_static (hu:Fixed U) (hv:Fixed V) :
    pderiv 2 (centerLine U V)=0 := by
  have h₂:pderiv 2 (2:Poly k)=0 := by rw [←map_ofNat C 2,pderiv_C]
  simp only [centerLine,map_add,pderiv_mul,h₂,part_embed (.inl rfl),hu.still (.inl rfl),
    hv.still (.inl rfl),pderiv_X_of_ne (by decide:(1:Fin 4)≠2)]
  simp

theorem centered_slope (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (he:4*em V*F = em K*centered D U V - em Zeta) (hQ:pderiv 2 F=Q) :
    4*em V*Q = em (pderiv 2 K)*centered D U V - em (pderiv 2 Zeta) := by
  have hc:pderiv 2 (centered D U V)=0 := by
    rw [centered,pow_two,pderiv_mul,pderiv_mul,centerLine_static hu hv,part_embed (.inl rfl),
       hd.still (.inl rfl)]
    simp
  have h₄:pderiv 2 (4:Poly k)=0 := by rw [←map_ofNat C 4,pderiv_C]
  have hh:=congrArg (pderiv 2) he
  simpa only [pderiv_mul,map_sub,part_embed (.inl rfl),h₄,hc,hQ,hv.still (.inl rfl),
    map_zero,mul_zero,zero_mul,zero_add,add_zero] using hh

theorem centered_time (hp:F=P+Q*MvPolynomial.X 2) (M:Poly k) :
    M^2*timePart P Q = timePart (M*F) (M*Q) := by
  rw [timePart,timePart,hp,drift_product,drift_product]
  have he:drift (P+Q*MvPolynomial.X 2)=drift P+drift Q*MvPolynomial.X 2 := by
    rw [drift,dx_add,dx_mul_X,map_add,pderiv_mul,pderiv_X_of_ne (by decide:(2:Fin 4)≠0),
      drift,drift]
    ring
  rw [he]
  ring

theorem centered_speed (hp:F=P+Q*MvPolynomial.X 2) (M:Poly k) :
    M^2*speedPart P Q = speedPart (M*F) (M*Q) := by
  rw [speedPart,speedPart,hp,pderiv_mul,pderiv_mul,map_add,pderiv_mul,
    pderiv_X_of_ne (by decide:(2:Fin 4)≠1)]
  ring

theorem centered_force (hk:Pure K) (Zeta:Four k) (H:Poly k) :
    timePart (em K*H-em Zeta) (em (pderiv 2 K)*H-em (pderiv 2 Zeta)) =
      (em (pderiv 2 K)*em Zeta-em K*em (pderiv 2 Zeta))*drift H -
      (em (pderiv 2 K)*drift (em Zeta)-em K*drift (em (pderiv 2 Zeta)))*H +
      timePart (em Zeta) (em (pderiv 2 Zeta)) := by
  rw [timePart,timePart,drift_sub,drift_sub,drift_product,drift_product,
    pure_embed hk,pure_embed (pure_part hk)]
  ring

theorem centered_jump (K Zeta:Four k) (H:Poly k) :
    speedPart (em K*H-em Zeta) (em (pderiv 2 K)*H-em (pderiv 2 Zeta)) =
      (em (pderiv 2 K)*em Zeta-em K*em (pderiv 2 Zeta))*pderiv 1 H := by
  simp only [speedPart,map_sub,pderiv_mul,vv_embed]
  ring
end
section
variable [Infinite k] [CharP k 2130706433]
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
theorem tail_dvd (hu:Fixed U) (hv:Fixed V) (he:Central U V Zeta) :
    centerLine U V∣2*em V*timePart (em Zeta) (em (pderiv 2 Zeta)) := by
  have hx:=congrArg (em) ((wr_transport hu hv Zeta).symm.trans he)
  unfold curl wr at hx
  simp only [map_sub,map_mul,map_ofNat,map_zero] at hx
  rw [pderiv_comm 2 0 Zeta,pderiv_comm 2 1 Zeta] at hx
  refine ⟨em (pderiv 2 Zeta)*em (pderiv 1 Zeta) - em Zeta * em (pderiv 1 (pderiv 2 Zeta)), ?_⟩
  rw [timePart,drift_embed,drift_embed,centerLine]
  linear_combination -hx

theorem center_force_dvd (hk:Pure K) (D:Four k) (hu:Fixed U) (hv:Fixed V)
    (he:Central U V Zeta) :
    centerLine U V∣2*em V*motion (em K*centered D U V-em Zeta)
      (em (pderiv 2 K)*centered D U V-em (pderiv 2 Zeta)) := by
  have hc:centerLine U V∣centered D U V :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by decide:2≠0)) _
  have ht:centerLine U V∣drift (centered D U V) := by
    rw [centered,pow_two,drift_product,drift_product]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_left ..) (dvd_mul_right ..)) _)
  have hw:centerLine U V∣pderiv 1 (centered D U V) := by
    rw [centered,pow_two,pderiv_mul,pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_left ..) (dvd_mul_right ..)) _)
  rw [motion,centered_force hk,centered_jump,mul_add,mul_add]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right
    (dvd_sub (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_right hc _)) _)
    (tail_dvd hu hv he)) (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hw _) _) _)

theorem center_motion_dvd (hp:F=P+Q*MvPolynomial.X 2) (hq:pderiv 2 F=Q) (hk:Pure K)
    (hd:Fixed D) (hu:Fixed U) (hv:Fixed V)
    (hf:4*em V*F = em K*centered D U V - em Zeta)
    (he:Central U V Zeta) :
    centerLine U V∣2*em V*((4*em V)^2*motion P Q) := by
  have hs:=centered_slope hd hu hv hf hq
  rw [motion,mul_add,←mul_assoc ((4*em V)^2),centered_time hp,centered_speed hp,hf,hs]
  exact center_force_dvd hk D hu hv he
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
def Width (P:Poly k) (n:ℕ) := degreeOf 1 P ≤ n

theorem Width.sub (hp:Width P b) (hq:Width Q b) : Width (P-Q) b :=
  (degreeOf_sub_le ..).trans (max_le hp hq)

theorem Width.add (hp:Width P b) (hq:Width Q b) : Width (P+Q) b :=
  (degreeOf_add_le ..).trans (max_le hp hq)

theorem Width.mul (hp:Width P b) (hq:Width Q d) : Width (P*Q) (b+d) :=
  (degreeOf_mul_le ..).trans (Nat.add_le_add hp hq)

theorem Width.along (hp:Width P b) : Width (drift P) (b+1) :=
  (drift_size P 1).trans (by simp [Width] at *;omega)

theorem Width.vertical (hp:Width P b) : Width (pderiv 1 P) (b-1) :=
  (part_bound P 1 1).trans (by simp [Width] at *;omega)

theorem width_embed (A:Four k) : Width (em A) 0 := Cramer.degree_embed A 1

theorem width_center (D U V:Four k) : Width (centered D U V) 2 := by
  have hx:Width (MvPolynomial.X 1:Poly k) 1 := by simp [Width]
  have ht:Width (2:Poly k) 0 := by rw [←map_ofNat C 2];exact (degreeOf_C ..).le
  have hu:Width (em U) 1 := (show degreeOf 1 (em U)≤0 from width_embed _).trans Dp
  have hl:Width (centerLine U V) 1 := ((ht.mul (width_embed V)).mul hx).add hu
  rw [centered,pow_two]
  exact (width_embed _).mul (hl.mul hl)

theorem width_rhs (hk:Pure K) (Zeta:Four k) (hh:Width F 2) :
    Width (timePart (em K*F-em Zeta) (em (pderiv 2 K)*F-em (pderiv 2 Zeta))) 3 ∧
    Width (speedPart (em K*F-em Zeta) (em (pderiv 2 K)*F-em (pderiv 2 Zeta))) 1 := by
  have h₀:=width_embed K
  have h₁:=width_embed Zeta
  have h₂:=width_embed (pderiv 2 K)
  have h₃:=width_embed (pderiv 2 Zeta)
  have hc:Width (timePart (em Zeta) (em (pderiv 2 Zeta))) 3 :=
    (show degreeOf 1 (timePart (em Zeta) (em (pderiv 2 Zeta)))≤1 from
      (h₃.mul h₁.along).sub (h₁.mul h₃.along)).trans Dp
  have ht:=(h₂.mul h₁).sub (h₀.mul h₃)
  rw [centered_force hk,centered_jump]
  exact ⟨((ht.mul hh.along).sub (((h₂.mul h₁.along).sub (h₀.mul h₃.along)).mul hh)).add hc,
    ht.mul hh.vertical⟩

theorem Width.reduce (hn:Q≠0) (hp:Width (Q*P) b) : Width P b := by
  by_cases he:P=0
  · simp [he,Width]
  unfold Width at hp ⊢
  rw [degreeOf_mul_eq hn he] at hp
  omega

theorem center_bound (hp:F=P+Q*MvPolynomial.X 2) (hq:pderiv 2 F=Q) (hk:Pure K)
    (hd:Fixed D) (hu:Fixed U) (hv:Fixed V) (hn:4*em V≠0)
    (hf:4*em V*F = em K*centered D U V - em Zeta) :
    Width (timePart P Q) 3 ∧ Width (speedPart P Q) 1 := by
  have hs:=centered_slope hd hu hv hf hq
  apply And.imp (Width.reduce (pow_ne_zero 2 hn)) (Width.reduce (pow_ne_zero 2 hn))
  rw [centered_time hp,centered_speed hp,hf,hs]
  exact width_rhs hk Zeta (width_center D U V)

theorem heat_bound (hp:Low P d b l) (hq:Low Q d b l)
    (hw:Width (timePart P Q) 3) (hs:Width (speedPart P Q) 1) :
    weightedTotalDegree heat (motion P Q) ≤ 3 := by
  apply Finset.sup_le
  intro u hu
  rw [heat_eq]
  unfold motion at hu
  rcases Finset.mem_union.mp (support_add hu) with ha|ha
  · have hv: u 1≤3 := (monomial_le_degreeOf _ ha).trans hw
    have hz: u 2=0 := ((time_low hp hq) u ha).2.2.1
    omega
  obtain ⟨i,hi,j,hj,rfl⟩:=Finset.mem_add.mp (support_mul _ _ ha)
  rw [support_X,mem_singleton] at hj
  subst j
  have hv:i 1≤1 := (monomial_le_degreeOf _ hi).trans hs
  have hz:i 2=0 := ((speed_low hp hq) i hi).2.2.1
  simp [Finsupp.single_apply,hz]
  omega
end
section
variable {H:Poly k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
theorem cooled (hs:degreeOf 1 F=0) (ht:degreeOf 2 F=0) :
    weightedTotalDegree heat F ≤ 0 := by
  apply Finset.sup_le
  intro u hu
  rw [heat_eq]
  have := monomial_le_degreeOf (1:Fin 4) hu
  have := monomial_le_degreeOf (2:Fin 4) hu
  omega

theorem line_hot (hn:2*em V≠0) (U:Four k) :
    1≤weightedTotalDegree heat (centerLine U V) := by
  by_contra! hf
  have h₀ : pderiv 1 (centerLine U V)=0 := by
    apply MvPolynomial.ext
    intro i
    by_contra he
    have hm:i+Finsupp.single 1 1 ∈ (centerLine U V).support := by
      by_contra hz
      simp [coeff_pderiv,notMem_support_iff.mp hz] at he
    have hh:=le_weightedTotalDegree heat hm
    simp [heat_eq,Finsupp.single_apply] at hh
    omega
  have h₂ : pderiv 1 (2:Poly k)=0 := by rw [←map_ofNat C 2,pderiv_C]
  rw [centerLine,map_add,pderiv_mul,pderiv_mul,h₂,vv_embed,vv_embed,pderiv_X_self] at h₀
  exact hn (by simpa using h₀)

theorem line_free (hu:Fixed U) (hv:Fixed V) :
    degreeOf 2 (centerLine U V)=0 := by
  have h₂:degreeOf 2 (2:Poly k)=0 := by rw [←map_ofNat C 2];exact degreeOf_C ..
  have hv':degreeOf 2 (em V)≤0 := (Cramer.degree_embed V 2).trans hv.1.le
  have hu':degreeOf 2 (em U)≤0 := (Cramer.degree_embed U 2).trans hu.1.le
  have hx:degreeOf 2 (MvPolynomial.X 1:Poly k)=0 := by simp [degreeOf_X_of_ne]
  apply Nat.eq_zero_of_le_zero
  exact (degreeOf_add_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_mul_le ..) le_rfl).trans (by omega))) hu')

theorem trim_heat (hg:Prime G) (hw:degreeOf 2 G=1)
    (hf:degreeOf 2 F=0) (hd:1≤weightedTotalDegree heat F)
    (h:weightedTotalDegree heat H≤3) (hn:H≠0) (hp:G∣H) (hq:F∣H) :
    weightedTotalDegree heat G=2 := by
  obtain ⟨R,rfl⟩:=hq
  have hr: G∣R := (hg.dvd_or_dvd hp).resolve_left (by
    intro he
    have ht:=degree_dvd he (left_ne_zero_of_mul hn) 2
    omega)
  obtain ⟨P,rfl⟩:=hr
  have h₁:=right_ne_zero_of_mul hn
  rw [weight_mul _ (left_ne_zero_of_mul hn) h₁,
    weight_mul _ hg.ne_zero (right_ne_zero_of_mul h₁)] at h
  have := heat_ge hw
  omega
end
section
variable [Infinite k] [CharP k 2130706433]
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
theorem cool_mul (hn:P≠0) (hm:Q≠0) (hp:weightedTotalDegree heat P≤0)
    (hq:weightedTotalDegree heat Q≤d) : weightedTotalDegree heat (P*Q)≤d := by
  rw [weight_mul _ hn hm]
  omega

theorem cold_const (n:ℕ) : weightedTotalDegree heat (n:Poly k)≤0 := by
  rw [show (n:Poly k)=C (n:Polynomial k) by rw [map_natCast]]
  exact cooled (degreeOf_C ..) (degreeOf_C ..)

theorem cold_scale (hv:Fixed V) (hn:em V≠0) (hn':(2:Poly k)≠0) (hn'':(4:Poly k)≠0)
    (hm:P≠0) (he:weightedTotalDegree heat P≤3) :
    weightedTotalDegree heat (2*em V*((4*em V)^2*P)) ≤ 3 := by
  have hv': weightedTotalDegree heat (em V)≤0 :=
    cooled (Nat.eq_zero_of_le_zero (Cramer.degree_embed V 1))
      (Nat.eq_zero_of_le_zero ((Cramer.degree_embed V 2).trans hv.1.le))
  have h₁:=mul_ne_zero hn'' hn
  have h₂:=mul_ne_zero hn' hn
  have h₃:=cool_mul hn'' hn (cold_const 4) hv'
  rw [pow_two]
  exact cool_mul h₂ (mul_ne_zero (mul_ne_zero h₁ h₁) hm) (cool_mul hn' hn (cold_const 2) hv')
    (cool_mul (mul_ne_zero h₁ h₁) hm (cool_mul h₁ h₁ h₃ h₃) he)

theorem conic_heat (hp:Low P d b l) (hq:Low Q d b l)
    (hf:F=P+Q*MvPolynomial.X 2) (hs:Surface F) (hn:rate F 2≠0) (hc:Shape F)
    (hg:Prime G) (hw:degreeOf 2 G=1) (hdiv:G∣motion P Q) (hm:motion P Q≠0) :
    weightedTotalDegree heat G=2 := by
  obtain ⟨K,J,U,R,W,hK,hJ,hU,hR,hW,_,_,h₁,h₂,hc'⟩:=hc.form
  have hD:=hR.mul hJ
  have hV:=hR.mul hW
  rw [h₂] at hn
  have hv:em (R*W)≠0 := by
    intro hz
    have ht:=Cramer.forward_embed (R*W)
    rw [hz,map_zero] at ht
    exact right_ne_zero_of_mul hn (Polynomial.C_eq_zero.mp ht.symm)
  have h₂k:(2:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂p:(2:Poly k)≠0 := by
    have ht:(2:Four k)≠0 := by
      rw [←map_ofNat C 2]
      exact (map_ne_zero_iff C (C_injective _ _)).mpr h₂k
    rw [←map_ofNat (em) 2]
    intro hx
    have he:=Cramer.forward_embed (2:Four k)
    rw [hx,map_zero] at he
    exact ht (Polynomial.C_eq_zero.mp he.symm)
  have h₄p:(4:Poly k)≠0 := by rw [show (4:Poly k)=2*2 by ring]; exact mul_ne_zero h₂p h₂p
  have he:=centered_mul hs h₁ h₂
  have hQ:pderiv 2 F=Q := by
    rw [hf,map_add,pderiv_mul,hp.deriv,hq.deriv,pderiv_X_self]
    ring
  have h₄:=mul_ne_zero h₄p hv
  have h₂':=mul_ne_zero h₂p hv
  have hh:=center_bound hf hQ hK hD hU hV h₄ he
  exact trim_heat hg hw (line_free hU hV) (line_hot h₂' U)
    (cold_scale hV hv h₂p h₄p hm (heat_bound hp hq hh.1 hh.2))
    (mul_ne_zero h₂' (mul_ne_zero (pow_ne_zero 2 h₄) hm))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdiv _) _)
    (center_motion_dvd hf hQ hK hD hU hV he hc')
end
section
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
theorem force_of_scene (h:Scene Γ g S T I site value F) :
    Force Γ g S T (weightedTotalDegree Cramer.total F) := by
  intro D B L ha G hg hv
  by_contra hn
  have h₁:=h.total_bounds.1
  have h₂:=h.total_bounds.2
  have hh:Old F (weightedTotalDegree Cramer.total F) 2 1 :=
    (Cramer.size_iff ..).mpr ⟨le_rfl,h.velocity.le,h.first.le,h.second.le⟩
  have hG:Old G D B L := by
    intro u hu
    specialize hg u hu
    omega
  have hc:bound (weightedTotalDegree Cramer.total F) D B L<45000000000000000 := by
    unfold bound
    unfold Allow at ha
    omega
  have hc':=narrow_force h.size h.marks h.sites h.inj h.degrees _ D B L
    (le_trans (by decide : 1≤2) h₁) h.prime
    (Cramer.Circle.four_bound hh) (Cramer.Circle.four_bound hG)
    h.equation h.smooth hv (hc.trans_le h.count)
  have hx:=degree_dvd hc' hn 2
  rw [hg.free,h.first] at hx
  omega

theorem scene_slope (h:Scene Γ g S T I site value F) :
    ∀z∈Γ,track (g z) (S z) (T z) (pderiv 1 F)≠0 := by
  intro z hz he
  apply h.smooth z hz
  simp only [disc,map_sub,map_pow,map_mul,he,h.equation z hz]
  ring

theorem conic_project (h:Scene Γ g S T I site value F) (hc:Shape F) :
    ∃P Q G:Poly k,Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2 ∧
      weightedTotalDegree heat G=2 := by
  have h₁:=h.total_bounds.1
  have h₂:=h.total_bounds.2
  have ha:Allow (weightedTotalDegree Cramer.total F) (weightedTotalDegree Cramer.total F) 2 1 := by
    unfold Allow
    omega
  have hh:Old F (weightedTotalDegree Cramer.total F) 2 1 :=
    (Cramer.size_iff ..).mpr ⟨le_rfl,h.velocity.le,h.first.le,h.second.le⟩
  have hf:=force_of_scene h
  obtain ⟨P,Q,G,p⟩:=hf.project ha hh h.first (by omega) Dp h.equation (scene_slope h)
  refine ⟨P,Q,G,p,conic_heat p.left p.right p.split h.bounds h.rate_ne hc p.prime p.linear p.factor ?_⟩
  obtain ⟨z,hz⟩:=hf.nonempty ha p.right p.live
  obtain ⟨hz',ha'⟩:=mem_filter.mp hz
  intro he
  exact motion_live p.left p.right p.split (h.equation z hz') ha' (scene_slope h z hz')
    (by rw [he,map_zero,map_zero])
end
end
end
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Jet.Sieve
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset
open scoped Classical
variable {D m n L p q t r j b h c : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
def triZ (n : ℕ) : ℤ := (n:ℤ)*(n+1)
theorem triZ_zero : triZ 0 = 0 := rfl

theorem triZ_drop (n : ℕ) : triZ (n-1)+2*(n:ℤ) = triZ n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.succ_sub_one]
    unfold triZ
    push_cast
    ring

theorem sum_cut (n h : ℕ) :
    2*(∑ i ∈ range (h+1), ((n-i:ℕ):ℤ)) = triZ n - triZ (n-h-1) := by
  induction h with
  | zero =>
    simp only [zero_add,sum_range_one,Nat.sub_zero]
    have := triZ_drop n
    omega
  | succ h ih =>
    rw [sum_range_succ,mul_add,ih,show n-h.succ=n-h-1 by omega]
    have := triZ_drop (n-h-1)
    omega

def flat (h c t : ℕ) : ℤ :=
  ∑ i∈range (h+1), ((t-(i+min (2*i) (2*c)):ℕ):ℤ)

theorem flat_price (hc : c≤h) (ht : 3*c≤t) :
    2*flat h c t = triZ (t-2*c) + 2*triZ c - triZ (t-2*c-h-1) := by
  have hh (i : ℕ) :
      ((t-(i+min (2*i) (2*c)):ℕ):ℤ) = ((t-2*c-i:ℕ):ℤ)+2*((c-i:ℕ):ℤ) := by omega
  unfold flat
  simp_rw [hh]
  rw [sum_add_distrib, ← Finset.mul_sum, mul_add, sum_cut, ←mul_assoc, mul_comm (2:ℤ) 2,
    mul_assoc, sum_cut c h, show c-h-1=0 by omega, triZ_zero]
  ring

theorem row_price (hc : c≤h) (hp : h+2*c≤p) (n : ℕ) :
    2*((p:ℤ)*p + flat h c (n+p) + flat (h+p) c (n+p) - flat (h+p) c (n+p+p)) =
      (n:ℤ)*(n+1)-4*n*c+6*c^2-triZ (n-h-2*c-1) := by
  rw [mul_sub,mul_add,mul_add,flat_price hc (by omega),
    flat_price (by omega : c≤h+p) (by omega),
    flat_price (by omega : c≤h+p) (by omega),
    show n+p-2*c-(h+p)-1=n-h-2*c-1 by omega,
    show n+p+p-2*c-(h+p)-1=n+p-2*c-h-1 by omega]
  unfold triZ
  rw [Nat.cast_sub (by omega : 2*c ≤ n+p),
      Nat.cast_sub (by omega : 2*c ≤ n+p+p)]
  push_cast
  ring

end
section
def depth (D m q s : ℕ) := D-(m+q-s)

def panel (m : ℕ) (f : ℕ → ℕ → ℤ) :=
  ∑ q∈range (m+1),∑ s∈range (2*q+1),f q s

theorem panel_congr (m : ℕ) {f g : ℕ → ℕ → ℤ}
    (h : ∀ q s, q≤m → s≤2*q → f q s=g q s) : panel m f = panel m g := by
  refine sum_congr rfl fun q hq => sum_congr rfl fun s hs => ?_
  rw [mem_range] at hq hs
  exact h q s (by omega) (by omega)

private abbrev Tidx := Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ
private def frame (D m L : ℕ) : Finset Tidx :=
  (range (m+1)).sigma fun q => (range (2*q+1)).sigma fun s =>
    (range (depth D m q s+1)) ×ˢ range (L+1)
private def chart (m : ℕ) (x : Tidx) : Index :=
  ((x.2.2.1,2*x.1-x.2.1),m-x.1,x.2.2.2)

theorem sum_panel (hd : 2*m ≤ D) (L : ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
    (∑ e:Col D (2*m) L, f e.val.1.1 e.val.1.2 e.val.2.1) =
     ((L:ℤ)+1)*panel m (fun q s =>
       ∑ i∈range (depth D m q s+1), f i (2*q-s) (m-q)) := by
  change (∑ e∈(box D (2*m) L).attach, f e.val.1.1 e.val.1.2 e.val.2.1) = _
  rw [Finset.sum_attach (f:=fun e : Index => f e.1.1 e.1.2 e.2.1)]
  let F : Index → ℤ := fun e => f e.1.1 e.1.2 e.2.1
  have h : ∑ x∈frame D m L,F (chart m x) = ∑ e∈box D (2*m) L,F e := by
    apply sum_bij (fun x _ => chart m x)
    · rintro ⟨q,s,i,l⟩ hx
      simp only [frame,mem_sigma,mem_product,mem_range,depth,mem_box,chart] at hx ⊢
      omega
    · rintro ⟨q,s,i,l⟩ hx ⟨q',s',i',l'⟩ hx' hh
      simp only [frame,mem_sigma,mem_product,mem_range,depth,chart,Prod.mk.injEq] at hx hx' hh
      obtain ⟨⟨rfl,_⟩,_,rfl⟩ := hh
      have hq : q=q' := by omega
      have hs : s=s' := by omega
      subst q' s'
      rfl
    · rintro ⟨⟨i,j⟩,k,l⟩ hx
      simp only [mem_box] at hx
      refine ⟨⟨m-k,2*(m-k)-j,i,l⟩,?_,?_⟩
      · simp only [frame,mem_sigma,mem_product,mem_range,depth]
        omega
      · change ((i,2*(m-k)-(2*(m-k)-j)),m-(m-k),l) = ((i,j),k,l)
        rw [show 2*(m-k)-(2*(m-k)-j)=j by omega, show m-(m-k)=k by omega]
    · exact fun _ _ => rfl
  rw [←h]
  unfold frame panel
  simp only [sum_sigma,sum_product,F,chart,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,←Finset.mul_sum]

theorem panel_cells (hd : 2*m≤D) (L : ℕ) :
    (cells D (2*m) L : ℤ) = ((L:ℤ)+1) *
      panel m (fun q s => ((depth D m q s:ℕ):ℤ)+1) := by
  simpa only [cells,sum_const,card_range,card_univ,nsmul_eq_mul,
    mul_one,Nat.cast_add,Nat.cast_one] using sum_panel hd L (fun _ _ _ => 1)

theorem panel_toll (hd : 2*m≤D) (L t : ℕ) :
    (toll D (2*m) L t : ℤ) = ((L:ℤ)+1)*
      panel m (fun q s => flat (depth D m q s) (min q s) t) := by
  unfold toll
  rw [Nat.cast_sum]
  refine Eq.trans (sum_panel hd L (fun i j k =>
    ((t-wt (2*m) ((i,j),k,0):ℕ):ℤ))) ?_
  congr 1
  apply panel_congr
  intro q s hq hs
  refine sum_congr rfl fun i _ => ?_
  dsimp only [wt,rise]
  omega

end
section
theorem zsum_one (b : ℕ) : 2*(∑ i∈range (b+1),(i:ℤ)) = (b:ℤ)*(b+1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

theorem zsum_sq (b : ℕ) : 6*(∑ i∈range (b+1),(i:ℤ)^2) = (b:ℤ)*(b+1)*(2*b+1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

theorem panel_fixed (m : ℕ) (a : ℤ) :
    panel m (fun _ _ => a) = ((m:ℤ)+1)^2 * a := by
  induction m with
  | zero => simp [panel]
  | succ m ih =>
    unfold panel at *
    rw [sum_range_succ,ih,sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring

theorem panel_bias (m : ℕ) :
    panel m (fun q s => (q:ℤ) - (s:ℤ)) = 0 := by
  refine sum_eq_zero fun q _ => ?_
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have hh := zsum_one (2*q)
  push_cast at hh ⊢
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination -hh

theorem panel_quad (m : ℕ) :
    6*panel m (fun q s => ((q:ℤ) - (s:ℤ))^2) =
      ((m:ℤ)+1)^2*m*(m+2) := by
  induction m with
  | zero => simp [panel]
  | succ m ih =>
    unfold panel at *
    rw [sum_range_succ,mul_add,ih]
    have term (q : ℕ) :
        6*(∑ s∈range (2*q+1),((q:ℤ)-(s:ℤ))^2) = 2*(q:ℤ)*(q+1)*(2*q+1) := by
      simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
      have h₁ := zsum_one (2*q)
      have h₂ := zsum_sq (2*q)
      push_cast at h₁ h₂ ⊢
      linear_combination h₂ - 6*(q:ℤ)*h₁
    rw [term]
    push_cast
    ring

theorem clampSum (f : ℕ → ℤ) (q : ℕ) :
    (∑ s∈range (2*q+1), f (min q s)) = (∑ s∈range (q+1),f s) + (q:ℤ)*f q := by
  rw [show 2*q+1=q+1+q by omega,sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [min_eq_right (by rw [mem_range] at hi;omega : i≤q)]
  · have ht (i : ℕ) : min q (q+1+i) = q := min_eq_left (by omega)
    simp [ht,nsmul_eq_mul]

theorem panel_one (m : ℕ) :
    2*panel m (fun q s => (min q s:ℕ)) = (m:ℤ)*(m+1)^2 := by
  induction m with
  | zero => simp [panel]
  | succ m ih =>
    unfold panel at *
    rw [sum_range_succ,mul_add,ih,clampSum (fun i => i) (m+1),mul_add,zsum_one]
    push_cast
    ring

theorem panel_sq (m : ℕ) :
    6*panel m (fun q s => ((min q s:ℕ):ℤ)^2) = (m:ℤ)*(m+1)^2*(2*m+1) := by
  induction m with
  | zero => simp [panel]
  | succ m ih =>
    unfold panel at *
    rw [sum_range_succ,mul_add,ih,clampSum (fun i => (i:ℤ)^2) (m+1),mul_add (6:ℤ),zsum_sq]
    push_cast
    ring

end
section
theorem panel_add (m : ℕ) (f g : ℕ → ℕ → ℤ) :
    panel m (fun q s => f q s + g q s) = panel m f + panel m g := by
  simp only [panel,sum_add_distrib]
theorem panel_sub (m : ℕ) (f g : ℕ → ℕ → ℤ) :
    panel m (fun q s => f q s - g q s) = panel m f - panel m g := by
  simp only [panel,sum_sub_distrib]
theorem panel_scalar (m : ℕ) (a : ℤ) (f : ℕ → ℕ → ℤ) :
    panel m (fun q s => a * f q s) = a * panel m f := by
  simp only [panel,mul_sum]

def num (D m L : ℕ) : ℤ :=
  ((L:ℤ)+1)*(m+1:ℤ)^2*((D:ℤ)-m+1)
def cost (D m L : ℕ) : ℤ :=
  ((L:ℤ)+1)*(m+1:ℤ)^2*(6*D*(D+1:ℤ)-7*(m:ℤ)^2+4*m)

theorem num_eq (hd : 2*m≤D) (L : ℕ) : (cells D (2*m) L:ℤ) = num D m L := by
  have h : panel m (fun q s => (depth D m q s:ℤ)+1) =
      panel m (fun q s => ((D:ℤ)-m+1) - ((q:ℤ)-s)) := by
    apply panel_congr
    intro q s hq hs
    unfold depth
    omega
  rw [panel_cells hd,h,panel_sub m (fun _ _ => (D:ℤ)-m+1) (fun q s => (q:ℤ)-s),
    panel_fixed,panel_bias]
  unfold num
  ring

private theorem phase (hd : 2*m≤D) {s : ℕ} (hq : q≤m) (hs : s≤2*q) :
    2*(∑ i∈range (depth D m q s+1), ((i:ℤ)+↑(2*q-s)+↑(m-q))) =
      ((D:ℤ)*(D+1) - (m:ℤ)*(m-1)) -
      (2*(m:ℤ)-1)*((q:ℤ)-s) - ((q:ℤ)-s)^2 := by
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul,mul_add,mul_add,zsum_one]
  unfold depth
  push_cast
  rw [Nat.cast_sub (by omega : m+q-s≤D),Nat.cast_sub (by omega : s≤m+q),
    Nat.cast_sub hs,Nat.cast_sub hq]
  push_cast
  ring

theorem cost_eq (hd : 2*m≤D) (L : ℕ) : 12*(degrees D (2*m) L:ℤ) = cost D m L := by
  let f := fun i j k : ℕ => (i:ℤ)+j+k
  have he : (degrees D (2*m) L:ℤ) =
      ((L:ℤ)+1)*panel m (fun q s => ∑ i∈range (depth D m q s+1), f i (2*q-s) (m-q)) := by
    simpa only [degrees,main,f,Nat.cast_sum,Nat.cast_add] using sum_panel hd L f
  let a : ℤ := (D:ℤ)*(D+1)-(m:ℤ)*(m-1)
  have h : 2*panel m (fun q s => ∑ i∈range (depth D m q s+1), f i (2*q-s) (m-q)) =
      (panel m (fun _ _ => a) - (2*(m:ℤ)-1)*panel m (fun q s => (q:ℤ)-s)) -
      panel m (fun q s => ((q:ℤ)-s)^2) := by
    rw [←panel_scalar,←panel_scalar,←panel_sub,←panel_sub]
    apply panel_congr
    intro q s hq hs
    exact phase hd hq hs
  rw [panel_fixed,panel_bias] at h
  rw [he]
  unfold cost
  unfold a at h
  linear_combination 6*((L:ℤ)+1)*h - ((L:ℤ)+1)*panel_quad m

end
section
def wedge (a : ℕ) : ℤ := (a:ℤ)*(a+1)*(a-1:ℤ)

def payStrip (z : ℕ) : ℕ → ℤ
  | 0 => 0
  | b+1 => payStrip z b + wedge (z-3*b)

theorem payStrip_eq (z m : ℕ) :
    payStrip z m = ∑ s∈range m, wedge (z-3*s) := by
  induction m with
  | zero => simp [payStrip]
  | succ m ih => rw [payStrip,ih,sum_range_succ]

private theorem sum_wedge (h : n≤m+1) :
    3*(∑ k∈range (m+1),triZ (n-k-1)) = wedge n := by
  induction m generalizing n with
  | zero => rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;> simp [triZ,wedge]
  | succ m ih =>
    rw [sum_range_succ',mul_add]
    simp only [Nat.sub_zero]
    have eq (k : ℕ) : n-(k+1)-1=n-1-k-1 := by omega
    simp only [eq]
    rw [ih (by omega)]
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.succ_sub_one]
      unfold wedge triZ
      push_cast
      ring

private theorem sum_extend (f : ℕ → ℤ) (u v r : ℕ) (h : ∀s, r≤s → f s=0)
    (hu : r≤u) (hv : r≤v) : ∑s∈range u,f s=∑s∈range v,f s := by
  have eq (n : ℕ) (hn : r≤n) : ∑s∈range n,f s=∑s∈range r,f s := by
    symm
    apply Finset.sum_subset (range_mono hn)
    exact fun s _ hs => h s (by rw [mem_range] at hs;omega)
  rw [eq u hu,eq v hv]

theorem panel_strip (h : n ≤ m+1) :
    3*panel m (fun q s => triZ (n-(m-q)-3*s-1)) = payStrip n (m+1) := by
  unfold panel
  have hq : (∑ q∈range (m+1),∑ s∈range (2*q+1),triZ (n-(m-q)-3*s-1)) =
            (∑ q∈range (m+1),∑ s∈range (m+1),triZ (n-(m-q)-3*s-1)) := by
    refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hq
    apply sum_extend _ _ _ (q+1) _ (by omega) (by omega)
    intro s hs
    rw [show n-(m-q)-3*s-1=0 by omega,triZ_zero]
  rw [hq,Finset.sum_comm,Finset.mul_sum,payStrip_eq]
  refine sum_congr rfl fun s _ => ?_
  have hh : (∑ q∈range (m+1),triZ (n-(m-q)-3*s-1)) =
      (∑ q∈range (m+1),triZ (n-3*s-q-1)) := by
    rw [←sum_range_reflect (fun q => triZ (n-3*s-q-1))]
    refine sum_congr rfl fun q hq => ?_
    congr 1
    omega
  rw [hh,sum_wedge (by omega)]

theorem tails (hd : 2*m≤D) (hn : n+m ≤ D+1) :
    3*panel m (fun q s => triZ (n-depth D m q s-2*min q s-1)) =
      payStrip (n+2*m-D) (m+1) := by
  rw [←panel_strip (by omega : n+2*m-D≤m+1)]
  congr 1
  apply panel_congr
  intro q s hq hs
  congr 1
  unfold depth
  omega

end
section
def toll12 (D m L n : ℕ) : ℤ :=
  ((L:ℤ)+1)*(6*(m+1:ℤ)^2*
    ((n:ℤ)*(n+1)-2*n*m+(m:ℤ)*(2*m+1))-2*payStrip (n+2*m-D) (m+1))

def paid (D m L n p : ℕ) : ℤ :=
    (p:ℤ)*((cells (D+p) (2*m) L:ℤ)-cells D (2*m) L) +
      toll D (2*m) L (n+p) + toll (D+p) (2*m) L (n+p) -
      toll (D+p) (2*m) L (n+p+p)

private theorem on_block (hd : 2*m≤D) (hp : D+2*m≤p) (n : ℕ)
    {s : ℕ} (hq : q≤m) (hs : s≤2*q) :
    2*((p:ℤ)*(((depth (D+p) m q s:ℤ)+1)-((depth D m q s:ℤ)+1)) +
      flat (depth D m q s) (min q s) (n+p) +
      flat (depth (D+p) m q s) (min q s) (n+p) -
      flat (depth (D+p) m q s) (min q s) (n+p+p)) =
      (n:ℤ)*(n+1)-4*n*(min q s:ℕ)+6*((min q s:ℕ):ℤ)^2 -
        triZ (n-depth D m q s-2*min q s-1) := by
  have e : depth (D+p) m q s = depth D m q s+p := by unfold depth; omega
  rw [e,show ((depth D m q s+p:ℕ):ℤ)+1-((depth D m q s:ℤ)+1) = (p:ℤ) by omega]
  exact row_price (by unfold depth; omega) (by unfold depth; omega) n

theorem paid_eq (hd : 2*m≤D) (hp : D+2*m≤p) (hn : n+m≤D+1) (L : ℕ) :
    12*paid D m L n p = toll12 D m L n := by
  have hd' : 2*m≤D+p := by omega
  let r := fun q s =>
    (p:ℤ)*(((depth (D+p) m q s:ℤ)+1)-((depth D m q s:ℤ)+1)) +
      flat (depth D m q s) (min q s) (n+p) +
      flat (depth (D+p) m q s) (min q s) (n+p) -
      flat (depth (D+p) m q s) (min q s) (n+p+p)
  have hh : paid D m L n p = ((L:ℤ)+1)*panel m r := by
    unfold paid r
    rw [panel_cells hd',panel_cells hd,panel_toll hd,panel_toll hd',panel_toll hd']
    simp only [panel_sub,panel_add,panel_scalar]
    ring
  have h : 2*panel m r =
      panel m (fun _ _ => (n:ℤ)*(n+1)) -
      (4*(n:ℤ))*panel m (fun q s => (min q s:ℕ)) +
      6*panel m (fun q s => ((min q s:ℕ):ℤ)^2) -
      panel m (fun q s => triZ (n-depth D m q s-2*min q s-1)) := by
    rw [←panel_scalar,←panel_scalar,←panel_scalar,←panel_sub,←panel_add,←panel_sub]
    apply panel_congr
    intro q s hq hs
    exact on_block hd hp n hq hs
  rw [panel_fixed,panel_sq] at h
  rw [hh]
  unfold toll12
  linear_combination 6*((L:ℤ)+1)*h - 12*((L:ℤ)+1)*n*panel_one m -
    2*((L:ℤ)+1)*tails hd hn

end
end Aster71.Plane.Jet.Sieve
end
noncomputable section
namespace Aster71.Plane.Jet
section
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L N R : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 500000
def read (g : Polynomial k) (s : k) (f : Col D B L → Polynomial k) :=
  eval ![g,g.derivative,g.derivative.derivative,pc s] (pack f)

theorem read_degree (s : k) (g : Polynomial k) (f : Col D B L → Polynomial k)
    (hg : g.natDegree ≤ N)
    (hf : ∀ e,(f e).natDegree+N*(e.val.1.1+e.val.1.2+e.val.2.1) ≤ R) :
    (read g s f).natDegree ≤ R := by
  rw [read,pack,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ => ?_
  simp only [mon,map_mul,map_pow,eval_X,eval_C,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]
  refine (Polynomial.natDegree_mul_le ..).trans ((Nat.add_le_add_left ?_ _).trans (hf e))
  refine (Polynomial.natDegree_mul_le ..).trans
    ((Nat.add_le_add (Polynomial.natDegree_mul_le ..) le_rfl).trans
    ((Nat.add_le_add (Nat.add_le_add (Polynomial.natDegree_mul_le ..) le_rfl) le_rfl).trans ?_))
  have hg' := (Polynomial.natDegree_derivative_le g).trans ((Nat.sub_le _ _).trans hg)
  have hg'' := (Polynomial.natDegree_derivative_le g.derivative).trans ((Nat.sub_le _ _).trans hg')
  change ((g^e.val.1.1).natDegree + (g.derivative ^e.val.1.2).natDegree + (g.derivative.derivative^e.val.2.1).natDegree) + (pc s^e.val.2.2).natDegree ≤ N*(e.val.1.1+e.val.1.2+e.val.2.1)
  simp only [Polynomial.natDegree_pow,Polynomial.natDegree_C,mul_zero,add_zero,
    Nat.mul_add,Nat.mul_comm N,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left _ hg')) (Nat.mul_le_mul_left _ hg'')

theorem tube_eval [CharP k 2130706433] {α r : k} {g : Polynomial k} (s : k) (hg : g.eval α = r)
    {F : Poly k} {n : ℕ} (h : C (px-pc α)^n ∣ tube α r F) :
    (px-pc α)^n ∣ eval ![g,g.derivative,g.derivative.derivative,pc s] F := by
  subst r
  obtain ⟨q,hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p:=g) (a:=α)
  let c:=pc ((2:k)⁻¹)
  have htwo:(2:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have hc₂:2*c=1 := by
    change 2 * pc ((2:k)⁻¹)=1
    rw [show (2:Polynomial k)=pc (2:k) by rw [map_ofNat],←map_mul,mul_inv_cancel₀ htwo,map_one]
  have he : pc (g.eval α) + (px-pc α)*g.derivative - (px-pc α)^2*c*g.derivative.derivative +
      (px-pc α)^3*(c*q.derivative.derivative) = g := by
    have h₁:=congrArg Polynomial.derivative hq
    simp only [Polynomial.derivative_sub,Polynomial.derivative_X,Polynomial.derivative_C,
      Polynomial.derivative_mul,sub_zero,one_mul] at h₁
    have h₂:=congrArg Polynomial.derivative h₁
    simp only [Polynomial.derivative_sub,Polynomial.derivative_add,Polynomial.derivative_X,
      Polynomial.derivative_C,Polynomial.derivative_mul,sub_zero,one_mul] at h₂
    rw [h₂,h₁]
    linear_combination -hq - (px-pc α)^2*q.derivative*hc₂
  let v := eval ![c*q.derivative.derivative,g.derivative,g.derivative.derivative,pc s]
  have hc : v.comp (tube α (g.eval α)) = eval ![g,g.derivative,g.derivative.derivative,pc s] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [v,tube]
    intro i
    fin_cases i <;> simp [v,tube]
    exact he
  rw [←hc,RingHom.comp_apply]
  simpa only [v,map_pow,eval_C] using map_dvd v h

theorem read_add (s : k) (g : Polynomial k) (f f' : Col D B L → Polynomial k) :
    read g s (f + f') = read g s f + read g s f' := by
  simp [read,pack,add_mul,Finset.sum_add_distrib]

theorem read_smul (s : k) (g : Polynomial k) (c : k) (f : Col D B L → Polynomial k) :
    read g s (c • f) = c • read g s f := by
  simp only [read,pack,map_sum,map_mul,Pi.smul_apply,eval_C,
    Polynomial.smul_eq_C_mul,mul_assoc,Finset.mul_sum]

end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ β : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

def pivot (f : Polynomial k) : Poly k := «X» 0 - C f

def mesh (I : Finset κ) (site : κ → k) (q : ℕ) :=
  ∏ i ∈ I, (px-pc (site i))^q

theorem mesh_degree (I : Finset κ) (site : κ → k) (q : ℕ) :
    (mesh I site q).natDegree = q*I.card := by
  unfold mesh
  rw [Polynomial.natDegree_prod _ _ (fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
  simp [Polynomial.natDegree_pow,mul_comm]

theorem mesh_ne (I : Finset κ) (site : κ → k) (q : ℕ) : mesh I site q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)

theorem mesh_div {i : κ} (hi : i ∈ I) (q : ℕ) :
    (px-pc (site i))^q ∣ mesh I site q :=
  Finset.dvd_prod_of_mem (fun i => (px-pc (site i))^q) hi

theorem pivot_size (f : Polynomial k) (p : ℕ) : limited p 0 0 (pivot f^p) := by
  show ∀ u∈_,_
  induction p with
  | zero =>
    intro u hu
    rw [pow_zero,support_one,Finset.mem_singleton] at hu
    simp [hu]
  | succ p ih =>
    intro u hu
    rw [pow_succ] at hu
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    have hz : b=Finsupp.single (0 : Fin 4) 1 ∨ b=0 := by
      have h := support_sub _ («X» 0 : Poly k) (C f) hb
      rcases Finset.mem_union.mp h with h | h
      · exact .inl (Finset.mem_singleton.mp (by simpa only [support_X] using h))
      · right
        by_contra hn
        exact (mem_support_iff.mp h) (by simp [coeff_C,Ne.symm hn])
    have := ih a ha
    rcases hz with rfl|rfl
    · simp [Finsupp.single_apply]
      omega
    · simp only [add_zero]
      omega

theorem Fits.raise {G : Poly k} {f : Polynomial k} (p : ℕ)
    (h : Fits I site value N R D B L n G) (hf : ∀ i∈I, f.eval (site i)=value i)
    (ht : R+altitude N (pivot f^p)≤r) :
    Fits I site value N r (D+p) B L (n+p) (G * pivot f^p) := by
  refine ⟨?_,(altitude_product h.2.1 le_rfl).trans ht,?_⟩
  · intro u hu
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    have h₁ := h.1 _ ha
    have h₂ := pivot_size f p _ hb
    simp only [Finsupp.add_apply]
    omega
  intro i hi
  have hv : C (px-pc (site i)) ∣ tube (site i) (value i) (pivot f) := by
    have he : px-pc (site i) ∣ pc (value i)-f := by
      rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C,
        hf i hi,sub_self]
    have hz : C (px-pc (site i)) ∣ (C (pc (value i)-f) : Poly k) := map_dvd _ he
    simp only [map_sub] at hz
    simp only [tube,pivot,map_sub,eval₂Hom_C,eval₂Hom_X',Matrix.cons_val_zero]
    rw [add_sub_right_comm,sub_right_comm,add_sub_right_comm]
    exact dvd_add (dvd_sub (dvd_add hz (dvd_mul_right ..))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _) _))
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3≠0)) _)
  rw [map_mul,map_pow,pow_add]
  exact mul_dvd_mul (h.2.2 i hi) (pow_dvd_pow_of_dvd hv p)

theorem Fits.shift {G : Poly k} (q : ℕ) (h : Fits I site value N R D B L n G)
    (hr : R+q*I.card≤r) (hR : N*D≤R) :
    Fits I site value N r D B L (n+q) (C (mesh I site q) * G) := by
  let a : Col D B L → Polynomial k := fun z => G.coeff (key z)
  have he : pack a=G := unpack_eq G h.1
  have hg : pack (mesh I site q • a) = C (mesh I site q) * G := by rw [pack_smul,he]
  refine ⟨hg ▸ pack_support _,?_,?_⟩
  · rw [← hg]
    refine (altitude_pack _ _ _ (by omega)).mpr ?_
    have hm := (altitude_pack a N R hR).mp (he.symm ▸ h.2.1)
    intro z
    rw [Pi.smul_apply,smul_eq_mul]
    have ht := @Polynomial.natDegree_mul_le _ _ (mesh I site q) (a z)
    rw [mesh_degree] at ht
    have := hm z
    omega
  intro i hi
  rw [map_mul,show tube (site i) (value i) (C (mesh I site q)) = C (mesh I site q) by
    simp [tube],add_comm n q,pow_add]
  exact mul_dvd_mul (by simpa only [map_pow] using
    (map_dvd (C (σ:=Fin 4)) (mesh_div (site:=site) hi q))) (h.2.2 i hi)


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] [CharP k 2130706433] {D B L e δ β : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

theorem Fits.read_le {G : Poly k} (h : Fits I site value N R D B L n G)
    (hR : N*D≤R) (s : k) (u : Polynomial k) (hu : u.natDegree≤N) :
    (eval ![u,u.derivative,u.derivative.derivative,pc s] G).natDegree≤R := by
  let a : Col D B L → Polynomial k := fun z => G.coeff (key z)
  have he : pack a=G := unpack_eq G h.1
  have hm := (altitude_pack a N R hR).mp (he.symm ▸ h.2.1)
  rw [←he]
  exact read_degree s u a hu hm

theorem product_bound {q : κ → ℕ} {P : Polynomial k} (hs : Set.InjOn site ↑I)
    (hP : P ≠ 0) (h : ∀ i∈I, (px-pc (site i))^(q i) ∣ P) :
    (∑ i∈I, q i) ≤ P.natDegree := by
  have hv : (∏ i∈I, (px-pc (site i))^(q i)) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ h
    intro i hi j hj hne
    have hu := Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=k))
      (show site i ≠ site j from fun e => hne (hs hi hj e))
    exact hu.pow
  have hh := Polynomial.natDegree_le_of_dvd hv hP
  rw [Polynomial.natDegree_prod _ _ (fun i _ =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at hh
  simpa [Polynomial.natDegree_pow] using hh

theorem Fits.read_ge {G : Poly k} {k₀ : ℕ} (h : Fits I site value N R D B L (n+k₀) G)
    (hs : Set.InjOn site ↑I) (s : k) (u f : Polynomial k)
    (hf : ∀ i∈I, f.eval (site i)=value i)
    (hit : A ≤ (I.filter fun i => u.eval (site i)=value i).card)
    (p : ℕ) {P : Polynomial k}
    (hp : P=eval ![u,u.derivative,u.derivative.derivative,pc s] G)
    (he : mesh I site k₀ ∣ (u-f)^p * P) (hn : P≠0) :
    k₀*I.card+n*A ≤ P.natDegree := by
  let m := fun i => k₀ + (if u.eval (site i)=value i then n else 0)
  have hsum : k₀*I.card+n*A ≤ ∑ i∈I, m i := by
    unfold m
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      smul_eq_mul,smul_eq_mul,mul_comm k₀,mul_comm n]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right n hit) _
  refine hsum.trans (product_bound hs hn ?_)
  intro i hi
  unfold m
  split
  · rename_i h₁
    rw [add_comm,hp]
    exact tube_eval s h₁ (h.2.2 i hi)
  · rename_i h₁
    rw [add_zero]
    refine (Polynomial.prime_X_sub_C (site i)).pow_dvd_of_dvd_mul_left k₀ ?_ ((mesh_div (site:=site) hi k₀).trans he)
    intro h₂
    have hh := (Polynomial.prime_X_sub_C (site i)).dvd_of_dvd_pow h₂
    rw [Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,hf i hi,
      sub_eq_zero] at hh
    exact h₁ hh


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ β : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

/-- Dimension bound for the sum of two images when a short band of
coefficients determines the first coordinate in the kernel. -/
theorem meet {U V W : Space Γ k} [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    {Δ : Finset ι} (hΔ : Δ⊆Γ) (a b : ι → Polynomial k)
    (ha : ∀ u∈U,(fun z : ↥Γ => a z.val * u z)∈W)
    (hb : ∀ v∈V,(fun z : ↥Γ => b z.val * v z)∈W)
    (hn : ∀ z∈Γ,b z ≠ 0)
    (hd : ∀ u∈U,(∀ z : ↥Δ,u ⟨z.val,hΔ z.property⟩=0) → u=0)
    (hp : ∀ u∈U,∀ v∈V,(∀ z : ↥Γ,a z.val*u z=b z.val*v z) →
       ∀ z : ↥Γ, u z≠0 → n≤(u z).natDegree ∧ (u z).natDegree≤R) :
    finrank k U + finrank k V ≤ finrank k W + Δ.card*(R+1-n) := by
  let J : (U × V) →ₗ[k] W :=
    { toFun := fun t => ⟨_, W.sub_mem (ha _ t.1.property) (hb _ t.2.property)⟩
      map_add' := by
        intro s t
        apply Subtype.ext
        funext z
        change a z.val * (s.1.val z + t.1.val z) - b z.val * (s.2.val z + t.2.val z) =
          (a z.val*s.1.val z-b z.val*s.2.val z)+(a z.val*t.1.val z-b z.val*t.2.val z)
        ring
      map_smul' := by
        intro c t
        apply Subtype.ext
        funext z
        change a z.val * (c • t.1.val z) - b z.val * (c • t.2.val z) =
          c • (a z.val*t.1.val z-b z.val*t.2.val z)
        rw [smul_sub,mul_smul_comm,mul_smul_comm] }
  let T : LinearMap.ker J →ₗ[k] ((↥Δ × Fin (R+1-n)) → k) :=
    { toFun := fun f i => (f.val.1.val ⟨i.1.val,hΔ i.1.property⟩).coeff (n+i.2.val)
      map_add' := by
        intro f g
        funext i
        simp [Polynomial.coeff_add]
      map_smul' := by
        intro c f
        funext i
        simp [Polynomial.coeff_smul] }
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have he (z : ↥Γ) : a z.val*f.val.1.val z=b z.val*f.val.2.val z :=
      sub_eq_zero.mp (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp f.property)) z)
    have hu : f.val.1.val = 0 := by
      apply hd _ f.val.1.property
      intro z
      let z' : ↥Γ := ⟨z.val,hΔ z.property⟩
      change f.val.1.val z' = 0
      by_contra hn₀
      obtain ⟨hl,hr⟩ := hp _ f.val.1.property _ f.val.2.property he z' hn₀
      let i : Fin (R+1-n) := ⟨(f.val.1.val z').natDegree-n,by omega⟩
      have h := congrFun hf (z,i)
      change (f.val.1.val z').coeff (n+((f.val.1.val z').natDegree-n)) = 0 at h
      rw [Nat.add_sub_of_le hl] at h
      exact Polynomial.leadingCoeff_ne_zero.mpr hn₀ h
    apply Subtype.ext
    refine Prod.ext (Subtype.ext hu) (Subtype.ext ?_)
    funext z
    apply mul_left_cancel₀ (hn z.val z.property)
    rw [← he,hu,Pi.zero_apply]
    simp
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe] at hh
  rw [← Module.finrank_prod,← J.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_le _) hh


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] [CharP k 2130706433] {D B L e δ β : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

theorem Data.compare (h : Data Γ g S I site value F δ e β N μ)
    (w : Room δ e β D B L) (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    {U V W : Space Γ k} [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    {k₀ t : ℕ} (hR : N*D≤R) (hv₀ : N*(D+p)≤r)
    {f : Polynomial k} (hf : ∀ i∈I,f.eval (site i)=value i)
    (hq : R+altitude N (pivot f^p) ≤ t)
    (hq' : r+k₀*I.card≤t)
    (hu : Represents g S I site value N R D B L (n+k₀) U)
    (hv : Represents g S I site value N r (D+p) B L (n+p) V)
    (hw : Represents g S I site value N t (D+p) B L (n+k₀+p) W) :
    finrank k U + finrank k V ≤ finrank k W + gap δ e β D B L*(R+1-(k₀*I.card+n*A)) := by
  obtain ⟨Δ,hΔ,hd,_,hh⟩ := h.picked w
  refine le_trans (meet (U:=U) (V:=V) (W:=W) (R:=R) (n:=k₀*I.card+n*A) hΔ
    (fun z => (g z-f)^p) (fun _ => mesh I site k₀) ?_ ?_ (fun _ _ => mesh_ne I site k₀) ?_ ?_)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _)
  · intro u hU
    obtain ⟨G,hG,he⟩ := (hu _).mp hU
    refine (hw _).mpr ⟨G*pivot f^p,hG.raise p hf hq,?_⟩
    intro z
    rw [he]
    simp [see,pivot,mul_comm]
  · intro v hV
    obtain ⟨G,hG,he⟩ := (hv _).mp hV
    have ht := hG.shift k₀ hq' hv₀
    rw [add_right_comm] at ht
    refine (hw _).mpr ⟨C (mesh I site k₀)*G,ht,?_⟩
    intro z
    rw [he]
    simp [see]
  · intro u hU hx
    obtain ⟨G,hG,he⟩ := (hu _).mp hU
    have hz := hh G hG.1 (fun z hz => (he ⟨z,hΔ hz⟩).symm.trans (hx ⟨z,hz⟩))
    exact funext fun z => (he z).trans (hz _ z.property)
  intro u hU v hV he z hn
  obtain ⟨G,hG,eq⟩ := (hu _).mp hU
  constructor
  · exact hG.read_ge h.inj (S z.val) (g z.val) f hf (hit _ z.property) p
      (eq z) ⟨v z,he z⟩ hn
  rw [eq z]
  exact hG.read_le hR _ _ (h.height _ z.property)


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] [CharP k 2130706433] {D B L e δ β : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

theorem Data.compute (h : Data Γ g S I site value F δ e β N μ)
    (w : Room δ e β D B L) (hc : Cuts Γ g S F D B L)
    (n R : ℕ) (hr : N*D+altitude N F+I.card*n ≤ R) :
    ∃ U : Space Γ k, Module.Finite k U ∧ Represents g S I site value N R D B L n U ∧
       finrank k U + N*degrees D B L + I.card*toll D B L n =
        gap δ e β D B L*(R+1) + altitude N F*cells (D-δ) (B-e) (L-β) +
        N*degrees (D-δ) (B-e) (L-β) + (∑ i∈I,toll (D-δ) (B-e) (L-β) (n-μ i)) := by
  have hD : N*(D-δ) ≤ N*D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  obtain ⟨V,hV,hv,dv⟩ := sections I site value h.inj D B L N n R (fun _ => n)
    (fun _ _ => le_rfl) (by omega)
  obtain ⟨W,hW,hw,dw⟩ := sections I site value h.inj (D-δ) (B-e) (L-β) N n
    (R-altitude N F) (fun i => n-μ i) (fun _ _ => Nat.sub_le _ _) (by omega)
  letI : Module.Finite k V := hV
  letI : Module.Finite k W := hW
  let J : V →ₗ[k] (↥Γ → Polynomial k) :=
    { toFun := fun f z => read (g z.val) (S z.val) f.val
      map_add' := by intro f g;funext z;exact read_add _ _ _ _
      map_smul' := by intro c f;funext z;exact read_smul _ _ c _ }
  have je (f : V) (z : ↥Γ) : J f z = see g S (pack f.val) z.val := rfl
  have op (f : V) : Fits I site value N R D B L n (pack f.val) := by
    obtain ⟨h₁,h₂⟩ := (hv _).mp f.property
    exact ⟨pack_support _,(altitude_pack _ _ _ (by omega)).mpr h₁,h₂⟩
  refine ⟨LinearMap.range J,inferInstance,?_,?_⟩
  · intro f
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨pack u.val,op u,je u⟩
    rintro ⟨G,⟨hG,h₀,h₁⟩,he⟩
    let a := fun z : Col D B L => G.coeff (key z)
    have hga : pack a=G := unpack_eq G hG
    have ha : a∈V := by
      apply (hv a).mpr
      rw [← altitude_pack _ N R (by omega),hga]
      exact ⟨h₀,h₁⟩
    refine ⟨⟨a,ha⟩,?_⟩
    funext z
    rw [je,he]
    exact congrArg (fun m => see g S m z.val) hga
  have hj : finrank k (LinearMap.ker J) ≤ finrank k W := by
    refine sieve_kernel w.d w.b w.l h.ne h.weight h.velocity h.snd h.upper
      (show N*D+altitude N F≤R by omega) (fun f => (hv f).mp) hw J ?_
    intro f he
    exact hc _ (pack_support _) (fun z hz => (je f ⟨z,hz⟩).symm.trans (congrFun he ⟨z,hz⟩))
  have hm : finrank k W ≤ finrank k (LinearMap.ker J) := by
    obtain ⟨L₀,inj,prod⟩ := sieve_pack F δ D B L w.d w.b w.l h.ne h.size
    have lin (f : W) : L₀ f.val ∈ V := by
      obtain ⟨h₁,h₂⟩ := (hw _).mp f.property
      apply (hv _).mpr
      rw [← altitude_pack _ N R (by omega),prod]
      constructor
      · have hh := (altitude_pack f.val N (R-altitude N F) (by omega)).mpr h₁
        exact (altitude_product (le_refl (altitude N F)) hh).trans (by omega)
      intro i hi
      rw [map_mul]
      exact dvd_trans (pow_dvd_pow _ (show n≤μ i+(n-μ i) by omega))
        (by rw [pow_add];exact mul_dvd_mul (h.lower i hi) (h₂ i hi))
    let J₀ : W →ₗ[k] V := ((L₀.restrictScalars k).comp W.subtype).codRestrict V lin
    have lk (f : W) : J₀ f∈LinearMap.ker J := by
      apply LinearMap.mem_ker.mpr
      funext z
      rw [je]
      change see g S (pack (L₀ f.val)) z.val=0
      rw [prod]
      have he := h.zero z.val z.property
      unfold see at *
      rw [map_mul,he,zero_mul]
    have hi : Function.Injective (J₀.codRestrict _ lk) :=
      fun _ _ he => Subtype.ext (inj (congrArg Subtype.val (congrArg Subtype.val he)))
    exact LinearMap.finrank_le_finrank_of_injective hi
  rw [Finset.sum_const,smul_eq_mul] at dv
  change finrank k V + N*degrees D B L + I.card*toll D B L n = cells D B L*(R+1) at dv
  change finrank k W + N*degrees (D-δ) (B-e) (L-β) +
    (∑i∈I,toll (D-δ) (B-e) (L-β) (n-μ i)) =
    cells (D-δ) (B-e) (L-β)*(R-altitude N F+1) at dw
  have hh := LinearMap.finrank_range_add_finrank_ker J
  rw [le_antisymm hj hm] at hh
  have gg := (h.picked w).choose_spec.2.2.1
  have hp := Nat.sub_add_cancel gg
  have cq := congrArg (fun a => a*(R+1)) hp
  have cw := congrArg (fun a => cells (D-δ) (B-e) (L-β)*a)
    (show R-altitude N F+1+altitude N F=R+1 by omega)
  unfold gap
  rw [add_mul] at cq
  rw [mul_add _ _ (altitude N F),mul_comm _ (altitude N F)] at cw
  omega


end Sieve
end
section
namespace Sieve
variable {k ι κ : Type} [Field k] [CharP k 2130706433] {D B L e δ β : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

private theorem sieve_numbers {x y z g f R r m b p₀ a c d e t i j h u s : ℕ}
    (hr : m+b≤R)
    (hx : x+a+i=g*(R+1)+c+d+j)
    (hy : y+t+e=f*(r+1)+u+h)
    (hz : z+t+s=f*(r+m+1)+u+p₀)
    (ht : x+y ≤ z+g*(R+1-(m+b))) :
    c+d+(m+b)*g+s+(j+h) ≤ a+i+m*f+e+p₀ := by
  have h₀ := congrArg (fun k => g*k) (show R+1-(m+b)+(m+b)=R+1 by omega)
  have h₁ : f*(r+m+1)=f*(r+1)+m*f := by ring
  rw [mul_add,mul_comm g (m+b)] at h₀
  omega

theorem Data.sieve (h : Data Γ g S I site value F δ e β N μ)
    (w : Room δ e β D B L) (hc : Cuts Γ g S F (D+p) B L)
    (hit : ∀ z∈Γ, A ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (n k₀ : ℕ) :
    altitude N F*cells (D-δ) (B-e) (L-β) + N*degrees (D-δ) (B-e) (L-β) +
    (k₀*I.card+n*A)*gap δ e β D B L +
    I.card*toll (D+p) B L (n+k₀+p) +
    (∑ i∈I,(toll (D-δ) (B-e) (L-β) (n+k₀-μ i) +
      toll (D+p-δ) (B-e) (L-β) (n+p-μ i))) ≤
    N*degrees D B L + I.card*toll D B L (n+k₀) +
    k₀*I.card*gap δ e β (D+p) B L +
    I.card*toll (D+p) B L (n+p) +
    (∑ i∈I,toll (D+p-δ) (B-e) (L-β) (n+k₀+p-μ i)) := by
  let f := Lagrange.interpolate I site value
  have hf : ∀ i∈I, f.eval (site i)=value i := fun i hi =>
    Lagrange.eval_interpolate_at_node value h.inj hi
  let R := N*D+altitude N F+I.card*(n+k₀)+(k₀*I.card+n*A)
  let r := R+altitude N (pivot f^p)+N*(D+p)+altitude N F+I.card*(n+p)
  have hr : N*D+altitude N F+I.card*(n+k₀) ≤ R := by unfold R;omega
  have ht : N*(D+p)+altitude N F+I.card*(n+p) ≤ r := by unfold r;omega
  have hu : N*(D+p)+altitude N F+I.card*(n+k₀+p) ≤ r+k₀*I.card := by
    rw [add_right_comm n k₀,Nat.mul_add I.card (n+p),mul_comm k₀]
    omega
  obtain ⟨U,hU,u,du⟩ := h.compute w hc.down _ _ hr
  obtain ⟨V,hV,v,dv⟩ := h.compute (w.up p) hc _ _ ht
  obtain ⟨W,hW,z,dw⟩ := h.compute (w.up p) hc _ _ hu
  letI : Module.Finite k U := hU
  letI : Module.Finite k V := hV
  letI : Module.Finite k W := hW
  have gg := h.compare w hit (by omega : N*D≤R) (by omega : N*(D+p)≤r) hf
    (by unfold r;omega : R+altitude N (pivot f^p)≤r+k₀*I.card) le_rfl u v z
  rw [Finset.sum_add_distrib]
  rw [add_assoc (gap _ _ _ _ _ _ * _) _ (N * degrees _ _ _)] at dv dw
  exact sieve_numbers (by unfold R;omega : k₀*I.card+n*A≤R) du dv dw gg


end Sieve
end
end
end Aster71.Plane.Jet
end
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Jet.Sieve
open Finset
open scoped Classical
variable {D m n L p q t r j b h c : ℕ}
variable {k ι κ : Type} [Field k] [CharP k 2130706433]
    {Γ : Finset ι} {g : ι → Polynomial k} {S : ι → k}
    {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
    {δ e β N A : ℕ}
private theorem Data.numbers (h : Data Γ g S I site value F δ e β N μ)
    (w : Room δ e β D (2*m) L) (he : 2*m-e=2*t) :
    (gap δ e β D (2*m) L:ℤ) =
      (cells D (2*m) L:ℤ) - cells (D-δ) (2*t) (L-β) := by
  have hh := (h.picked w).choose_spec.2.2.1
  unfold gap
  rw [Nat.cast_sub hh,he]

theorem Data.account (h : Data Γ g S I site value F δ e β N μ)
    (w : Room δ e β D (2*m) L) (he : 2*m-e=2*t)
    (hc : Cuts Γ g S F (D+p) (2*m) L)
    (hit : ∀ z∈Γ, A≤(I.filter fun i => (g z).eval (site i)=value i).card)
    (hμ : ∀ i∈I, μ i ≤ n) :
    (altitude N F:ℤ)*cells (D-δ) (2*t) (L-β) + (N:ℤ)*degrees (D-δ) (2*t) (L-β) +
    (n:ℤ)*A*((cells D (2*m) L:ℤ)-cells (D-δ) (2*t) (L-β)) +
    (∑i∈I, paid (D-δ) t (L-β) (n-μ i) p) ≤
      (N:ℤ)*degrees D (2*m) L + (I.card:ℤ)*paid D m L n p := by
  have hh := h.sieve w hc hit n p
  have hi : D+p-δ=D-δ+p := by have := w.d; omega
  have hx : (∑ i∈I,(toll (D-δ) (2*m-e) (L-β) (n+p-μ i) +
      toll (D+p-δ) (2*m-e) (L-β) (n+p-μ i))) =
      ∑ i∈I,(toll (D-δ) (2*t) (L-β) (n-μ i+p)+
      toll (D-δ+p) (2*t) (L-β) (n-μ i+p)) := by
    refine sum_congr rfl fun i hl => ?_
    rw [he,hi,show n+p-μ i=n-μ i+p by have := hμ i hl;omega]
  have hy : (∑ i∈I,toll (D+p-δ) (2*m-e) (L-β) (n+p+p-μ i)) =
      ∑ i∈I,toll (D-δ+p) (2*t) (L-β) (n-μ i+p+p) := by
    refine sum_congr rfl fun i hl => ?_
    rw [he,hi,show n+p+p-μ i=n-μ i+p+p by have := hμ i hl;omega]
  rw [hx,hy,he] at hh
  have hz := (Nat.cast_le (α:=ℤ)).mpr hh
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at hz
  rw [h.numbers w he,h.numbers (w.up p) he,hi] at hz
  unfold paid
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at hz ⊢
  linear_combination hz

end Aster71.Plane.Jet.Sieve
end
