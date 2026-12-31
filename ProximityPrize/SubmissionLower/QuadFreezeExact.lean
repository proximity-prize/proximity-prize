import ProximityPrize.SubmissionLower.QuadEulerGrid
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Choose
import ProximityPrize.SubmissionLower.QuadLoomImage
import ProximityPrize.SubmissionLower.QuadReliefGrade
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Derivative
import ProximityPrize.SubmissionLower.QuadPivotLead
import ProximityPrize.SubmissionLower.QuadArrowDPair
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import ProximityPrize.SubmissionLower.QuadFreezeKernel
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic.Budget
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Polynomial
variable {K : Type} [Field K] {ι α : Type*}
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
private def lowEval (β : K) (n : ℕ) (f : K[X]) (ξ : K) : K :=
  ∑ j : Fin (n+1), (taylor β f).coeff j * (ξ-β)^j.val

private theorem eval_split (β ξ : K) (n : ℕ) (f : K[X]) :
    f.eval ξ = lowEval β n f ξ + (ξ-β)^(n+1) *
      ((taylor β f) /ₘ («X» : K[X])^(n+1)).eval (ξ-β) := by
  let T := taylor β f
  let Q : K[X] := «X»^(n+1)
  have hm : Q.Monic := monic_X.pow _
  have hQ : Q.degree = (n+1 : ℕ) := degree_X_pow _
  have hqr := modByMonic_add_div T Q
  have hcoeff (j : Fin (n+1)) : (T %ₘ Q).coeff j = T.coeff j := by
    have h := congrArg (fun p : K[X] => p.coeff j) hqr
    simpa [Q, coeff_X_pow_mul', Nat.not_le.mpr j.isLt] using h
  have hlow : (T %ₘ Q).eval (ξ-β) = lowEval β n f ξ := by
    rw [← sum_modByMonic_coeff (p:=T) hm (le_of_eq hQ)]
    simp [lowEval, eval_finsetSum, hcoeff, T]
  have h := congrArg (eval (ξ-β)) hqr
  change (T %ₘ Q + Q * (T /ₘ Q)).eval (ξ-β) = T.eval (ξ-β) at h
  rw [eval_add, eval_mul, hlow] at h
  simpa [Q, T, taylor_eval_sub] using h.symm

private theorem quotient_degree (β : K) (n m : ℕ) (f : K[X])
    (hf : f.natDegree ≤ n+m) :
    ((taylor β f) /ₘ («X» : K[X])^(n+1)).degree < (m : ℕ) := by
  let T := taylor β f
  let Q : K[X] := «X»^(n+1)
  have hm : Q.Monic := monic_X.pow _
  have hT : T.natDegree = f.natDegree := natDegree_taylor f β
  change (T /ₘ Q).degree < (m : ℕ)
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hq : T /ₘ Q = 0 := (divByMonic_eq_zero_iff hm).2 (by
      have hlt : T.natDegree < n+1 := by omega
      rw [show Q.degree = ↑(n+1 : ℕ) from degree_X_pow _]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt))
    simp [hq]
  by_cases hq : T /ₘ Q = 0
  · simp [hq]
  rw [degree_eq_natDegree hq]
  simp only [Nat.cast_withBot, WithBot.coe_lt_coe, natDegree_divByMonic _ hm, hT]
  have : Q.natDegree = n+1 := natDegree_X_pow _
  omega

private theorem eval_interpolated [DecidableEq ι] (β ξ : K) (n : ℕ) (S : Finset ι)
    (site : ι → K) (hinj : Set.InjOn site S) (hβ : ∀ i∈S, site i ≠ β)
    (f : K[X]) (hf : f.natDegree ≤ n+S.card) :
    f.eval ξ = lowEval β n f ξ + (ξ-β)^(n+1) *
      ∑ i ∈ S, ((f.eval (site i) - lowEval β n f (site i)) / (site i-β)^(n+1)) *
        (Lagrange.basis S (fun i => site i-β) i).eval (ξ-β) := by
  let R := (taylor β f) /ₘ («X» : K[X])^(n+1)
  let v := fun i => site i-β
  let r := fun i => (f.eval (site i) - lowEval β n f (site i)) / v i ^ (n+1)
  have hv : Set.InjOn v S := by
    intro i hi j hj he
    exact hinj hi hj (sub_left_inj.mp he)
  have hR : R = Lagrange.interpolate S v r := by
    refine Lagrange.eq_interpolate_of_eval_eq r hv (quotient_degree β n S.card f hf) ?_
    intro i hi
    dsimp [r]
    apply (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr (hβ i hi)))).2
    rw [mul_comm, eq_sub_iff_add_eq, add_comm]
    exact (eval_split β (site i) n f).symm
  have h := eval_split β ξ n f
  change f.eval ξ = lowEval β n f ξ + (ξ-β)^(n+1) * R.eval (ξ-β) at h
  rw [h, hR, Lagrange.interpolate_apply]
  simp [eval_finsetSum, r, v]

variable {R : Type} [CommRing R] [Algebra K R]

variable {W : Filtered K R} {Λ : Finset α} {φ : α → R →ₐ[K] K} {δ : α → Polynomial K}

def Covers (W : Filtered K R) (Λ : Finset α) (φ : α → R →ₐ[K] K) (δ : α → Polynomial K) : Prop :=
  ∀ n≤132162, ∃ (D:R) (P:ℕ→R), D ∈ W.W (n+1) ∧ (∀ j≤n, P j ∈ W.W (n+1)) ∧
    ∀ z∈Λ, φ z D≠0 ∧ ∀ j≤n,φ z (P j) = φ z D * (δ z).coeff j

theorem Covers.inj (h : Covers W Λ φ δ)
    (hd : ∀ z∈Λ,(δ z).natDegree ≤ 132162) (hi : Set.InjOn δ ↑Λ) :
    Set.InjOn φ ↑Λ := by
  intro z hz w hw hzw
  apply hi hz hw
  ext n
  by_cases hn : n ≤ 132162
  · obtain ⟨D,P,_,_,he⟩ := h n hn
    have ho := (he z hz).2 n le_rfl
    rw [hzw] at ho
    exact mul_left_cancel₀ (he w hw).1 (ho.symm.trans ((he w hw).2 n le_rfl))
  · rw [coeff_eq_zero_of_natDegree_lt ((hd _ hz).trans_lt (not_le.mp hn)),
      coeff_eq_zero_of_natDegree_lt ((hd _ hw).trans_lt (not_le.mp hn))]

theorem Covers.tests (h : Covers W Λ φ δ)
    (hd : ∀ z∈Λ,(δ z).natDegree ≤ 132162)
    (I : Finset ι) (site value : ι → K) (hi : Set.InjOn site ↑I) (hs : ∀ i∈I, site i ≠ 0) :
    Tests W Λ I φ (fun i z => (δ z).eval (site i) = value i) := by
  classical
  intro Γ hΓ _ S hS hcard hh i _ _
  let n := 132162 - S.card
  have hn : n ≤ 132162 := Nat.sub_le _ _
  have hn' : n + S.card = 132162 := Nat.sub_add_cancel hcard
  have hs' : n+1 ≤ 132163-S.card := by omega
  obtain ⟨D,P,hD,hP,he⟩ := h n hn
  let L := fun ξ : K => ∑ j : Fin (n+1), ξ^j.val • P j.val
  let ξ := site i
  let c := fun j : ι => (Lagrange.basis S (fun l => site l-0) j).eval (ξ-0)
  let F := fun j : ι => (c j / site j^(n+1)) • (value j • D - L (site j))
  refine ⟨L ξ + ξ^(n+1) • (∑ j∈S,F j) - value i • D,?_,?_⟩
  · have hL (x : K) : L x ∈ W.W (n+1) := by
      apply Submodule.sum_mem
      exact fun j _ => Submodule.smul_mem _ _ (hP _ (Nat.le_of_lt_succ j.isLt))
    apply W.mono hs'
    refine Submodule.sub_mem _ (Submodule.add_mem _ (hL _)
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_))) (Submodule.smul_mem _ _ hD)
    exact fun j _ => Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ hD) (hL _))
  · intro z hz
    have hL x : φ z (L x) = φ z D * lowEval 0 n (δ z) x := by
      simp only [L,lowEval,map_sum,map_smul,smul_eq_mul,taylor_zero,sub_zero,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [(he z (hΓ hz)).2 _ (Nat.le_of_lt_succ j.isLt)]
      ring
    have hF : φ z (∑ j∈S,F j) = φ z D *
        ∑ j∈S, (((δ z).eval (site j) - lowEval 0 n (δ z) (site j)) / (site j-0)^(n+1)) * c j := by
      rw [map_sum,mul_sum]
      refine sum_congr rfl fun j hj => ?_
      simp only [F,map_smul,map_sub,hL,hh j hj z hz,smul_eq_mul,sub_zero]
      ring
    have eqn := eval_interpolated 0 ξ n S site (hi.mono hS)
      (fun j hj => hs _ (hS hj)) (δ z) (by rw [hn'];exact hd _ (hΓ hz))
    change (δ z).eval ξ = lowEval 0 n (δ z) ξ + (ξ-0)^(n+1) *
      (∑ j∈S, (((δ z).eval (site j) - lowEval 0 n (δ z) (site j)) / (site j-0)^(n+1)) * c j) at eqn
    rw [sub_zero] at eqn
    rw [map_sub,map_add,map_smul,map_smul,hF,hL,smul_eq_mul,smul_eq_mul]
    change (δ z).eval ξ = value i ↔ _
    rw [eqn,mul_left_comm (ξ^(n+1)),←mul_add,mul_comm (value i),←mul_sub,mul_eq_zero,
      or_iff_right (he z (hΓ hz)).1,sub_eq_zero]
end Aster71.Plane.Cubic.Grid.Generic.Budget
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Generic
section
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k ι : Type} [Field k] {α : Type*}
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem price {Γ : Finset ι} {δ : ι → Polynomial k}
    {I : Finset α} {site value : α → k}
    (h : Chart Γ δ I site value) (S T v : ι → k) (w q : ℕ) (hw : 1≤w) (hq : 0<q)
    (J : Tri k) (hJ : J≠0) (hfit : Box w q J)
    (hz : ∀ z∈Γ, eval ![S z,T z,v z] J = 0)
    (hp : ∀ n≤132162, ∃ D : Tri k, ∃ P : ℕ → Tri k,
      Box w (2*(n+1)) D ∧ (∀ j≤n, Box w (2*(n+1)) (P j)) ∧
      ∀ z∈Γ, eval ![S z,T z,v z] D ≠ 0 ∧ ∀ j≤n,
        eval ![S z,T z,v z] (P j) = eval ![S z,T z,v z] D * (δ z).coeff j) :
    Γ.card ≤ 24*w*q*194310^2 := by
  let φ : ι → Tri k →ₐ[k] k := fun z =>
    { toRingHom := eval ![S z,T z,v z], commutes' := fun a => eval_C _ }
  have hh : Budget.Covers (Budget.fast (Budget.filt k hw)) Γ φ δ := hp
  exact (Budget.project_cut (Budget.filt k hw) Γ I φ (fun i z => (δ z).eval (site i) = value i)
    h.hN h.hA h.overlap (hh.inj h.hd h.hi) (hh.tests h.hd I site value h.hs h.hz)
    (Budget.free hw) (Budget.growth k hw) J hJ (a:=q) hfit hq hz).trans (le_of_eq (by ring))

end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset
open Aster71.Plane.QuadTaylor.Euler
open Aster71.Plane.QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k]
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
def layer (P : Four k) (a b : ℕ) : Tri k :=
  ∑ m ∈ bounds P, if m.1=a ∧ b≤m.2 then
    C (m.2.choose b : k) * incl (pick P m.1 m.2) * «X» 2 ^ (m.2-b)
    else 0

variable {W : ℕ}

theorem box_iff {n : ℕ} {P : Tri k} :
    Box W n P ↔ ∀ i, degreeOf i P ≤ if i=2 then W*n else n := by
  refine ⟨fun h i => ?_, fun h => ⟨h 0,h 1,h 2⟩⟩
  fin_cases i
  · exact h.1
  · exact h.2.1
  exact h.2.2

theorem layer_bound {P : Four k} (hp : Aster71.Plane.QuadTaylor.Euler.Simple.narrow P) (hy : degreeOf 1 P ≤ W)
    (a b : ℕ) (i : Fin 3) :
    degreeOf i (layer P a b) ≤ if i=2 then W else 1 := by
  unfold layer
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun m hm => ?_)
  split
  · refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_C_mul_le ..)
      (degreeOf_pow_le ..)).trans ?_)
    have hb : m.2 ≤ W := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
      exact (monomial_le_degreeOf 1 ht).trans hy
    have hp' := pick_bound hp m.1 m.2
    fin_cases i
    · have he : degreeOf 0 (incl (pick P m.1 m.2)) ≤ 1 :=
        (degreeOf_rename_of_injective (p:=pick P m.1 m.2)
          (Fin.castSucc_injective 2) (0:Fin 2)).le.trans (hp' 0)
      simpa [degreeOf_X_of_ne (by decide : (2:Fin 3)≠0),
        degreeOf_X_of_ne (by decide : (0:Fin 3)≠2)] using he
    · have he : degreeOf 1 (incl (pick P m.1 m.2)) ≤ 1 :=
        (degreeOf_rename_of_injective (p:=pick P m.1 m.2)
          (Fin.castSucc_injective 2) (1:Fin 2)).le.trans (hp' 1)
      simpa [degreeOf_X_of_ne (by decide : (2:Fin 3)≠1),
        degreeOf_X_of_ne (by decide : (1:Fin 3)≠2)] using he
    · have e := incl_no (pick P m.1 m.2)
      simp [incl] at e
      simp [incl]
      omega
  · simp


theorem layer_box {P : Four k} (hp : Aster71.Plane.QuadTaylor.Euler.Simple.narrow P) (hy : degreeOf 1 P ≤ W)
    (a b : ℕ) : Box W 1 (layer P a b) :=
  box_iff.mpr fun i => by simpa only [Nat.mul_one] using layer_bound hp hy a b i

def window (P : Four k) : Finset (ℕ×ℕ) :=
  (range (degreeOf 0 P + 1)) ×ˢ (range (degreeOf 1 P + 1))

theorem origin (P : Four k) : (0,0) ∈ window P := by simp [window]

private theorem mix (f : Polynomial k) (s t v : k) (P : Four k)
    (u : ℕ×ℕ) (hu : u.1 ≤ degreeOf 0 P) (hy : u.2 ≤ degreeOf 1 P) :
    pc (eval ![s,t] (pick P u.1 u.2)) * (px^u.1 * (f+pc v)^u.2) =
      ∑ ab ∈ window P,
        pc (eval ![s,t,v] (if u.1=ab.1 ∧ ab.2≤u.2 then
          C (u.2.choose ab.2 : k) * incl (pick P u.1 u.2) * «X» 2 ^ (u.2-ab.2)
          else 0)) * (px^ab.1 * f^ab.2) := by
  rw [window,Finset.sum_product, Finset.sum_eq_single_of_mem u.1
    (mem_range.mpr (Nat.lt_succ_of_le hu))]
  · simp only [eq_self,true_and]
    rw [←Finset.sum_subset (range_mono (Nat.succ_le_succ hy))
      (by
        intro x hx hn
        have hf : ¬x≤u.2 := by simp only [mem_range] at hn;omega
        simp [hf])]
    rw [add_pow,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
    simp only [if_pos hb',map_mul,eval_C,incl_eval,map_pow,eval_X]
    simp only [show ![s,t,v] (2:Fin 3)=v by rfl,
      map_mul,map_pow,map_natCast]
    ring
  intro a ha hne
  simp [Ne.symm hne]

theorem collect_layer (f : Polynomial k) (s t v : k) (P : Four k) :
    applyTo (f+pc v) s t P = ∑ ab ∈ window P,
        pc (eval ![s,t,v] (layer P ab.1 ab.2)) * (px^ab.1 * f^ab.2) := by
  rw [collect _ _ _ _ (L:=bounds P) (fun _ h => h)]
  simp only [layer,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s:=window P)]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
  exact mix _ _ _ _ _ _ (monomial_le_degreeOf 0 hm) (monomial_le_degreeOf 1 hm)

def shift (g : Polynomial k) := g - pc (g.coeff 0)

theorem shift_zero (g : Polynomial k) : (shift g).coeff 0 = 0 := by simp [shift]

theorem regular (g : Polynomial k) (s t : k) (P : Four k) :
    (applyTo g s t P).coeff 0 = eval ![s,t,g.coeff 0] (layer P 0 0) := by
  have h := collect_layer (shift g) s t (g.coeff 0) P
  rw [show shift g + pc (g.coeff 0) = g from sub_add_cancel ..] at h
  rw [h,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem (0,0) (origin P)]
  · simp
  intro u _ hu
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_zero_eq_eval_zero (_ * _),Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_X,
    ←Polynomial.coeff_zero_eq_eval_zero (shift g),shift_zero]
  by_cases h₁:u.1=0
  · have h₂:u.2≠0 := fun e => hu (Prod.ext h₁ e)
    rw [zero_pow h₂,mul_zero,mul_zero]
  rw [zero_pow h₁,zero_mul,mul_zero]

end
section
set_option linter.all false
open MvPolynomial Finset
open Aster71.Plane.QuadTaylor.Euler
open Aster71.Plane.QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k]
section
variable {W a b c d:ℕ} {P Q:Tri k}
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem Box.up (h:Box W a P) (ha:a≤c) : Box W c P :=
  ⟨h.1.trans ha,h.2.1.trans ha,h.2.2.trans (Nat.mul_le_mul_left _ ha)⟩

theorem Box.mul (h:Box W a P) (g:Box W c Q) : Box W (a+c) (P*Q) := by
  refine ⟨(degreeOf_mul_le ..).trans (Nat.add_le_add h.1 g.1),
    (degreeOf_mul_le ..).trans (Nat.add_le_add h.2.1 g.2.1),
    (degreeOf_mul_le ..).trans ?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add h.2.2 g.2.2

theorem Box.add (h:Box W a P) (g:Box W a Q) : Box W a (P+Q) :=
  ⟨(degreeOf_add_le ..).trans (max_le h.1 g.1),
    (degreeOf_add_le ..).trans (max_le h.2.1 g.2.1),
    (degreeOf_add_le ..).trans (max_le h.2.2 g.2.2)⟩

theorem Box.scale (h:Box W a P) (x:k) : Box W a (C x*P) :=
  ⟨(degreeOf_C_mul_le ..).trans h.1,(degreeOf_C_mul_le ..).trans h.2.1,
    (degreeOf_C_mul_le ..).trans h.2.2⟩

structure Sheet (ι k : Type) [Field k] where
  labels : Finset ι
  x : ι → Fin 3 → k
  W : ℕ
  D : Tri k
  size : Box W 1 D
  live : ∀ z∈labels, eval (x z) D≠0

namespace Sheet
variable (t : Sheet ι k)

def Can (a:ℕ) (F:ι→k) : Prop :=
  ∃ P : Tri k, Box t.W a P ∧ ∀ z∈t.labels,
    eval (t.x z) P = eval (t.x z) t.D ^ a * F z

theorem den (a:ℕ) : Box t.W a (t.D ^ a) := by
  induction a with
  | zero => simp [Box]
  | succ n ih => rw [pow_succ];exact ih.mul t.size

theorem const (a:ℕ) (x:k) : t.Can a (fun _ => x) := by
  refine ⟨C x*t.D^a,((t.den a).scale _),?_⟩
  intro z _
  rw [map_mul,map_pow,eval_C,mul_comm]

theorem zero (a:ℕ) : t.Can a (fun _ => 0) := t.const a 0

variable {t} {F G:ι→k}
theorem Can.like (h:t.Can a F) (he : ∀ z∈t.labels,G z=F z) : t.Can a G := by
  obtain ⟨P,hP,hv⟩ := h
  exact ⟨P,hP,fun z hz => by rw [he z hz,hv z hz]⟩

theorem Can.mul (h:t.Can a F) (g:t.Can c G) : t.Can (a+c) (fun z => F z*G z) := by
  obtain ⟨P,hP,hv⟩ := h
  obtain ⟨Q,hQ,hw⟩ := g
  refine ⟨P*Q,hP.mul hQ,?_⟩
  intro z hz
  rw [map_mul,pow_add,hv z hz,hw z hz]
  ring

theorem Can.raise (h:t.Can a F) (ha:a≤c) : t.Can c F := by
  have hm := h.mul (t.const (c-a) 1)
  simpa only [Nat.add_sub_of_le ha,mul_one] using hm

theorem Can.scale (h:t.Can a F) (x:k) : t.Can a (fun z => F z*x) := by
  obtain ⟨P,hP,hv⟩ := h
  refine ⟨C x*P,hP.scale x,?_⟩
  intro z hz
  rw [map_mul,eval_C,hv z hz]
  ring

theorem Can.add (h:t.Can a F) (g:t.Can a G) : t.Can a (fun z => F z+G z) := by
  obtain ⟨P,hP,hv⟩ := h
  obtain ⟨Q,hQ,hw⟩ := g
  exact ⟨P+Q,hP.add hQ,fun z hz => by rw [map_add,hv z hz,hw z hz,mul_add]⟩

theorem can_sum {α:Type} {s:Finset α} {F:α→ι→k}
    (h:∀ i∈s,t.Can a (F i)) : t.Can a (fun z => ∑ i∈s,F i z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using t.zero a
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Can.divide (h:t.Can a F) {P:Tri k} (hp:Box t.W 1 P) :
    t.Can (a+1) (fun z => eval (t.x z) P * F z / eval (t.x z) t.D) := by
  obtain ⟨Q,hQ,hv⟩ := h
  refine ⟨Q*P,hQ.mul hp,?_⟩
  intro z hz
  rw [map_mul,hv z hz,pow_succ,mul_assoc _ (eval (t.x z) t.D) _,mul_div_cancel₀ _ (t.live z hz)]
  ring

end Sheet
end
section
local notation "px" => Polynomial.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Sheet
variable {k ι : Type} [Field k]
structure Series (c : Sheet ι k) (b r : ℕ) (F : ι → Polynomial k) : Prop where
  low : ∀ n < r, ∀ z∈c.labels, (F z).coeff n = 0
  fits : ∀ n < r+b, c.Can (2*n-r) (fun z => (F z).coeff n)

variable {c : Sheet ι k} {r s b : ℕ} {F G : ι → Polynomial k}

theorem Series.theta (h : c.Series b r F) :
    c.Series b r (fun z => Aster71.Plane.QuadTaylor.Euler.theta (F z)) := by
  constructor
  · intro n hn z hz
    rw [theta_coeff,h.low _ hn z hz,zero_mul]
  intro n hn
  simpa only [theta_coeff] using (h.fits n hn).scale (n:k)

theorem Series.prod (h : c.Series b r F) (g : c.Series b s G) :
    c.Series b (r+s) (fun z => F z * G z) := by
  constructor
  · intro n hn z hz
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.mem_antidiagonal.mp hu
    by_cases h₀ : u.1 < r
    · rw [h.low _ h₀ _ hz,zero_mul]
    · rw [g.low _ (by omega : u.2<s) _ hz,mul_zero]
  intro n hn
  simp only [Polynomial.coeff_mul]
  refine can_sum (F:=fun (u : ℕ × ℕ) z => (F z).coeff u.1 * (G z).coeff u.2) ?_
  intro u hu
  have he := Finset.mem_antidiagonal.mp hu
  by_cases h₀ : u.1 < r
  · exact (c.zero ..).like fun z hz => by rw [h.low _ h₀ _ hz,zero_mul]
  by_cases h₁ : u.2 < s
  · exact (c.zero ..).like fun z hz => by rw [g.low _ h₁ _ hz,mul_zero]
  have hp := (h.fits u.1 (by omega)).mul (g.fits u.2 (by omega))
  exact hp.raise (by omega)

theorem X_series (c : Sheet ι k) (b : ℕ) : c.Series b 1 (fun _ => Polynomial.X) := by
  constructor
  · intro n hn z hz
    rw [Nat.eq_zero_of_le_zero (by omega : n≤0)]
    simp
  · intro n hn
    exact c.const _ ((Polynomial.X:Polynomial k).coeff n)

theorem Series.pow (h : c.Series b 1 F) (m : ℕ) :
    c.Series b m (fun z => F z ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact ⟨fun n hn => False.elim (Nat.not_lt_zero _ hn), fun n _ =>
      c.const _ ((1:Polynomial k).coeff n)⟩
  | succ j ih => simpa only [pow_succ] using ih.prod h


theorem Series.term (h : c.Series b 1 F) (u v w : ℕ) :
    c.Series b (u+v+w) (fun z => product u v w (F z)) :=
  ((X_series c b).pow u |>.prod (h.pow v)).prod (h.theta.pow w)

end Sheet
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset
open Aster71.Plane.QuadTaylor.Euler
open Aster71.Plane.QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k]
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
section
def contribution (P : Four k) (a c : ℕ) (f : Polynomial k) (x : Fin 3 → k)
    (u : ℕ × ℕ) := pc (eval x (layer P u.1 u.2)) * product (u.1+a) u.2 c f

theorem expand_contribution (g : Polynomial k) (s t : k) (P : Four k) (a c:ℕ) :
    applyTo g s t P * (px^a * theta (shift g)^c) =
      ∑ u∈window P, contribution P a c (shift g) ![s,t,g.coeff 0] u := by
  have h := collect_layer (shift g) s t (g.coeff 0) P
  rw [show shift g + pc (g.coeff 0) = g from sub_add_cancel ..] at h
  rw [h,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [contribution,product,euler,theta,pow_add]
  ring

def term (P : Four k) (a c n : ℕ) (f : Polynomial k) (x : Fin 3 → k)
    (u : ℕ × ℕ) := eval x (layer P u.1 u.2) * (product (u.1+a) u.2 c f).coeff n

theorem coeff_recur {g : Polynomial k} {s t : k} {D N : Four k}
    (he : px^132400 ∣ applyTo g s t D * g.derivative - applyTo g s t N)
    (n:ℕ) (hn:n≤132162) :
    (n:k)*eval ![s,t,g.coeff 0] (layer D 0 0) * (shift g).coeff n =
      (∑ u∈window N, term N 1 0 n (shift g) ![s,t,g.coeff 0] u) -
      ∑ u∈(window D).erase (0,0), term D 0 1 n (shift g) ![s,t,g.coeff 0] u := by
  have hv : px^132400 ∣ applyTo g s t D * (px^0 * theta (shift g)^1) -
      applyTo g s t N * (px^1 * theta (shift g)^0) := by
    convert dvd_mul_of_dvd_right he px using 1
    simp only [pow_zero,one_mul,pow_one,mul_one,theta,shift,map_sub,Polynomial.derivative_C,
      sub_zero]
    ring
  have h := Polynomial.X_pow_dvd_iff.mp hv n (by omega)
  rw [expand_contribution,expand_contribution,Polynomial.coeff_sub,
    Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff,
    ←Finset.add_sum_erase _ _ (origin D)] at h
  have hu : (contribution D 0 1 (shift g) ![s,t,g.coeff 0] (0,0)).coeff n =
      (n:k) * eval ![s,t,g.coeff 0] (layer D 0 0) * (shift g).coeff n := by
    simp only [contribution,product,Nat.add_zero,pow_zero,pow_one,one_mul,Polynomial.coeff_C_mul]
    change _ * (theta (shift g)).coeff n = _
    rw [theta_coeff]
    ring
  rw [hu] at h
  simp only [contribution,Polynomial.coeff_C_mul] at h
  exact eq_sub_of_add_eq (sub_eq_zero.mp h)

end
section
namespace Sheet
variable {t:Sheet ι k} {n:ℕ} {f:ι→Polynomial k}

theorem charges {P:Four k} (hP:Aster71.Plane.QuadTaylor.Euler.Simple.narrow P) (hy:degreeOf 1 P≤t.W)
    (h:t.Series (n-1) 1 f) (hn:1≤n)
    {a c:ℕ} {L:Finset (ℕ×ℕ)}
    (hu:∀u∈L,2≤u.1+a+u.2+c ∨ u.2=0 ∧ c=0) :
    t.Can (2*n-1) (fun z =>
      ∑ u∈L, term P a c n (f z) (t.x z) u / eval (t.x z) t.D) := by
  apply can_sum (F:=fun (u:ℕ×ℕ) z => term P a c n (f z) (t.x z) u / eval (t.x z) t.D)
  intro u hv
  have hs : t.Can (2*n-2) (fun z => (product (u.1+a) u.2 c (f z)).coeff n) := by
    rcases hu u hv with hb | ⟨hb,hc⟩
    · exact ((h.term (u.1+a) u.2 c).fits n (by omega)).raise (by omega)
    simp only [product,hb,hc,pow_zero,mul_one]
    exact t.const _ (((px:Polynomial k)^(u.1+a)).coeff n)
  exact (hs.divide (layer_box hP hy _ _)).raise (by omega)

theorem solve [CharP k 2130706433] (t:Sheet ι k) (f:ι→Polynomial k) (D N:Four k)
    (hD:Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hN:Aster71.Plane.QuadTaylor.Euler.Simple.narrow N) (hyD:degreeOf 1 D≤t.W) (hyN:degreeOf 1 N≤t.W)
    (hz:∀z∈t.labels,(f z).coeff 0=0)
    (he:∀z∈t.labels,∀ n:ℕ,n≤132162 →
      (n:k)*eval (t.x z) t.D * (f z).coeff n =
      (∑ u∈window N, term N 1 0 n (f z) (t.x z) u) -
      ∑ u∈(window D).erase (0,0), term D 0 1 n (f z) (t.x z) u)
    (n:ℕ) (hn:n≤132162) : t.Can (2*n-1) (fun z => (f z).coeff n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz' : n=0
    · subst n
      exact (t.zero ..).like hz
    have hp := Nat.pos_of_ne_zero hz'
    have hs : t.Series (n-1) 1 f := by
      constructor
      · intro i hi
        rw [show i=0 by omega]
        exact hz
      intro i hi
      exact ih i (by omega) (by omega)
    have h1 := charges hN hyN hs hp (a:=1) (c:=0) (L:=window N) (by intro u _; omega)
    have h2 := charges hD hyD hs hp (a:=0) (c:=1) (L:=(window D).erase (0,0)) (by
      intro u hu
      left
      have hx := (mem_erase.mp hu).1
      by_contra! hq
      exact hx (Prod.ext (by dsimp;omega) (by dsimp;omega)))
    apply ((h1.add (h2.scale (-1))).scale (n:k)⁻¹).like
    intro z h
    rw [←Finset.sum_div,←Finset.sum_div,mul_neg_one,←sub_eq_add_neg,
      ←sub_div,←he z h n hn]
    have hm := t.live z h
    have hne : (n:k) ≠ 0 := by
      rw [←Nat.cast_zero (R:=k)]
      exact fun he => hz' (CharP.natCast_injOn_Iio k 2130706433
        (show n<2130706433 by omega) (show 0<2130706433 by decide) he)
    field_simp

end Sheet
end
section
theorem Sheet.packet (t:Sheet ι k) (δ:ι→Polynomial k)
    (hw:1≤t.W) (hv:∀ z∈t.labels,t.x z 2=(δ z).coeff 0)
    (h : ∀ i≤132162, t.Can (2*i-1) (fun z => (shift (δ z)).coeff i))
    (n:ℕ) (hn:n≤132162) :
    ∃ D:Tri k,∃ P:ℕ→Tri k,Box t.W (2*(n+1)) D ∧ (∀ l≤n, Box t.W (2*(n+1)) (P l)) ∧
      ∀ z∈t.labels,eval (t.x z) D ≠ 0 ∧ ∀ l≤n,
        eval (t.x z) (P l)=eval (t.x z) D * (δ z).coeff l := by
  let a := 2*n-1
  have fit (l:ℕ) (hl:l≤n) : ∃ P:Tri k, Box t.W (2*(n+1)) P ∧ ∀ z∈t.labels,
      eval (t.x z) P=eval (t.x z) (t.D^a)*(δ z).coeff l := by
    by_cases h0:l=0
    · subst l
      have hx : Box t.W 1 («X» 2:Tri k) := by simp [Box,degreeOf_X,hw]
      exact ⟨t.D^a * «X» 2, ((t.den a).mul hx).up (by unfold a;omega),
        fun z h => by rw [map_mul,eval_X,hv z h]⟩
    obtain ⟨P,hP,hvP⟩ := (h l (by omega)).raise (show 2*l-1≤a by unfold a;omega)
    refine ⟨P,hP.up (by unfold a;omega),?_⟩
    intro z hz'
    rw [map_pow]
    simpa only [shift,Polynomial.coeff_sub,Polynomial.coeff_C_of_ne_zero h0,
      sub_zero] using hvP z hz'
  choose! P hP hval using fit
  exact ⟨t.D^a,P,(t.den a).up (by unfold a;omega),hP,
    fun z hz' => ⟨by rw [map_pow]; exact pow_ne_zero _ (t.live z hz'), fun l hl => hval l hl z hz'⟩⟩

theorem packet [CharP k 2130706433] {Γ : Finset ι}
    (δ : ι → Polynomial k) (S T : ι→k) (D N : Four k) (W : ℕ)
    (hw : 1≤W) (hD : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hN : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hyD : degreeOf 1 D ≤ W) (hyN : degreeOf 1 N ≤ W)
    (he : ∀ z∈Γ, px^132400 ∣
      applyTo (δ z) (S z) (T z) D * (δ z).derivative - applyTo (δ z) (S z) (T z) N)
    (hreg : ∀ z∈Γ,(applyTo (δ z) (S z) (T z) D).coeff 0≠0)
    (n:ℕ) (hn:n≤132162) :
    ∃ F : Tri k, ∃ P : ℕ → Tri k,
      Box W (2*(n+1)) F ∧ (∀ l≤n,Box W (2*(n+1)) (P l)) ∧
      ∀ z∈Γ, eval ![S z,T z,(δ z).coeff 0] F≠0 ∧
        ∀ l≤n,eval ![S z,T z,(δ z).coeff 0] (P l) =
          eval ![S z,T z,(δ z).coeff 0] F * (δ z).coeff l := by
  let t : Sheet ι k := ⟨Γ,fun z => ![S z,T z,(δ z).coeff 0],W,
    layer D 0 0,layer_box hD hyD 0 0,
    fun z hz=>by rw [←regular];exact hreg z hz⟩
  exact t.packet δ hw (fun _ _ => rfl)
    (t.solve (fun z => shift (δ z)) D N hD hN hyD hyN (fun z _ => shift_zero _)
      (fun z h => coeff_recur (he z h))) n hn

end
end
section
set_option linter.all false
open MvPolynomial Finset
section
open Aster71.Plane.QuadTaylor.Euler
open Aster71.Plane.QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433]
    {α : Type*} {Γ : Finset ι} {δ : ι → Polynomial k}
    {I : Finset α} {site value : α → k}
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem count (h : Chart Γ δ I site value) (S T : ι→k) (D N : Four k)
    (W : ℕ) (hw : 1≤W) (hD : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hN : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hyD : degreeOf 1 D ≤ W) (hyN : degreeOf 1 N ≤ W)
    (he : ∀ z∈Γ, Polynomial.X^132400 ∣
      applyTo (δ z) (S z) (T z) D * (δ z).derivative - applyTo (δ z) (S z) (T z) N)
    (hreg : ∀ z∈Γ,(applyTo (δ z) (S z) (T z) D).coeff 0≠0)
    (q : ℕ) (hq : 0<q) (J : Tri k) (hJ : J≠0) (hfit : Box W q J)
    (hz : ∀ z∈Γ, eval ![S z,T z,(δ z).coeff 0] J = 0) :
    Γ.card ≤ 24*W*q*194310^2 :=
  price h S T (fun z => (δ z).coeff 0) W q hw hq J hJ hfit hz
    (packet δ S T D N W hw hD hN hyD hyN he hreg)

end
section
open QuadTaylor.Euler.Simple
open QuadTaylor.Singular.Fine.Arrow (drift drift_degree)
open scoped Classical
section
variable {k ι : Type} [Field k] [Infinite k] [CharP k 2130706433] {α : Type*}
    {Γ : Finset ι} {g : ι → Polynomial k} {I : Finset α} {site value : α → k}
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
theorem transfer_raw (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (S T : ι → k) (A B : Four k) (W : ℕ) (hw : 1≤W) (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hyA : degreeOf 1 A ≤ W) (hyB : degreeOf 1 B ≤ W)
    (he : ∀ z∈Γ,applyTo (g z) (S z) (T z) A = applyTo (g z) (S z) (T z) B * (g z).derivative)
    (hreg : ∀ z∈Γ,applyTo (g z) (S z) (T z) B ≠ 0)
    (q : ℕ) (hq : 0<q) (J : Four k) (hJ : J≠0)
    (hyJ : degreeOf 1 J ≤ W*q) (hsJ : degreeOf 2 J ≤ q) (htJ : degreeOf 3 J ≤ q)
    (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) J = 0) :
    Γ.card ≤ 24*W*q*194310^2 := by
  obtain ⟨ξ,hξ,hr,hj⟩ := good_point I site hreg hJ
  exact Generic.count (shift_chart hN hA hs hi hd hξ) S T (drift ξ 0 B) (drift ξ 0 A) W hw
    (shift_narrow ξ hb) (shift_narrow ξ ha) ((drift_degree ..).trans hyB)
    ((drift_degree ..).trans hyA) (shift_eq ξ he) (shift_reg hr)
    q hq (sectionAt ξ J) hj (section_box ξ hyJ hsJ htJ) (shift_section_zero ξ hz)

theorem transfer (h : Chart Γ g I site value)
    (S T : ι → k) (A B : Four k) (W : ℕ) (hw : 1≤W) (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hyA : degreeOf 1 A ≤ W) (hyB : degreeOf 1 B ≤ W)
    (he : ∀ z∈Γ,applyTo (g z) (S z) (T z) A = applyTo (g z) (S z) (T z) B * (g z).derivative)
    (hreg : ∀ z∈Γ,applyTo (g z) (S z) (T z) B ≠ 0)
    (q : ℕ) (hq : 0<q) (J : Four k) (hJ : J≠0)
    (hyJ : degreeOf 1 J ≤ W*q) (hsJ : degreeOf 2 J ≤ q) (htJ : degreeOf 3 J ≤ q)
    (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) J = 0) :
    Γ.card ≤ 24*W*q*194310^2 :=
  transfer_raw h.hN h.hA h.hs h.hi h.hd S T A B W hw ha hb hyA hyB he hreg
    q hq J hJ hyJ hsJ htJ hz

end
section
variable {k ι : Type} [Field k] [CharP k 2130706433] {α : Type*}
    {Γ : Finset ι} {g : ι → Polynomial k} {I : Finset α} {site value : α → k}
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
open Polynomial in
private theorem shift_congruence {ξ : k} {S T : ι → k} {A B : Four k}
    (he : ∀ z∈Γ, (Polynomial.X - Polynomial.C ξ)^2130706433 ∣
      applyTo (g z) (S z) (T z) B * (g z).derivative - applyTo (g z) (S z) (T z) A) :
    ∀ z∈Γ, Polynomial.X^132400 ∣
      applyTo (taylor ξ (g z)) (S z) (T z) (drift ξ 0 B) * (taylor ξ (g z)).derivative -
      applyTo (taylor ξ (g z)) (S z) (T z) (drift ξ 0 A) := by
  intro z hz
  obtain ⟨f,hf⟩ := he z hz
  refine dvd_trans (pow_dvd_pow _ (by decide : 132400 ≤ 2130706433)) ⟨taylor ξ f,?_⟩
  rw [shift_sample,shift_sample,← taylor_derivative,← taylor_mul,← map_sub,hf,
    taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]

theorem transfer_at_raw (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (ξ : k) (hξ : ∀ i∈I,site i≠ξ)
    (S T : ι → k) (A B : Four k) (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hyA : degreeOf 1 A ≤ 170) (hyB : degreeOf 1 B ≤ 170)
    (he : ∀ z∈Γ, (Polynomial.X - Polynomial.C ξ)^2130706433 ∣
      applyTo (g z) (S z) (T z) B * (g z).derivative - applyTo (g z) (S z) (T z) A)
    (hreg : ∀ z∈Γ,(applyTo (g z) (S z) (T z) B).eval ξ ≠ 0)
    (J : Four k) (hJ : J≠0) (hj : Aster71.Plane.QuadTaylor.Euler.Simple.narrow J) (hyJ : degreeOf 1 J ≤ 170)
    (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) J = 0) :
    Γ.card ≤ 155000000000000 := by
  obtain ⟨P,hp,hdeg,hpz⟩ := trim_section ξ hJ hz
  refine le_trans (Generic.count (shift_chart hN hA hs hi hd hξ) S T
    (drift ξ 0 B) (drift ξ 0 A) 170 Dp (shift_narrow ξ hb) (shift_narrow ξ ha)
    ((drift_degree ..).trans hyB) ((drift_degree ..).trans hyA)
    (shift_congruence he) (shift_reg hreg) 1 Dp (sectionAt ξ P) hp
    (section_box ξ ((hdeg 1).trans hyJ) ((hdeg 2).trans hj.1) ((hdeg 3).trans hj.2))
    (shift_section_zero ξ hpz)) Dp


end
end
end
end Aster71.Plane.Cubic.Grid.Generic
end
noncomputable section
namespace Aster71.Plane.Freeze
set_option linter.all false
open Polynomial
abbrev Col := Fin 171 × Fin 2 × Fin 2 × Fin 2
def mon {k : Type} [Field k] (g : k[X]) (s t : k) (i : Col) : k[X] :=
  g ^ (i.1.val) * g.derivative ^ (i.2.1.val) *
    C s ^ (i.2.2.1.val) * C t ^ (i.2.2.2.val)
end Aster71.Plane.Freeze
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
private theorem segment (F : Form k) (h : First.Sized 170 1 1 F)
    (a b : k) (e : Fin 2) :
    ∃ p : Freeze.Col → k[X], ∀ (g : k[X]) (s t : k),
      ∑ i, p i * Freeze.mon g s t i = First.sample (a*s) (b*t) g F * g.derivative^e.val := by
  have atom (m : Fin 4 →₀ ℕ) (hm : m ∈ F.support) :
      ∃ p : Freeze.Col → k[X], ∀ (g : k[X]) (s t : k),
        ∑ i, p i * Freeze.mon g s t i =
          First.sample (a*s) (b*t) g (MvPolynomial.monomial m (F.coeff m)) * g.derivative^e.val := by
    have h₁ := (MvPolynomial.monomial_le_degreeOf 1 hm).trans h.1
    have h₂ := (MvPolynomial.monomial_le_degreeOf 2 hm).trans h.2.1
    have h₃ := (MvPolynomial.monomial_le_degreeOf 3 hm).trans h.2.2
    let j : Freeze.Col := (⟨m 1,by omega⟩, e, ⟨m 2,by omega⟩, ⟨m 3,by omega⟩)
    let c := C (F.coeff m) * «X»^(m 0) * C a^(m 2) * C b^(m 3)
    refine ⟨fun i => if i=j then c else 0, ?_⟩
    intro g s t
    rw [Finset.sum_eq_single j]
    · simp [Freeze.mon,c,j,First.sample,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,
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

def tag (U V : k[X]) (z : k) : k := if V=0 then z else V.eval z / U.eval z

theorem tag_eq (U V : k[X]) (z : k) :
    (if V=0 then (0:k) else 1) * tag U V z = V.eval z / U.eval z := by
  by_cases hv : V=0 <;> simp [tag,hv]

theorem seed_sum (hA : First.Sized 170 1 1 A₀) (hB : First.Sized 170 1 1 B₀)
    (U V R W : k[X]) :
    ∃ P : Freeze.Col → k[X], ∀ (g : k[X]) (z w : k),
      ∑ i, P i * Freeze.mon g (tag U V z) (tag R W w) i =
        First.sample (V.eval z/U.eval z) (W.eval w/R.eval w) g B₀ * g.derivative -
          First.sample (V.eval z/U.eval z) (W.eval w/R.eval w) g A₀ := by
  obtain ⟨p,hp⟩ := segment A₀ hA (if V=0 then 0 else 1) (if W=0 then 0 else 1) 0
  obtain ⟨q,hq⟩ := segment B₀ hB (if V=0 then 0 else 1) (if W=0 then 0 else 1) 1
  refine ⟨fun i => q i - p i, fun g z w => ?_⟩
  simp only [sub_mul,Finset.sum_sub_distrib,hp,hq,tag_eq,Fin.val_zero,Fin.val_one,
    pow_zero,pow_one,mul_one]

theorem sample_full (ξ z w : k) (g : k[X]) (A : Form k) :
    (First.sample z w g A).eval ξ = MvPolynomial.eval ![ξ,g.eval ξ,z,w] A := by
  suffices (evalRingHom ξ).comp (First.sample z w g) = MvPolynomial.eval ![ξ,g.eval ξ,z,w]
    from DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro a; simp [First.sample]
  · intro i; fin_cases i <;> simp [First.sample]

theorem BilinearFull.value_at (h : BilinearFull ξ U V R W A A₀)
    (g : k[X]) {z w : k} (hu : U.eval z ≠ 0) (hr : R.eval w ≠ 0) :
    MvPolynomial.eval ![ξ,g.eval ξ,z,w] A = U.eval z * R.eval w *
      (First.sample (V.eval z/U.eval z) (W.eval w/R.eval w) g A₀).eval ξ := by
  have e := dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide : 2130706433 ≠ 0)).trans (h z w g hu hr))
  rw [Polynomial.IsRoot,eval_sub,eval_mul,eval_C,sample_full,sub_eq_zero] at e
  exact e

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Freeze
set_option linter.all false
section
open MvPolynomial Finset QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k]
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
private def powers (i:Col) (n:ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![n,i.1.val,i.2.2.1.val,i.2.2.2.val]

private def piece (Q:Col→Polynomial k) (b:Fin 2) : Four k :=
  ∑ i:Col, if i.2.1=b then
    ∑ n∈(Q i).support, monomial (powers i n) ((Q i).coeff n)
    else 0

private theorem piece_degree (Q:Col→Polynomial k) (b:Fin 2) (j:Fin 4) (d:ℕ)
    (h:∀ i n, powers i n j ≤ d) : degreeOf j (piece Q b)≤d := by
  unfold piece
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun i hi => ?_)
  split
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le fun n hn => ?_)
    rw [degreeOf_monomial_eq _ _ (Polynomial.mem_support_iff.mp hn)]
    exact h i n
  simp

private theorem piece_size (Q:Col→Polynomial k) (b:Fin 2) :
    narrow (piece Q b) ∧ degreeOf 1 (piece Q b)≤170 :=
  ⟨⟨piece_degree Q b 2 1 (fun i n => Nat.le_of_lt_succ i.2.2.1.isLt),
    piece_degree Q b 3 1 (fun i n => Nat.le_of_lt_succ i.2.2.2.isLt)⟩,
    piece_degree Q b 1 170 (fun i n => Nat.le_of_lt_succ i.1.isLt)⟩

private theorem powers_inj {i j:Col} {n m:ℕ} (hb:i.2.1=j.2.1) (he:powers i n=powers j m) :
    i=j ∧ n=m := by
  have h (a:Fin 4) : powers i n a=powers j m a := congrArg (fun u:Fin 4 →₀ ℕ => u a) he
  exact ⟨Prod.ext (Fin.ext (h 1)) (Prod.ext hb (Prod.ext (Fin.ext (h 2)) (Fin.ext (h 3)))),h 0⟩

private theorem piece_coeff (Q:Col→Polynomial k) (i:Col) (n:ℕ)
    (hn:n∈(Q i).support) :
    (piece Q i.2.1).coeff (powers i n) = (Q i).coeff n := by
  rw [piece,coeff_sum,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · rw [if_pos rfl,coeff_sum,Finset.sum_eq_single_of_mem n hn,coeff_monomial,if_pos rfl]
    intro m hm hne
    rw [coeff_monomial,if_neg (fun h => hne (powers_inj rfl h).2)]
  intro j _ hj
  split
  · next hb =>
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [coeff_monomial,if_neg (fun h => hj (powers_inj hb h).1)]
  simp

private theorem piece_nonzero {Q:Col→Polynomial k} (hQ:Q≠0) :
    piece Q 0≠0 ∨ -piece Q 1≠0 := by
  by_contra! he
  have h (b:Fin 2) : piece Q b=0 := by
    fin_cases b
    · exact he.1
    exact neg_eq_zero.mp he.2
  apply hQ
  funext i
  apply Polynomial.ext
  intro n
  rw [Pi.zero_apply,Polynomial.coeff_zero]
  by_contra hn
  have hx := piece_coeff Q i n (Polynomial.mem_support_iff.mpr hn)
  simp [h] at hx
  exact hn hx.symm

private theorem piece_apply (Q:Col→Polynomial k) (g:Polynomial k) (s t:k) (b:Fin 2) :
    applyTo g s t (piece Q b) =
      ∑ i:Col, if i.2.1=b then
        Q i * g^i.1.val * Polynomial.C s ^ i.2.2.1.val * Polynomial.C t ^ i.2.2.2.val
        else 0 := by
  rw [piece,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [map_sum]
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow (Q i),
      Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [applyTo,eval₂Hom_monomial,Finsupp.prod_fintype]
    · simp [powers,Fin.prod_univ_succ]
      ring
    intro i
    exact pow_zero _
  exact map_zero _

theorem recover {Γ:Finset ι} {g:ι→Polynomial k} {S T:ι→k} {Q:Col→Polynomial k}
    (hQ:Q≠0) (h:∀ z∈Γ, ∑ i,Q i * mon (g z) (S z) (T z) i=0) :
    ∃ A B:Four k,(A≠0 ∨ B≠0) ∧ Aster71.Plane.QuadTaylor.Euler.Simple.narrow A ∧ Aster71.Plane.QuadTaylor.Euler.Simple.narrow B ∧
      degreeOf 1 A≤170 ∧ degreeOf 1 B≤170 ∧
      ∀ z∈Γ, applyTo (g z) (S z) (T z) A =
        applyTo (g z) (S z) (T z) B * (g z).derivative := by
  obtain ⟨hA,ha⟩ := piece_size Q 0
  obtain ⟨hB,hb⟩ := piece_size Q 1
  refine ⟨piece Q 0,-piece Q 1,piece_nonzero hQ,hA,
    by simpa only [narrow,degreeOf_neg] using hB,ha,by rwa [degreeOf_neg],?_⟩
  intro z hz
  rw [map_neg,neg_mul,eq_neg_iff_add_eq_zero,piece_apply,piece_apply,
    Finset.sum_mul,←Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h z hz)
  rcases i with ⟨i,b,j,l⟩
  fin_cases b <;> simp [mon] <;> ring

end
section
open Polynomial Finset
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
theorem col_count : Fintype.card Col = 1368 := by
  simp [Col,Fintype.card_prod]

theorem tariff : (∑ i : Col, (116-i.1.val)) = 54288 := by
  have h : (∑ i : Fin 171, (116-i.val)) = 6786 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 116-i)]
    rw [← sum_range_add_sum_Ico _ (show 116 ≤ 171 by decide)]
    have h₁ : ∑ i ∈ Ico 116 171, (116-i) = 0 := sum_eq_zero fun i hi =>
      Nat.sub_eq_zero_of_le (mem_Ico.mp hi).1
    rw [h₁, add_zero]
    have hu : (∑ i ∈ range 116, (116-i)) + (∑ i ∈ range 116, i) = 116*116 := by
      rw [← sum_add_distrib]
      exact sum_const_nat (fun i hi => Nat.sub_add_cancel (mem_range.mp hi).le)
    rw [sum_range_id] at hu
    exact Nat.add_right_cancel (show (∑ i ∈ range 116, (116-i)) + 6670 = 6786 + 6670 from hu)
  change ∑ i : Fin 171 × Fin 2 × Fin 2 × Fin 2, (116-i.1.val) = _
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  rw [← mul_sum, h]
  decide

theorem sum_weight : (∑ i : Col, (i.1.val+i.2.1.val)) = 116964 := by
  change ∑ i : Fin 171 × Fin 2 × Fin 2 × Fin 2, (i.1.val+i.2.1.val) = _
  rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  simp only [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  norm_num

def block (g : Col → k[X]) (s t : Col → k) : Matrix Col Col k[X] :=
  Matrix.of fun i j => mon (g i) (s i) (t i) j

theorem block_bound (g : Col → k[X]) (s t : Col → k)
    (hg : ∀ i,(g i).natDegree ≤ 132162) :
    (block g s t).det.natDegree ≤ 15458196168 := by
  have h (i j : Col) : ((block g s t) i j).natDegree ≤ (j.1.val + j.2.1.val)*132162 := by
    change (mon (g i) (s i) (t i) j).natDegree ≤ _
    unfold mon
    have hd := (natDegree_derivative_le (g i)).trans ((Nat.sub_le ..).trans (hg i))
    refine (natDegree_mul_le ..).trans ?_
    refine (add_le_add (natDegree_mul_le ..) natDegree_pow_le).trans ?_
    rw [natDegree_C,mul_zero,add_zero]
    refine (add_le_add (natDegree_mul_le ..) natDegree_pow_le).trans ?_
    rw [natDegree_C,mul_zero,add_zero,add_mul]
    exact add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hg i)))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd))
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hh := (Polynomial.natDegree_prod_le univ (fun i => block g s t (σ i) i)).trans
    (sum_le_sum fun i _ => h (σ i) i)
  rw [← sum_mul,sum_weight] at hh
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
    simpa [hs,Units.smul_def] using hh

private def translated (g : Col → k[X]) (s t : Col → k) (r : k) : Matrix Col Col k[X] :=
  Matrix.of fun i j => (g i-C r)^j.1.val * (g i).derivative^j.2.1.val *
    C (s i)^j.2.2.1.val*C (t i)^j.2.2.2.val

private theorem shift (g : Col → k[X]) (s t : Col → k) (r : k) :
    (translated g s t r).det ∣ (block g s t).det := by
  let v (j : Col) (m : ℕ) : Col := (⟨m % 171, Nat.mod_lt _ Dp⟩, j.2)
  let B : Matrix Col Col k[X] := Matrix.of fun l j =>
    ∑ m ∈ range (j.1.val+1), if l=v j m then C r ^ (j.1.val-m) * (↑(j.1.val.choose m) : k[X]) else 0
  have he : block g s t = translated g s t r * B := by
    ext i j : 1
    rw [Matrix.mul_apply]
    change mon (g i) (s i) (t i) j = _
    simp only [B, Matrix.of_apply, mul_sum]
    rw [sum_comm]
    unfold mon
    rw [show g i ^ j.1.val = ((g i-C r) + C r) ^ j.1.val by rw [sub_add_cancel],add_pow]
    simp only [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [sum_eq_single (v j m)]
    · have h : m<171 := by have hj := j.1.isLt; have := mem_range.mp hm; omega
      simp only [translated,Matrix.of_apply,v,Nat.mod_eq_of_lt h,if_true]
      ring
    · intro b _ hb
      simp [hb]
    · simp
  rw [he, Matrix.det_mul]
  exact dvd_mul_right _ _

theorem block_order (g : Col → k[X]) (s t : Col → k) (a r : k)
    (hn : (block g s t).det ≠ 0) :
    (∑ i : Col, if (g i).eval a = r then 116 else 0) ≤
      rootMultiplicity a (block g s t).det + 54288 := by
  rw [← Nat.sub_le_iff_le_add,le_rootMultiplicity_iff hn]
  refine dvd_trans ?_ (shift g s t r)
  rw [Matrix.det_apply']
  apply dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let cost (i : Col) : ℕ := if (g (σ i)).eval a = r then i.1.val else 0
  have he : (∑ i : Col, if (g i).eval a=r then 116 else 0) ≤ ∑ i : Col, (cost i + (116-i.1.val)) := by
    rw [← Equiv.sum_comp σ (fun i => if (g i).eval a = r then 116 else 0)]
    exact sum_le_sum fun i _ => by dsimp only [cost]; split <;> omega
  rw [sum_add_distrib,tariff] at he
  refine dvd_trans (pow_dvd_pow («X»-C a) (Nat.sub_le_iff_le_add.mpr he)) ?_
  rw [← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  unfold cost
  split
  · next h =>
      have hdiv : «X»-C a ∣ g (σ i)-C r := by
        rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_C,h,sub_self]
      simp only [translated,Matrix.of_apply]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow_of_dvd hdiv _) _) _) _
  · simp
end
end Aster71.Plane.Freeze
end
noncomputable section
namespace Aster71.Plane.Cramer
section
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}
section
set_option maxHeartbeats 850000
def adapted (B : ℕ) (r t : Polynomial k) (u : Index) : Poly k :=
  let m := min u.1.1 (B-u.1.2)
  («X» 0-C r)^(u.1.1-m) * («X» 0-C r-C t*«X» 1)^m * «X» 1^u.1.2 * «X» 2^u.2.1 * «X» 3^u.2.2

theorem adapted_zero (B : ℕ) (r : Polynomial k) (u : Index) :
    adapted B r 0 u = («X» 0-C r)^u.1.1 * «X» 1^u.1.2 * «X» 2^u.2.1 * «X» 3^u.2.2 := by
  simp only [adapted,map_zero,zero_mul,sub_zero,←pow_add,Nat.sub_add_cancel (min_le_left ..)]

def space (D B L : ℕ) (r t : Polynomial k) : Submodule (Polynomial k) (Poly k) :=
  Submodule.span _ (Set.range fun e : Col D B L => adapted B r t e.val)

private theorem member (r t : Polynomial k) (u : Index) (h : u ∈ box D B L) :
    adapted B r t u ∈ space D B L r t :=
  Submodule.subset_span ⟨⟨u,h⟩,rfl⟩

private theorem tilt_le (D B L : ℕ) (r t t' : Polynomial k) :
    space D B L r t ≤ space D B L r t' := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨⟨i,j⟩,a,b⟩,hu⟩,rfl⟩
  simp only [mem_box] at hu
  let m := min i (B-j)
  have h : («X» 0-C r-C t*«X» 1 : Poly k) = C (t'-t)*«X» 1 + («X» 0-C r-C t'*«X» 1) := by
    rw [map_sub]; ring
  simp only [adapted,h,add_pow,Finset.mul_sum,Finset.sum_mul]
  apply Submodule.sum_mem
  intro l hl
  have hl' : l ≤ m := Nat.le_of_lt_succ (mem_range.mp hl)
  have hv : ((i-l,j+l),a,b) ∈ box D B L := by
    rw [mem_box]
    simp only
    unfold m at hl'
    omega
  have hp := (space D B L r t').smul_mem ((t'-t)^l*(m.choose l : Polynomial k))
    (member r t' _ hv)
  rw [smul_eq_C_mul,map_mul,map_pow,map_natCast] at hp
  have he : min (i-l) (B-(j+l)) = m-l := by unfold m;omega
  have he' : i-l-(m-l)=i-m := by omega
  simp only [adapted,he,he',pow_add] at hp
  convert hp using 1
  simp only [m,mul_pow]
  ring

private theorem shift_le (D B L : ℕ) (r r' : Polynomial k) :
    space D B L r 0 ≤ space D B L r' 0 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨⟨i,j⟩,a,b⟩,hu⟩,rfl⟩
  simp only [mem_box] at hu
  have h : («X» 0-C r : Poly k) = C (r'-r) + («X» 0-C r') := by rw [map_sub];ring
  simp only [adapted_zero,h,add_pow,Finset.sum_mul]
  apply Submodule.sum_mem
  intro l hl
  have hv : ((i-l,j),a,b) ∈ box D B L := by
    rw [mem_box]
    simp only
    omega
  have hp := (space D B L r' 0).smul_mem ((r'-r)^l*(i.choose l : Polynomial k))
    (member r' 0 _ hv)
  rw [smul_eq_C_mul,map_mul,map_pow,map_natCast,adapted_zero] at hp
  convert hp using 1
  simp only
  ring

theorem space_eq (D B L : ℕ) (r t : Polynomial k) :
    space D B L r t = space D B L 0 0 :=
  le_antisymm ((tilt_le _ _ _ r t 0).trans (shift_le _ _ _ r 0))
    ((shift_le _ _ _ 0 r).trans (tilt_le _ _ _ r 0 t))

end
section
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 750000
def symbol (B : ℕ) (u : Index) : Fin 4 →₀ ℕ :=
  let m := min u.1.1 (B-u.1.2)
  idx m (u.1.1-m+u.1.2) u.2.1 u.2.2

def norm (B : ℕ) (t : Polynomial k) (u : Index) : Poly k :=
  let m := min u.1.1 (B-u.1.2)
  («X» 1 + C t * «X» 0)^(u.1.1-m) * «X» 0^m * «X» 1^u.1.2 * «X» 2^u.2.1 * «X» 3^u.2.2

theorem symbol_inj (D B L : ℕ) :
    Function.Injective fun u : Col D B L => symbol B u.val := by
  rintro ⟨⟨⟨i,j⟩,a,b⟩,hu⟩ ⟨⟨⟨i',j'⟩,a',b'⟩,hv⟩ h
  simp only [mem_box] at hu hv
  simp only [symbol] at h
  obtain ⟨h₀,h₁,rfl,rfl⟩ := idx_eq h
  have hi : i=i' := by omega
  have hj : j=j' := by omega
  subst i' j'
  rfl

theorem norm_at (α : k) (B : ℕ) (u : Index) :
    MvPolynomial.map (Polynomial.evalRingHom α) (norm B (px-pc α) u) =
      monomial (symbol B u) 1 := by
  simp only [norm,symbol,map_mul,map_add,map_pow,map_X,map_C,Polynomial.coe_evalRingHom,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self,map_zero,
    zero_mul,add_zero,← idx_mon,pow_add]
  ring

theorem tube_adapted (α r : k) (B : ℕ) (u : Index) :
    tube α r (adapted B (pc r) (px-pc α) u) =
      C (px-pc α)^wt B u * norm B (px-pc α) u := by
  let t : Poly k := C (px-pc α)
  have h₀ : tube α r («X» 0 - C (pc r)) = t * («X» 1 + t * «X» 0) := by
    simp [tube,t]; ring
  have h₁ : tube α r («X» 0 - C (pc r) - C (px-pc α) * «X» 1) = t^2 * «X» 0 := by
    rw [map_sub,h₀]; simp [tube,t]; ring
  have hx (i : Fin 4) (hi : i≠0) : tube α r («X» i) = «X» i := by
    fin_cases i <;> simp_all [tube]
  let m := min u.1.1 (B-u.1.2)
  have hw : wt B u = (u.1.1-m) + 2*m := by unfold wt m; omega
  unfold adapted
  dsimp only
  rw [map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,map_pow,h₀,h₁,
    hx 1 Dp,hx 2 Dp,hx 3 Dp]
  simp only [norm,hw,t,m,mul_pow,pow_add,pow_mul]
  ring

private theorem cancel (t : Polynomial k) (ht : t ≠ 0) (n w : ℕ) (f : Polynomial k) :
    t^n ∣ t^w*f ↔ t^(n-w) ∣ f := by
  rcases le_total n w with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,iff_true_intro (dvd_mul_of_dvd_left (pow_dvd_pow t h) f),
      iff_true_intro (one_dvd _)]
  conv_lhs => lhs; rw [← Nat.add_sub_of_le h,pow_add]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ ht)

def draw (α r : k) (f : Col D B L → Polynomial k) :=
  ∑ e, C (f e) * adapted B (pc r) (px-pc α) e.val

theorem tube_draw (α r : k) (f : Col D B L → Polynomial k) (n : ℕ) :
    C (px-pc α)^n ∣ tube α r (draw α r f) ↔
    ∀ e, (px-pc α)^(n-wt B e.val) ∣ f e := by
  let t := px-pc α
  have he : tube α r (draw α r f) =
      ∑ e, C (t^wt B e.val * f e) * norm B t e.val := by
    rw [draw,map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul,tube_adapted,show tube α r (C (f e))=C (f e) by simp [tube],map_mul,map_pow]
    dsimp [t]
    ring
  rw [he,lift_dvd α _ (symbol_inj D B L) _ (fun e => norm_at α B e.val)]
  exact forall_congr' fun e => cancel _ (Polynomial.X_sub_C_ne_zero _) _ _ _

end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 130000
private def rep (D B L : ℕ) (r t : Polynomial k) :
    (Col D B L → Polynomial k) →ₗ[Polynomial k] Poly k :=
  Fintype.linearCombination (Polynomial k) (fun e => adapted B r t e.val)

private theorem rep_draw (α r : k) (f : Col D B L → Polynomial k) :
    rep D B L (pc r) (px-pc α) f = draw α r f := by
  simp only [rep,Fintype.linearCombination_apply,draw,smul_eq_C_mul]

private theorem rep_pack (f : Col D B L → Polynomial k) : rep D B L 0 0 f = pack f := by
  simp only [rep,Fintype.linearCombination_apply,pack,smul_eq_C_mul,mon,adapted_zero,
    map_zero,sub_zero]

private theorem rep_inj (D B L : ℕ) (α r : k) :
    Function.Injective (rep D B L (pc r) (px-pc α)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  rw [rep_draw] at h
  funext e
  by_contra he
  let n := (f e).natDegree + 1 + wt B e.val
  have hn := (tube_draw α r f n).mp (by rw [h,map_zero]; exact dvd_zero _) e
  have hd := Polynomial.natDegree_le_of_dvd hn he
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at hd
  unfold n at hd
  omega

private theorem init_inj (k : Type) [Field k] (D B L : ℕ) :
    Function.Injective (rep D B L (0 : Polynomial k) 0) := by
  let m : Col D B L → Fin 4 →₀ ℕ := fun e =>
    idx e.val.1.1 e.val.1.2 e.val.2.1 e.val.2.2
  have hi : Function.Injective m := by
    rintro ⟨⟨⟨i,j⟩,a,b⟩,hu⟩ ⟨⟨⟨i',j'⟩,a',b'⟩,hv⟩ h
    simp only [m] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := idx_eq h
    rfl
  intro f g h
  rw [rep_pack,rep_pack] at h
  simp only [pack,mon,idx_mon] at h
  funext e
  exact (idx_coeff m hi f e).symm.trans
    ((congrArg (fun p : Poly k => p.coeff (m e)) h).trans (idx_coeff m hi g e))

private theorem move {R U V : Type} [CommRing R] [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] {A B : U →ₗ[R] V}
    (ha : Function.Injective A) (hb : Function.Injective B)
    (he : LinearMap.range A = LinearMap.range B) :
    ∃ T : U ≃ₗ[R] U, ∀ f, B (T f) = A f := by
  refine ⟨((LinearEquiv.ofInjective A ha).trans (LinearEquiv.ofEq _ _ he)).trans
    (LinearEquiv.ofInjective B hb).symm,fun f => ?_⟩
  simp only [LinearEquiv.trans_apply,LinearEquiv.ofInjective_symm_apply,
    LinearEquiv.coe_ofEq_apply,LinearEquiv.ofInjective_apply]

/-- A polynomial change of columns records contact order in the row weights. -/
theorem change (D B L : ℕ) (α r : k) :
    ∃ T : ((Col D B L → Polynomial k) ≃ₗ[Polynomial k] (Col D B L → Polynomial k)),
    ∀ f n, C (px-pc α)^n ∣ tube α r (pack f) ↔
      ∀ e, (px-pc α)^(n-wt B e.val) ∣ T f e := by
  have he : LinearMap.range (rep D B L (0:Polynomial k) 0) =
      LinearMap.range (rep D B L (pc r) (px-pc α)) := by
    simp only [rep,Fintype.range_linearCombination]
    exact (space_eq D B L (pc r) (px-pc α)).symm
  obtain ⟨T,hT⟩ := move (init_inj k D B L) (rep_inj D B L α r) he
  refine ⟨T,fun f n => ?_⟩
  rw [← rep_pack,← hT,rep_draw,tube_draw]

end
section
open Polynomial Finset Module
set_option maxHeartbeats 800000
private theorem bounded_crt {k J : Type} [Field k] [Fintype J]
    (site : J → k) (hs : Function.Injective site) (n : ℕ) (g : J → (Polynomial k)) :
    ∃ f : (Polynomial k), f.natDegree ≤ Fintype.card J*n ∧
      ∀ i, («X»-C (site i))^n ∣ f-g i := by
  classical
  let B (i : J) := («X»-C (site i))^n
  let D := ∏ i, B i
  let A (i : J) : Ideal (Polynomial k) := Ideal.span {B i}
  have hB (i : J) : (B i).Monic := (monic_X_sub_C _).pow _
  have hD : D.Monic := monic_prod_of_monic univ B fun i _ => hB i
  have hdeg : D.natDegree = Fintype.card J*n := by
    unfold D
    rw [natDegree_prod_of_monic univ B fun i _ => hB i]
    simp [B,natDegree_pow]
  have hA : Pairwise (Function.onFun IsCoprime A) := by
    intro i j hij
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    exact (pairwise_coprime_X_sub_C hs hij).pow
  obtain ⟨a,ha⟩ := Ideal.exists_forall_sub_mem_ideal hA g
  refine ⟨a %ₘ D,?_,fun i => ?_⟩
  · apply natDegree_le_iff_degree_le.mpr
    rw [← hdeg,← degree_eq_natDegree hD.ne_zero]
    exact (degree_modByMonic_lt a hD).le
  · have hi : B i ∣ a-g i := Ideal.mem_span_singleton.mp (ha i)
    have hd : B i ∣ D := dvd_prod_of_mem B (mem_univ i)
    have ht := dvd_add (hd.trans (dvd_modByMonic_sub a D)) hi
    rwa [sub_add_sub_cancel] at ht

private theorem transform_dvd {k E : Type} [Field k]
    (T : (E → (Polynomial k)) ≃ₗ[(Polynomial k)] (E → (Polynomial k))) {d : (Polynomial k)} {f g : E → (Polynomial k)}
    (h : ∀ e, d ∣ f e-g e) : ∀ e, d ∣ T f e-T g e := by
  choose v hv using h
  have ht : f-g = d • v := funext hv
  have he := congrArg T ht
  rw [map_sub,map_smul] at he
  exact fun e => ⟨T v e,congrFun he e⟩

private theorem mem_weighted_degree {k : Type} [Field k] {R w : ℕ} (hw : w ≤ R)
    {f : (Polynomial k)} : f ∈ degreeLT k (R+1-w) ↔ f.natDegree+w ≤ R := by
  rw [mem_degreeLT]
  by_cases hz : f = 0
  · simp [hz,hw]
  rw [← natDegree_lt_iff_degree_lt hz]
  omega

private def residueMap {k : Type} [Field k] {n : ℕ} (d : (Polynomial k))
    (hm : d.Monic) (hd : d.degree = n) : (Polynomial k) →ₗ[k] degreeLT k n :=
  (modByMonicHom d).codRestrict _ fun f =>
    mem_degreeLT.mpr ((degree_modByMonic_lt f hm).trans_le hd.le)

/-- At distinct sites, the twisted residue conditions have independent
codimensions once every column contains low-degree CRT representatives. -/
theorem dim_crt {k E ι : Type} [Field k] [Fintype E] (I : Finset ι)
    (site : ι → k) (hs : Set.InjOn site ↑I) (w : E → ℕ) (q : ι → E → ℕ)
    (T : ι → ((E → (Polynomial k)) ≃ₗ[(Polynomial k)] (E → (Polynomial k)))) (n R : ℕ)
    (hq : ∀ i ∈ I, ∀ e, q i e ≤ n) (hr : ∀ e, w e+I.card*n ≤ R) :
    ∃ U : Submodule k (E → (Polynomial k)), Module.Finite k U ∧
      (∀ f, f ∈ U ↔ (∀ e, (f e).natDegree+w e ≤ R) ∧
        ∀ i ∈ I, ∀ e, («X»-C (site i))^(q i e) ∣ T i f e) ∧
      finrank k U + (∑ e,w e) + (∑ i ∈ I,∑ e,q i e) = Fintype.card E*(R+1) := by
  classical
  let V := ∀ e : E, degreeLT k (R+1-w e)
  let W := ∀ (i : I) (e : E), degreeLT k (q i e)
  let inc : V →ₗ[k] (E → (Polynomial k)) :=
    LinearMap.pi fun e => (degreeLT k (R+1-w e)).subtype.comp (LinearMap.proj e)
  have hinj : Function.Injective inc := fun x y h =>
    funext fun e => Subtype.ext (congrFun h e)
  let d (i : I) (e : E) := («X»-C (site i))^(q i e)
  have hm (i : I) (e : E) : (d i e).Monic := (monic_X_sub_C _).pow _
  have hd (i : I) (e : E) : (d i e).degree = q i e := by
    rw [degree_eq_natDegree (hm i e).ne_zero]
    simp [d,natDegree_pow]
  let L : V →ₗ[k] W := LinearMap.pi fun i : I => LinearMap.pi fun e : E =>
    (residueMap (d i e) (hm i e) (hd i e)).comp
      ((LinearMap.proj e).comp (((T i).toLinearMap.restrictScalars k).comp inc))
  have hL (f : V) (i : I) (e : E) :
      (L f i e : (Polynomial k)) = T i (inc f) e %ₘ d i e := rfl
  have hker (f : V) : f ∈ L.ker ↔ ∀ (i : I) (e : E), d i e ∣ T i (inc f) e := by
    rw [LinearMap.mem_ker]
    constructor
    · intro h i e
      apply (modByMonic_eq_zero_iff_dvd (hm i e)).mp
      rw [← hL,h]
      rfl
    · intro h
      funext i e
      apply Subtype.ext
      rw [hL]
      exact (modByMonic_eq_zero_iff_dvd (hm i e)).mpr (h i e)
  have hsurj : Function.Surjective L := by
    intro r
    let g (i : I) := (T i).symm fun e => (r i e : (Polynomial k))
    have hsites : Function.Injective (fun i : I => site i) :=
      fun i j h => Subtype.ext (hs i.property j.property h)
    choose f hf₀ hf₁ using fun e : E => bounded_crt (fun i : I => site i) hsites n (fun i => g i e)
    let x : V := fun e => ⟨f e, (mem_weighted_degree (by have := hr e; omega)).mpr (by
      have hh := hf₀ e
      rw [Fintype.card_coe] at hh
      have := hr e
      omega)⟩
    refine ⟨x,?_⟩
    funext i e
    apply Subtype.ext
    rw [hL]
    have h₁ : («X»-C (site i))^n ∣ T i (inc x) e-T i (g i) e :=
      transform_dvd (T i) (fun j => hf₁ j i) e
    have h₂ : d i e ∣ T i (inc x) e-(r i e : (Polynomial k)) := by
      have hg : T i (g i) e = (r i e : (Polynomial k)) := congrFun ((T i).apply_symm_apply _) e
      rw [hg] at h₁
      exact (pow_dvd_pow _ (hq i i.property e)).trans h₁
    rw [modByMonic_eq_of_dvd_sub (hm i e) h₂]
    apply (modByMonic_eq_self_iff (hm i e)).mpr
    rw [hd]
    exact mem_degreeLT.mp (r i e).property
  let U := L.ker.map inc
  let eq : L.ker ≃ₗ[k] U := Submodule.equivMapOfInjective inc hinj L.ker
  have hfinite : Module.Finite k U := Module.Finite.of_surjective eq.toLinearMap eq.surjective
  have hw (e : E) : w e ≤ R := (Nat.le_add_right _ _).trans (hr e)
  refine ⟨U,hfinite,?_,?_⟩
  · intro f
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨fun e => (mem_weighted_degree (hw e)).mp (x e).property,
        fun i hi e => (hker x).mp hx ⟨i,hi⟩ e⟩
    · rintro ⟨hb,hz⟩
      let x : V := fun e => ⟨f e,(mem_weighted_degree (hw e)).mpr (hb e)⟩
      exact ⟨x,(hker x).mpr fun i e => hz i i.property e,rfl⟩
  · have hdim (m : ℕ) : finrank k (degreeLT k m) = m := by
      simpa using Module.finrank_eq_card_basis (degreeLT.basis k m)
    have hV : finrank k V + ∑ e,w e = Fintype.card E*(R+1) := by
      have ht (e : E) : R+1-w e+w e = R+1 := by have := hw e; omega
      unfold V
      rw [Module.finrank_pi_fintype,← sum_add_distrib]
      simp only [hdim,ht,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
    have hW : finrank k W = ∑ i ∈ I,∑ e,q i e := by
      unfold W
      rw [Module.finrank_pi_fintype]
      simp_rw [Module.finrank_pi_fintype,hdim]
      exact Finset.sum_attach I (fun i => ∑ e, q i e)
    have ht := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,hW,eq.finrank_eq] at ht
    omega

end
section
set_option linter.all false
open MvPolynomial Finset QuadTaylor.Euler.Simple
open scoped Classical
section
variable {k : Type} [Field k] {A B : Four k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
theorem degree_embed (A : Four k) (i : Fin 4) :
    degreeOf i (embed k A) ≤ ![degreeOf 1 A,0,degreeOf 2 A,degreeOf 3 A] i := by
  conv_lhs => rw [A.as_sum,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun u hu => ?_)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  simp only [map_mul,map_pow,embed,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,mul_assoc]
  change degreeOf i (C (pc (A.coeff u)) * (C px ^ u 0 * («X» 0 ^ u 1 * («X» 2 ^ u 2 * «X» 3 ^ u 3))) : Poly k) ≤ _
  refine (degreeOf_C_mul_le ..).trans ?_
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_pow_le ..)
    ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
        (degreeOf_pow_le ..)))))).trans ?_)
  have hx := monomial_le_degreeOf 1 hu
  have hy := monomial_le_degreeOf 2 hu
  have hz := monomial_le_degreeOf 3 hu
  fin_cases i <;> simp [degreeOf_X] <;> assumption

theorem law_support (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) {u : Fin 4 →₀ ℕ}
    (hu : u ∈ (law A B).support) :
    u 0+u 1 ≤ max (degreeOf 1 A) (degreeOf 1 B + 1) ∧ u 1≤1 ∧ u 2≤1 ∧ u 3≤1 := by
  rw [law_eq] at hu
  rcases mem_union.mp (support_sub _ _ _ hu) with hv|hv
  · have h (i:Fin 4) := (monomial_le_degreeOf i hv).trans
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degree_embed B i) (le_refl _)))
    have hx := h 0
    have hv' := h 1
    have hs := h 2
    have ht := h 3
    obtain ⟨a,b⟩ := hb
    simp [degreeOf_X] at hx hv' hs ht
    omega
  · have h (i : Fin 4) := (monomial_le_degreeOf i hv).trans (degree_embed A i)
    have hx : u 0≤degreeOf 1 A := h 0
    have hv' : u 1≤0 := h 1
    exact ⟨by omega,by omega,(h 2).trans ha.1,(h 3).trans ha.2⟩

end
section
variable {k : Type} [Field k] {A B : Four k} {G : Poly k} {b D L W : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
theorem law_cancel (hB : B≠0) (hr : IsRelPrime A B)
    (hd : law A B ∣ embed k B ^ b * G) : law A B ∣ G := by
  have h : IsRelPrime (pc B * px - pc A) (pc B) := by
    intro f hf hg
    have hz : f.natDegree = 0 := Nat.eq_zero_of_le_zero
      ((Polynomial.natDegree_le_of_dvd hg (by simpa using hB)).trans (by simp))
    have h₁ := Polynomial.eq_C_of_natDegree_eq_zero hz
    have ha : f ∣ pc A := by
      have ht := dvd_sub (dvd_mul_of_dvd_left hg px) hf
      rwa [sub_sub_cancel] at ht
    rw [h₁]
    apply IsUnit.map
    apply hr
    · simpa [Polynomial.coeff_zero_eq_eval_zero] using map_dvd (Polynomial.evalRingHom (0:Four k)) ha
    · simpa [Polynomial.coeff_zero_eq_eval_zero] using map_dvd (Polynomial.evalRingHom (0:Four k)) hg
  have h' := map_dvd (velocity k) hd
  simp only [law,RingEquiv.apply_symm_apply,map_mul,map_pow,
    show velocity k (embed k B)=pc B from forward_embed B] at h'
  simpa only [law,map_mul,map_sub,RingEquiv.symm_apply_apply,from_C,from_X,law_eq] using
    map_dvd (velocity k).symm (h.pow_right.dvd_of_dvd_mul_left h')

def collapse (A B : Four k) (b : ℕ) (G : Poly k) : Four k :=
  ∑ u∈G.support, base k (G.coeff u) *
    («X» 1^u 0 * (A^u 1 * («X» 2^u 2 * «X» 3^u 3))) * B^(b-u 1)

theorem collapse_dvd (A B : Four k) (hG : ∀ u∈G.support, u 1 ≤ b) :
    law A B ∣ embed k B ^ b * G - embed k (collapse A B b G) := by
  unfold collapse
  conv_rhs =>
    lhs
    rhs
    rw [G.as_sum]
  rw [mul_sum,map_sum,←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun u hu => ?_
  have hf := sub_dvd_pow_sub_pow (embed k B*«X» 1) (embed k A) (u 1)
  have he := dvd_mul_of_dvd_left hf
    (C (G.coeff u) * «X» 0^u 0 * «X» 2^u 2 * «X» 3^u 3 * embed k B^(b-u 1))
  rw [law_eq]
  refine he.trans (dvd_of_eq ?_)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  simp only [map_mul,map_pow,embed_base]
  rw [show embed k («X» 1)=«X» 0 by simp [embed],show embed k («X» 2)=«X» 2 by simp [embed],
    show embed k («X» 3)=«X» 3 by simp [embed],mul_pow,
    show embed k B^b = embed k B^(u 1)*embed k B^(b-u 1) by rw [←pow_add,Nat.add_sub_of_le (hG u hu)]]
  ring

theorem collapse_eval {g v : Polynomial k} {s t : k}
    (hG : ∀ u∈G.support, u 1 ≤ b) (he : applyTo g s t A=applyTo g s t B*v)
    (hv : eval ![g,v,pc s,pc t] G=0) :
    applyTo g s t (collapse A B b G) = 0 := by
  have ht := map_dvd (eval ![g,v,pc s,pc t]) (collapse_dvd A B hG)
  rwa [law_eval he,map_sub,map_mul,hv,mul_zero,zero_sub,zero_dvd_iff,neg_eq_zero,eval_embed] at ht

theorem collapse_ne (hB : B≠0) (hr : IsRelPrime A B)
    (hG : ∀ u∈G.support, u 1 ≤ b) (hn : ¬law A B ∣ G) :
    collapse A B b G ≠ 0 := by
  intro hz
  apply hn
  exact law_cancel (b:=b) hB hr (by simpa only [hz,map_zero,sub_zero] using collapse_dvd A B hG)

end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
theorem base_degree (p:Polynomial k) (i:Fin 4) (hi : i≠0) :
    degreeOf i (base k p)=0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le hp.le hq.le))
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
    simp only [base,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_C_mul_le ..).trans ((degreeOf_pow_le ..).trans (by simp [degreeOf_X,hi]))

private theorem collapse_bound (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hyA : degreeOf 1 A ≤ W) (hyB : degreeOf 1 B ≤ W)
    (hG : ∀ u∈G.support,u 0 + u 1 ≤ D ∧ u 1≤b ∧ u 2≤L ∧ u 3≤L)
    (i:Fin 4) (hi:i≠0) :
    degreeOf i (collapse A B b G) ≤ if i=1 then D+b*W else L+b := by
  unfold collapse
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun u hu => ?_)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hG _ hu
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add
    ((degreeOf_mul_le ..).trans (Nat.add_le_add (base_degree _ _ hi).le
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
        ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
          ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
            (degreeOf_pow_le ..)))))))))
    (degreeOf_pow_le ..)).trans ?_)
  have h : u 1 * degreeOf 1 A + (b-u 1) * degreeOf 1 B ≤ b*W := by
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ hyA) (Nat.mul_le_mul_left _ hyB)).trans ?_
    rw [←add_mul,Nat.add_sub_of_le h₁]
  have hs := Nat.mul_le_mul_left (u 1) ha.1
  have hs' := Nat.mul_le_mul_left (u 1) ha.2
  have ht := Nat.mul_le_mul_left (b-u 1) hb.1
  have ht' := Nat.mul_le_mul_left (b-u 1) hb.2
  simp only [mul_one] at hs hs' ht ht'
  fin_cases i <;> simp [degreeOf_X] at * <;> omega

theorem collapse_size (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hyA : degreeOf 1 A ≤ W) (hyB : degreeOf 1 B ≤ W)
    (hG : ∀ u∈G.support,u 0 + u 1 ≤ D ∧ u 1≤b ∧ u 2≤L ∧ u 3≤L) :
    degreeOf 1 (collapse A B b G) ≤ D+b*W ∧ degreeOf 2 (collapse A B b G) ≤ L+b ∧
      degreeOf 3 (collapse A B b G) ≤ L+b :=
  ⟨collapse_bound ha hb hyA hyB hG 1 Dp,
    collapse_bound ha hb hyA hyB hG 2 Dp,collapse_bound ha hb hyA hyB hG 3 Dp⟩

end
end
section
variable {k : Type} [Field k] {A B : Four k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
private theorem coeff_formula (G:Poly k) (i:ℕ) :
    (velocity k G).coeff i = ∑ u∈G.support,
      if i=u 1 then base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3)) else 0 := by
  conv_lhs => rw [G.as_sum,map_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun u hu => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  have he : velocity k (C (G.coeff u) * («X» 0 ^ u 0 * «X» 1 ^ u 1 * «X» 2 ^ u 2 * «X» 3 ^ u 3)) =
      pc (base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3))) * px^(u 1) := by
    simp only [map_mul,map_pow,velocity_C,velocity_X]
    simp
    <;> ring
  rw [he,Polynomial.coeff_C_mul_X_pow]

private theorem visible {G:Poly k} {i:ℕ} (hn : (velocity k G).coeff i≠0) :
    ∃ u∈G.support, i=u 1 ∧ degreeOf 1 ((velocity k G).coeff i) ≤ u 0 := by
  have hG : ((G.support).filter (fun u => i=u 1)).Nonempty := by
    by_contra h
    apply hn
    rw [coeff_formula]
    refine sum_eq_zero (fun u hu => if_neg (fun he => h ⟨u,mem_filter.mpr ⟨hu,he⟩⟩))
  obtain ⟨u,hu,hm⟩ := exists_max_image _ (fun u => u 0) hG
  refine ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
  rw [coeff_formula]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun v hv => ?_)
  split
  · rename_i h
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (base_degree _ _ Dp).le
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
        ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))))).trans ?_)
    simpa [degreeOf_X] using hm v (mem_filter.mpr ⟨hv,h⟩)
  simp

private theorem wt_eq (u : Fin 4 →₀ ℕ) :
    Finsupp.weight (![1,1,0,0]:Fin 4→ℕ) u = u 0+u 1 := by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_four]

private theorem witnessB (A : Four k) (hB : B≠0) :
    ∃ u∈(law A B).support, 1=u 1 ∧ degreeOf 1 B≤u 0 := by
  have he : (velocity k (law A B)).coeff 1 = B := by simp [law]
  simpa only [he] using visible (show (velocity k (law A B)).coeff 1 ≠ 0 by rwa [he])

theorem law_degree (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hB : B≠0) :
    degreeOf 1 (law A B)=1 := by
  obtain ⟨u,hu,h,-⟩ := witnessB A hB
  refine le_antisymm ?_ (h.trans_le (monomial_le_degreeOf 1 hu))
  rw [degreeOf_eq_sup]
  exact Finset.sup_le (fun _ hv => (law_support ha hb hv).2.1)

theorem law_weight (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hB : B≠0) :
    weightedTotalDegree ![1,1,0,0] (law A B)=max (degreeOf 1 A) (degreeOf 1 B+1) := by
  refine le_antisymm (Finset.sup_le fun u hu => (wt_eq u).le.trans (law_support ha hb hu).1) ?_
  refine max_le ?_ ?_
  · by_cases he : A=0
    · simp [he]
    have h : (velocity k (law A B)).coeff 0 = -A := by simp [law]
    obtain ⟨u,hu,h₀,h₁⟩ := visible (show (velocity k (law A B)).coeff 0 ≠ 0 by simpa [h])
    rw [h,degreeOf_neg] at h₁
    exact h₁.trans ((Nat.le_add_right _ _).trans ((wt_eq u).ge.trans (le_weightedTotalDegree _ hu)))
  · obtain ⟨u,hu,h,h₀⟩ := witnessB A hB
    exact (Nat.add_le_add h₀ h.le).trans ((wt_eq u).ge.trans (le_weightedTotalDegree _ hu))

end
end
end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.Freeze
set_option linter.all false
section
open Polynomial Finset Matrix
open scoped Classical
variable {k ι : Type} [Field k]
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
private theorem order_sum (P : (Polynomial k)) (I : Finset ι) (s : ι → k) (hs : Set.InjOn s (I : Set ι))
    (ξ : k) (hx : ∀ i ∈ I,s i ≠ ξ) :
    rootMultiplicity ξ P + ∑ i ∈ I, rootMultiplicity (s i) P ≤ P.natDegree := by
  have he : ξ ∉ I.image s := by
    intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hx i hi rfl
  rw [← sum_image (f:=fun z => rootMultiplicity z P) hs, ← sum_insert (f:=fun z => rootMultiplicity z P) he]
  let W := insert ξ (I.image s)
  have hw : ∑ z ∈ W, rootMultiplicity z P = ∑ z ∈ W ∩ P.roots.toFinset, rootMultiplicity z P := by
    symm
    apply sum_subset inter_subset_left
    intro z hz h
    have hv : z ∉ P.roots := fun e => h (mem_inter.mpr ⟨hz,Multiset.mem_toFinset.mpr e⟩)
    rw [← count_roots, Multiset.count_eq_zero_of_notMem hv]
  rw [hw]
  refine (sum_le_sum_of_subset inter_subset_right).trans ?_
  simpa only [← count_roots,Multiset.toFinset_sum_count_eq] using
    (show ∑ z ∈ P.roots.toFinset, Multiset.count z P.roots ≤ P.natDegree by
      rw [Multiset.toFinset_sum_count_eq]; exact card_roots' _)

private theorem order_at (M : Matrix Col Col (Polynomial k)) (hn : M.det ≠ 0)
    (ξ : k) (P : Col → (Polynomial k)) (hp : ∃ i, (P i).eval ξ ≠ 0)
    (hm : ∀ i,(«X»-C ξ)^2130706433 ∣ ∑ j, P j * M i j) :
    2130706433 ≤ rootMultiplicity ξ M.det := by
  obtain ⟨i, hi⟩ := hp
  have hd : («X»-C ξ)^2130706433 ∣ (M.adjugate *ᵥ (M *ᵥ P)) i := by
    change («X»-C ξ)^2130706433 ∣ ∑ j, M.adjugate i j * (∑ l, M j l * P l)
    apply dvd_sum
    intro j _
    apply dvd_mul_of_dvd_right
    simpa only [mul_comm] using hm j
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,smul_eq_mul] at hd
  have hp₀ : P i ≠ 0 := fun he => hi (he ▸ eval_zero)
  rw [← le_rootMultiplicity_iff (mul_ne_zero hn hp₀),rootMultiplicity_mul (mul_ne_zero hn hp₀),
    rootMultiplicity_eq_zero (show ¬(P i).IsRoot ξ from hi),add_zero] at hd
  exact hd

private theorem erase_site (I : Finset ι) (s : ι → k) (hs : Set.InjOn s (I : Set ι))
    (ξ : k) (P : ι → Prop) :
    (I.filter P).card ≤ ((I.filter fun i => s i ≠ ξ).filter P).card + 1 := by
  let J := (I.filter P).filter fun i => s i = ξ
  have bound : J.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    exact hs (mem_filter.mp hi).1 (mem_filter.mp hj).1 (he.trans hf.symm)
  rw [← card_filter_add_card_filter_not (s:=I.filter P) (fun i => s i = ξ)]
  rw [add_comm]
  apply Nat.add_le_add _ bound
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he⟩, hp⟩

theorem singular (I : Finset ι) (g : Col → (Polynomial k)) (s t : Col → k)
    (site value : ι → k) (hN : I.card ≤ 262144)
    (hI : Set.InjOn site (I : Set ι))
    (hA : ∀ j,178305 ≤ (I.filter fun i => (g j).eval (site i)=value i).card)
    (hg : ∀ j,(g j).natDegree ≤ 132162) (ξ : k) (P : Col → (Polynomial k))
    (hp : ∃ i, (P i).eval ξ≠0)
    (hm : ∀ j,(«X»-C ξ)^2130706433 ∣ ∑ i, P i * mon (g j) (s j) (t j) i) :
    (block g s t).det = 0 := by
  by_contra hn
  let J := I.filter fun i => site i ≠ ξ
  have hJ : J ⊆ I := filter_subset _ _
  have hJ₁ : J.card ≤ 262144 := (card_le_card hJ).trans hN
  have hJ₂ (j : Col) : 178304 ≤ (J.filter fun i => (g j).eval (site i)=value i).card :=
    Nat.le_of_succ_le_succ ((hA j).trans
      (erase_site I site hI ξ (fun i => (g j).eval (site i)=value i)))
  have hs := order_sum (block g s t).det J site (hI.mono hJ) ξ (fun i hi => (mem_filter.mp hi).2)
  have hp₀ := order_at (block g s t) hn ξ P hp hm
  have lower : 1368 * (178304*116) ≤
      ∑ i ∈ J, ∑ j : Col, if (g j).eval (site i) = value i then 116 else 0 := by
    rw [sum_comm]
    rw [← col_count,← card_univ,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hJ₂ j)
  have hb := lower.trans (sum_le_sum (fun i _ => block_order g s t (site i) (value i) hn))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hb
  have hx := block_bound g s t hg
  omega
end
section
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
/-- A nontrivial equation to order 2130706433 forces an exact polynomial equation. -/
theorem freeze {ι α k : Type} [Field k] (Λ : Finset α) (I : Finset ι)
    (g : α → (Polynomial k)) (s t : α → k) (site value : ι → k)
    (hN : I.card ≤ 262144) (hI : Set.InjOn site (I : Set ι))
    (hA : ∀ z∈Λ, 178305 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (hg : ∀ z∈Λ,(g z).natDegree ≤ 132162)
    (ξ : k) (P : Col → (Polynomial k)) (hp : ∃ i,(P i).eval ξ≠0)
    (hm : ∀ z∈Λ,(«X»-C ξ)^2130706433 ∣ ∑ i, P i * mon (g z) (s z) (t z) i) :
    ∃ Q : Col → (Polynomial k), Q≠0 ∧ ∀ z∈Λ, ∑ i,Q i*mon (g z) (s z) (t z) i = 0 := by
  apply exists_kernel Λ (fun z => mon (g z) (s z) (t z))
  intro a ha
  exact singular I (g ∘ a) (s ∘ a) (t ∘ a) site value hN hI
    (fun j => hA (a j) (ha j)) (fun j => hg (a j) (ha j)) ξ P hp
    (fun j => hm (a j) (ha j))
end
end Aster71.Plane.Freeze
end
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer
open MvPolynomial Finset QuadTaylor.Euler.Simple
open scoped Classical
section
variable {k ι : Type} [Field k] [Infinite k] [CharP k 2130706433] {α : Type*}
    {Γ : Finset ι} {g : ι → Polynomial k} {I : Finset α} {site value : α → k}
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
theorem force (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (S T : ι → k) (A B : Four k) (W : ℕ) (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hyA : degreeOf 1 A ≤ W) (hyB : degreeOf 1 B + 1 ≤ W)
    (he : ∀ z∈Γ,applyTo (g z) (S z) (T z) A = applyTo (g z) (S z) (T z) B * (g z).derivative)
    (hreg : ∀ z∈Γ,applyTo (g z) (S z) (T z) B ≠ 0)
    (hB : B≠0) (hcop : IsRelPrime A B)
    (D b L q : ℕ) (hq : 0<q) (hY : D+b*W ≤ W*q) (hS : L+b ≤ q)
    (hlarge : 24*W*q*194310^2 < Γ.card)
    (G : Poly k)
    (hG : ∀ u∈G.support,u 0+u 1≤D ∧ u 1≤b ∧ u 2≤L ∧ u 3≤L)
    (hv : ∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] G=0) :
    law A B ∣ G := by
  by_contra hn
  have h₁ (u) (hu : u∈G.support) := (hG u hu).2.1
  have hJ := collapse_ne hB hcop h₁ hn
  obtain ⟨hy,hs',ht⟩ := collapse_size ha hb hyA (by omega) hG
  apply hlarge.not_ge
  exact Cubic.Grid.Generic.transfer_raw hN hA hs hi hd S T A B W (by omega) ha hb
    hyA (by omega) he hreg q hq _ hJ (hy.trans hY) (hs'.trans hS) (ht.trans hS)
    (fun z hz => collapse_eval h₁ (he z hz) (hv z hz))

end
section
variable {k ι : Type} [Field k] {α : Type*}
    {Γ : Finset ι} {g : ι → Polynomial k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
set_option maxHeartbeats 1300000
set_option maxRecDepth 13000
private theorem law_same {A B : Four k} {g : Polynomial k} {s t u w : k}
    (h : ∀ v:Polynomial k,eval ![g,v,pc s,pc t] (law A B)=eval ![g,v,pc u,pc w] (law A B)) :
    applyTo g s t A=applyTo g u w A ∧ applyTo g s t B=applyTo g u w B := by
  simp only [law_eq,map_sub,map_mul,eval_embed,eval_X,Matrix.cons_val_one,Matrix.cons_val_zero] at h
  have ha : applyTo g s t A=applyTo g u w A := by simpa using h 0
  exact ⟨ha,by simpa [ha] using h 1⟩

theorem law_axes [Infinite k] [CharP k 2130706433] (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (S T : ι → k) (A B : Four k) (ha : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hb : Aster71.Plane.QuadTaylor.Euler.Simple.narrow B)
    (hyA : degreeOf 1 A ≤ 171) (hyB : degreeOf 1 B ≤ 171)
    (he : ∀ z∈Γ,applyTo (g z) (S z) (T z) A = applyTo (g z) (S z) (T z) B * (g z).derivative)
    (hreg : ∀ z∈Γ,applyTo (g z) (S z) (T z) B ≠ 0)
    (hlarge : 45000000000000000 ≤ Γ.card) :
    degreeOf 2 (law A B)=1 ∧ degreeOf 3 (law A B)=1 := by
  have step (i : Fin 4) (hi' : i=2 ∨ i=3) : degreeOf i (law A B)=1 := by
    have hu : degreeOf i (law A B)≤1 := by
      rw [degreeOf_eq_sup]
      refine Finset.sup_le fun u hu => ?_
      rcases hi' with rfl|rfl
      · exact (law_support ha hb hu).2.2.1
      exact (law_support ha hb hu).2.2.2
    by_contra hn
    have hz : i ∉ (law A B).vars := fun h => (mem_vars_iff_degreeOf_ne_zero.mp h) (by omega)
    let U := fun z => if i=2 then 0 else S z
    let V := fun z => if i=3 then 0 else T z
    have heq (z:ι) : applyTo (g z) (U z) (V z) A=applyTo (g z) (S z) (T z) A ∧
        applyTo (g z) (U z) (V z) B=applyTo (g z) (S z) (T z) B := by
      apply law_same
      intro v
      refine hom_congr_vars ?_ ?_ rfl
      · apply RingHom.ext; intro a; simp
      intro j hj _
      have hji : j≠i := fun h => hz (h ▸ hj)
      rw [eval_X,eval_X]
      rcases hi' with rfl|rfl <;> fin_cases j <;> simp [U,V] at *
    have he' (z) (hz:z∈Γ) : applyTo (g z) (U z) (V z) A =
        applyTo (g z) (U z) (V z) B*(g z).derivative := by
      rw [(heq z).1,(heq z).2,he z hz]
    have hr' (z) (hz:z∈Γ) : applyTo (g z) (U z) (V z) B≠0 := by
      rw [(heq z).2];exact hreg z hz
    have hv (z:ι) (_:z∈Γ) : applyTo (g z) (U z) (V z) («X» i)=0 := by
      rcases hi' with rfl|rfl <;> simp [applyTo,U,V]
    have pay := Cubic.Grid.Generic.transfer_raw hN hA hs hi hd U V A B 171 Dp
      ha hb hyA hyB he' hr' 1 Dp («X» i) (X_ne_zero i)
      (by rw [degreeOf_X]; split <;> decide) (by rw [degreeOf_X]; split <;> decide)
      (by rw [degreeOf_X]; split <;> decide) hv
    omega
  exact ⟨step 2 (.inl rfl),step 3 (.inr rfl)⟩

end
end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : (Polynomial k)}
open Euler.Simple (applyTo)
local notation "v₄" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "a₄" => MvPolynomial.C (σ:=Fin 4) (R:=k)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
def gate (V W : (Polynomial k)) : Form k →+* Form k :=
  MvPolynomial.eval₂Hom a₄ ![v₄ 0,v₄ 1,
    a₄ (if V = 0 then 0 else 1) * v₄ 2, a₄ (if W = 0 then 0 else 1) * v₄ 3]

theorem gate_degree (V W : (Polynomial k)) (P : Form k) (i : Fin 4) :
    degreeOf i (gate V W P) ≤ degreeOf i P := by
  have hx (j : Fin 4) :
      degreeOf i (![v₄ 0,v₄ 1,a₄ (if V = 0 then 0 else 1)*v₄ 2,
        a₄ (if W = 0 then 0 else 1)*v₄ 3] j : Form k) ≤ if i=j then 1 else 0 := by
    fin_cases j
    · simp [MvPolynomial.degreeOf_X]
    · simp [MvPolynomial.degreeOf_X]
    · exact (MvPolynomial.degreeOf_C_mul_le ..).trans (by simp [MvPolynomial.degreeOf_X])
    · exact (MvPolynomial.degreeOf_C_mul_le ..).trans (by simp [MvPolynomial.degreeOf_X])
  conv_lhs => rw [MvPolynomial.as_sum P,map_sum]
  refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun m hm => ?_)
  rw [gate,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow]
  refine (MvPolynomial.degreeOf_C_mul_le ..).trans ((MvPolynomial.degreeOf_prod_le ..).trans ?_)
  apply le_trans (b := ∑ j, m j * (if i = j then 1 else 0))
  · exact Finset.sum_le_sum fun j _ =>
      (MvPolynomial.degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (hx j))
  simpa using MvPolynomial.monomial_le_degreeOf i hm

theorem gate_narrow (V W : (Polynomial k)) (ha : First.Sized 170 1 1 A₀) :
    First.Sized 170 1 1 (gate V W A₀) :=
  ⟨(gate_degree ..).trans ha.1,(gate_degree ..).trans ha.2.1,(gate_degree ..).trans ha.2.2⟩

theorem gate_eval (U V R W : (Polynomial k)) (z w : k) (g : (Polynomial k)) (A : Form k) :
    applyTo g (tag U V z) (tag R W w) (gate V W A) =
      First.sample (V.eval z / U.eval z) (W.eval w / R.eval w) g A := by
  suffices (applyTo g (tag U V z) (tag R W w)).comp (gate V W) =
      First.sample (V.eval z / U.eval z) (W.eval w / R.eval w) g from DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro a; simp [gate,applyTo,First.sample]
  · intro i
    by_cases hv : V=0 <;> by_cases hw : W=0 <;>
      fin_cases i <;> simp [gate,applyTo,First.sample,tag,hv,hw]

theorem BilinearFull.regular (h : BilinearFull ξ U V R W B B₀)
    {g : (Polynomial k)} {z w : k} (hu : U.eval z ≠ 0) (hr : R.eval w ≠ 0)
    (he : (First.sample z w g B).eval ξ ≠ 0) :
    (applyTo g (tag U V z) (tag R W w) (gate V W B₀)).eval ξ ≠ 0 := by
  rw [gate_eval]
  rw [sample_full,h.value_at g hu hr] at he
  exact right_ne_zero_of_mul he

theorem BilinearFull.solves_full (ha : BilinearFull ξ U V R W A A₀)
    (hb : BilinearFull ξ U V R W B B₀) {g : (Polynomial k)} {z w : k}
    (he : Solves g z w (A,B)) (hu : U.eval z ≠ 0) (hr : R.eval w ≠ 0) :
    («X»-C ξ)^2130706433 ∣ applyTo g (tag U V z) (tag R W w) (gate V W B₀) * g.derivative -
      applyTo g (tag U V z) (tag R W w) (gate V W A₀) := by
  rw [gate_eval,gate_eval]
  let c := U.eval z * R.eval w
  have hc : c ≠ 0 := mul_ne_zero hu hr
  have he' : First.sample z w g A = First.sample z w g B * g.derivative := he.2
  have h : («X»-C ξ)^2130706433 ∣ C c *
      (First.sample (V.eval z/U.eval z) (W.eval w/R.eval w) g B₀ * g.derivative -
        First.sample (V.eval z/U.eval z) (W.eval w/R.eval w) g A₀) := by
    have h' := dvd_sub (ha z w g hu hr) (dvd_mul_of_dvd_left (hb z w g hu hr) g.derivative)
    rw [he'] at h'
    convert h' using 1
    unfold c
    ring
  have h' := dvd_mul_of_dvd_right h (C c⁻¹)
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h'
  exact h'

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : (Polynomial k)}
open Euler.Simple (applyTo)
variable {α : Type} {Γ : Finset k} {g : k → (Polynomial k)}
  {I : Finset α} {site value : α → k} {σ : k →+* k}
private theorem nonzero_seed {s t : k} {P : Freeze.Col → (Polynomial k)} {f : (Polynomial k)}
    (hp : ∀ q : (Polynomial k), ∑ i, P i * Freeze.mon q s t i =
        applyTo q s t B * q.derivative - applyTo q s t A)
    (hB : (applyTo f s t B).eval ξ ≠ 0) :
    ∃ i,(P i).eval ξ≠0 := by
  by_contra! hz
  have zero (q : (Polynomial k)) :
      MvPolynomial.eval ![ξ,q.eval ξ,s,t] B * q.derivative.eval ξ -
        MvPolynomial.eval ![ξ,q.eval ξ,s,t] A = 0 := by
    have h := congrArg (Polynomial.eval ξ) (hp q)
    change (∑ i,P i * Freeze.mon q s t i).eval ξ =
      (First.sample s t q B * q.derivative - First.sample s t q A).eval ξ at h
    rw [eval_sub,eval_mul,sample_full,sample_full,eval_finsetSum] at h
    rw [←h]
    exact Finset.sum_eq_zero fun i _ => by rw [eval_mul,hz,zero_mul]
  have h₀ := zero (C (f.eval ξ))
  have h₁ := zero (C (f.eval ξ)+(«X»-C ξ))
  simp only [eval_add,eval_sub,eval_C,eval_X,sub_self,add_zero,derivative_add,derivative_sub,
    derivative_C,derivative_X,zero_add,sub_zero,eval_zero,eval_one,mul_zero,mul_one,zero_sub,
    neg_eq_zero] at h₀ h₁
  apply hB
  change (First.sample s t f B).eval ξ = 0
  rw [sample_full]
  exact (sub_eq_zero.mp h₁).trans h₀

def Thin (Γ : Finset k) (g : k → (Polynomial k)) (S T : k → k) : Prop :=
  ∀ (Δ : Finset k), Δ ⊆ Γ → ∀ J : Form k, J≠0 → First.Sized 170 1 1 J →
    (∀ z∈Δ,applyTo (g z) (S z) (T z) J=0) → Δ.card≤155000000000000

theorem freeze_exact [CharP k 2130706433] (hΓ : Γ.Nonempty)
    (hN : I.card≤262144)
    (hA : ∀ z∈Γ,178305 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hg : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree≤132162)
    (hξ : ∀ i∈I,site i≠ξ)
    (hA₀ : First.Sized 170 1 1 A₀) (hB₀ : First.Sized 170 1 1 B₀)
    (ha : BilinearFull ξ U V R W A A₀) (hb : BilinearFull ξ U V R W B B₀)
    (he : ∀ z∈Γ,Solves (g z) z (σ z) (A,B))
    (hB : ∀ z∈Γ,(First.sample z (σ z) (g z) B).eval ξ ≠ 0)
    (hu : ∀ z∈Γ,U.eval z ≠ 0) (hr : ∀ z∈Γ,R.eval (σ z) ≠ 0) :
    let S := tag U V
    let T := fun z => tag R W (σ z)
    Thin Γ g S T ∧
    ∃ F G : Form k,(F≠0 ∨ G≠0) ∧ First.Sized 170 1 1 F ∧ First.Sized 170 1 1 G ∧
      ∀ z∈Γ,applyTo (g z) (S z) (T z) F =
        applyTo (g z) (S z) (T z) G * (g z).derivative := by
  intro S T
  have hl (z : k) (hz : z∈Γ) : («X»-C ξ)^2130706433 ∣
      applyTo (g z) (S z) (T z) (gate V W B₀) * (g z).derivative -
        applyTo (g z) (S z) (T z) (gate V W A₀) :=
    ha.solves_full hb (he z hz) (hu z hz) (hr z hz)
  have hreg (z : k) (hz : z∈Γ) :
      (applyTo (g z) (S z) (T z) (gate V W B₀)).eval ξ ≠ 0 :=
    hb.regular (hu z hz) (hr z hz) (hB z hz)
  constructor
  · intro Δ hΔ J hJ hj hz
    have h₁ := gate_narrow V W hA₀
    have h₂ := gate_narrow V W hB₀
    refine Cubic.Grid.Generic.transfer_at_raw (value:=value) hN ?_ hs (hg.mono (fun _ h => hΔ h))
      (fun z h => hd z (hΔ h)) ξ hξ S T _ _ h₁.2 h₂.2 h₁.1 h₂.1
      (fun z h => hl z (hΔ h)) (fun z h => hreg z (hΔ h)) J hJ hj.2 hj.1 hz
    exact fun z h => le_trans (by decide : 178304≤178305) (hA z (hΔ h))
  obtain ⟨P,hp⟩ := seed_sum hA₀ hB₀ U V R W
  have hsum (z : k) (q : (Polynomial k)) :
      ∑ i,P i * Freeze.mon q (S z) (T z) i =
        applyTo q (S z) (T z) (gate V W B₀) * q.derivative -
        applyTo q (S z) (T z) (gate V W A₀) := by
    dsimp only [S,T]
    rw [gate_eval,gate_eval]
    exact hp q z (σ z)
  obtain ⟨a,ha'⟩ := hΓ
  have hval := nonzero_seed (hsum a) (hreg a ha')
  obtain ⟨Q,hQ,hq⟩ := Freeze.freeze Γ I g S T site value hN hs hA hd ξ P hval
    (fun z hz => by rw [hsum]; exact hl z hz)
  obtain ⟨F,G,hn,hf,hg',hw,hv,hx⟩ := Freeze.recover hQ hq
  exact ⟨F,G,hn,⟨hw,hf⟩,⟨hv,hg'⟩,hx⟩

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
