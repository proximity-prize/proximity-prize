import ProximityPrize.SubmissionLower.QuadFreezeExact
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import ProximityPrize.SubmissionLower.QuadThinTags
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import ProximityPrize.SubmissionLower.ContactOrders
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Vanish
open MvPolynomial Finset
open QuadTaylor.Euler.Simple
section
open scoped Classical
variable {k : Type} [Field k] {P Q : Four k}
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
theorem grad (P : Four k) (i j : Fin 4) : degreeOf i (pderiv j P)≤degreeOf i P := by
  apply degreeOf_le_iff.mpr
  intro m hm
  have hu := mem_support_iff.mp hm
  rw [coeff_pderiv] at hu
  have ht := le_degreeOf_of_mem_support i (mem_support_iff.mpr (left_ne_zero_of_mul hu))
  rw [Finsupp.add_apply] at ht
  omega

theorem chain (s t : k) (g : Polynomial k) (P : Four k) :
    Polynomial.derivative (applyTo g s t P)=applyTo g s t (pderiv 0 P)+
      Polynomial.derivative g * applyTo g s t (pderiv 1 P) := by
  have hx (l : Fin 4) : Polynomial.derivative (applyTo g s t («X» l))=applyTo g s t (pderiv 0 («X» l))+
      Polynomial.derivative g * applyTo g s t (pderiv 1 («X» l)) := by
    fin_cases l <;> simp [applyTo]
  induction P using MvPolynomial.induction_on with
  | C c => simp [applyTo]
  | add _ _ ha hb => simp only [map_add,ha,hb]; ring
  | mul_X _ l ha => rw [map_mul,Polynomial.derivative_mul,ha,hx,pderiv_mul,pderiv_mul];simp only [map_add,map_mul];ring

theorem regular [Infinite k] [CharP k 2130706433] {α : Type*} {Γ : Finset k} {g : k → Polynomial k}
    {I : Finset α} {site value : α → k} {S T : k → k} {w : ℕ}
    (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (hw : 1≤w) (hP : P≠0) (hp : degreeOf 1 P≤w) (hn : narrow P)
    (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) P = 0)
    (hnz : ∀ z∈Γ,applyTo (g z) (S z) (T z) (pderiv 1 P) ≠ 0) :
    Γ.card ≤ 24*w*194310^2 := by
  have h₁ : narrow (-pderiv 0 P) := by
    constructor <;> rw [degreeOf_neg]
    · exact (grad ..).trans hn.1
    · exact (grad ..).trans hn.2
  have h₂ : narrow (pderiv 1 P) := ⟨(grad ..).trans hn.1,(grad ..).trans hn.2⟩
  have he : ∀ z∈Γ, applyTo (g z) (S z) (T z) (-pderiv 0 P)=
      applyTo (g z) (S z) (T z) (pderiv 1 P) * (g z).derivative := by
    intro z h
    have hh := chain (S z) (T z) (g z) P
    rw [hz z h,map_zero] at hh
    rw [map_neg];linear_combination hh
  simpa using Generic.transfer_raw hN hA hs hi hd S T _ _ w hw h₁ h₂
    (by rw [degreeOf_neg];exact (grad ..).trans hp) ((grad ..).trans hp)
    he hnz 1 (by decide) P hP (by simpa using hp) hn.1 hn.2 hz

variable [CharP k 2130706433]
theorem decreases {i : Fin 4} (hP : 0<degreeOf i P) :
    degreeOf i (pderiv i P)<degreeOf i P := by
  apply Nat.lt_of_succ_le
  apply Nat.le_sub_one_iff_lt hP |>.mp
  apply degreeOf_le_iff.mpr
  intro e he
  have hd := mem_support_iff.mp he
  rw [coeff_pderiv] at hd
  have hm : e+Finsupp.single i 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul hd)
  have ha := le_degreeOf_of_mem_support i hm
  rw [Finsupp.add_apply,Finsupp.single_eq_same] at ha
  omega

private theorem zero_axis (h : degreeOf 1 P<2130706433) (hd : P∣pderiv 1 P) :
    degreeOf 1 P=0 := by
  by_contra! hn
  have hP : P≠0 := by rintro rfl;simp at hn
  have hp : 0<degreeOf 1 P := Nat.pos_of_ne_zero hn
  have hz : pderiv 1 P=0 := by
    by_contra hh
    exact (decreases hp).not_ge (by
      obtain ⟨R,hR⟩ := hd
      have hR' : R≠0 := right_ne_zero_of_mul (hR ▸ hh)
      rw [hR,degreeOf_mul_eq hP hR'];omega)
  obtain ⟨m,hm,ht⟩ := Finset.exists_mem_eq_sup P.support
    (support_nonempty.mpr hP) (fun m => m 1)
  rw [←degreeOf_eq_sup] at ht
  let e := m-Finsupp.single 1 1
  have he : e+Finsupp.single 1 1=m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hm' : e 1 + 1 = m 1 := by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun u : Fin 4 →₀ ℕ => u 1) he
  have hc : (m 1:k)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    exact fun e => (show m 1<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega) e)
  have hx : (pderiv 1 P).coeff e=0 := by rw [hz];rfl
  rw [coeff_pderiv,he,←Nat.cast_succ,show (e 1).succ=m 1 by omega] at hx
  exact (mul_ne_zero (mem_support_iff.mp hm) hc) hx

theorem split_zero (hP : P≠0) (_hQ : Q≠0) (h : pderiv 1 P*Q-P*pderiv 1 Q=0)
    (hp : degreeOf 1 P<2130706433) :
    ∃ G U : Four k, P=G*U ∧ G∣Q ∧ degreeOf 1 U=0 := by
  letI : GCDMonoid (Four k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨U,V,hu,hw,hG⟩ := extract_gcd P Q
  let G := gcd P Q
  change P=G*U at hu
  change Q=G*V at hw
  have hrel : IsRelPrime U V := gcd_isUnit_iff_isRelPrime.mp hG
  have hgn : G≠0 := left_ne_zero_of_mul (hu ▸ hP)
  have hn : U≠0 := right_ne_zero_of_mul (hu ▸ hP)
  have hx : pderiv 1 U*V=U*pderiv 1 V := by
    rw [hu,hw,pderiv_mul,pderiv_mul] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hgn)
    linear_combination h
  exact ⟨G,U,hu,⟨V,hw⟩,zero_axis (by rw [hu,degreeOf_mul_eq hgn hn] at hp;omega)
    (hrel.dvd_of_dvd_mul_right ⟨_,hx⟩)⟩
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
def pin (s t : k) : Four k →+* Four k := eval₂Hom C ![«X» 0,«X» 1,C s,C t]

theorem pin_degree (s t : k) (P : Four k) (i : Fin 4) :
    degreeOf i (pin s t P) ≤ if i=0 ∨ i=1 then degreeOf i P else 0 := by
  have hx (l : Fin 4) :
      degreeOf i (![«X» 0,«X» 1,C s,C t] l : Four k) ≤ if (i=0 ∨ i=1) ∧ i=l then 1 else 0 := by
    fin_cases l <;> fin_cases i <;> simp [degreeOf_X]
  conv_lhs => rw [P.as_sum,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun m hm => ?_)
  rw [pin,eval₂Hom_monomial,Finsupp.prod_pow]
  refine (degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans ?_)
  refine le_trans (Finset.sum_le_sum fun j _ => (degreeOf_pow_le ..).trans
    (Nat.mul_le_mul_left _ (hx j))) ?_
  rw [Finset.sum_eq_single i]
  · split <;> simp_all [monomial_le_degreeOf i hm]
  · intro j _ h; simp [Ne.symm h]
  · simp

theorem pin_diff (s t : k) (P : Four k) :
    pin s t (pderiv 1 P)=pderiv 1 (pin s t P) := by
  have hx (l : Fin 4) : pin s t (pderiv 1 («X» l))=pderiv 1 (pin s t («X» l)) := by
    fin_cases l <;> simp [pin]
  induction P using MvPolynomial.induction_on with
  | C c => simp [pin]
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | mul_X _ l ha => rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,pderiv_mul,ha,hx]

theorem interpolate (h : narrow P) :
    P=(1-«X» 2)*(1-«X» 3)*pin 0 0 P+(1-«X» 2)*«X» 3*pin 0 1 P+
      «X» 2*(1-«X» 3)*pin 1 0 P+«X» 2*«X» 3*pin 1 1 P := by
  rw [P.as_sum]
  simp only [map_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm₂ := (monomial_le_degreeOf 2 hm).trans h.1
  have hm₃ := (monomial_le_degreeOf 3 hm).trans h.2
  simp only [pin,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
  simp
  rw [monomial_eq,Finsupp.prod_pow,Fin.prod_univ_four]
  rcases show m 2=0 ∨ m 2=1 by omega with ha|ha <;>
    rcases show m 3=0 ∨ m 3=1 by omega with hb|hb <;> rw [ha,hb] <;> ring

abbrev Axis := Fin 2 × Fin 2
def atAxis (i : Axis) (P : Four k) : Four k := pin (i.1.val:k) (i.2.val:k) P
def axes (P : Four k) : Finset Axis := univ.filter (fun i => atAxis i P ≠ 0)

theorem live_axis (h : narrow P) (hn : P≠0) : (axes P).Nonempty := by
  by_contra! he
  have hz (i : Axis) : atAxis i P = 0 := by
    by_contra h₁
    have hx : i ∈ axes P := mem_filter.mpr ⟨mem_univ _,h₁⟩
    simp [he] at hx
  have h₁ := hz (0,0)
  have h₂ := hz (0,1)
  have h₃ := hz (1,0)
  have h₄ := hz (1,1)
  simp [atAxis] at h₁ h₂ h₃ h₄
  exact hn ((interpolate h).trans (by simp [h₁,h₂,h₃,h₄]))

def cut (P Q : Four k) := pderiv 1 P * Q - P * pderiv 1 Q

theorem cut_degree (i : Fin 4) (P Q : Four k) :
    degreeOf i (cut P Q) ≤ degreeOf i P+degreeOf i Q :=
  (degreeOf_sub_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans (Nat.add_le_add_right (grad ..) _))
    ((degreeOf_mul_le ..).trans (Nat.add_le_add_left (grad ..) _)))

theorem cut_axes {i : Axis} (hi : i ∈ axes P) :
    (axes (cut P (atAxis i P))).card < (axes P).card := by
  refine card_lt_card ⟨?_,?_⟩
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hj).2 ?_⟩
    unfold atAxis at e ⊢
    simp only [cut,map_sub,map_mul,pin_diff,e,map_zero,zero_mul,sub_zero]
  intro e
  apply (mem_filter.mp (e hi)).2
  have ht (s t : k) : pin s t (pin s t P)=pin s t P := by
    suffices (pin s t).comp (pin s t)=pin s t from DFunLike.congr_fun this P
    apply MvPolynomial.ringHom_ext
    · intro a;simp [pin]
    intro j;fin_cases j <;> simp [pin]
  simp only [cut,atAxis,map_sub,map_mul,pin_diff,ht,mul_comm,sub_self]
end
section
local notation "Pc" => Polynomial.C
local notation "Px" => Polynomial.X
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
private def curve : Four k →+* Polynomial (Polynomial k) :=
  eval₂Hom (Polynomial.C.comp Polynomial.C) ![Pc Px,Px,0,0]

private theorem curve_le (P : Four k) :
    (curve P).natDegree≤degreeOf 1 P := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  rw [curve,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
  simp
  refine (Polynomial.natDegree_mul_le ..).trans ?_
  rw [Polynomial.natDegree_C,zero_add]
  apply (Polynomial.natDegree_mul_le ..).trans
  apply (add_le_add (Polynomial.natDegree_mul_le ..) (le_refl _)).trans
  apply (add_le_add (add_le_add (Polynomial.natDegree_mul_le ..) (le_refl _)) (le_refl _)).trans
  simpa [Polynomial.natDegree_pow] using monomial_le_degreeOf 1 hm

private theorem curve_eval (g : Polynomial k) (P : Four k) :
    (curve P).eval g=applyTo g 0 0 P := by
  suffices (Polynomial.evalRingHom g).comp curve=applyTo g 0 0 from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a;simp [curve,applyTo]
  intro i;fin_cases i <;> simp [curve,applyTo]

private theorem lift_const (h₂ : degreeOf 2 P=0) (h₃ : degreeOf 3 P=0)
    (g : Polynomial k) (s t : k) : applyTo g 0 0 P=applyTo g s t P := by
  refine MvPolynomial.hom_congr_vars ?_ (fun j hj _ => ?_) rfl
  · ext a; simp [applyTo]
  fin_cases j
  · simp [applyTo]
  · simp [applyTo]
  · exact (mem_vars_iff_degreeOf_ne_zero.mp hj h₂).elim
  · exact (mem_vars_iff_degreeOf_ne_zero.mp hj h₃).elim

private theorem curve_ne [Infinite k] (h₂ : degreeOf 2 P=0) (h₃ : degreeOf 3 P=0)
    (hp : P≠0) : curve P≠0 := by
  intro hz
  apply hp
  apply MvPolynomial.funext
  intro x
  have he : (Polynomial.evalRingHom (x 0)).comp (applyTo (Pc (x 1)) (x 2) (x 3))=eval x := by
    apply MvPolynomial.ringHom_ext
    · intro a;simp [applyTo]
    intro i;fin_cases i <;> simp [applyTo]
  rw [←he,RingHom.comp_apply,←lift_const h₂ h₃,←curve_eval,hz,Polynomial.eval_zero,map_zero,map_zero]

theorem static_bound [Infinite k] {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    (hi : Set.InjOn g ↑Γ) (hP : P≠0) (h₂ : degreeOf 2 P=0) (h₃ : degreeOf 3 P=0)
    (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) P = 0) : Γ.card ≤ degreeOf 1 P := by
  rw [←Finset.card_image_of_injOn hi]
  refine (Polynomial.card_le_degree_of_subset_roots (p:=curve P) ?_).trans (curve_le P)
  intro u hu
  obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp hu
  rw [Polynomial.mem_roots (curve_ne h₂ h₃ hP),Polynomial.IsRoot.def,curve_eval,
    lift_const h₂ h₃ _ (S z) (T z),hz z h]
end
end
section
open QuadTaylor.Singular.Fine.Arrow (BasisPair)
open scoped Classical
section
variable {k : Type} [Field k] {P Q : Four k}
    {Γ : Finset k} {S T : k → k} {g : k → Polynomial k}
    {U V R W : Polynomial k} {σ : k →+* k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
private def restrict (x y : k) : Four k →+* Bi k :=
  eval₂Hom C ![C x,C y,«X» 0,«X» 1]

private theorem restrict_narrow (x y : k) (hn : narrow P) (i : Fin 2) :
    degreeOf i (restrict x y P) ≤ 1 := by
  let j : Fin 4 := ![2,3] i
  have hx (l : Fin 4) :
      degreeOf i (![C x,C y,«X» 0,«X» 1] l : Bi k) ≤ if j=l then 1 else 0 := by
    fin_cases l <;> fin_cases i <;> simp [j,degreeOf_X]
  have h : degreeOf j P ≤ 1 := by fin_cases i;exact hn.1;exact hn.2
  conv_lhs => rw [P.as_sum,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun m hm => ?_)
  rw [restrict,eval₂Hom_monomial,Finsupp.prod_pow]
  refine (degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans ?_)
  refine le_trans (Finset.sum_le_sum fun l _ => (degreeOf_pow_le ..).trans
    (Nat.mul_le_mul_left _ (hx l))) ?_
  rw [Finset.sum_eq_single j]
  · simpa using (monomial_le_degreeOf j hm).trans h
  · intro l _ hl; simp [Ne.symm hl]
  · simp

private theorem restrict_eval (x y s t : k) (P : Four k) :
    eval ![s,t] (restrict x y P)=eval ![x,y,s,t] P := by
  suffices (eval ![s,t]).comp (restrict x y)=eval ![x,y,s,t] from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a;simp [restrict]
  intro i;fin_cases i <;> simp [restrict]

private theorem horizontal (x y s t : k) (g : Polynomial k) (h : degreeOf 1 P=0) :
    eval ![x,y,s,t] P = (applyTo g s t P).eval x := by
  change eval ![x,y,s,t] P = (Polynomial.evalRingHom x).comp (applyTo g s t) P
  refine MvPolynomial.hom_congr_vars ?_ (fun j hj _ => ?_) rfl
  · ext a; simp [applyTo]
  fin_cases j
  · simp [applyTo]
  · exact (mem_vars_iff_degreeOf_ne_zero.mp hj h).elim
  · simp [applyTo]
  · simp [applyTo]

def Sparse (Γ : Finset k) (S T : k → k) :=
  ∀ Δ : Finset k, Δ ⊆ Γ → ∀ (g : k → Polynomial k) (P : Four k), P≠0 →
    degreeOf 1 P=0 → narrow P → (∀ z∈Δ,applyTo (g z) (S z) (T z) P=0) →
    Δ.card≤359*(2130706433+1)

theorem sparse [Infinite k] [CharP k 2130706433] (hσ : ∀ z, σ z ^ 2130706433 = z)
    (hU : BasisPair U V) (hR : BasisPair R W)
    (hu : ∀ z∈Γ,U.eval z ≠ 0) (hr : ∀ z∈Γ,R.eval (σ z) ≠ 0)
    (hS : ∀ z∈Γ,S z = if V=0 then z else V.eval z / U.eval z)
    (hT : ∀ z∈Γ,T z = if W=0 then σ z else W.eval (σ z) / R.eval (σ z)) :
    Sparse Γ S T := by
  intro Δ hΔ g P hP hy hn hz
  by_contra! hd
  apply hP
  apply MvPolynomial.funext
  intro x
  have hh := tags hσ hU hR (fun z h => hu z (hΔ h)) (fun z h => hr z (hΔ h))
    (fun z h => hS z (hΔ h)) (fun z h => hT z (hΔ h))
    (restrict (x 0) (x 1) P) (restrict_narrow _ _ hn)
    (fun z h => by rw [restrict_eval,horizontal _ _ _ _ (g z) hy,hz z h,Polynomial.eval_zero])
    hd (x 2) (x 3)
  rw [restrict_eval,show ![x 0,x 1,x 2,x 3]=x by funext i;fin_cases i <;> rfl] at hh
  rw [map_zero];exact hh

theorem terminal [Infinite k] [CharP k 2130706433]
    (hi : Set.InjOn g ↑Γ) (hl : Sparse Γ S T) (hP : P≠0) (hQ : Q≠0)
    (hn : narrow P) (hp : degreeOf 1 P<2130706433)
    (h₂ : degreeOf 2 Q=0) (h₃ : degreeOf 3 Q=0)
    (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) P=0)
    (he : cut P Q=0) :
    Γ.card≤degreeOf 1 P+359*(2130706433+1) := by
  obtain ⟨G,L,hg,⟨H,hh⟩,hy⟩ := split_zero hP hQ he hp
  have hg' := left_ne_zero_of_mul (hg ▸ hP : G*L≠0)
  have hl' := right_ne_zero_of_mul (hg ▸ hP : G*L≠0)
  have hh' := right_ne_zero_of_mul (hh ▸ hQ : G*H≠0)
  rw [hh,degreeOf_mul_eq hg' hh'] at h₂ h₃
  have hl₁ : narrow L := by
    have h := hn.1
    have h' := hn.2
    rw [hg,degreeOf_mul_eq hg' hl'] at h h'
    exact ⟨by omega,by omega⟩
  let f := fun z => applyTo (g z) (S z) (T z) G=0
  rw [←card_filter_add_card_filter_not (s:=Γ) f]
  apply Nat.add_le_add
  · exact (static_bound (P:=G) (S:=S) (T:=T)
      (hi.mono (show ↑(Γ.filter f) ⊆ (Γ:Set k) from fun _ h => (mem_filter.mp h).1))
      hg' (by omega) (by omega) (fun z h => (mem_filter.mp h).2)).trans
      (by rw [hg,degreeOf_mul_eq hg' hl'];omega)
  · apply hl _ (filter_subset ..) g L hl' hy hl₁
    intro z h
    have e := hz z (mem_filter.mp h).1
    rw [hg,map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (mem_filter.mp h).2
end
section
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
    {Γ : Finset k} {S T : k → k} {g : k → Polynomial k}
    {U V R W : Polynomial k} {σ : k →+* k} {α : Type*}
    {I : Finset α} {site value : α → k} {P : Four k}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
private theorem charge
    (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (hl : Sparse Γ S T) (n w : ℕ) (hn : (axes P).card ≤ n)
    (hw : 1≤w) (hcap : 2^n*w≤2736)
    (hP : P≠0) (hp : degreeOf 1 P≤w) (hpr : narrow P)
    (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) P = 0) :
    Γ.card+24*w*194310^2≤24*1368*194310^2+1368+359*(2130706433+1) := by
  induction n generalizing Γ w P with
  | zero => exact ((card_pos.mpr (live_axis hpr hP)).not_ge hn).elim
  | succ n ih =>
    obtain ⟨i,hi'⟩ := live_axis hpr hP
    let A := atAxis i P
    have hA' : A≠0 := (mem_filter.mp hi').2
    have ha₁ : degreeOf 1 A≤w := (show degreeOf 1 A≤degreeOf 1 P by
      simpa [A,atAxis] using pin_degree (i.1.val:k) (i.2.val:k) P 1).trans hp
    have ha₂ : degreeOf 2 A=0 := Nat.eq_zero_of_le_zero
      (by simpa [A,atAxis] using pin_degree (i.1.val:k) (i.2.val:k) P 2)
    have ha₃ : degreeOf 3 A=0 := Nat.eq_zero_of_le_zero
      (by simpa [A,atAxis] using pin_degree (i.1.val:k) (i.2.val:k) P 3)
    rw [pow_succ,mul_assoc] at hcap
    have h₀ : w≤1368 := by
      have h₀ : 2*w≤2^n*(2*w) := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    by_cases he : cut P A=0
    · have h := terminal hi hl hP hA' hpr (by omega) ha₂ ha₃ hz he
      omega
    let reg := fun z => applyTo (g z) (S z) (T z) (pderiv 1 P)≠0
    have hsub : Γ.filter reg ⊆ Γ := filter_subset ..
    have hsub' : Γ.filter (fun z => ¬reg z) ⊆ Γ := filter_subset ..
    have h₁ := regular hN (fun z h => hA z (hsub h)) hs (hi.mono (fun _ h => hsub h))
      (fun z h => hd z (hsub h)) hw hP hp hpr (fun z h => hz z (hsub h))
      (fun z h => (mem_filter.mp h).2)
    have h₂ : (axes (cut P A)).card ≤ n := Nat.le_of_lt_succ ((cut_axes hi').trans_le hn)
    have h₃ : narrow (cut P A) := ⟨(cut_degree ..).trans (by rw [ha₂,add_zero];exact hpr.1),
      (cut_degree ..).trans (by rw [ha₃,add_zero];exact hpr.2)⟩
    have h₄ : degreeOf 1 (cut P A)≤2*w := (cut_degree ..).trans (by omega)
    have h₅ : Sparse (Γ.filter (fun z => ¬reg z)) S T :=
      fun Δ h => hl Δ (h.trans hsub')
    have h₆ := ih (fun z h => hA z (hsub' h)) (hi.mono (fun _ h => hsub' h))
      (fun z h => hd z (hsub' h)) h₅ (2*w) h₂ (by omega) hcap he h₄ h₃
      (fun z h => by
        have hv : applyTo (g z) (S z) (T z) (pderiv 1 P)=0 := not_ne_iff.mp (mem_filter.mp h).2
        rw [cut,map_sub,map_mul,map_mul,hv,hz z (hsub' h),zero_mul,zero_mul,sub_zero])
    have h₇ := card_filter_add_card_filter_not (s:=Γ) reg
    omega

theorem algebraic
    (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    (hσ : ∀ z, σ z ^ 2130706433 = z)
    (hU : BasisPair U V) (hR : BasisPair R W)
    (hu : ∀ z∈Γ,U.eval z ≠ 0) (hr : ∀ z∈Γ,R.eval (σ z) ≠ 0)
    (hS : ∀ z∈Γ,S z = if V=0 then z else V.eval z / U.eval z)
    (hT : ∀ z∈Γ,T z = if W=0 then σ z else W.eval (σ z) / R.eval (σ z))
    (P : Four k) (hP : P≠0) (hp : degreeOf 1 P≤171) (hpr : narrow P)
    (hz : ∀ z∈Γ,applyTo (g z) (S z) (T z) P = 0) :
    Γ.card≤1100000000000000 := by
  have hn : (axes P).card≤4 := (card_le_univ _).trans (by simp [Axis])
  have h := charge hN hA hs hi hd (sparse hσ hU hR hu hr hS hT)
    4 171 hn (by decide) (by decide) hP hp hpr hz
  omega
end
end
end Aster71.Plane.Cubic.Grid.Vanish
end
noncomputable section
namespace Aster71.Plane.Cramer
set_option linter.all false
open Polynomial QuadTaylor.Euler.Simple
variable {k : Type} [Field k]
theorem leading_altitude (A : Four k) {B : Four k} (hB : B≠0) (N : ℕ) :
    (polar k B).leadingCoeff.natDegree + N*((polar k B).natDegree+1) ≤ altitude N (law A B) := by
  by_cases hn : polar k B=0
  · have h := law_altitude A hB N
    rw [hn,leadingCoeff_zero,natDegree_zero,natDegree_zero,Nat.zero_add,Nat.zero_add,Nat.mul_one]
    exact (Nat.le_mul_of_pos_left N (by omega)).trans h
  have he : (velocity k (law A B)).coeff 1 = B := by simp [law]
  have h := polar_height (law A B) N 1 (polar k B).natDegree (by
    rw [he,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn)
  rwa [he,coeff_natDegree,mul_comm] at h

end Aster71.Plane.Cramer
end
namespace Aster71.Plane.Cramer
set_option linter.all false
open Finset
set_option maxHeartbeats 550000
def first_fee (b u : ℕ) := if u≤b then 0 else max 1 (u-1-b)

def floor_fee (D B L n b : ℕ) :=
  min (toll D B L (n-b)) (cells D B L+toll D B L (n-(b+2)))

private theorem toll_change (D B L n m a : ℕ) (hb : B≤D) (ha : n≤m+a) :
    toll D B L n ≤ a*cells D B L + toll D B L m := by
  unfold toll cells
  rw [←card_formula D B L hb,←price_formula D B L n hb,←price_formula D B L m hb,
    mul_comm a,show Fintype.card (Col D B L) * a = ∑ _ : Col D B L, a by simp,
    ←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by omega

private theorem floor_lower (D B L n b u : ℕ) (h : B≤D) :
    floor_fee D B L n b ≤ first_fee b u * cells D B L + toll D B L (n-u) := by
  unfold floor_fee first_fee
  split
  · exact (min_le_left ..).trans (toll_change D B L _ _ _ h (by omega))
  · refine (min_le_right ..).trans ?_
    have hm := toll_change D B L (n-(b+2)) (n-u) (u-(b+2)) h (by omega)
    rw [show max 1 (u-1-b)=u-(b+2)+1 by omega,add_mul,one_mul]
    omega

private theorem small_arg {κ : Type} {I : Finset κ} {μ : κ → ℕ} {H δ b : ℕ}
    (hN : I.card ≤ 262144) (hres : Residual I μ H δ)
    (hcost : (b+1)*132162 + (∑ i∈I, first_fee b (μ i)) ≤ H)
    (D B L n q : ℕ) (hd : δ≤D) (hb : 1≤B) (hl : 1≤L) (hw : B-1≤D-δ)
    (hbd : B≤D) (hq : 0<q) (hq' : δ*q≤49500) (hy : D+B*δ≤δ*q) (ht : L+B≤q)
    (hp : 132162*degrees D B L + 262144*(toll D B L n-floor_fee (D-δ) (B-1) (L-1) n b) <
      (b+1)*132162*cells (D-δ) (B-1) (L-1) +
      132162*degrees (D-δ) (B-1) (L-1) +
      n*178305*(cells D B L-cells (D-δ) (B-1) (L-1))) : False := by
  have hc := hres D B L n q hd hb hl hw hbd hq hq' hy ht
  have hf := Finset.sum_le_sum (s:=I) fun i _ => floor_lower _ _ (L-1) n b (μ i) hw
  rw [sum_const,smul_eq_mul,sum_add_distrib,← Finset.sum_mul] at hf
  have hg := Nat.mul_le_mul_right (cells (D-δ) (B-1) (L-1)) hcost
  rw [add_mul] at hg
  let c := floor_fee (D-δ) (B-1) (L-1) n b
  have he : I.card * toll D B L n ≤ I.card*c+262144*(toll D B L n-c) := by
    calc
      _ ≤ I.card*(c+(toll D B L n-c)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_add];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hN) _
  unfold c at he
  omega

theorem small_exclude {κ : Type} {I : Finset κ} {μ : κ → ℕ} {H δ b : ℕ}
    (hN : I.card ≤ 262144) (hres : Residual I μ H δ) (hd : δ≤2) (hb : b+1≤δ)
    (hcost : (b+1)*132162 + (∑ i∈I, first_fee b (μ i)) ≤ H) : False := by
  rcases (show δ=1 ∧ b=0 ∨ δ=2 ∧ b=0 ∨ δ=2 ∧ b=1 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply small_arg hN hres hcost 192 36 49464 131 49500 <;> decide +kernel
  · apply small_arg hN hres hcost 227 52 24698 138 24750 <;> decide +kernel
  · apply small_arg hN hres hcost 203 47 24703 123 24750 <;> decide +kernel

end Aster71.Plane.Cramer
set_option linter.all false
set_option maxHeartbeats 550000
noncomputable section
namespace Aster71.Plane.Cramer
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ : Type} [Field K] {I : Finset κ} {site value : κ → K}
  {A B : K[X][X]} {μ : κ → ℕ} {H δ : ℕ}
private theorem fee_at {m b : ℕ} {P Q : K[X][X]} (hq : Koala29.Contact.Syl.ordinary Q (m-1))
    (hp : 0<m → Koala29.Contact.Syl.ordinary (C «X» * P - «X» * Q) (m-1+2)) :
    «X»^(first_fee b m) ∣ Q.coeff b := by
  unfold first_fee
  split
  · simp
  rename_i h
  by_cases ht : 1≤m-1-b
  · rw [max_eq_right ht]
    exact hq b
  rw [max_eq_left (by omega),pow_one]
  have he := hp (by omega) (b+1)
  rw [coeff_sub,coeff_C_mul,coeff_X_mul] at he
  have hm : («X» : K[X]) ∣ «X»*(P.coeff (b+1)) - Q.coeff b :=
    (dvd_pow_self _ (by omega : m-1+2-(b+1) ≠ 0)).trans he
  simpa using dvd_sub (dvd_mul_right «X» (P.coeff (b+1))) hm

private theorem fee_moved (α r : K) (m : ℕ) (h : Koala29.Contact.Syl.ordinary (moved α r B) (m-1))
    (hh : 0<m → Koala29.Contact.Syl.ordinary (C «X» * moved α r A - «X» * moved α r B) (m-1+2)) :
    («X»-C α)^(first_fee B.natDegree m) ∣ B.leadingCoeff := by
  have he := fee_at (b:=B.natDegree) h hh
  have hd : (moved α r B).coeff B.natDegree = taylor α B.leadingCoeff := by
    have hd : (B.map (taylorAlgHom α).toRingHom).natDegree = B.natDegree :=
      natDegree_map_eq_of_injective (f:=(taylorAlgHom α).toRingHom) (taylor_injective α) B
    rw [moved_def,← hd,coeff_taylor_natDegree,leadingCoeff,hd,coeff_map]
    rfl
  rw [hd] at he
  obtain ⟨p,hp⟩ := he
  refine ⟨taylor (-α) p,?_⟩
  have hz := congrArg (taylor (-α)) hp
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
    map_neg,sub_eq_add_neg] using hz

theorem fee_bound (hB : B ≠ 0) (hs : Set.InjOn site ↑I)
    (hc : ∀ i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) A) (μ i-1) ∧
      Koala29.Contact.Syl.ordinary (moved (site i) (value i) B) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary
        (C «X» * moved (site i) (value i) A - «X» * moved (site i) (value i) B)
        (μ i-1+2))) :
    (∑ i∈I, first_fee B.natDegree (μ i)) ≤ B.leadingCoeff.natDegree := by
  have he : (∏ i∈I,(«X»-C (site i))^(first_fee B.natDegree (μ i))) ∣ B.leadingCoeff := by
    refine Finset.prod_dvd_of_coprime ?_ fun i hi =>
      fee_moved (site i) (value i) (μ i) (hc i hi).2.1 (hc i hi).2.2
    intro i hi j hj hne
    have hu := Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=K))
      (show site i ≠ site j from fun e => hne (hs hi hj e))
    exact hu.pow
  have hd := natDegree_le_of_dvd he (leadingCoeff_ne_zero.mpr hB)
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at hd
  simpa [natDegree_pow] using hd

theorem small_center (hN : I.card≤262144) (hres : Residual I μ H δ)
    (hd : δ≤2) (hb : B.natDegree+1≤δ) (hB : B≠0)
    (hH : B.leadingCoeff.natDegree+132162*(B.natDegree+1)≤H)
    (hs : Set.InjOn site ↑I)
    (hc : ∀ i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) A) (μ i-1) ∧
      Koala29.Contact.Syl.ordinary (moved (site i) (value i) B) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary
        (C «X» * moved (site i) (value i) A - «X» * moved (site i) (value i) B)
        (μ i-1+2))) : False := by
  have hh := fee_bound hB hs hc
  refine small_exclude hN hres hd hb ?_
  rw [Nat.mul_comm]
  omega

end Aster71.Plane.Cramer
end
