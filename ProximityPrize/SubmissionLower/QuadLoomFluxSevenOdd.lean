import ProximityPrize.SubmissionLower.QuadTensorAmberRate
import ProximityPrize.SubmissionLower.QuadCoalGlide
import ProximityPrize.SubmissionLower.QuadLensFirm
import ProximityPrize.SubmissionLower.QuadTensorWovenSix
import ProximityPrize.SubmissionLower.QuadFocusProportional
import ProximityPrize.SubmissionLower.QuadTensorRock
import ProximityPrize.SubmissionLower.QuadLensWedge
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadPadExtend
import ProximityPrize.SubmissionLower.QuadLoomFluxDuty51W
import ProximityPrize.SubmissionLower.QuadLoomFluxRate
import ProximityPrize.SubmissionLower.QuadLoomFluxWakeRefocus
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
def amberCharge (Q : (Polynomial K)[X]) («Z»:(Polynomial K)) :=
  (polarDisc 4 Q)^4*«Z»^5


end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
end
section
variable {K : Type} [Field K] {E D R Q A L : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def amberBill (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) :=
  (∑i∈I,amberCost (μ i))+45*(6*N) ≤ 108*N+45*H


end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
end Aster71.Plane.Cramer.Lens
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Koala29.Contact.Syl
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
open QuadTaylor.Singular.Fine.Arrow.Origin
variable {L:(Frozen k)[X][X]} {G:(Frozen k)[X]}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem amber_normal [Infinite k] (N:ℕ)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (ha : (polar k A).natDegree≤6)
    (hp : Q.natDegree=4)
    (hB : polar k B=C (F.map (Aster71.Plane.Cramer.incl k)*G)*fixedPlane k P₀)
    (hL : swing σ G (polar k A)=Q*L)
    (h₀ : Q≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    L.natDegree≤2 ∧ weighted (Q*L) N (altitude N (law A B)+G.natDegree) ∧
      ∀ i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (Q*L)) (μ i) := by
  rw [←hL]
  refine ⟨?_,wedge_weight σ G (numerator_weight A B N),?_⟩
  · by_cases hl:L=0
    · simp [hl]
    have h : (swing σ G (polar k A)).natDegree≤6 := (natDegree_sub_le ..).trans (max_le
        ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
        ((natDegree_C_mul_le ..).trans ha))
    rw [hL,natDegree_mul h₀ hl,hp] at h
    omega
  intro i hi
  by_cases h₁ : μ i=0
  · rw [h₁]
    exact ordinary_zero _
  have hx := (center_contact_pow (ht i hi)).2.2 (by omega)
  rw [hB,show μ i-1+2=μ i+1 by omega] at hx
  exact axis_moved (hσ _) (hσ _) (fixed_plane_map hσ _) (fixed_map hσ _) hx




end
section
open scoped Classical
variable {K:Type} [Field K] {Q R E:(Polynomial K)[X]} {U:(Polynomial K)} {a b:K} {w p u:ℕ}
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000
section
def opalVal {R:Type} [CommRing R] (a b c d e:R) :=
  256*e^3*a-64*e^2*b*d+16*e*c*d^2-3*d^4

private theorem opal_div {R:Type} [CommRing R] (a b c d e y:R) :
    d+4*e*y ∣ (4*e)^4*(a+b*y+c*y^2+d*y^3+e*y^4) - e * opalVal a b c d e := by
  refine ⟨(4*e)^3*b+(4*e)^2*c*(4*e*y-d)+
    (4*e)*d*((4*e*y)^2-d*(4*e*y)+d^2)+
    e*((4*e*y)^3-d*(4*e*y)^2+d^2*(4*e*y)-d^3),?_⟩
  unfold opalVal
  ring

private theorem opal_expand {R:Type} [CommRing R] {P:R[X]} (hp:P.natDegree≤4) :
    P=C (P.coeff 0)+C (P.coeff 1)*«X»+C (P.coeff 2)*«X»^2+C (P.coeff 3)*«X»^3+C (P.coeff 4)*«X»^4 := by
  have h := as_sum_range_C_mul_X_pow' P (show P.natDegree<5 by omega)
  simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one] using h

theorem opal_val {P L:(Polynomial K)[X]} (hp:P.natDegree=4) (hl:L.natDegree≠0)
    (hl₁:L∣P) (hl₂:L∣C (P.coeff 3)+4*C (P.coeff 4)*«X») :
    opalVal (P.coeff 0) (P.coeff 1) (P.coeff 2) (P.coeff 3) (P.coeff 4)=0 := by
  have hd := hl₂.trans (opal_div (C (P.coeff 0)) (C (P.coeff 1)) (C (P.coeff 2))
    (C (P.coeff 3)) (C (P.coeff 4)) «X»)
  rw [←opal_expand hp.le] at hd
  have hx := (dvd_sub_right (dvd_mul_of_dvd_right hl₁ _)).mp hd
  have hh : L ∣ C (P.coeff 4*opalVal (P.coeff 0) (P.coeff 1) (P.coeff 2)
      (P.coeff 3) (P.coeff 4)) := by
    simpa only [opalVal,map_mul,map_sub,map_add,map_ofNat,map_pow] using hx
  by_contra h
  have he : P.coeff 4 ≠ 0 := by
    rw [←hp,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<P.natDegree))
  have hn := natDegree_le_of_dvd hh (C_ne_zero.mpr (mul_ne_zero he h))
  rw [natDegree_C] at hn
  omega

theorem opal_form (hq:Q.natDegree=4) (h₄:((4:ℕ):K)≠0) (a b:K) :
    moved a b (hasseDeriv 3 Q) =
      C ((moved a b Q).coeff 3)+4*C ((moved a b Q).coeff 4)*«X» := by
  have h₁ : (moved a b (hasseDeriv 3 Q)).natDegree=1 := by
    rw [moved_natDegree,center_line (e:=3) hq h₄]
  have h := as_sum_range_C_mul_X_pow' (moved a b (hasseDeriv 3 Q))
    (show (moved a b (hasseDeriv 3 Q)).natDegree<2 by omega)
  have h₀ : (moved a b (hasseDeriv 3 Q)).coeff 0=(moved a b Q).coeff 3 := by
    rw [moved_def,taylor_coeff_zero,←hasseDeriv_map,←taylor_coeff,moved_def]
  have hx : (moved a b (hasseDeriv 3 Q)).coeff 1=4*(moved a b Q).coeff 4 := by
    rw [top_shift (center_line (e:=3) hq h₄),top_shift hq,leadingCoeff,center_line (e:=3) hq h₄,
      hasseDeriv_coeff,leadingCoeff,hq,taylor_mul]
    norm_num [Nat.choose]
    exact Or.inl (map_ofNat (taylorAlgHom a) 4)
  simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one,h₀,hx,map_mul,
    map_ofNat] using h

end
section
def opalThin (Q:(Polynomial K)[X]) :=
  let F := fiber Q
  ((F.coeff 3)^2)*(16*F.coeff 4*F.coeff 2-3*(F.coeff 3)^2)=0

theorem opal_patch (hq:Q.natDegree=4) (hQ:Q.IsPrimitive) (h₄:((4:ℕ):K)≠0)
    (hh:¬IsRelPrime Q (hasseDeriv 3 Q)) (a b:K)
    (hv : vertical_order (moved a b Q) 2) : opalThin (moved a b Q) := by
  unfold IsRelPrime at hh
  push Not at hh
  obtain ⟨L,h₀,h₁,h₂⟩ := hh
  have hn : (moved a b L).natDegree≠0 := by
    rw [moved_natDegree]
    intro h
    rw [eq_C_of_natDegree_eq_zero h] at h₀ h₂
    exact h₂ (isUnit_C.mpr (hQ _ h₀))
  have ht := opal_val (P:=moved a b Q) (by rw [moved_natDegree,hq]) hn
    (map_dvd (moved a b) h₀) (by rw [←opal_form hq h₄];exact map_dvd (moved a b) h₁)
  have hh' := congrArg (evalRingHom 0) ht
  have hx : (fiber (moved a b Q)).coeff 0=0 :=
    by rw [fiber_coeff];exact X_dvd_iff.mp (hv 0 Dp)
  have hy : (fiber (moved a b Q)).coeff 1=0 :=
    by rw [fiber_coeff];exact X_dvd_iff.mp (hv 1 Dp)
  simp only [opalVal,map_mul,map_pow,map_ofNat,map_add,map_sub,map_zero,coe_evalRingHom,
    ←coeff_zero_eq_eval_zero,←fiber_coeff,hx,hy] at hh'
  dsimp only [opalThin]
  linear_combination hh'

theorem opal_full (h₃:(3:K)≠0) (hh:opalThin Q) (hv:vertical_order Q 3) :
    vertical_order Q 4 := by
  intro i hi
  by_cases hx:i<3
  · exact hv i hx
  have hm : (fiber Q).coeff 2=0 := by
    rw [fiber_coeff];exact X_dvd_iff.mp (hv 2 Dp)
  rw [show i=3 by omega,X_dvd_iff,←fiber_coeff]
  dsimp only [opalThin] at hh
  rw [hm,mul_zero,zero_sub] at hh
  by_contra h
  exact mul_ne_zero (pow_ne_zero 2 h) (neg_ne_zero.mpr (mul_ne_zero h₃ (pow_ne_zero 2 h))) hh

private theorem opalProd₁ (f g : (Polynomial K)) : (f*g).coeff 1=f.coeff 0*g.coeff 1+f.coeff 1*g.coeff 0 := by
  rw [coeff_mul,show antidiagonal 1=({(0,1),(1,0)}:Finset (ℕ×ℕ)) by decide]
  simp

private theorem opalProd₂ (f g : (Polynomial K)) :
    (f*g).coeff 2=f.coeff 0*g.coeff 2+f.coeff 1*g.coeff 1+f.coeff 2*g.coeff 0 := by
  rw [coeff_mul,show antidiagonal 2=({(0,2),(1,1),(2,0)}:Finset (ℕ×ℕ)) by decide]
  simp [add_assoc]

theorem opal_square {T:(Polynomial K)} (h₂:(2:K)≠0) (hd:T.natDegree≤2)
    (hn:T.eval 0≠0) (h:¬IsCoprime T T.derivative) :
    (T.coeff 1)^2=4*T.coeff 2*T.coeff 0 := by
  obtain ⟨R,hr,he⟩ := twin_ratio hn hd h₂ h
  have h₀ := congrArg (fun «Y»:(Polynomial K) => «Y».coeff 0) he
  have h₁ := congrArg (fun «Y»:(Polynomial K) => «Y».coeff 1) he
  have h₂' := congrArg (fun «Y»:(Polynomial K) => «Y».coeff 2) he
  have hz (f g:(Polynomial K)) : (f*g).coeff 0=f.coeff 0*g.coeff 0 := by
    simp only [coeff_zero_eq_eval_zero,eval_mul]
  norm_num [two_mul,coeff_derivative,opalProd₁,opalProd₂,hz,
    coeff_eq_zero_of_natDegree_lt (show R.natDegree<2 by omega)] at h₀ h₁ h₂'
  have hr₀ : R.coeff 0=1 := by
    rw [←coeff_zero_eq_eval_zero] at hn
    apply mul_left_cancel₀ (mul_ne_zero h₂ hn)
    linear_combination h₀
  rw [hr₀] at h₁
  rw [hr₀,show («X»:(Polynomial K)).coeff 2=0 by simp [coeff_X]] at h₂'
  apply mul_left_cancel₀ h₂
  linear_combination -T.coeff 1*h₁+2*T.coeff 0*h₂'


theorem opal_thin_simple {T:(Polynomial K)} (h₂:(2:K)≠0) (hd:T.natDegree≤2)
    (hn:T.eval 0≠0) (hf:fiber Q=«X»^2*T) (hh:opalThin Q) : IsCoprime T T.derivative := by
  by_contra h
  have hs:=opal_square h₂ hd hn h
  dsimp only [opalThin] at hh
  rw [hf] at hh
  norm_num [coeff_X_pow_mul'] at hh
  have hl : T.natDegree=2 := by
    by_contra h₀
    exact h (twin_line hn (by omega))
  have hd' : T.coeff 2 ≠ 0 := by
    rw [←hl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<T.natDegree))
  have hm : T.coeff 0≠0 := by rwa [coeff_zero_eq_eval_zero]
  have h₄ : (4:K)≠0 := by convert mul_ne_zero h₂ h₂ using 1; norm_num
  have hs₀ : T.coeff 1^2≠0 := hs.symm ▸ mul_ne_zero (mul_ne_zero h₄ hd') hm
  have h₀ := hh.resolve_left (fun h=>hs₀ (by rw [h];simp))
  apply hs₀
  linear_combination h₀ + 4*hs

end
section
private theorem opal_unit {T : (Polynomial K)} {c:K}
    (hc:c≠0) (hh:IsCoprime T T.derivative) : IsCoprime (T*C c) (derivative (T*C c)) := by
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  rw [derivative_mul,derivative_C,mul_zero,add_zero]
  exact (hh.mul_right hu.isRelPrime_right.isCoprime).mul_left hu.isRelPrime_left.isCoprime

theorem opal_fail (hq : Q.natDegree=4) (he:E.natDegree=2)
    (h₂:(2:K)≠0) (h₄:((4:ℕ):K)≠0)
    (h:pinch u w 0 (U.rootMultiplicity a) w)
    (hw:Sharp (moved a b Q) w)
    (hm:Koala29.Contact.Syl.ordinary (moved a b E) (u-w))
    (hn:¬NeedleSite Q (Q*E) U a b u) :
    «X»∣taylor a E.leadingCoeff ∨
      (w=2 ∧ «X»^3∣polarDisc 4 (moved a b Q) ∧ ¬opalThin (moved a b Q)) := by
  obtain ⟨ht,hl,hh,rfl,_,_⟩ := h
  rw [Nat.add_sub_cancel_left] at hm
  by_cases hz : fiber (moved a b E)=0
  · left
    rw [←top_shift he a b,X_dvd_iff,←fiber_coeff,hz,coeff_zero]
  obtain ⟨T,hT⟩ := ordinary_fiber hw.low
  have ht₀ := hw.top
  rw [←fiber_coeff,hT,coeff_X_pow_mul',if_pos le_rfl,tsub_self,coeff_zero_eq_eval_zero] at ht₀
  obtain ⟨J,hJ⟩ := ordinary_fiber hm
  have hj₀ : J≠0 := right_ne_zero_of_mul (hJ ▸ hz)
  have hd : (fiber (moved a b E)).natDegree≤2 := natDegree_map_le.trans
    (by rw [moved_natDegree];exact he.le)
  rw [hJ,natDegree_mul (pow_ne_zero _ X_ne_zero) hj₀,natDegree_X_pow] at hd
  have hc : ¬IsCoprime T T.derivative := by
    intro hc
    have heJ := eq_C_of_natDegree_eq_zero (show J.natDegree=0 by omega)
    have hdJ : J.coeff 0≠0 := fun h=>hj₀ (by rw [heJ,h,map_zero])
    apply hn
    refine ⟨w,hl,hh,rfl,ht,T,T*C (J.coeff 0),hT,ht₀,?_,?_,opal_unit hdJ hc⟩
    · rw [map_mul,fiber_mul,hT,hJ]
      nth_rw 1 [heJ]
      ring
    rw [eval_mul,eval_C]
    exact mul_ne_zero ht₀ hdJ
  have hq' : (moved a b Q).natDegree=4 := by rw [moved_natDegree,hq]
  have h₀ : (fiber (moved a b Q)).natDegree≤4 := natDegree_map_le.trans hq'.le
  rw [hT,natDegree_mul (pow_ne_zero _ X_ne_zero) (fun h=>ht₀ (by rw [h,eval_zero])),
    natDegree_X_pow] at h₀
  have hw' : w=2 := by
    by_contra hh'
    exact hc (twin_line ht₀ (by omega))
  subst w
  exact Or.inr ⟨rfl,twin_extra hq' hw.low ht₀ hT h₂ h₄ hc,
    fun h => hc (opal_thin_simple h₂ (by omega) ht₀ hT h)⟩


end
section
def opalPrice (j:Bool) (u:ℕ) (good:Bool) : ℕ :=
  if j then (if good then (if u=4 then 15 else 23) else [0,0,2,6,17,28,39].getD u 0)
  else (if good then (if u=4 then 11 else 19) else [0,0,2,7,14,21,31].getD u 0)

def opalRise (j:Bool) (w k:ℕ) := if j=false ∧ w=2 ∧ k=3 then 4 else k
def opalTime (j:Bool) := if j then 11 else 7
def opalTilt (j:Bool) := if j then 6 else 5
def opalMid (j:Bool) (w k:ℕ) := if j then needleMid w k else 0
def opalBonus (j:Bool) (w:ℕ) := if j=true ∧ w=2 then 2 else opalTilt j
def opalBase (j:Bool) (u w k:ℕ) :=
  2*floorDisc 4 w (opalRise j w k)+opalMid j w k+opalTilt j*(u-w-2)

private theorem opal_check (j:Bool) :
    ∀u:Fin 7,∀w:Fin 5,∀k:Fin 5, w.val≤k.val → (w.val=0 → k.val=0) →
    ∀t:Fin 7,u.val-1≤t.val+w.val → (t.val=0 → u.val≤k.val) →
    let y := opalBase j u w k+opalTime j*t.val
    if pinch u w 0 t k then
      opalPrice j u true≤y ∧ opalPrice j u false≤y+opalBonus j w
    else opalPrice j u false≤y := by
  cases j <;> decide +kernel

theorem opal_price (j:Bool) {u w t k:ℕ} (hu:u≤6) (hw:w≤4) (hk:k≤4)
    (hl:w≤k) (hz:w=0 → k=0) (ht:u-1≤t+w) (hv:t=0 → u≤k)
    (good:Prop) [Decidable good] (hg:good → 4≤u ∧ u≤5) :
    opalPrice j u (decide good) ≤ opalBase j u w k+opalTime j*t+
      (if pinch u w 0 t k ∧ ¬good then opalBonus j w else 0) := by
  have hs : opalPrice j u (decide good) ≤ opalPrice j u false := by
    by_cases h : good
    · obtain ⟨h₁,h₂⟩ := hg h
      rw [decide_eq_true h]
      cases j <;> interval_cases u <;> decide
    simp [h]
  by_cases h:t≤6
  · have hc := opal_check j ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨k,by omega⟩ hl hz
      ⟨t,by omega⟩ ht hv
    dsimp only at hc
    by_cases h₁:pinch u w 0 t k
    · rw [if_pos h₁] at hc
      by_cases h₂:good
      · simpa [h₂] using hc.1
      rw [if_pos (And.intro h₁ h₂),decide_eq_false h₂]
      exact hc.2
    rw [if_neg h₁] at hc
    exact hs.trans (hc.trans (Nat.le_add_right ..))
  have hb : opalPrice j u false≤39 := by cases j <;> interval_cases u <;>decide
  have hh : 7≤opalTime j := by cases j <;> decide
  have ht' := Nat.mul_le_mul_right t hh
  omega


end
end
section
variable {A:(Polynomial K)[X]} {j:Bool}
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000
def opalCore (j:Bool) (Q:(Polynomial K)[X]) := if j then resultant (hasseDeriv 3 Q) Q 1 4 else 1
def opalTest (j:Bool) (Q E:(Polynomial K)[X]) :=
  (polarDisc 4 Q)^2 * opalCore j Q * E.leadingCoeff^(opalTilt j)

theorem opal_point (hu:u≤6) (hq:Q.natDegree=4) (he:E.natDegree=2)
    (hQ:Q.IsPrimitive) (h₂:(2:K)≠0) (h₃:(3:K)≠0) (h₄:((4:ℕ):K)≠0)
    (hj:j=false→¬IsRelPrime Q (hasseDeriv 3 Q)) (hU:U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*Q)) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*Q)) (u-1+2))
    (hD : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) :
    («X»-C a)^(opalPrice j u (decide (NeedleSite Q (Q*E) U a b u)) - opalTime j*U.rootMultiplicity a)
      ∣ opalTest j Q E := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hQ)
  rw [moved_natDegree,hq] at hw'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=4) hw (prim_moved hQ a b) (by rw [moved_natDegree,hq])
  have h₁ : («X»-C a)^floorDisc 4 w (opalRise j w (cordV s w)) ∣ polarDisc 4 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=3) hq h₄]
    apply floor_disc hw.low
    unfold opalRise
    split
    · next h =>
      rw [h.2.2] at hk₁
      exact opal_full h₃ (opal_patch hq hQ h₄ (hj h.1) a b (fun i hi=>hk₁ i (by omega))) hk₁
    exact hk₁
  have h₂' : («X»-C a)^opalMid j w (cordV s w) ∣ opalCore j Q := by
    unfold opalMid opalCore
    split
    · exact needle_middle hq h₄ hw hk₁
    simp
  rw [map_mul] at hD
  have hm := exact_cut hw hD
  have h₃' : («X»-C a)^(u-w-2) ∣ E.leadingCoeff := by
    rw [←xd_taylor,←top_shift he a b]
    exact hm 2
  have hb := vertical_contact hc
  rw [map_mul,moved_cast] at hB hb
  have ht := exact_le hw (ordinary_scalar hU hB)
  let good := NeedleSite Q (Q*E) U a b u
  have hg : good → 4≤u ∧ u≤5 := by
    rintro ⟨t,h₀,h₁,h₂,_⟩
    omega
  have hv : U.rootMultiplicity a=0 → u≤cordV s w := by
    intro h
    by_contra! h'
    unfold cordV at h'
    split at h'
    · next hz => exact (hs hz).2 (X_dvd_iff.mp (vertical_scalar hU hb h w h'))
    omega
  have hz : w=0 → cordV s w=0 := by
    intro h
    have h₀ : s=true := by
      cases s
      · have := hk' rfl
        omega
      rfl
    simp [cordV,h₀,h]
  have hprice := opal_price j hu hw' hk (by unfold cordV;split <;>omega) hz
    (by omega : u-1≤U.rootMultiplicity a+w) hv good hg
  have hsum (x y:ℕ) (hx : («X»-C a)^x∣polarDisc 4 Q) (hy : («X»-C a)^y∣E.leadingCoeff) :
      («X»-C a)^(2*x+opalMid j w (cordV s w)+opalTilt j*y)∣opalTest j Q E := by
    rw [mul_comm 2,mul_comm (opalTilt j),pow_add,pow_add,pow_mul,pow_mul]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd hx 2) h₂') (pow_dvd_pow_of_dvd hy _)
  change («X»-C a)^(opalPrice j u (decide good)-opalTime j*U.rootMultiplicity a) ∣ opalTest j Q E
  unfold opalBase at hprice
  split at hprice
  · next h =>
    obtain ⟨hpin,hbad⟩ := h
    have hh := hpin
    obtain ⟨h₀,h₄',h₅,h₆,h₇,_⟩ := hh
    have hs' : s=true := by unfold cordV at h₇;split at h₇ <;>omega
    rw [h₇] at hpin
    have hₐ := opal_fail hq he h₂ h₄ hpin (hs hs') hm hbad
    rw [show u-w-2=0 by omega,mul_zero,add_zero] at hprice
    rcases hₐ with hₐ | ⟨hₐ,hₐ',hthin⟩
    · have hd : («X»-C a)^1∣E.leadingCoeff := by rw [←xd_taylor,pow_one];exact hₐ
      refine dvd_trans (pow_dvd_pow _ ?_) (hsum _ _ h₁ hd)
      have hh' : opalBonus j w≤opalTilt j := by
        unfold opalBonus opalTilt
        split_ifs <;> omega
      rw [mul_one]
      omega
    have hj' : j=true := by
      by_contra! hh'
      apply hthin
      rw [h₇,hₐ] at hk₁
      exact opal_patch hq hQ h₄ (hj (by cases j; rfl; contradiction)) a b hk₁
    have hd : («X»-C a)^3∣polarDisc 4 Q := by rw [←xd_taylor,←polarDisc_moved a b (e:=3) hq h₄];exact hₐ'
    refine dvd_trans (pow_dvd_pow _ ?_) (hsum _ _ hd h₃')
    rw [h₇,hₐ,hj'] at hprice ⊢
    norm_num [opalBonus,opalRise,floorDisc] at hprice
    omega
  exact dvd_trans (pow_dvd_pow _ (by omega)) (hsum _ _ h₁ h₃')

end
section
variable {K:Type} [Field K] {Q R E A:(Polynomial K)[X]} {U F G:(Polynomial K)} {N H:ℕ}
    {ι : Type} {I : Finset ι} {site value : ι→K} {μ : ι→ℕ}
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000
def opalBill (j:Bool) (I:Finset ι) (μ:ι→ℕ) (good:ι→Prop) (H N:ℕ) : Prop :=
  (∑ i∈I,opalPrice j (μ i) (decide (good i)))+(if j then 17 else 12)*(6*N)
    ≤ (if j then 39 else 31)*N+(if j then 17 else 12)*H

theorem opal_total (hq : Q.natDegree=4) (he:E.natDegree=2)
    (hQ:Q.IsPrimitive)
    (h₂:(2:K)≠0) (h₃:(3:K)≠0) (h₄:((4:ℕ):K)≠0) (hU:F*G≠0)
    (hB : weighted (C (F*G)*Q) N (H-N)) (hH : 6*N≤H)
    (hD : weighted (Q*E) N (H+G.natDegree))
    (hdisc : polarDisc 4 Q≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6)
    (hc : gates I site value μ A (C (F*G)*Q))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree) :
    ∃ j:Bool,opalBill j I μ (fun i=>NeedleSite Q (Q*E) (F*G) (site i) (value i) (μ i)) H N := by
  have hq₀ := hQ.ne_zero
  have he₀ := ne_zero_of_natDegree_gt (by omega : 0<E.natDegree)
  have h₁ := crest_weighted_iff.mpr hB
  have h₀ := crest_weighted_iff.mpr hD
  rw [crest_mul (C_ne_zero.mpr hU) hq₀] at h₁
  rw [crest_mul hq₀ he₀] at h₀
  have h₃' := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃'
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  rw [hq] at hx
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have hwQ := crest_weighted_iff.mp hx.le
  have hv := leadingCoeff_ne_zero.mpr he₀
  have hwE : weighted E N (Aster71.Plane.Cramer.crest N E) := crest_weighted_iff.mp le_rfl
  have h₅ : E.leadingCoeff.natDegree+2*N ≤ Aster71.Plane.Cramer.crest N E := by
    have h := hwE E.natDegree (by rw [coeff_natDegree];exact hv)
    rw [coeff_natDegree,he] at h
    omega
  have hL := center_line (e:=3) hq h₄
  have h₇ := degree_resultant (center_weight (e:=3) hwQ) hwQ
  let j := decide (IsRelPrime Q (hasseDeriv 3 Q))
  have hj : j=false→¬IsRelPrime Q (hasseDeriv 3 Q) := fun h=>of_decide_eq_false h
  have hcore : opalCore j Q≠0 ∧ (opalCore j Q).natDegree ≤ (if j then 4*N+5*x else 0) := by
    unfold opalCore
    split
    · next h =>
      have hrel : IsRelPrime Q (hasseDeriv 3 Q) := of_decide_eq_true h
      have hv' := Koala29.Contact.resultant_ne_of_isRelPrime
        (by omega : 0<(hasseDeriv 3 Q).natDegree) hq.le hrel.symm
      rw [hL] at hv'
      exact ⟨hv',by omega⟩
    simp
  have hn' : opalTest j Q E≠0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ hdisc) hcore.1) (pow_ne_zero _ hv)
  let v (i : ι) := opalPrice j (μ i) (decide (NeedleSite Q (Q*E) (F*G) (site i) (value i) (μ i)))
  let t (i : ι) := opalTime j*(F*G).rootMultiplicity (site i)
  have ht : (∑i∈I,(v i-t i)) ≤ (opalTest j Q E).natDegree :=
    charge_length hn' hi (fun i h => opal_point (hμ i h) hq he hQ h₂ h₃ h₄ hj hU
      (hc i h).2.1 (hc i h).2.2 (hm i h))
  rw [opalTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) hcore.1)
    (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc) hcore.1,
    natDegree_pow,natDegree_pow] at ht
  have h₆ : (polarDisc 4 Q).natDegree≤3*(4*N+2*x) := polarDisc_height (e:=3) hwQ
  have h₈ : ∑i∈I,v i ≤ (∑i∈I,(v i-t i))+opalTime j*F.natDegree := by
    refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hS) _)
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _=>by unfold t;omega
  refine ⟨j,?_⟩
  change (∑i∈I,v i)+(if j then 17 else 12)*(6*N)≤(if j then 39 else 31)*N+(if j then 17 else 12)*H
  have h₉ := hcore.2
  cases hj' : j <;> simp only [hj',opalTime,opalTilt,Bool.false_eq_true,if_false,if_true] at ht h₈ h₉ ⊢ <;> omega

end
end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
open QuadTaylor.Singular.Fine.Arrow.Origin
variable {L:(Frozen k)[X][X]} {G:(Frozen k)[X]}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_opal [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hqd : (fixedPlane k P₀).natDegree=4)
    (hf:(fixedPlane k P₀).IsPrimitive)
    (ha : (polar k A).natDegree≤6)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hU : U≠0)
    (hH : 6*N≤ altitude N (law A B))
    (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6)
    (hσ:Forward σ)
    (hE : swing σ U (polar k A)=fixedPlane k P₀*E)
    (he:E.natDegree=2)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    ∃ (F:k[X]) (G:(Frozen k)[X]),U=F.map (Aster71.Plane.Cramer.incl k)*G ∧
    ∃ j:Bool, opalBill j I μ (fun i=>NeedleSite (fixedPlane k P₀) (swing σ G (polar k A)) U
      (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)) (altitude N (law A B)) N := by
  have he₂ : (2:Frozen k)≠0 := by
    simpa using (show ((2:ℕ):Frozen k)≠0 from small_degree Dp Dp)
  have he₃ : (3:Frozen k)≠0 := by
    simpa using (show ((3:ℕ):Frozen k)≠0 from small_degree Dp Dp)
  have he₄ : ((4:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤4) hqd he₄ hk
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB] at hc hw
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨L,hL,rfl⟩ := tile_trim hσ.1 hfq hU hE
  rw [natDegree_C_mul (left_ne_zero_of_mul hU)] at he
  obtain ⟨_,hwL,hm⟩ := amber_normal N hσ.1 ha hqd hB hL hfq.ne_zero ht
  refine ⟨F,G,rfl,?_⟩
  rw [hL]
  exact opal_total hqd he hfq he₂ he₃ he₄ hU hw hH hwL hdq hi' hμ hc hm hu

end
end
section
open Finset
open scoped Classical
variable {α ι : Type} {I : Finset α} {Γ : Finset ι}
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
theorem opal_gather (I:Finset α) (good:α→Prop) (hit:ι→α→Prop)
    (m:ℕ) (h : ∀i∈I,good i → (Γ.filter fun z=>¬hit z i).card ≤ m)
    (hh : ∀z∈Γ,178305 ≤ (I.filter (hit z)).card) :
    ∃ Δ:Finset ι, Δ⊆Γ ∧ Γ.card≤Δ.card+12*m ∧
      ∀z∈Δ,418*178305+330*(I.filter good).card ≤
        ∑i∈I.filter (hit z), (if good i then 778 else 418 : ℕ) := by
  obtain ⟨Δ,hs,hc,hg⟩ := count_fraction (Γ:=Γ) (I.filter good) hit m
    (fun i hi=>h i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  refine ⟨Δ,hs,hc,fun z hz=>?_⟩
  have hu := hg z hz
  have hv := hh z (hs hz)
  have h₁ : ((I.filter good).filter (hit z))=((I.filter (hit z)).filter good) := by
    ext i; simp [and_comm,and_left_comm,and_assoc]
  rw [h₁] at hu
  have h₂ (i:α) : (if good i then 778 else 418 : ℕ)=418+360*(if good i then 1 else 0) := by
    split <;>decide
  simp only [h₂,sum_add_distrib,←mul_sum,sum_boole,sum_const,nsmul_eq_mul,Nat.cast_id]
  change 418*178305+330*(I.filter good).card ≤ (I.filter (hit z)).card*418+360*((I.filter (hit z)).filter good).card
  omega

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
private def rate (j:Bool) := if j then 772095442872 else 1213292838800
private def tip (j:Bool) := if j then 27728181435212 else 23867704220828

private theorem fee_opal (u:ℕ) (hu:u≤6) (good:Prop) [Decidable good]
    (hg : good → 4≤u ∧ u≤5) (j:Bool) :
    fee 6 790 242 11060 (if good then 778 else 418) u ≤
      rate j*Tensor.opalPrice j u (decide good)+tip j+218118308647*330*(if good then 1 else 0) := by
  by_cases h : good
  · obtain ⟨h₀,h₁⟩ := hg h
    simp only [if_pos h,decide_eq_true h]
    cases j <;> interval_cases u <;> decide +kernel
  simp only [if_neg h,decide_eq_false h]
  cases j <;> interval_cases u <;> decide +kernel

theorem window_opal {H:ℕ} {j:Bool} (hi:I.card≤262144)
    (hμ:∀i∈I,μ i≤6) (hh:6*132162≤H)
    (good:κ→Prop) (hg:∀i∈I,good i → 4≤μ i ∧ μ i≤5)
    (h:Window I μ (fun i=>if good i then 778 else 418) H 6 790 242 11060
      (418*178305+330*(I.filter good).card))
    (hr:Tensor.opalBill j I μ good H 132162) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => fee_opal (μ i) (hμ i hi) _ (hg i hi) j)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_boole,sum_const,smul_eq_mul,Nat.cast_id] at hv
  change (∑ i∈I,fee 6 790 242 11060 (if good i then 778 else 418) (μ i)) ≤
    rate j*(∑i∈I,Tensor.opalPrice j (μ i) (decide (good i))) + I.card*tip j+
    218118308647*330*(I.filter good).card at hv
  norm_num [Window,weight,size] at h
  cases j <;> simp only [rate,tip,Tensor.opalBill,Bool.false_eq_true,if_false,if_true] at hv hr <;> omega

end Aster71.Plane.Cramer.Lens
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 25000
theorem Firm.no_opal (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=4) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {E : (Frozen k)[X][X]} {σ:Frozen k→+*Frozen k}
    (hσ:Tensor.Forward σ)
    (hE : Tensor.swing σ U (polar k A)=fixedPlane k P₀*E) (heE:E.natDegree=2) : False := by
  have hk := (h.low_tail (e:=4) hd Dp Dp hp hf hB).1
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  have he : degreeOf 1 B+2≤6 := by rw [←polar_natDegree,hB,natDegree_C_mul hU',hp]
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) he h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  have hh' : 6*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  obtain ⟨F,G,rfl,j,hfee⟩ := Tensor.protected_opal 132162 hp hf ha hB hk hU' hh'
    (polar_weights A B 132162).2 h.sites hcap hσ hE heE (fun i _ => (hμ i).1)
  let good (i:κ) := Tensor.NeedleSite (fixedPlane k P₀) (Tensor.swing σ G (polar k A))
    (F.map (Aster71.Plane.Cramer.incl k)*G) (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)
  have hg : ∀i∈I,good i → 4≤μ i ∧ μ i≤5 := by
    rintro i _ ⟨w,hl,hr,he,_⟩
    omega
  have hh : ∀i∈I,good i →
      (Γ.filter fun z=>(g z).eval (site i) ≠ value i).card ≤ 2*(2*194310)^2*851 := by
    intro i _ hx
    exact h.miss_swing (by omega) (by omega) hB hU' hσ (hμ i).1 hx
  obtain ⟨Δ,hs,hc,ht⟩ := Tensor.opal_gather I good (fun z i=>(g z).eval (site i)=value i)
    (2*(2*194310)^2*851) hh h.hits
  have hw := h.lens_window hd he hμ Δ hs 790 242 11060 (418*178305+330*(I.filter good).card)
    (fun i => if good i then 778 else 418) Dp Dp Dp Dp Dp
    (by have := h.large; omega) (fun i hi => (hcap i hi).trans (by split <;> decide)) ht
  exact Lens.window_opal h.size hcap hh' good hg hw hfee

end
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.no_rail (h : Firm Γ g S T I site value A B)
    {l:ℕ} {R E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
    (hd:e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl:4≤e) (hu:e≤5)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hr:R.natDegree=l) (hll:l≤1) (hfr:R.IsPrimitive)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE:Tensor.swing σ U (polar k A)=fixedPlane k P₀*R*E)
    (hD:Tensor.swing τ U (polar k A)=fixedPlane k P₀*R*D)
    (he:E.natDegree=1) (hd':D.natDegree≤1) (hne:resultant E D 1 1≠0) : False := by
  have hk := (h.low_tail hd hl hu hp hf hB).1
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hU := C_ne_zero.mp (left_ne_zero_of_mul hn)
  have hb : degreeOf 1 B+2≤e+2 := by rw [←polar_natDegree,hB,natDegree_C_mul hU,hp]
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) hb h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤e+2 := by rw [polar_natDegree];omega
  have hH := (resultant_altitude h.live hd 132162).2
  obtain ⟨s,hs,hx⟩ := Tensor.rail_main 132162 hl hu hp hr hll hfr ha hB hk (polar_prime h.reduced) hU hH
    (polar_weights A B 132162).2 h.sites hcap hσ hτ hE hD he hd' hne (fun i _ => (hμ i).1)
  interval_cases e
  · apply Lens.rail_price4 hll hs _ h.size hH hcap hx
    exact h.lens_window hd hb hμ Γ (by rfl) _ _ _ _ _ Dp Dp
      Dp Dp Dp (lt_of_lt_of_le Dp h.large)
      (fun i hi => (hcap i hi).trans Dp) (fun z hz => by
        rw [sum_const,smul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_right _ (h.hits z hz))
  apply Lens.rail_price5 hll hs _ h.size hH hcap hx
  exact h.lens_window hd hb hμ Γ (by rfl) _ _ _ _ _ Dp Dp
    Dp Dp Dp (lt_of_lt_of_le Dp h.large)
    (fun i hi => (hcap i hi).trans Dp) (fun z hz => by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (h.hits z hz))

end
section
open Euler.Simple Cubic.Grid.Generic
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
def ThreeLimit (k:Type) [Field k] : Prop :=
  ∀ {α:Type} {Γ:Finset k} {g:k→k[X]} {S T:k→k} {I:Finset α} {site value:α→k} {A B:Form k}
    {P₀:k[X][X]} {U:(Frozen k)[X]}, Firm Γ g S T I site value A B → Coal.Seal A B →
    6=max (degreeOf 1 A) (degreeOf 1 B+1) → (fixedPlane k P₀).natDegree=4 →
    (fixedPlane k P₀).IsPrimitive → polar k B=C U*fixedPlane k P₀ →
    overlap (fixedPlane k P₀) (angular k A B 4)=3 → False

theorem Cross.Flat.flipped (h:Cross.Flat B) : Cross.Flat (flip23 B) := by
  have hp (s t:k):Flux.plane s t (flip23 B)=Flux.plane t s B:=by
    suffices h:(Flux.plane s t).comp flip23=Flux.plane t s from DFunLike.congr_fun h B
    apply MvPolynomial.ringHom_ext
    · intro a;simp [flip_const,Flux.plane]
    intro i
    rw [RingHom.comp_apply,flip_var]
    fin_cases i <;>simp [Flux.plane,switchIndex,Equiv.swap_apply_def]
  have he (i:ℕ) (r:Fin 4) : Flux.panel (flip23 B) i r=Flux.panel B i (Equiv.swap 1 2 r):=by
    fin_cases r <;>simp [Flux.panel,hp,Equiv.swap_apply_def] <;>ring
  intro i j r s
  unfold Flux.blade
  rw [he,he,he,he]
  exact h i j _ _

private theorem crown_full {K:Type} [Field K] {P «Z»:(Polynomial K)[X]}
    (hf:P.IsPrimitive) (hg:overlap P «Z»=P.natDegree) : P∣«Z»:=full_common hf.ne_zero hf hg

theorem Firm.crown_side (h:Firm Γ g S T I site value A B)
    (ht:ThreeLimit k) (hs:Coal.Seal A B) (hflat:Cross.Flat B)
    (hd:e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl:4≤e) (hu:e≤5)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) :
    fixedPlane k P₀∣angular k A B e ∧ (e=4 → (angular k A B e).coeff 6=0) := by
  have hv:fixedPlane k P₀∣angular k A B e:=by
    have ho:=(h.low_tail hd hl hu hp hf hB).2
    let q:=overlap (fixedPlane k P₀) (angular k A B e)
    have hq:q≤e:=(overlap_le hf.ne_zero).trans hp.le
    change 3≤q at ho
    apply crown_full hf
    change q=_
    rcases (by omega:e=4 ∨ e=5) with rfl|rfl
    · have h₃:q≠3:=fun hh=>ht h hs hd hp hf hB hh
      omega
    have h₃:q≠3:=fun hh=>h.no_third hd hflat hp hf hB hh
    have h₄:q≠4:=fun hh=>h.no_quartet hs hd hflat hp hf hB hh
    omega
  refine ⟨hv,?_⟩
  rintro rfl
  obtain ⟨σ,hσ,hm⟩:=nudge_lift k
  have hs₀:angular k A B 4=C ((fixedPlane k P₀).coeff 4)*Tensor.swing σ U (polar k A):=
    Tensor.panel_map hσ hB (hm A) (hm B) 4
  have hc:(fixedPlane k P₀).coeff 4≠0:=by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  rw [hs₀] at hv ⊢
  obtain ⟨E,hE⟩:=(Tensor.prim_relConst hf hc).dvd_of_dvd_mul_left hv
  rw [coeff_C_mul,hE]
  suffices hh:(fixedPlane k P₀*E).natDegree<6 by rw [coeff_eq_zero_of_natDegree_lt hh,mul_zero]
  by_cases hz:E=0
  · simp [hz]
  have ha:(polar k A).natDegree≤6:=by rw [polar_natDegree];omega
  have hh:(Tensor.swing σ U (polar k A)).natDegree≤6:=
    (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
      ((natDegree_C_mul_le ..).trans ha))
  rw [hE,natDegree_mul hf.ne_zero hz,hp] at hh
  rw [natDegree_mul hf.ne_zero hz,hp]
  exact lt_of_not_ge (fun hn=>h.no_opal hd hp hf hB ⟨hσ,hm⟩ hE (by omega))

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset
open QuadTaylor.Singular.Fine.Arrow QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
variable {k : Type} [Field k] {A B : MvPolynomial (Fin 4) k} {e:ℕ}
    {Q : (Frozen k)[X][X]} {U:(Frozen k)[X]} {P₀:k[X][X]}
    {σ τ: Frozen k→+*Frozen k}
set_option maxHeartbeats 2700000
set_option maxRecDepth 22500
def Sailed (P Q : (Frozen k)[X][X]) (e:ℕ) : Prop := P∣Q ∧ (e=4 → Q.coeff 6=0)

theorem Sailed.scale {K:(Frozen k)[X][X]} (h:Sailed K Q e) (g:(Frozen k)[X]) :
    Sailed K (C g*Q) e := by
  refine ⟨h.1.trans (dvd_mul_left Q (C g)),fun hx=>?_⟩
  rw [coeff_C_mul,h.2 hx,mul_zero]

theorem Sailed.unscale {K:(Frozen k)[X][X]} {g:(Frozen k)[X]} (h:Sailed K (C g*Q) e)
    (hf:K.IsPrimitive) (hg:g≠0) : Sailed K Q e := by
  refine ⟨(prim_relConst hf hg).dvd_of_dvd_mul_left h.1,fun hx=>?_⟩
  have hh:=h.2 hx
  rw [coeff_C_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hg

theorem Sailed.add {K R:(Frozen k)[X][X]} (h:Sailed K Q e) (h':Sailed K R e) :
    Sailed K (Q+R) e := by
  refine ⟨dvd_add h.1 h'.1,fun hx=>?_⟩
  rw [coeff_add,h.2 hx,h'.2 hx,zero_add]

theorem Sailed.round
    (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hu:U≠0)
    (hf:(fixedPlane k P₀).IsPrimitive)
    (hs:Sailed (fixedPlane k P₀) (swing σ U Q) e)
    (ht:Sailed (fixedPlane k P₀) (swing τ U Q) e) :
    Sailed (fixedPlane k P₀) (swing (τ.comp σ) U Q) e := by
  refine ⟨swing_join_dvd hτ hu hf hs.1 ht.1,fun h=>?_⟩
  have hx:=congrArg (fun «Z»:(Frozen k)[X][X]=>«Z».coeff 6) (swing_join σ τ U Q)
  simp only [coeff_C_mul,coeff_add,coeff_map,hs.2 h,ht.2 h,map_zero,mul_zero,zero_add] at hx
  exact (mul_eq_zero.mp hx).resolve_left (Polynomial.map_ne_zero hu)

theorem sail_span
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hu:U≠0)
    (hs:Sailed (fixedPlane k P₀) (angular k A B e) e)
    (ht:Sailed (fixedPlane k P₀) (angularT k A B e) e)
    (a b:Frozen k) :
    Sailed (fixedPlane k P₀) (panel e (polar k A) (polar k B)
      (spanQuad a b (polar k A) (polar k (nudge k A)) (polar k (nudgeT k A)) (polar k (nudgeT k (nudge k A))))
      (spanQuad a b (polar k B) (polar k (nudge k B)) (polar k (nudgeT k B)) (polar k (nudgeT k (nudge k B))))) e := by
  obtain ⟨ρ,hρ,hm⟩:=nudge_lift k
  obtain ⟨τ,hτ,ho⟩:=nudgeT_lift k
  have hp₀:(fixedPlane k P₀).coeff e≠0:=by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have h₀ : angular k A B e=C ((fixedPlane k P₀).coeff e)*swing ρ U (polar k A) :=
    panel_map hρ hB (hm A) (hm B) e
  have h₁ : angularT k A B e=C ((fixedPlane k P₀).coeff e)*swing τ U (polar k A) :=
    panel_map hτ hB (ho A) (ho B) e
  have hmove (P:MvPolynomial (Fin 4) k) :
      (polar k P).map (mapRingHom (τ.comp ρ))=polar k (nudgeT k (nudge k P)) := by
    rw [←mapRingHom_comp,←Polynomial.map_map,hm,ho]
  have h₂:Sailed (fixedPlane k P₀) (panel e (polar k A) (polar k B)
      (polar k (nudgeT k (nudge k A))) (polar k (nudgeT k (nudge k B)))) e:=by
    rw [panel_map (fun x=>by simp only [RingHom.comp_apply,hρ,hτ]) hB (hmove A) (hmove B)]
    rw [h₀] at hs
    rw [h₁] at ht
    exact (Sailed.round hτ hu hf (hs.unscale hf hp₀) (ht.unscale hf hp₀)).scale _
  have hz:Sailed (fixedPlane k P₀) (panel e (polar k A) (polar k B) (polar k A) (polar k B)) e:=by
    rw [panel,sub_self]
    exact ⟨dvd_zero _,fun _=>coeff_zero _⟩
  rw [panel_span,spanQuad]
  exact (((hz.scale _).add (hs.scale _)).add (ht.scale _)).add (h₂.scale _)

theorem sail_all
    (hA:MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hu:U≠0)
    (hs:Sailed (fixedPlane k P₀) (angular k A B e) e)
    (ht:Sailed (fixedPlane k P₀) (angularT k A B e) e)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) :
    Sailed (fixedPlane k P₀) (swing σ U (polar k A)) e := by
  have hp₀:(fixedPlane k P₀).coeff e≠0:=by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  refine Sailed.unscale (g:=(fixedPlane k P₀).coeff e) ?_ hf hp₀
  rw [←panel_pull hσ hB,branch_shift hσ hA,branch_shift hσ hb]
  exact sail_span hp hf hB hu hs ht _ _

end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
open Cubic.Grid.Generic
variable {E D:(Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.rim_break (h:Firm Γ g S T I site value A B)
    {m:ℕ}
    (hd:e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl:4≤e) (hu:e≤5)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hfp:L.IsPrimitive) (hlo:1≤ m) (hll:L.natDegree+m≤e-3)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE:Tensor.swing σ U (polar k A)=fixedPlane k P₀*L*E)
    (hD:Tensor.swing τ U (polar k A)=fixedPlane k P₀*L*D)
    (he:E.natDegree=m) (hde:D.natDegree≤ m) (hne:resultant E D m m≠0) : False := by
  by_cases hm:m=1
  · subst hm
    exact h.no_rail hd hl hu hp hf hB rfl (by omega) hfp hσ hτ hE hD he hde hne
  have h₀:L.natDegree=0:=by omega
  have he₀:e=5:=by omega
  have hm₀:m=2:=by omega
  subst he₀ hm₀
  have hr:=Tensor.swell_untrim hfp h₀ hne
  rw [mul_assoc] at hE hD
  exact h.no_surf (q:=5) (R:=1) hd hp hf hB Dp Dp (mul_one _).symm hp
    hσ hτ hE hD (by rw [natDegree_mul hfp.ne_zero (ne_zero_of_natDegree_gt
      (by omega:0<E.natDegree)),h₀,he]) hr

theorem Firm.rim_narrow (h:Firm Γ g S T I site value A B)
    (hd:e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl:4≤e) (hu:e≤5)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hE:Tensor.swing σ U (polar k A)=fixedPlane k P₀*E)
    (hz:e=4 → (Tensor.swing σ U (polar k A)).coeff 6=0) : E.natDegree≤e-3:=by
  by_cases hn:E=0
  · simp [hn]
  have ha:(polar k A).natDegree≤e+2:=by rw [polar_natDegree];omega
  have hh:(Tensor.swing σ U (polar k A)).natDegree≤e+2:=
    (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
      ((natDegree_C_mul_le ..).trans ha))
  rw [hE,natDegree_mul hf.ne_zero hn,hp] at hh
  by_contra! h₀
  have h₁: (fixedPlane k P₀*E).natDegree=6:=by rw [natDegree_mul hf.ne_zero hn,hp];omega
  have hz₀:=hz (by omega)
  rw [hE,←h₁,←leadingCoeff] at hz₀
  exact leadingCoeff_ne_zero.mpr (mul_ne_zero hf.ne_zero hn) hz₀

theorem Firm.rim_pencil (h:Firm Γ g S T I site value A B)
    (hd:e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl:4≤e) (hu:e≤5)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hs:Tensor.Sailed (fixedPlane k P₀) (angular k A B e) e)
    (ht:Tensor.Sailed (fixedPlane k P₀) (angularT k A B e) e)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE:Tensor.swing σ U (polar k A)=fixedPlane k P₀*E) (hen:E≠0) :
    Tensor.UniformAxis (fixedPlane k P₀*E) U A := by
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hU := C_ne_zero.mp (left_ne_zero_of_mul hn)
  intro τ hτ
  have hv:=Tensor.sail_all h.num.2 h.den.2 hp hf hB hU hs ht hτ
  obtain ⟨D,hD⟩:=hv.1
  have hc:=h.rim_narrow hd hl hu hp hf hE (Tensor.sail_all h.num.2 h.den.2 hp hf hB hU hs ht hσ).2
  have hw:=h.rim_narrow hd hl hu hp hf hD hv.2
  by_cases hz:Tensor.InPencil E D
  · obtain ⟨a,ha,b,hx⟩:=hz
    exact ⟨a,ha,b,by rw [hD,mul_left_comm,hx,mul_left_comm]⟩
  obtain ⟨L,V,W,m,hL,h₀,h₁,hlo,hhi,hx⟩:=Tensor.swell_cut hen hz hc hw
  rw [h₀,←mul_assoc] at hE
  rw [h₁,←mul_assoc] at hD
  exfalso
  rcases hx with ⟨he,hde,hne⟩|⟨he,hde,hne⟩
  · exact h.rim_break hd hl hu hp hf hB hL hlo hhi hσ hτ hE hD he hde hne
  exact h.rim_break hd hl hu hp hf hB hL hlo hhi hτ hσ hD hE he hde hne

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Koala29.Contact.Syl
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}

def quayIdx (d q l:ℕ):=d-6+l+2*(q-1)
def quayT (d q l:ℕ):=[2,7,5,5].getD (quayIdx d q l) 0
def quayA (d q l:ℕ):=[0,0,0,2].getD (quayIdx d q l) 0
def quayB (d q l:ℕ):=[1,2,1,2].getD (quayIdx d q l) 0
def quayC (d q l:ℕ):=[2,3,1,1].getD (quayIdx d q l) 0
def quayD (d q l:ℕ):=[5,7,1,5].getD (quayIdx d q l) 0
def quayMax (d q l:ℕ):=[25,59,24,35].getD (quayIdx d q l) 0
def quayCap (d q l:ℕ):=[12,17,7,12].getD (quayIdx d q l) 0
def quayFee (d q l u:ℕ):= (match quayIdx d q l with
  | 0=>[0,0,2,6,11,18,25]
  | 1=>[0,0,4,11,18,29,44,59]
  | 2=>[0,0,1,3,7,12,17,24]
  | 3=>[0,0,1,4,9,18,25,35]
  | _=>[]).getD u 0

def quayPole (q u w:ℕ):=w*(u+1)-q

private theorem quay_tab {d:ℕ} (hd:6≤d) (hu:d≤7) (hq:1≤q) (hl:q+l≤d-5)
    (s r b:Bool) :
    ∀u:Fin (d+1),∀w:Fin (q+1),∀p:Fin (d-2-q+1),
    cordV s w≤q → (s=false → 1≤w.val) →
    cordV r p≤d-2-q → (r=false → 1≤p.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → r=true → b=true → u.val≤w.val+p.val) →
    let t:=if b then 0 else max 1 (u.val-1-w.val-p.val)
    quayFee d q l u≤quayA d q l*floorDisc q w (cordV s w)+
      quayB d q l*floorDisc (d-2-q) p (cordV r p)+
      quayC d q l*quayPole q u w+quayD d q l*(u.val-(w.val+p.val+w.val)-l)+
      quayT d q l*t := by
  rcases (by omega:(d=6 ∧ q=1 ∧ l=0) ∨ (d=7 ∧ q=1 ∧ l=0) ∨
      (d=7 ∧ q=1 ∧ l=1) ∨ (d=7 ∧ q=2 ∧ l=0)) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    cases s <;> cases r <;> cases b <;> decide +kernel

theorem quay_bound {r:Bool} {d:ℕ} (hd:6≤d) (hd':d≤7) (hq:1≤q) (hl:q+l≤d-5)
    (hu:u≤d) (hw:w≤q) (hp:p≤d-2-q)
    (hk:cordV s w≤q) (hs:s=false → 1≤w)
    (hk':cordV r p≤d-2-q) (hr:r=false → 1≤p)
    (ht:u-1≤t+(w+p)) (hv:s=true → r=true → t=0 → u≤w+p) :
    quayFee d q l u≤quayA d q l*floorDisc q w (cordV s w)+
      quayB d q l*floorDisc (d-2-q) p (cordV r p)+
      quayC d q l*quayPole q u w+quayD d q l*(u-(w+p+w)-l)+
      quayT d q l*t := by
  have h (b:Bool):=quay_tab hd hd' hq hl s r b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ hk hs hk' hr
  dsimp only at h
  by_cases hz : t=0
  · rw [hz]
    exact h true (fun _ => by omega) (fun a c _ => hv a c hz)
  have h₁ := h false (by simp) (by simp)
  simp only [Bool.false_eq_true,if_false] at h₁
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


variable {d:ℕ}

def quayTest (d q l:ℕ) (Q R A L:(Polynomial K)[X]) :=
  polarDisc q Q ^ quayA d q l * polarDisc (d-2-q) R ^ quayB d q l *
    (resultant Q A q d) ^ quayC d q l * L.leadingCoeff ^ quayD d q l

theorem quay_pole (hd:6≤d) (hq:1≤q) (hl:q≤d-5)
    (hQ:Q.natDegree=q) (hR:R.natDegree=d-2-q)
    (hA:A.natDegree≤d) (hw:ExactAt (moved a b Q) w) (hw':w≤q)
    (hc:0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2)) :
    («X»-C a)^quayPole q u w ∣ resultant Q A q d := by
  have hx:=moved_resultant (R:=Q) a b hA
  rw [hQ] at hx
  rw [←xd_taylor,←hx,quayPole]
  by_cases h₀:w*(u+1)≤q
  · rw [Nat.sub_eq_zero_of_le h₀,pow_zero];exact one_dvd _
  have hu:0<u:=by by_contra! h;rw [show u=0 by omega] at h₀;simp at h₀;omega
  rw [map_mul,moved_cast,map_mul,show C (taylor a U)*(moved a b Q*moved a b R)=
    moved a b Q*(C (taylor a U)*moved a b R) by ring] at hc
  have he:=order_resultant (q:=d) hw' hw.low (hc hu)
  let V:=C (taylor a U)*moved a b R
  have hv:V.natDegree≤d-2-q:=(natDegree_C_mul_le ..).trans (by rw [moved_natDegree,hR])
  have hz:(-(«X»*V)).natDegree+q≤d:=by
    rw [natDegree_neg]
    have h:=natDegree_mul_le (p:=(«X»:(Polynomial K)[X])) (q:=V)
    rw [natDegree_X] at h
    omega
  rw [show C «X»*moved a b A-«X»*(moved a b Q*V)=
      C «X»*moved a b A+moved a b Q*(-(«X»*V)) by ring,
    resultant_add_mul_right _ _ _ _ _ hz (by rw [moved_natDegree,hQ]),
    resultant_C_mul_right,show u-1+2=u+1 by omega,
    show w*(u+1)=q+(w*(u+1)-q) by omega,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at he
  exact he

theorem quay_point (hd:6≤d) (hd':d≤7) (hq:1≤q) (hl:q+l≤d-5) (hu:u≤d)
    (hQ:Q.natDegree=q) (hR:R.natDegree=d-2-q) (hL:L.natDegree=l)
    (hA:A.natDegree≤d) (hf:Q.IsPrimitive) (hr:R.IsPrimitive)
    (he:(q:K)≠0) (he':((d-2-q:ℕ):K)≠0) (hU:U≠0)
    (hB:Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc:0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ:Koala29.Contact.Syl.ordinary (moved a b (Q*R*Q*L)) u) :
    («X»-C a)^(quayFee d q l u-quayT d q l*U.rootMultiplicity a) ∣ quayTest d q l Q R A L := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hf)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩:=cord_exact (e:=q) hw (prim_moved hf a b) (by rw [moved_natDegree,hQ])
  obtain ⟨r,hv,hv',hs',hk₂⟩:=cord_exact (e:=d-2-q) hp (prim_moved hr a b) (by rw [moved_natDegree,hR])
  have hb:=vertical_contact hc
  rw [map_mul,moved_cast,map_mul] at hB hb
  have ht:=exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have hfee:=quay_bound hd hd' hq hl hu hw' hp' hk hk' hv hv'
    (by omega:u-1≤U.rootMultiplicity a+(w+p)) (by
      intro h₁ h₂ ht
      by_contra! hh
      exact ((hs h₁).mul (hs' h₂)).2 (X_dvd_iff.mp (vertical_scalar hU hb ht (w+p) hh)))
  have h₁ : («X»-C a)^(floorDisc q w (cordV s w)) ∣ polarDisc q Q := by
    obtain ⟨m,hx⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:q≠0)
    rw [hx] at hQ he ⊢
    rw [←xd_taylor,←polarDisc_moved a b (e:=m) hQ he]
    exact floor_disc hw.low hk₁
  have h₂ : («X»-C a)^(floorDisc (d-2-q) p (cordV r p)) ∣ polarDisc (d-2-q) R := by
    obtain ⟨m,hx⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:d-2-q≠0)
    rw [hx] at hR he' ⊢
    rw [←xd_taylor,←polarDisc_moved a b (e:=m) hR he']
    exact floor_disc hp.low hk₂
  have h₃:=quay_pole hd hq (by omega) hQ hR hA hw hw' hc
  have h₄:(«X»-C a)^(u-(w+p+w)-l) ∣ L.leadingCoeff:=by
    rw [map_mul,map_mul,map_mul] at hₑ
    have hh:=exact_cut ((hw.mul hp).mul hw) hₑ l
    rw [top_shift hL] at hh
    rw [←xd_taylor]
    exact hh
  have hh:=mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (pow_dvd_pow_of_dvd h₁ (quayA d q l)) (pow_dvd_pow_of_dvd h₂ (quayB d q l)))
    (pow_dvd_pow_of_dvd h₃ (quayC d q l))) (pow_dvd_pow_of_dvd h₄ (quayD d q l))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add,
    mul_comm (floorDisc q ..),mul_comm (floorDisc (d-2-q) ..),mul_comm (quayPole ..),
    mul_comm (u-(w+p+w)-l)] at hh
  exact dvd_trans (pow_dvd_pow _ (by omega)) hh

end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


variable {d v₀ z:ℕ}

def quayHeight (d q l N x y z v₀:ℕ) :=
  quayA d q l*((q-1)*(q*N+2*x))+
  quayB d q l*((d-2-q-1)*((d-2-q)*N+2*y))+
  quayC d q l*(q*(d*N+z)+d*x)+quayD d q l*v₀

theorem quay_total (hd:6≤d) (hd':d≤7) (hq:1≤q) (hl:q+l≤d-5)
    (hQ:Q.natDegree=q) (hR:R.natDegree=d-2-q) (hL:L.natDegree=l)
    (hA:A.natDegree≤d) (hf:Q.IsPrimitive) (hr:R.IsPrimitive)
    (he:(q:K)≠0) (he':((d-2-q:ℕ):K)≠0) (hU:U≠0)
    (hw:weighted Q N (q*N+x)) (hw':weighted R N ((d-2-q)*N+y))
    (ha:weighted A N (d*N+z)) (hv:L.leadingCoeff.natDegree≤v₀)
    (hdisc:polarDisc q Q ^ quayA d q l≠0) (hdR:polarDisc (d-2-q) R≠0)
    (hres:resultant Q A q d≠0) (hnL:L≠0)
    (hi:Set.InjOn site ↑I) (hμ:∀i∈I,μ i≤d)
    (hc:gates I site value μ A (C U*(Q*R)))
    (hm:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*R*Q*L)) (μ i)) :
    (∑i∈I,quayFee d q l (μ i)) ≤ quayHeight d q l N x y z v₀+
      quayT d q l*(∑i∈I,U.rootMultiplicity (site i)) := by
  have h₀:=mul_ne_zero hdisc (pow_ne_zero (quayB d q l) hdR)
  have h₁:=mul_ne_zero h₀ (pow_ne_zero (quayC d q l) hres)
  have h₂:=pow_ne_zero (quayD d q l) (leadingCoeff_ne_zero.mpr hnL)
  have hn:quayTest d q l Q R A L≠0:=mul_ne_zero h₁ h₂
  let s (i:ι):=quayT d q l*U.rootMultiplicity (site i)
  let f (i:ι):=quayFee d q l (μ i)-s i
  have hh:(∑i∈I,f i) ≤ (quayTest d q l Q R A L).natDegree:=
    charge_length hn hi (fun i h=>quay_point hd hd' hq hl (hμ i h) hQ hR hL hA hf hr he he' hU
      (hc i h).2.1 (hc i h).2.2 (hm i h))
  rw [quayTest,natDegree_mul h₁ h₂,natDegree_mul h₀ (pow_ne_zero _ hres),
    natDegree_mul hdisc (pow_ne_zero _ hdR),
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆:(polarDisc q Q).natDegree≤(q-1)*(q*N+2*x):=by
    obtain ⟨m,hx⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:q≠0)
    rw [hx] at hw ⊢
    exact polarDisc_height (e:=m) hw
  have h₇:(polarDisc (d-2-q) R).natDegree≤(d-2-q-1)*((d-2-q)*N+2*y):=by
    obtain ⟨m,hx⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:d-2-q≠0)
    rw [hx] at hw' ⊢
    exact polarDisc_height (e:=m) hw'
  have h₈:=degree_resultant hw ha
  have htot : (∑i∈I,f i) ≤ quayHeight d q l N x y z v₀ :=
    hh.trans (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₆) (Nat.mul_le_mul_left _ h₇))
        (Nat.mul_le_mul_left _ h₈)) (Nat.mul_le_mul_left _ hv))
  have hs : ∑ i∈I,s i = quayT d q l*(∑i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  rw [← hs]
  refine le_trans ?_ (Nat.add_le_add_right htot _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


variable {d:ℕ}

def quayBill (d q l:ℕ) (I:Finset ι) (μ:ι→ℕ) (H N:ℕ) :=
  (∑i∈I,quayFee d q l (μ i))+quayCap d q l*(d*N) ≤ quayMax d q l*N+quayCap d q l*H

private theorem quay_ledger {f c z r v₀ b:ℕ} (hd:6≤d) (hd':d≤7) (hq:1≤q) (hl:q+l≤d-5)
    (h:q*N+x+(d-2-q)*N+y+f+c+N≤d*N+z)
    (hv:q*N+x+((d-2-q)*N+y)+(q*N+x)+(l*N+v₀)≤d*N+z+c)
    (hg:d=6 → c≤z) (hp:r≤f)
    (ht:b≤quayHeight d q l N x y z v₀+quayT d q l*r) :
    b+quayCap d q l*(d*N)≤quayMax d q l*N+quayCap d q l*(d*N+z) := by
  rcases (by omega:(d=6 ∧ q=1 ∧ l=0) ∨ (d=7 ∧ q=1 ∧ l=0) ∨
      (d=7 ∧ q=1 ∧ l=1) ∨ (d=7 ∧ q=2 ∧ l=0)) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    norm_num [quayHeight,quayIdx,quayA,quayB,quayC,quayD,quayT,quayCap,quayMax] at h hv hg ht ⊢ <;> omega

theorem quay_budget (hd:6≤d) (hd':d≤7) (hq:1≤q) (hl:q+l≤d-5)
    (hQ:Q.natDegree=q) (hR:R.natDegree=d-2-q) (hL:L.natDegree=l)
    (hA:A.natDegree≤d) (hf:Q.IsPrimitive) (hr:R.IsPrimitive)
    (he:(q:K)≠0) (he':((d-2-q:ℕ):K)≠0) (hU:F*G≠0)
    (ha:weighted A N H) (hB:weighted (C (F*G)*(Q*R)) N (H-N)) (hH:d*N≤H)
    (hₑ:weighted (Q*R*Q*L) N (H+G.natDegree))
    (hg:d=6 → G.natDegree+d*N≤H)
    (hdisc:polarDisc q Q ^ quayA d q l≠0) (hdR:polarDisc (d-2-q) R≠0)
    (hres:resultant Q A q d≠0) (hnL:L≠0)
    (hi:Set.InjOn site ↑I) (hμ:∀i∈I,μ i≤d)
    (hc:gates I site value μ A (C (F*G)*(Q*R)))
    (hm:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*R*Q*L)) (μ i))
    (hS:∑i∈I,(F*G).rootMultiplicity (site i)≤F.natDegree) :
    quayBill d q l I μ H N := by
  have h₀:=mul_ne_zero hf.ne_zero hr.ne_zero
  have h₁:=crest_weighted_iff.mpr hB
  have h₂:=crest_weighted_iff.mpr hₑ
  rw [crest_mul (C_ne_zero.mpr hU) h₀,crest_mul hf.ne_zero hr.ne_zero] at h₁
  rw [crest_mul (mul_ne_zero h₀ hf.ne_zero) hnL,crest_mul h₀ hf.ne_zero,
    crest_mul hf.ne_zero hr.ne_zero] at h₂
  have h₃:=crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩:=Nat.exists_eq_add_of_le (crest_floor (N:=N) hf.ne_zero)
  obtain ⟨y,hy⟩:=Nat.exists_eq_add_of_le (crest_floor (N:=N) hr.ne_zero)
  obtain ⟨v₀,hv⟩:=Nat.exists_eq_add_of_le (crest_floor (N:=N) hnL)
  obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le hH
  rw [hQ] at hx
  rw [hR] at hy
  rw [hL] at hv
  have hv₀:L.leadingCoeff.natDegree≤v₀:=by
    have hh:=crest_weighted_iff.mp hv.le l (by
      rw [←hL,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hnL)
    rw [←hL,←leadingCoeff] at hh
    omega
  rw [hz] at ha
  have ht:=quay_total hd hd' hq hl hQ hR hL hA hf hr he he' hU (crest_weighted_iff.mp hx.le)
    (crest_weighted_iff.mp hy.le) ha hv₀ hdisc hdR hres hnL hi hμ hc hm
  unfold quayBill
  rw [hz]
  refine quay_ledger (c:=G.natDegree) hd hd' hq hl (by
    have hN:N≤d*N:=Nat.le_mul_of_pos_left _ (by omega)
    omega) (by omega) (fun h=>by have :=hg h;omega) hS ht

end
end
section
open Polynomial Finset
open QuadTaylor.Singular.Fine.Arrow QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
variable {k : Type} [Field k] {A B : MvPolynomial (Fin 4) k} {e:ℕ}
    {Q : (Frozen k)[X][X]} {U:(Frozen k)[X]} {P₀:k[X][X]}
    {σ τ: Frozen k→+*Frozen k}
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 22500
theorem sail_trim {V:(Frozen k)[X]} {W D:k[X]}
    (hu:U≠0) (hv:V≠0) (hw:W.map (Aster71.Plane.Cramer.incl k)≠0)
    (he:U*D.map (Aster71.Plane.Cramer.incl k)=W.map (Aster71.Plane.Cramer.incl k)*V) :
    ∃ (F:k[X]) (G:(Frozen k)[X]), U=F.map (Aster71.Plane.Cramer.incl k)*G ∧
      (∀a:k,G.eval (Aster71.Plane.Cramer.incl k a)≠0) ∧ G.natDegree≤V.natDegree := by
  have hw₀:W≠0:=by intro hh;apply hw;rw [hh,Polynomial.map_zero]
  obtain ⟨J,P,Q,hj,hq,hp⟩:=root_gcd hw₀ D
  rw [hj,Polynomial.map_mul] at hw
  rw [hj,hq,Polynomial.map_mul,Polynomial.map_mul,mul_left_comm, mul_assoc] at he
  have h₀:=mul_left_cancel₀ (left_ne_zero_of_mul hw) he
  have h₁:IsCoprime (P.map (Aster71.Plane.Cramer.incl k)) (Q.map (Aster71.Plane.Cramer.incl k)):=
    IsCoprime.map hp.isCoprime (mapRingHom (Aster71.Plane.Cramer.incl k))
  obtain ⟨G,hG⟩:=h₁.dvd_of_dvd_mul_right (show P.map (Aster71.Plane.Cramer.incl k)∣U*Q.map (Aster71.Plane.Cramer.incl k) from ⟨V,h₀⟩)
  rw [hG] at hu h₀
  rw [mul_assoc] at h₀
  have h₂:=mul_left_cancel₀ (right_ne_zero_of_mul hw) h₀
  obtain ⟨X₀,G',hx,hg⟩:=extract_constants G (right_ne_zero_of_mul hu)
  refine ⟨P*X₀,G',by rw [Polynomial.map_mul,hG,hx,mul_assoc],hg,?_⟩
  exact natDegree_le_of_dvd ((show G'∣G from ⟨_,hx.trans (mul_comm ..)⟩).trans ⟨_,h₂.symm⟩) hv

theorem sail_height
    (hA:MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hp:(fixedPlane k P₀).natDegree=4) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hu:U≠0)
    (hs:Sailed (fixedPlane k P₀) (angular k A B 4) 4)
    (ht:Sailed (fixedPlane k P₀) (angularT k A B 4) 4)
    (ha:(polar k A).coeff 6≠0) :
    ∃ (F:k[X]) (G:(Frozen k)[X]), U=F.map (Aster71.Plane.Cramer.incl k)*G ∧
      (∀a:k,G.eval (Aster71.Plane.Cramer.incl k a)≠0) ∧ G.natDegree≤((polar k A).coeff 6).natDegree := by
  have hp₀:(fixedPlane k P₀).coeff 4≠0:=by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  obtain ⟨s,t,hv⟩:=pane_anchor hb (show (polar k B).coeff 4≠0 by
    rw [hB,coeff_C_mul];exact mul_ne_zero hu hp₀)
  have hh:(panel 4 (polar k A) (polar k B) (panePair A s t) (panePair B s t)).coeff 6=0:=by
    rw [panePair,panePair,pane_shift _ _ hA,pane_shift _ _ hb]
    exact (sail_span hp hf hB hu hs ht _ _).2 rfl
  rw [panel,coeff_sub,coeff_C_mul,coeff_C_mul,hB,coeff_C_mul,mul_assoc] at hh
  unfold panePair fixedPlane at hv hh
  rw [coeff_map] at hv
  rw [coeff_map,coeff_map,coeff_map,←_root_.map_mul] at hh
  exact sail_trim (W:=(pane B s t).coeff 4) (D:=P₀.coeff 4*(pane A s t).coeff 6) hu ha hv
    (sub_eq_zero.mp hh)

end
section
open Koala29.Contact.Syl
variable {d q l:ℕ} {R L:(Frozen k)[X][X]} {F:k[X]} {G:(Frozen k)[X]}
    {ι:Type*} {I:Finset ι} {site value:ι→k} {μ:ι→ℕ}
set_option maxHeartbeats 2700000
set_option maxRecDepth 22500
theorem quay_main [Infinite k] [CharP k 2130706433] (N:ℕ)
    (hd:6≤d) (hd':d≤7) (hq:1≤q) (hl:q+l≤d-5)
    (hp:(fixedPlane k P₀).natDegree=d-2) (hf:(fixedPlane k P₀).IsPrimitive)
    (hsplit:fixedPlane k P₀=Q*R) (hQ:Q.natDegree=q)
    (hL:L.natDegree=l) (hnL:L≠0)
    (hA:(polar k A).natDegree≤d) (hB:polar k B=C (F.map (Aster71.Plane.Cramer.incl k)*G)*fixedPlane k P₀)
    (hk:IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hr:IsRelPrime (polar k A) (polar k B))
    (hU:F.map (Aster71.Plane.Cramer.incl k)*G≠0) (hg:∀a:k,G.eval (Aster71.Plane.Cramer.incl k a)≠0)
    (hG:d=6 → G.natDegree+d*N≤altitude N (law A B))
    (hH:d*N≤altitude N (law A B))
    (hi:Set.InjOn site ↑I) (hμ:∀i∈I,μ i≤d)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE:swing σ (F.map (Aster71.Plane.Cramer.incl k)*G) (polar k A)=fixedPlane k P₀*Q*L)
    (ht:∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i)∣tube (site i) (value i) (law A B)) :
    quayBill d q l I μ (altitude N (law A B)) N := by
  have h₀:Q∣fixedPlane k P₀:=by rw [hsplit];exact dvd_mul_right ..
  have h₁:R∣fixedPlane k P₀:=by rw [hsplit];exact dvd_mul_left R Q
  have hfq:Q.IsPrimitive:=isPrimitive_of_dvd hf h₀
  have hfr:R.IsPrimitive:=isPrimitive_of_dvd hf h₁
  have hR:R.natDegree=d-2-q:=by
    rw [hsplit,natDegree_mul hfq.ne_zero hfr.ne_zero,hQ] at hp
    omega
  have he:(q:Frozen k)≠0:=small_degree (by omega) (by omega)
  have he':((d-2-q:ℕ):Frozen k)≠0:=small_degree (by omega) (by omega)
  have hdisc:polarDisc q Q ^ quayA d q l≠0:=by
    by_cases hz:q=1
    · have hq₀:quayA d q l=0:=by
        rcases (by omega:(d=6 ∧ q=1 ∧ l=0) ∨ (d=7 ∧ q=1 ∧ l=0) ∨
          (d=7 ∧ q=1 ∧ l=1)) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
      rw [hq₀,pow_zero];exact one_ne_zero
    rw [hsplit,mul_comm Q R] at hk
    exact pow_ne_zero _ (simple_axis (by omega) hQ he (relay_simple hk)).2.1
  have hdisc':polarDisc (d-2-q) R≠0:=by
    rw [hsplit] at hk
    exact (simple_axis (by omega) hR he' (relay_simple hk)).2.1
  have hdv:Q∣polar k B:=by rw [hB];exact h₀.trans (dvd_mul_left (fixedPlane k P₀) (C (F.map (Aster71.Plane.Cramer.incl k)*G)))
  have hres:=Koala29.Contact.resultant_ne_of_isRelPrime (by omega:0<Q.natDegree) hA
    (show IsRelPrime Q (polar k A) from fun _ hx hy=>hr hy (hx.trans hdv))
  rw [hQ] at hres
  have hqp:=hf.mul hfq
  obtain ⟨M,hM,hL'⟩:=tile_trim hσ hqp hU hE
  rw [hL'] at hnL hL
  rw [natDegree_C_mul (left_ne_zero_of_mul hU)] at hL
  have hdeg:(fixedPlane k P₀*Q).natDegree=d-2+q:=by
    rw [natDegree_mul hf.ne_zero hfq.ne_zero,hp,hQ]
  obtain ⟨_,hW,hT⟩:=surf_normal N hσ (hA.trans hd') hdeg hB hM hqp.ne_zero ht
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc:gates I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) μ (polar k A) (polar k B):=
    fun i h=>center_contact_pow (ht i h)
  have hs:=scalar_places hU hi (fun i _=>hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hs
  have hw:=polar_weights A B N
  rw [hB,hsplit] at hw hc
  rw [hsplit] at hW hT
  exact quay_budget hd hd' hq hl hQ hR hL hA hfq hfr he he' hU hw.1 hw.2 hH hW hG
    hdisc hdisc' hres (right_ne_zero_of_mul hnL) hi' hμ hc hT hs

end
end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
set_option backward.isDefEq.respectTransparency true
open Finset Tensor
variable {κ : Type} {I : Finset κ} {μ : κ → ℕ} {H q : ℕ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 25000
private theorem quay610_item (u:ℕ) (hu:u≤6) :
    fee 6 1103 339 24124 585 u≤255361267629271+11342377881847*quayFee 6 1 0 u := by
  interval_cases u <;> decide +kernel

private theorem quay610_price (hw:Window I μ (fun _=>585) H 6 1103 339 24124 (585*178305))
    (hi:I.card≤262144) (hl:6*132162≤H) (hm:∀i∈I,μ i≤6) (hb:quayBill 6 1 0 I μ H 132162) : False := by
  change H*149938074752640+10869139535748936612480+150641112313333570500≤11033851004840010937500+
    ∑i∈I,fee 6 1103 339 24124 585 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>quay610_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold quayBill at hb
  norm_num [quayIdx,quayCap,quayMax] at hb
  omega

private theorem quay710_item (u:ℕ) (hu:u≤7) :
    fee 7 520 255 20814 192 u≤40633774998596+320989062130*quayFee 7 1 0 u := by
  interval_cases u <;> decide +kernel

private theorem quay710_price (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:quayBill 7 1 0 I μ H 132162) : False := by
  change H*28722658114800+973685271063542684400+26733855229515648000≤1013804892018627072000+
    ∑i∈I,fee 7 520 255 20814 192 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>quay710_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold quayBill at hb
  norm_num [quayIdx,quayCap,quayMax] at hb
  omega

private theorem quay711_item (u:ℕ) (hu:u≤7) :
    fee 7 520 255 20814 192 u≤38386851563698+962967186389*quayFee 7 1 1 u := by
  interval_cases u <;> decide +kernel

private theorem quay711_price (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:quayBill 7 1 1 I μ H 132162) : False := by
  change H*28722658114800+973685271063542684400+26733855229515648000≤1013804892018627072000+
    ∑i∈I,fee 7 520 255 20814 192 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>quay711_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold quayBill at hb
  norm_num [quayIdx,quayCap,quayMax] at hb
  omega

private theorem quay720_item (u:ℕ) (hu:u≤7) :
    fee 7 520 255 20814 192 u≤39538319316889+608758976617*quayFee 7 2 0 u := by
  interval_cases u <;> decide +kernel

private theorem quay720_price (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:quayBill 7 2 0 I μ H 132162) : False := by
  change H*28722658114800+973685271063542684400+26733855229515648000≤1013804892018627072000+
    ∑i∈I,fee 7 520 255 20814 192 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>quay720_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold quayBill at hb
  norm_num [quayIdx,quayCap,quayMax] at hb
  omega

theorem quay_price {d l:ℕ} (hd:6≤d) (hd':d≤7) (hq:1≤q) (hl:q+l≤d-5)
    (hw₆:d=6→Window I μ (fun _=>585) H d 1103 339 24124 (585*178305))
    (hw₇:d=7→Window I μ (fun _=>192) H d 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hh:d*132162≤H) (hm:∀i∈I,μ i≤d) (hb:quayBill d q l I μ H 132162) : False := by
  rcases (by omega:(d=6 ∧ q=1 ∧ l=0) ∨ (d=7 ∧ q=1 ∧ l=0) ∨
      (d=7 ∧ q=1 ∧ l=1) ∨ (d=7 ∧ q=2 ∧ l=0)) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact quay610_price (hw₆ rfl) hi hh hm hb
  · exact quay710_price (hw₇ rfl) hi hh hm hb
  · exact quay711_price (hw₇ rfl) hi hh hm hb
  · exact quay720_price (hw₇ rfl) hi hh hm hb

end Aster71.Plane.Cramer.Lens
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Koala29.Contact.Syl
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


open scoped Classical
variable {d:ℕ}

theorem sail_parts (hf:Q.IsPrimitive) (hen:E≠0) (hh:E.natDegree≤d) (hr:¬IsRelPrime Q E) :
    ∃ P R L:(Polynomial K)[X], Q=P*R ∧ E=P*L ∧ 1≤P.natDegree ∧ P.natDegree+L.natDegree≤d ∧ L≠0:=by
  obtain ⟨R,hR⟩:=gcd_dvd_left Q E
  obtain ⟨L,hL⟩:=gcd_dvd_right Q E
  have hq:1≤(gcd Q E).natDegree:=by
    by_contra! hn
    have hx:=gcd_dvd_left Q E
    have hc:=eq_C_of_natDegree_eq_zero (by omega:(gcd Q E).natDegree=0)
    rw [hc] at hx
    have hu:IsUnit (gcd Q E):=by rw [hc];exact isUnit_C.mpr (hf _ hx)
    exact hr (fun S h₁ h₂=>isUnit_of_dvd_unit (dvd_gcd h₁ h₂) hu)
  rw [hL] at hen hh
  rw [natDegree_mul (left_ne_zero_of_mul hen) (right_ne_zero_of_mul hen)] at hh
  exact ⟨_,_,_,hR,hL,hq,hh,right_ne_zero_of_mul hen⟩

end
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u w p t:ℕ} {s:Bool} {j : Fin 4}
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
def ivoryTime : Fin 4→ℕ := ![28,12,16,13]
def ivoryDisc : Fin 4→ℕ := ![17,5,10,3]
def ivoryLine : Fin 4→ℕ := ![4,3,3,2]
def ivoryCoef : Fin 4→ℕ := ![8,4,13,6]
def ivoryFixed : Fin 4→ℕ := ![214,83,85,43]
def ivoryLoad : Fin 4→ℕ := ![80,31,32,21]

def ivoryCost (j:Fin 4) (u:ℕ) (good:Bool) :=
  if good then ![214,83,85,25] j
  else (![ [0,0,12,57,91,162,214], [0,0,7,19,37,58,83],
    [0,0,3,29,36,65,85], [0,0,2,7,19,31,43] ] j).getD u 0

def ivoryRate (j:Fin 4) (w v p k:ℕ) : ℕ :=
  ![weaveRate v,slateRate w v,v-w,(v-3)+(if k=3 then p else 0)] j

def ivoryExtra (j:Fin 4) (Q R E D : (Polynomial K)[X]) (G «Z»:(Polynomial K)) : Prop :=
  ![resultant E D 3 3=G^3*«Z»,slateTest Q E D=G^2*«Z»,E=Q*C «Z»,
    «Z»=resultant (hasseDeriv 2 Q) R 1 1*E.leadingCoeff] j

def ivoryGood (j:Fin 4) (Q R E:(Polynomial K)[X]) (U:(Polynomial K)) (a b:K) (u:ℕ) : Prop :=
  if j=3 then u=5 ∧ NeedleSite (Q*R) (Q*E) U a b u else u=6

def ivoryBill {ι:Type} (j:Fin 4) (I:Finset ι) (μ:ι→ℕ) (good:ι→Prop) (H N:ℕ) : Prop :=
  (∑i∈I, ivoryCost j (μ i) (decide (good i)))+ivoryLoad j*(6*N)≤
    ivoryFixed j*N+ivoryLoad j*H

end
end
section
open Finset
open scoped Classical
variable {α ι : Type} {I : Finset α} {Γ : Finset ι}
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
theorem ivory_fraction (J:Finset α) (hit:ι→α→Prop) (m:ℕ)
    (h : ∀i∈J,(Γ.filter fun z=>¬hit z i).card ≤ m) :
    ∃ Δ:Finset ι, Δ⊆Γ ∧ Γ.card≤Δ.card+32*m ∧
      ∀z∈Δ,31*J.card ≤ 32*(J.filter (hit z)).card := by
  let ok z := 31*J.card≤32*(J.filter (hit z)).card
  let Δ := Γ.filter ok
  let B := Γ.filter fun z=>¬ok z
  refine ⟨Δ,filter_subset ..,?_,fun _ hz=>(mem_filter.mp hz).2⟩
  have hp : Δ.card+B.card=Γ.card := card_filter_add_card_filter_not ok
  by_cases hj : J.card=0
  · have hb : B=∅ := by ext z;simp [B,ok,hj]
    rw [hb,card_empty] at hp
    omega
  have ht : B.card*J.card ≤ 32*∑z∈B,(J.filter fun i=>¬hit z i).card := by
    rw [←sum_const_nat (s:=B) (f:=fun _=>J.card) (fun _ _=>rfl),mul_sum]
    apply sum_le_sum
    intro z hz
    have hn := (mem_filter.mp hz).2
    unfold ok at hn
    have he : (J.filter (hit z)).card + (J.filter (fun i=>¬hit z i)).card=J.card :=
      card_filter_add_card_filter_not (hit z)
    omega
  have hv : (∑z∈B,(J.filter fun i=>¬hit z i).card) ≤ m*J.card := by
    have hcount (z:ι) : (J.filter fun i=>¬hit z i).card=∑i∈J,if ¬hit z i then 1 else 0 := by rw [sum_boole,Nat.cast_id]
    simp only [hcount]
    rw [sum_comm,mul_comm m,←sum_const_nat (s:=J) (f:=fun _=>m) (fun _ _=>rfl)]
    apply sum_le_sum
    intro i hi
    rw [sum_boole,Nat.cast_id]
    exact (card_le_card (filter_subset_filter _ (show B⊆Γ from filter_subset ..))).trans (h i hi)
  have hh := ht.trans (Nat.mul_le_mul_left _ hv)
  rw [←mul_assoc] at hh
  have hc := Nat.le_of_mul_le_mul_right hh (Nat.pos_of_ne_zero hj)
  omega

theorem ivory_gather (I:Finset α) (good:α→Prop) (hit:ι→α→Prop)
    (m:ℕ) (h : ∀i∈I,good i → (Γ.filter fun z=>¬hit z i).card ≤ m)
    (hh : ∀z∈Γ,178305 ≤ (I.filter (hit z)).card) :
    ∃ Δ:Finset ι, Δ⊆Γ ∧ Γ.card≤Δ.card+32*m ∧
      ∀z∈Δ,404*178305+372*(I.filter good).card ≤
        ∑i∈I.filter (hit z), (if good i then 788 else 404 : ℕ) := by
  obtain ⟨Δ,hs,hc,hg⟩ := ivory_fraction (Γ:=Γ) (I.filter good) hit m
    (fun i hi=>h i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  refine ⟨Δ,hs,hc,fun z hz=>?_⟩
  have hu := hg z hz
  have hv := hh z (hs hz)
  have h₁ : ((I.filter good).filter (hit z))=((I.filter (hit z)).filter good) := by
    ext i; simp [and_comm,and_left_comm,and_assoc]
  rw [h₁] at hu
  have h₂ (i:α) : (if good i then 788 else 404 : ℕ)=404+384*(if good i then 1 else 0) := by
    split <;>decide
  simp only [h₂,sum_add_distrib,←mul_sum,sum_boole,sum_const,nsmul_eq_mul,Nat.cast_id]
  change 404*178305+372*(I.filter good).card ≤ (I.filter (hit z)).card*404+384*((I.filter (hit z)).filter good).card
  omega

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Aster71.Plane.Cramer.Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
private def ivoryScale : Fin 4→ℕ :=
  ![86207242816,291462582857,214860475982,510059520000]
private def ivoryTip : Fin 4→ℕ :=
  ![21483301035486,18544044565972,21593182996364,19637029251678]

private theorem fee_ivory (u:ℕ) (hu:u≤6) (good:Prop) [Decidable good] (j:Fin 4)
    (hg : good ↔ if j=3 then u=5 ∧ good else u=6) :
    fee 6 790 242 9600 (if good then 788 else 404) u ≤
      ivoryScale j*Tensor.ivoryCost j u (decide good)+ivoryTip j+164670987807*372*(if good then 1 else 0) := by
  by_cases h : good
  · have h₀ := hg.mp h
    simp only [if_pos h,decide_eq_true h]
    by_cases hj:j=3
    · rw [if_pos hj] at h₀
      rw [hj,h₀.1]
      decide +kernel
    rw [if_neg hj] at h₀
    rw [h₀]
    fin_cases j <;> first | decide +kernel | contradiction
  simp only [if_neg h,decide_eq_false h]
  by_cases hj:j=3
  · subst j;interval_cases u <;> decide +kernel
  rw [if_neg hj] at hg
  have h₁ : u≠6 := fun hu=>h (hg.mpr hu)
  have h₂ : u≤5 := by omega
  fin_cases j <;> interval_cases u <;> decide +kernel

theorem window_ivory {H:ℕ} {j:Fin 4} (hi:I.card≤262144)
    (hμ:∀i∈I,μ i≤6) (hh:6*132162≤H)
    (good:κ→Prop) (hg:∀i∈I,good i ↔ if j=3 then μ i=5 ∧ good i else μ i=6)
    (h:Window I μ (fun i=>if good i then 788 else 404) H 6 790 242 9600
      (404*178305+372*(I.filter good).card))
    (hr:Tensor.ivoryBill j I μ good H 132162) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => fee_ivory (μ i) (hμ i hi) _ j (hg i hi))
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_boole,sum_const,smul_eq_mul,Nat.cast_id] at hv
  change (∑ i∈I,fee 6 790 242 9600 (if good i then 788 else 404) (μ i)) ≤
    ivoryScale j*(∑i∈I,Tensor.ivoryCost j (μ i) (decide (good i))) + I.card*ivoryTip j+
    164670987807*372*(I.filter good).card at hv
  norm_num [Window,weight,size] at h
  fin_cases j <;> norm_num [ivoryScale,ivoryTip,Tensor.ivoryBill,Tensor.ivoryFixed,Tensor.ivoryLoad] at hv hr <;> omega

end Aster71.Plane.Cramer.Lens
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
section
set_option synthInstance.maxSize 2048
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u w p t:ℕ} {s:Bool} {j : Fin 4}
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
abbrev ivoryPin (j:Fin 4) (u w p t:ℕ) (s:Bool) :=
  j=3 ∧ u=5 ∧ w=2 ∧ p=1 ∧ t=1 ∧ s=true

abbrev ivoryFlat (j:Fin 4) (w p:ℕ) (s:Bool) :=
  j≠3 → w=2 → p=1 → s=true → False

private theorem ivory_table (j:Fin 4) (s:Bool) :
    ∀u : Fin 7, ∀w : Fin 4, ∀p : Fin 2, ∀t:Fin 7,
    cordV s w≤3 → (s=false → 1≤w.val) →
    u.val-1≤t.val+(w.val+p.val) →
    (s=true → t.val=0 → u.val≤w.val+p.val) →
    ivoryFlat j w p s →
    let a := u.val-w.val
    let b := floorDisc 3 w (cordV s w)*ivoryDisc j+p.val*a*ivoryLine j+
      ivoryRate j w a p (cordV s w)*ivoryCoef j+ivoryTime j*t.val
    if ivoryPin j u w p t s then
      ivoryCost j u true≤b ∧ ivoryCost j u false≤b+6
    else ivoryCost j u false≤b := by
  dsimp only [ivoryPin,ivoryFlat]
  fin_cases j <;> cases s <;> decide +kernel


theorem ivory_bound (hu:u≤6) (hw:w≤3) (hp:p≤1) (hk:cordV s w≤3)
    (hs:s=false→1≤w) (ht:u-1≤t+(w+p)) (hv:s=true→t=0→u≤w+p)
    (hf:ivoryFlat j w p s) (good:Prop) [Decidable good]
    (hg:good → if j=3 then u=5 else u=6) :
    ivoryCost j u (decide good) ≤ floorDisc 3 w (cordV s w)*ivoryDisc j+p*(u-w)*ivoryLine j+
      ivoryRate j w (u-w) p (cordV s w)*ivoryCoef j+ivoryTime j*t+
      (if ivoryPin j u w p t s ∧ ¬good then 6 else 0) := by
  have hh : ivoryCost j u (decide good) ≤ ivoryCost j u false := by
    by_cases h : good
    · rw [decide_eq_true h]
      have he:=hg h
      by_cases hz:j=3
      · rw [if_pos hz] at he
        rw [hz,he]
        decide
      rw [if_neg hz] at he
      rw [he]
      fin_cases j <;> decide
    simp [h]
  have h0 := ivory_table j s ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩
  by_cases h:t≤6
  · have h₁ := h0 ⟨t,by omega⟩ hk hs ht hv hf
    dsimp only at h₁
    by_cases hb : ivoryPin j u w p t s
    · rw [if_pos hb] at h₁
      by_cases hc : good
      · rw [decide_eq_true hc]
        exact h₁.1.trans (Nat.le_add_right ..)
      rw [if_pos (And.intro hb hc),decide_eq_false hc]
      exact h₁.2
    rw [if_neg hb] at h₁
    exact hh.trans (h₁.trans (Nat.le_add_right ..))
  have h₁ := h0 ⟨6,by decide⟩ hk hs (by dsimp;omega) (by simp) hf
  dsimp only at h₁
  rw [if_neg (by simp [ivoryPin])] at h₁
  exact hh.trans (h₁.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans
    (Nat.le_add_right ..)))

end
section
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u w p t:ℕ} {s:Bool} {j : Fin 4}
open scoped Classical
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
section
theorem ivory_flat (hQ : Q.natDegree=3) (hR:R.natDegree=1) (hr:R.IsPrimitive)
    (h:j≠3→¬IsRelPrime R (hasseDeriv 2 Q)) (hq:s=true→Sharp (moved a b Q) w)
    (hp:ExactAt (moved a b R) p) : ivoryFlat j w p s := by
  rintro hj rfl rfl hs
  have hd : R∣hasseDeriv 2 Q := not_not.mp
    (fun h₀=>h hj ((line_prim_irred hR hr).isRelPrime_iff_not_dvd.mpr h₀))
  have hm : Koala29.Contact.Syl.ordinary (moved a b (hasseDeriv 2 Q)) 1 := by
    obtain ⟨L,hL⟩ := hd
    rw [hL,map_mul]
    simpa using ordinary_mul hp.low (ordinary_zero (moved a b L))
  have hh := hm 0
  rw [Nat.sub_zero,pow_one,moved_def,taylor_coeff_zero,←hasseDeriv_map,←taylor_coeff] at hh
  exact (hq hs).top (X_dvd_iff.mp hh)

private theorem ivory_tail (hq:Sharp Q w) :
    ∃ T:(Polynomial K),fiber Q=«X»^w*T ∧ T.eval 0≠0 := by
  obtain ⟨T,hT⟩ := ordinary_fiber hq.low
  have ht := hq.top
  rw [←fiber_coeff,hT,coeff_X_pow_mul',if_pos le_rfl,tsub_self,coeff_zero_eq_eval_zero] at ht
  exact ⟨T,hT,ht⟩

theorem ivory_touch (hQ : Q.natDegree=3) (hR:R.natDegree=1)
    (hE:E.natDegree=3) (hr:R.IsPrimitive)
    (hpin:ivoryPin j u w p (U.rootMultiplicity a) s)
    (hq:s=true→Sharp (moved a b Q) w) (hp:ExactAt (moved a b R) p)
    (hm:Koala29.Contact.Syl.ordinary (moved a b E) (u-w))
    (hbad:¬ivoryGood j Q R E U a b u) :
    («X»-C a)^1∣E.leadingCoeff := by
  obtain ⟨rfl,rfl,rfl,rfl,ht,rfl⟩:=hpin
  have hq' := hq rfl
  obtain ⟨v,hv,hv',hs',_⟩ := cord_exact (e:=1) hp (prim_moved hr a b) (by rw [moved_natDegree,hR])
  have hv₀ : v=true := by cases v <;> simp [cordV] at hv ⊢
  rw [←xd_taylor,pow_one]
  by_contra he
  have hs₀ : Sharp (moved a b E) 3 := by
    refine ⟨hm,?_⟩
    rw [top_shift hE]
    exact mt X_dvd_iff.mpr he
  have hd₀ : Sharp (moved a b (Q*R)) 3 := by
    rw [map_mul]
    exact hq'.mul (hs' hv₀)
  have hx₀ : Sharp (moved a b (Q*E)) 5 := by
    rw [map_mul]
    exact hq'.mul hs₀
  obtain ⟨D,hD,hD₀⟩ := ivory_tail hd₀
  obtain ⟨T,hT,hT₀⟩ := ivory_tail hx₀
  have hd : (fiber (moved a b (Q*E))).natDegree ≤ 6 :=
    natDegree_map_le.trans (by rw [moved_natDegree];exact natDegree_mul_le.trans (by omega))
  rw [hT,natDegree_mul (pow_ne_zero _ X_ne_zero) (fun h=>hT₀ (by rw [h,eval_zero])),
    natDegree_X_pow] at hd
  refine hbad ?_
  rw [ivoryGood,if_pos rfl]
  exact ⟨rfl,3,by decide,by decide,rfl,ht,D,T,hD,hD₀,hT,hT₀,twin_line hT₀ (by omega)⟩

end
section
theorem ivory_extra (hQ : Q.natDegree=3) (hR:R.natDegree=1)
    (hE:E.natDegree=3) (hD:D.natDegree≤3)
    (hr:R.IsPrimitive) (he:((3:ℕ):K)≠0)
    (hw:ExactAt (moved a b Q) w) (hp:ExactAt (moved a b R) p)
    (hp':p≤1) (hs:s=true→Sharp (moved a b Q) w)
    (hk:vertical_order (moved a b Q) (cordV s w))
    (hZ:ivoryExtra j Q R E D G «Z») (hg:G.eval a≠0)
    (hₑ:Koala29.Contact.Syl.ordinary (moved a b Q*moved a b E) u)
    (hₓ:Koala29.Contact.Syl.ordinary (moved a b Q*moved a b D) u) (U:(Polynomial K)) :
    («X»-C a)^(ivoryRate j w (u-w) p (cordV s w) +
      if ivoryPin j u w p (U.rootMultiplicity a) s ∧ ¬ivoryGood j Q R E U a b u then 1 else 0)
      ∣ «Z» := by
  have hA := exact_cut hw hₑ
  have hB := exact_cut hw hₓ
  fin_cases j
  · change resultant E D 3 3=G^3*«Z» at hZ
    rw [if_neg (fun h=> (by decide : (0:Fin 4)≠3) h.1.1),add_zero]
    change («X»-C a)^weaveRate (u-w)∣«Z»
    have hx := weave_result (by rw [moved_natDegree,hE]) hA hB
    have h₀:=moved_resultant (R:=E) a b hD
    rw [hE] at h₀
    rw [h₀,hZ,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero,eval_pow]
    exact pow_ne_zero _ hg
  · change slateTest Q E D=G^2*«Z» at hZ
    rw [if_neg (fun h=> (by decide : (1:Fin 4)≠3) h.1.1),add_zero]
    change («X»-C a)^slateRate w (u-w)∣«Z»
    have hx := slate_order hw.low hA hB
    rw [slate_move hQ.le hE.le hD,hZ,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero,eval_pow]
    exact pow_ne_zero _ hg
  · change E=Q*C «Z» at hZ
    rw [if_neg (fun h=> (by decide : (2:Fin 4)≠3) h.1.1),add_zero]
    change («X»-C a)^(u-w-w)∣«Z»
    rw [hZ,map_mul,moved_cast] at hA
    have hm:=exact_cut hw hA 0
    rw [Nat.sub_zero,coeff_C_zero] at hm
    rw [←xd_taylor]
    exact hm
  · change «Z»=resultant (hasseDeriv 2 Q) R 1 1*E.leadingCoeff at hZ
    have h₀ : («X»-C a)^(if cordV s w=3 then p else 0) ∣ resultant (hasseDeriv 2 Q) R 1 1 := by
      split
      · next hh =>
        have hx:=moved_resultant (R:=hasseDeriv 2 Q) a b hR.le
        rw [center_line (e:=2) hQ he] at hx
        rw [←xd_taylor,←hx]
        rw [hh] at hk
        have hy:=order_resultant (q:=1) (by decide : 1≤1) (center_pass (e:=2) hk) hp.low
        rwa [one_mul] at hy
      simp
    have h₁ : («X»-C a)^(u-w-3)∣E.leadingCoeff := by
      rw [←xd_taylor,←top_shift hE a b]
      exact hA 3
    rw [hZ]
    change («X»-C a)^(u-w-3+(if cordV s w=3 then p else 0)+
      if ivoryPin 3 u w p (U.rootMultiplicity a) s ∧ ¬ivoryGood 3 Q R E U a b u then 1 else 0)∣ _
    by_cases h:ivoryPin 3 u w p (U.rootMultiplicity a) s ∧ ¬ivoryGood 3 Q R E U a b u
    · rw [if_pos h]
      have hv:=ivory_touch hQ hR hE hr h.1 hs hp hA h.2
      rw [show u-w-3=0 by have := h.1.2.1;have := h.1.2.2.1;omega,zero_add,pow_add]
      exact mul_dvd_mul h₀ hv
    rw [if_neg h,add_zero,add_comm,pow_add]
    exact mul_dvd_mul h₀ h₁

end
section
def ivoryTest (j:Fin 4) (Q R L : (Polynomial K)[X]) («Z»:(Polynomial K)) :=
  (polarDisc 3 Q)^ivoryDisc j*(resultant R L 1 3)^ivoryLine j*«Z»^ivoryCoef j

theorem ivory_point (hu : u≤6)
    (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hE : E.natDegree=3) (hD : D.natDegree≤3) (hL:L=E ∨ L=D)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (hU : U≠0)
    (hf:j≠3→¬IsRelPrime R (hasseDeriv 2 Q)) (hZ:ivoryExtra j Q R E D G «Z») (hg : G.eval a≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) (hₓ : Koala29.Contact.Syl.ordinary (moved a b (Q*D)) u) :
    («X»-C a)^(ivoryCost j u (decide (ivoryGood j Q R E U a b u))-ivoryTime j*U.rootMultiplicity a)
      ∣ ivoryTest j Q R L «Z» := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  rw [map_mul,moved_cast,map_mul] at hB
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (cordV s w)) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low hk₁
  rw [map_mul] at hₑ hₓ
  have h₂ : («X»-C a)^(p*(u-w)) ∣ resultant R L 1 3 := by
    have hl:L.natDegree≤3:=by rcases hL with rfl|rfl <;> omega
    have h₀:=moved_resultant (R:=R) a b hl
    rw [hR] at h₀
    rw [←xd_taylor,←h₀]
    apply order_resultant hp' hp.low
    rcases hL with rfl|rfl
    · exact exact_cut hw hₑ
    exact exact_cut hw hₓ

  have h₃ := ivory_extra hQ hR hE hD hr he hw hp hp' hs hk₁ hZ hg hₑ hₓ U
  let good := ivoryGood j Q R E U a b u
  have hg' (h:good) : if j=3 then u=5 else u=6 := by
    unfold good ivoryGood at h
    split
    · next h₀ => rw [if_pos h₀] at h;exact h.1
    · next h₀ => rwa [if_neg h₀] at h
  have hfee := ivory_bound hu hw' hp' hk hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (by
      intro hx ht'
      by_contra! hh
      have hm := hv ⟨hx,ht',by omega⟩
      omega) (ivory_flat hQ hR hr hf hs hp) good hg'
  have h₅ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ (ivoryDisc j))
    (pow_dvd_pow_of_dvd h₂ (ivoryLine j))) (pow_dvd_pow_of_dvd h₃ (ivoryCoef j))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,add_mul (ivoryRate ..)] at h₅
  apply dvd_trans _ h₅
  apply pow_dvd_pow
  unfold good at hfee
  split at hfee
  · next h =>
    rw [if_pos h,one_mul,show ivoryCoef j=6 by rw [h.1.1];rfl]
    rw [show ivoryCoef j=6 by rw [h.1.1];rfl] at hfee
    omega
  · next h =>
    rw [if_neg h,zero_mul]
    omega

end
end
section
variable {ι : Type} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
theorem ivory_total {N x:ℕ}
    (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hE : E.natDegree=3) (hD : D.natDegree≤3) (hL:L=E ∨ L=D)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x))
    (hf:j≠3→¬IsRelPrime R (hasseDeriv 2 Q)) (hZ:ivoryExtra j Q R E D G «Z») (hz:«Z»≠0)
    (hdisc : polarDisc 3 Q≠0) (hl : resultant R L 1 3≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6) (hg:∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hd : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i)) :
    (∑i∈I,ivoryCost j (μ i) (decide (ivoryGood j Q R E U (site i) (value i) (μ i)))) ≤ ivoryDisc j*(2*(3*N+2*x))+ivoryLine j*(resultant R L 1 3).natDegree+
      ivoryCoef j*«Z».natDegree+ivoryTime j*(∑i∈I,U.rootMultiplicity (site i)) := by
  have hn₁ := mul_ne_zero (pow_ne_zero (ivoryDisc j) hdisc) (pow_ne_zero (ivoryLine j) hl)
  have hn : ivoryTest j Q R L «Z»≠0 := mul_ne_zero hn₁ (pow_ne_zero _ hz)
  let s (i:ι):=ivoryTime j*U.rootMultiplicity (site i)
  let f (i:ι):=ivoryCost j (μ i) (decide (ivoryGood j Q R E U (site i) (value i) (μ i)))-s i
  have hh : (∑i∈I,f i) ≤ (ivoryTest j Q R L «Z»).natDegree :=
    charge_length hn hi (fun i h =>
      ivory_point (hμ i h) hQ hR hE hD hL hq hr he hU hf hZ (hg i h)
        (hc i h).2.1 (hc i h).2.2 (hm i h) (hd i h))
  rw [ivoryTest,natDegree_mul hn₁ (pow_ne_zero _ hz),
    natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hl),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have hs : (∑i∈I,ivoryCost j (μ i) (decide (ivoryGood j Q R E U (site i) (value i) (μ i)))) ≤ (∑i∈I,f i)+ivoryTime j*(∑i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold f s;omega

  have hg' := Nat.mul_le_mul_left (ivoryDisc j) h₆
  omega

end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
structure IvoryCase (j:Fin 4) (Q R E D:(Polynomial K)[X]) : Prop where
  res : j=0 → resultant E D 3 3≠0
  norm : j=1 → slateTest Q E D≠0
  sq : j=2 → Q∣E
  line : j=3 → IsRelPrime R (hasseDeriv 2 Q)
  flat : j≠3 → ¬IsRelPrime R (hasseDeriv 2 Q)

theorem IvoryCase.trim {F:(Polynomial K)} (h:IvoryCase j Q R (C F*E) (C F*D))
    (hf:F≠0) (hq:Q.IsPrimitive) : IvoryCase j Q R E D := by
  refine ⟨fun hj=>?_,fun hj=>?_,fun hj=>?_,h.line,h.flat⟩
  · have hh := h.res hj
    rw [resultant_C_mul_left,resultant_C_mul_right] at hh
    exact right_ne_zero_of_mul (right_ne_zero_of_mul hh)
  · have hh:=h.norm hj
    rw [slate_scale] at hh
    exact right_ne_zero_of_mul hh
  exact (prim_relConst hq hf).dvd_of_dvd_mul_left (h.sq hj)

def ivoryRoof (j:Fin 4) (N x y h c m:ℕ) : Prop :=
  ![m+6*x≤9*N+6*h+3*c, m+2*x≤8*N+4*h+2*c,
    m+2*x≤h+c, m≤N+h+y+c] j

theorem ivory_height {N x y z:ℕ} (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hE : E.natDegree=3)
    (he : ((3:ℕ):K)≠0) (hc:IvoryCase j Q R E D)
    (hW:Flux.Wedge E D G)
    (hwQ:weighted Q N (3*N+x)) (hq:Aster71.Plane.Cramer.crest N Q=3*N+x)
    (hwR:weighted R N (1*N+y))
    (hx:x≤z+G.natDegree) (hG:G≠0)
    (hwE:weighted E N (3*N+(z+G.natDegree-x)))
    (hwD:weighted D N (3*N+(z+G.natDegree-x))) :
    ∃ «Z»:(Polynomial K), ivoryExtra j Q R E D G «Z» ∧ «Z»≠0 ∧
      ivoryRoof j N x y z G.natDegree «Z».natDegree := by
  have he₀:=ne_zero_of_natDegree_gt (by omega:0<E.natDegree)
  have hq₀:=ne_zero_of_natDegree_gt (by omega:0<Q.natDegree)
  fin_cases j
  · obtain ⟨V,hV⟩ := hW.result hE.le
    have hn:=hc.res rfl
    rw [hV] at hn
    refine ⟨V,hV,right_ne_zero_of_mul hn,?_⟩
    have hh:=degree_resultant hwE hwD
    rw [hV,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_pow] at hh
    change V.natDegree+6*x≤9*N+6*z+3*G.natDegree
    omega
  · obtain ⟨V,hV⟩ := slate_factor (Q:=Q) hW
    have hn:=hc.norm rfl
    rw [hV] at hn
    refine ⟨V,hV,right_ne_zero_of_mul hn,?_⟩
    have hh:=slate_height hwQ hwE hwD
    rw [hV,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_pow] at hh
    change V.natDegree+2*x≤8*N+4*z+2*G.natDegree
    omega
  · obtain ⟨V,hV⟩ := hc.sq rfl
    rw [hV] at he₀
    have hv:=right_ne_zero_of_mul he₀
    have h₀:=natDegree_mul hq₀ hv
    rw [←hV] at h₀
    have heq := eq_C_of_natDegree_eq_zero (by omega : V.natDegree=0)
    rw [heq] at hV hv
    refine ⟨V.coeff 0,hV,C_ne_zero.mp hv,?_⟩
    have hh:=crest_weighted_iff.mpr hwE
    rw [hV,crest_mul hq₀ hv] at hh
    have := crest_scalar N (C_ne_zero.mp hv)
    change (V.coeff 0).natDegree+2*x≤z+G.natDegree
    omega
  have hL:=center_line (e:=2) hQ he
  have hv:=Koala29.Contact.resultant_ne_of_isRelPrime
    (by omega:0<(hasseDeriv 2 Q).natDegree) hR.le (hc.line rfl).symm
  rw [hL] at hv
  have ht:=leadingCoeff_ne_zero.mpr he₀
  refine ⟨_,rfl,mul_ne_zero hv ht,?_⟩
  have hv' := degree_resultant (center_weight (e:=2) hwQ) hwR
  have hh := hwE E.natDegree (by rw [coeff_natDegree];exact ht)
  rw [coeff_natDegree,hE] at hh
  change (resultant (hasseDeriv 2 Q) R 1 1*E.leadingCoeff).natDegree≤N+z+y+G.natDegree
  rw [natDegree_mul hv ht]
  omega

end
section
variable {ι : Type} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
theorem ivory_budget {F:(Polynomial K)} {N H:ℕ}
    (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hE : weighted (Q*E) N (H+G.natDegree)) (hD : weighted (Q*D) N (H+G.natDegree))
    (hl : E.natDegree=3) (hd : D.natDegree≤3)
    (hne : D≠0) (hW : Flux.Wedge E D G) (hdisc : polarDisc 3 Q≠0)
    (hz:IvoryCase j Q R E D) (hL:L=E ∨ L=D) (hrl:IsRelPrime R L)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6) (hg : ∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree) :
    ivoryBill j I μ (fun i=>ivoryGood j Q R E (F*G) (site i) (value i) (μ i)) H N := by
  have hq₀ := hq.ne_zero
  have he₀ : E≠0 := by exact ne_zero_of_natDegree_gt (by omega : 0<E.natDegree)
  have hd₀:= hne
  have hr₀ := hr.ne_zero
  have hrl' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree)
    (show L.natDegree≤3 by rcases hL with rfl|rfl <;> omega) hrl
  rw [hR] at hrl'
  have h₄' := crest_weighted_iff.mpr hD
  rw [crest_mul hq₀ hd₀] at h₄'
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz'⟩ := Nat.exists_eq_add_of_le hH
  have he₁:=crest_floor (N:=N) he₀
  rw [hl] at he₁
  have hw : weighted E N (3*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have hw' : weighted D N (3*N+(z+G.natDegree-x)) := crest_weighted_iff.mp (by omega)
  have hwL : weighted L N (3*N+(z+G.natDegree-x)) := by rcases hL with rfl|rfl <;> assumption

  obtain ⟨«Z»,hZ,hz₀,hroof⟩ := ivory_height hQ hR hl he hz hW (crest_weighted_iff.mp hx.le)
    hx (crest_weighted_iff.mp hy.le) (by omega : x≤z+G.natDegree) (right_ne_zero_of_mul hU)
    hw hw'
  have ht := ivory_total hQ hR hl hd hL hq hr he hU (crest_weighted_iff.mp hx.le)
    hz.flat hZ hz₀ hdisc hrl' hi hμ hg hc hm hn
  have hh := degree_resultant (crest_weighted_iff.mp hy.le) hwL
  unfold ivoryBill
  fin_cases j <;>
    norm_num [ivoryRoof,ivoryLine,ivoryCoef,ivoryDisc,ivoryTime,ivoryLoad,ivoryFixed] at ht hroof ⊢ <;>
    omega

end
end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_ivory {j:Fin 4} [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=3) (hrd:R.natDegree=1)
    (hf:(fixedPlane k P₀).IsPrimitive)
    (ha : (polar k A).natDegree≤6)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hU : U≠0)
    (hH : 6*N≤ altitude N (law A B))
    (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=Q*E) (hD : swing τ U (polar k A)=Q*D)
    (he:E.natDegree=3) (hne:D≠0)
    (hz:IvoryCase j Q R E D) (hrl:IsRelPrime R E ∨ IsRelPrime R D)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    ∃ (F:k[X]) (G:(Frozen k)[X]) (L:(Frozen k)[X][X]), U=F.map (Aster71.Plane.Cramer.incl k)*G ∧
      swing σ G (polar k A)=Q*L ∧ ivoryBill j I μ
        (fun i=>ivoryGood j Q R L U (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i))
        (altitude N (law A B)) N := by
  have hks : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₃ : ((3:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤3) hqd he₃ hks
  have hfr:R.IsPrimitive := fun g h=> hf _ (h.trans (by rw [hsplit];exact dvd_mul_left ..))
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨L,hL,rfl⟩ := tile_trim hσ hfq hU hE
  obtain ⟨M,hM,rfl⟩ := tile_trim hτ hfq hU hD
  rw [natDegree_C_mul (left_ne_zero_of_mul hU)] at he
  obtain ⟨hl,hW,hM₁⟩ := tile_normal N hσ ha hqd hB hL hfq.ne_zero ht
  obtain ⟨hm,hZ,hM₂⟩ := tile_normal N hτ ha hqd hB hM hfq.ne_zero ht
  have hv : Flux.Wedge (Q*L) (Q*M) G := by
    intro i j
    rw [←hL,←hM,swing,swing]
    simp only [coeff_sub,coeff_C_mul]
    set «Y»:=(polar k A).map (mapRingHom σ)
    set «Z»:=(polar k A).map (mapRingHom τ)
    refine ⟨G*tilePair «Y» «Z» i j-(G.map σ)*tilePair (polar k A) «Z» i j-
      (G.map τ)*tilePair «Y» (polar k A) i j,?_⟩
    unfold tilePair
    ring
  have hex : ∃ J, (J=L ∨ J=M) ∧ IsRelPrime R J := by
    rcases hrl with ha|ha
    · exact ⟨L,Or.inl rfl,fun _ h h' => ha h (dvd_mul_of_dvd_right h' (C (F.map (Aster71.Plane.Cramer.incl k))))⟩
    exact ⟨M,Or.inr rfl,fun _ h h' => ha h (dvd_mul_of_dvd_right h' (C (F.map (Aster71.Plane.Cramer.incl k))))⟩
  obtain ⟨J,hJ,hjr⟩:=hex
  refine ⟨F,G,L,rfl,hL,?_⟩
  exact ivory_budget hqd hrd hfq hfr he₃ hU hw hH hW hZ he hm
    (right_ne_zero_of_mul hne)
    (hv.strip hfq (right_ne_zero_of_mul hU)) hdq (hz.trim (left_ne_zero_of_mul hU) hfq)
    hJ hjr hi' hμ (fun i _=>hg _) hc hM₁ hM₂ hu

end
end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
section
variable {k : Type} [Field k] {A B D N : Form k} {ξ r : k}
    {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
theorem ivory_face (h : Firm Γ g S T I site value A B)
    (hδ : 6=max (degreeOf 1 A) (degreeOf 1 B+1)) (ht : mc («X»-C ξ)^6 ∣ tube ξ r (law A B)) :
    let a := Euler.Simple.pick (drift ξ r A) 0 5
    let b := Euler.Simple.pick (drift ξ r A) 0 6
    let c := Euler.Simple.pick (drift ξ r B) 1 5
    (a≠0 ∨ b≠0) ∧
    (∀j,Euler.Simple.pick (drift ξ r A) 0 j = (if j=5 then a else 0)+(if j=6 then b else 0)) ∧
    ∃ D : Form k, drift ξ r B=mx 0*D ∧ Aster71.Plane.QuadTaylor.Euler.Simple.narrow D ∧ degreeOf 1 D<6 ∧
      ∀j,Euler.Simple.pick D 0 j=(if j=4 then a else 0)+(if j=5 then c else 0) := by
  have hA : degreeOf 1 (drift ξ r A) ≤ 6 :=
    (drift_degree ..).trans (by omega)
  have hB : degreeOf 1 (drift ξ r B) ≤ 5 :=
    (drift_degree ..).trans (by omega)
  obtain ⟨ha,hb,he⟩ := origin_coeffs ht
  have hb₀ (j : ℕ) : Euler.Simple.pick (drift ξ r B) 0 j=0 := by
    by_cases hj : j<6
    · exact hb j hj
    exact pick_above 0 j (by omega)
  obtain ⟨D,hD,hN,hdeg,hp⟩ := Cubic.Fuss.remove_t (narrow_drift ξ r h.den.2) hb₀
  refine ⟨?_,?_,D,hD,hN,(hdeg 1).trans_lt (by omega),?_⟩
  · by_contra! hz
    have ha₀ (j : ℕ) : Euler.Simple.pick (drift ξ r A) 0 j=0 := by
      by_cases hj : j<5
      · exact ha j (by omega)
      by_cases hj' : 6<j
      · exact pick_above 0 j (by omega)
      rcases (by omega : j=5 ∨ j=6) with rfl|rfl
      · exact hz.1
      · exact hz.2
    obtain ⟨E,hE,_⟩ := Cubic.Fuss.remove_t (narrow_drift ξ r h.num.2) ha₀
    exact together h.reduced ⟨E,hE⟩ ⟨D,hD⟩
  · intro j
    by_cases hj : j=5
    · simp [hj]
    by_cases hj' : j=6
    · simp [hj']
    rw [if_neg hj,if_neg hj',zero_add]
    by_cases hl : j<5
    · exact ha j (by omega)
    exact pick_above 0 j (by omega)
  · intro j
    rw [hp]
    by_cases hj : j=4
    · subst j
      simpa using he 4 Dp
    by_cases hj' : j=5
    · simp [hj']
    rw [if_neg hj,if_neg hj',zero_add,zero_add]
    by_cases hl : j<4
    · rw [he j (by omega)]
      exact ha (j+1) (by omega)
    exact pick_above 1 j (by omega)

theorem ivory_face_value (N : Form k) {a b : PairPoly k}
    (hN : ∀j,Euler.Simple.pick N 0 j = (if j=5 then a else 0)+(if j=6 then b else 0))
    (s t : k) (f : k[X]) :
    (applyTo f s t N).coeff 0 =
      f.coeff 0 ^ 5 * (ev ![s,t] a + ev ![s,t] b * f.coeff 0) := by
  let L : Finset (ℕ×ℕ) := insert (0,5) (insert (0,6) (bounds N))
  rw [collect _ _ _ _ (show bounds N ⊆ L from fun _ h => mem_insert_of_mem
        (mem_insert_of_mem h)),finsetSum_coeff]
  let F (u : ℕ×ℕ) := (C (ev ![s,t] (Euler.Simple.pick N u.1 u.2)) * («X»^u.1 * f^u.2)).coeff 0
  change ∑ u∈L,F u=_
  have hs : ({(0,5),(0,6)} : Finset (ℕ×ℕ)) ⊆ L := by simp [L]
  have hr : ∑ u∈L,F u = ∑ u∈({(0,5),(0,6)} : Finset (ℕ×ℕ)),F u := by
    symm
    refine sum_subset hs fun u _ hu => ?_
    unfold F
    rw [coeff_C_mul,coeff_X_pow_mul']
    by_cases hz : u.1=0
    · have ht : u.2≠5 ∧ u.2≠6 := by
        exact ⟨fun h => hu (mem_insert.mpr (.inl (Prod.ext hz h))),
          fun h => hu (mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext hz h))))⟩
      simp [hz,hN,ht.1,ht.2]
    simp [hz]
  rw [hr]
  have hpow (j : ℕ) : (f^j).coeff 0 = f.coeff 0 ^ j := map_pow constantCoeff f j
  simp [F,hN,coeff_C_mul,hpow]
  <;>ring

end
section
variable {k : Type} [Field k] {A B D : Form k} {ξ r : k}
    {α : Type} {Γ Δ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
private def ivory_tags : Fin 2 → Fin 4 := ![2,3]

private theorem inj_ivory_tags : Function.Injective ivory_tags := by
  intro i j
  fin_cases i <;>fin_cases j <;>simp [ivory_tags]

private theorem read_ivory_tags (p : k[X]) (s t : k) (P : PairPoly k) :
    applyTo p s t (MvPolynomial.rename ivory_tags P) = C (ev ![s,t] P) := by
  have he : (applyTo p s t).comp (MvPolynomial.rename (R:=k) ivory_tags).toRingHom =
      C.comp (ev ![s,t]) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [applyTo]
    · fin_cases i <;> simp [ivory_tags,applyTo]
  exact DFunLike.congr_fun he P

theorem ivory_label [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hδ : 6=max (degreeOf 1 A) (degreeOf 1 B+1)) (hΔ : Δ⊆Γ)
    {P : PairPoly k} (hp : P≠0) (hw : ∀i, degreeOf i P≤1)
    (he : ∀z∈Δ, ev ![S z,T z] P=0) : Δ.card ≤ 2*(2*194310)^2*12 := by
  have hJ : MvPolynomial.rename ivory_tags P ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.rename_injective _ inj_ivory_tags)).mpr hp
  have h₁ : degreeOf 1 (MvPolynomial.rename ivory_tags P) ≤ 0 := by
    by_contra! hn
    obtain ⟨j,_,hj⟩ := MvPolynomial.mem_vars_rename _ _
      (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn.ne')
    fin_cases j <;>simp [ivory_tags] at hj
  have h₂ : degreeOf 2 (MvPolynomial.rename ivory_tags P) ≤ 1 :=
    (MvPolynomial.degreeOf_rename_of_injective (p:=P) inj_ivory_tags 0).trans_le (hw 0)
  have h₃ : degreeOf 3 (MvPolynomial.rename ivory_tags P) ≤ 1 :=
    (MvPolynomial.degreeOf_rename_of_injective (p:=P) inj_ivory_tags 1).trans_le (hw 1)
  exact Cubic.Grid.Generic.mixed_transfer h.size
    (fun z hz => le_trans (by decide : 178304≤178305) (h.hits z (hΔ hz))) h.sites
    (h.inj.mono (fun _ hz => hΔ hz)) (fun z hz => h.degrees z (hΔ hz)) S T A B 6
    Dp h.num.2 h.den.2 (by omega) (by omega) (fun z hz => h.equation z (hΔ hz))
    (fun z hz => h.reg z (hΔ hz)) 1 0 _ hJ h₁ h₂ h₃ (fun z hz => by
      rw [read_ivory_tags,he z hz,map_zero])

theorem on_ivory_face (h : Firm Γ g S T I site value A B)
    (hD : drift ξ r B=mx 0*D) {a b : PairPoly k}
    (hN : ∀j,Euler.Simple.pick (drift ξ r A) 0 j = (if j=5 then a else 0)+(if j=6 then b else 0))
    (z : k) (hz : z∈Γ) (hm : (g z).eval ξ ≠ r) :
    ev ![S z,T z] a + ev ![S z,T z] b*((g z).eval ξ-r) = 0 := by
  have hh := ivory_face_value (drift ξ r A) hN (S z) (T z) (taylor ξ (g z)-C r)
  have he := drift_flow h hD z hz
  dsimp only at he
  rw [he,coeff_sub,taylor_coeff_zero,coeff_C_zero,Euler.theta,←mul_assoc,mul_right_comm,
    mul_comm _ «X»,coeff_X_mul_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hm))

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Cramer Euler.Simple Origin
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {A B : Form k}
    {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
theorem Firm.ivory_tame (h : Firm Γ g S T I site value A B)
    (hδ : 6=max (degreeOf 1 A) (degreeOf 1 B+1)) (ξ r : k)
    (hμ : mc («X»-C ξ)^6 ∣ tube ξ r (law A B))
    (ht : Euler.Simple.pick (drift ξ r A) 0 5 = 0 ∨ Euler.Simple.pick (drift ξ r A) 0 6 = 0) :
    (Γ.filter fun z => (g z).eval ξ ≠ r).card ≤ 2*(2*194310)^2*12 := by
  obtain ⟨hne,hN,D,hD,_⟩ := ivory_face h hδ hμ
  have hw := narrow_drift ξ r h.num.2
  rcases ht with h₀|h₀
  · refine ivory_label h hδ (filter_subset ..) (hne.resolve_left (not_not.mpr h₀))
      (pick_bound hw 0 6) ?_
    intro z hz
    obtain ⟨hz',hm⟩ := mem_filter.mp hz
    have e := on_ivory_face h hD hN z hz' hm
    rw [h₀,map_zero,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hm)
  · refine ivory_label h hδ (filter_subset ..) (hne.resolve_right (not_not.mpr h₀))
      (pick_bound hw 0 5) ?_
    intro z hz
    obtain ⟨hz',hm⟩ := mem_filter.mp hz
    have e := on_ivory_face h hD hN z hz' hm
    rwa [h₀,map_zero,zero_mul,add_zero] at e

theorem Firm.tensor_miss6 (h : Firm Γ g S T I site value A B)
    (hδ : 6=max (degreeOf 1 A) (degreeOf 1 B+1)) (ξ r : k)
    (hμ : mc («X»-C ξ)^6 ∣ tube ξ r (law A B))
    (heB:degreeOf 1 B≤4) :
    (Γ.filter fun z => (g z).eval ξ ≠ r).card ≤ 2*(2*194310)^2*572 := by
  obtain ⟨hne,hN,D,hD,hd,hD',hD₀⟩ := ivory_face h hδ hμ
  let a := Euler.Simple.pick (drift ξ r A) 0 5
  let b := Euler.Simple.pick (drift ξ r A) 0 6
  let c := Euler.Simple.pick (drift ξ r B) 1 5
  by_cases hb : b=0
  · exact (h.ivory_tame hδ ξ r hμ (Or.inr hb)).trans Dp
  have ht : ∀j:ℕ,1≤j → j≤132162 → mc ((j:k)+1)*b - mc (j:k)*c ≠ 0 := by
    intro j _ hj
    have hc : c=0 := pick_above 1 5 ((drift_degree ..).trans_lt (by omega))
    rw [hc,mul_zero,sub_zero,←Nat.cast_succ]
    refine mul_ne_zero (MvPolynomial.C_ne_zero.mpr ?_) hb
    intro hz
    have := Nat.le_of_dvd (Nat.succ_pos j) ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
    omega
  let M := Γ.filter (fun z => (g z).eval ξ ≠ r)
  let pos (z : k) := ev ![S z,T z] b ≠ 0
  let Δ := M.filter pos
  let E := M.filter fun z => ¬pos z
  have hm : M⊆Γ := filter_subset ..
  have hΔ : Δ⊆M := filter_subset ..
  have hE : E⊆M := filter_subset ..
  have hn := narrow_drift ξ r h.num.2
  have hw := narrow_drift ξ r h.den.2
  have hex : E.card ≤ 2*(2*194310)^2*12 := by
    refine ivory_label h hδ (Subset.trans hE hm) hb (pick_bound hn 0 6) (fun z hz => ?_)
    exact not_not.mp (mem_filter.mp hz).2
  have hreg (z : k) (hz : z∈Δ) :
      ev ![S z,T z] a + ev ![S z,T z] b * ((g z).eval ξ-r)=0 :=
    on_ivory_face h hD hN z (hm (hΔ hz)) (mem_filter.mp (hΔ hz)).2
  have hab (z : k) (hz : z∈Δ) : ev ![S z,T z] a ≠ 0 ∧ ev ![S z,T z] b ≠ 0 := by
    have hnz : pos z := (mem_filter.mp hz).2
    refine ⟨fun h₀ => ?_,hnz⟩
    have hy := hreg z hz
    rw [h₀,zero_add] at hy
    exact (mul_ne_zero hnz (sub_ne_zero.mpr (mem_filter.mp (hΔ hz)).2)) hy
  have hchart := graph_chart h ξ r (Subset.trans hΔ hm)
  have hrest : Δ.card ≤ 2*(2*194310)^2*(14^2+13*28) := by
    refine hchart.euler_all S T D (drift ξ r A) 6 hd hn hD'
      ((drift_degree ..).trans (by omega)) a b c (pick_bound hn 0 5)
      (pick_bound hn 0 6) (pick_bound hw 1 5) ?_ hab ?_ hD₀ hN ht Dp Dp
    · intro z hz
      rw [coeff_sub,taylor_coeff_zero,coeff_C_zero,eq_div_iff (hab z hz).2]
      linear_combination hreg z hz
    · intro z hz
      rw [drift_flow h hD z (hm (hΔ hz)),sub_self]
      exact dvd_zero _
  have hh : Δ.card + E.card = M.card := card_filter_add_card_filter_not pos
  change M.card ≤ _
  omega

end
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2600000
set_option maxRecDepth 25000
section
theorem Firm.no_ivory (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=4) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k} {j:Fin 4}
    (hs : fixedPlane k P₀=Q*R) (hq:Q.natDegree=3) (hr:R.natDegree=1)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : Tensor.swing σ U (polar k A)=Q*E) (hD : Tensor.swing τ U (polar k A)=Q*D)
    (heE:E.natDegree=3) (hD₀:D≠0) (hz:Tensor.IvoryCase j Q R E D)
    (hrl:IsRelPrime R E ∨ IsRelPrime R D)
    (hj:j=3 → Tensor.Forward σ) : False := by
  have hk := (h.low_tail (e:=4) hd Dp Dp hp hf hB).1
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  have he : degreeOf 1 B+2≤6 := by rw [←polar_natDegree,hB,natDegree_C_mul hU',hp]
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) he h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  have hh' : 6*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  obtain ⟨F,G,L',rfl,hL,hfee⟩ := Tensor.protected_ivory 132162 hs hq hr hf ha hB hk hU' hh'
    (polar_weights A B 132162).2 h.sites hcap hσ hτ hE hD heE hD₀ hz hrl (fun i _ => (hμ i).1)
  let good (i:κ) := Tensor.ivoryGood j Q R L' (F.map (Aster71.Plane.Cramer.incl k)*G)
    (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (μ i)
  have hg : ∀i∈I,good i ↔ if j=3 then μ i=5 ∧ good i else μ i=6 := by
    intro i _
    by_cases hj' : j=3 <;> simp [good, Tensor.ivoryGood, hj']
  have hh : ∀i∈I,good i →
      (Γ.filter fun z=>(g z).eval (site i) ≠ value i).card ≤ 2*(2*194310)^2*851 := by
    intro i _ hx
    unfold good Tensor.ivoryGood at hx
    by_cases hj' : j=3
    · rw [if_pos hj'] at hx
      have hw := hx.2
      rw [←hs,←hL] at hw
      exact h.miss_swing (by omega) (by omega) hB hU' (hj hj') (hμ i).1 hw
    rw [if_neg hj'] at hx
    exact (h.tensor_miss6 hd (site i) (value i) (by rw [←hx];exact (hμ i).1) (by omega)).trans
      Dp
  obtain ⟨Δ,hs,hc,ht⟩ := Tensor.ivory_gather I good (fun z i=>(g z).eval (site i)=value i)
    (2*(2*194310)^2*851) hh h.hits
  have hw := h.lens_window hd he hμ Δ hs 790 242 9600 (404*178305+372*(I.filter good).card)
    (fun i => if good i then 788 else 404) Dp Dp Dp Dp Dp
    (by have := h.large; omega) (fun i hi => (hcap i hi).trans (by split <;> decide)) ht
  exact Lens.window_ivory h.size hcap hh' good hg hw hfee

end
section
theorem Firm.no_flint (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=4) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
    (hs : fixedPlane k P₀=Q*R) (hq:Q.natDegree=3) (hr:R.natDegree=1)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : Tensor.swing σ U (polar k A)=Q*E) (hD : Tensor.swing τ U (polar k A)=Q*D)
    (hne:Tensor.slateTest Q E D=0) (hz:Tensor.flintTest Q E D≠0) : False := by
  have hk := (h.low_tail (e:=4) hd Dp Dp hp hf hB).1
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  have he : degreeOf 1 B+2≤6 := by rw [←polar_natDegree,hB,natDegree_C_mul hU',hp]
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) he h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  have hh' : 6*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  have hfee := Tensor.protected_flint 132162 hs hq hr hf ha hB hk hU' hh'
    (polar_weights A B 132162).1 (polar_prime h.reduced) (polar_weights A B 132162).2
    h.sites hcap hσ hτ hE hD hne hz (fun i _ => (hμ i).1)
  obtain ⟨q₀,_⟩ := h.sieve_data hd hμ
  have hw₀ : Lens.Sieve.Data Γ g S T I site value (law A B) 6 1 132162 μ :=
    ⟨q₀.ne,Lens.law_slope h.num.2 h.den.2 h.live hd he,q₀.velocity,q₀.fst,q₀.snd,
     q₀.lower,q₀.upper,q₀.inj,h.degrees,q₀.zero⟩
  have ht₀ : 178305≤I.card := by
    have := h.large
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hw₁ := Lens.Sieve.River.idle_rich (D:=790) (B:=242) (L:=11920) (n:=418) hw₀
    ⟨by decide,by decide,by decide,by decide,by decide⟩ Dp Dp
    (Lens.Sieve.River.cuts_of_firm h hd _ _ _ Dp) h.hits
    (fun i hi => (hcap i hi).trans Dp) ht₀
  exact Lens.Sieve.River.rich_flint h.size hcap hh' hw₁ hfee

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
open scoped Classical
variable {K : Type} [Field K] {E D R Q A B H : (Polynomial K)[X]} {G U V : (Polynomial K)}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem flint_root (a b:(Polynomial K)) (ha:a≠0) (hq:Q.natDegree=3) (hi:Irreducible Q)
    (h : Q.coeff 0*a^3-Q.coeff 1*a^2*b+Q.coeff 2*a*b^2-Q.coeff 3*b^3=0) : False := by
  let L : (Polynomial K)[X] := C a*«X»+C b
  have hl:L.natDegree=1 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · unfold L
      refine (natDegree_add_le ..).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le ..).trans natDegree_X.le
      rw [natDegree_C];decide
    simp [L,ha]
  have hx : Q=∑ i∈range 4,C (Q.coeff i)*«X»^i :=
    as_sum_range_C_mul_X_pow' Q (by omega)
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one] at hx
  have hd : L ∣ C (a^3)*Q := by
    refine ⟨C (a^2)*(C (Q.coeff 1)+C (Q.coeff 2)*«X»+C (Q.coeff 3)*«X»^2)-
      C (a*b)*(C (Q.coeff 2)+C (Q.coeff 3)*«X»)+C (b^2)*C (Q.coeff 3),?_⟩
    nth_rw 1 [hx]
    unfold L
    have hv := congrArg (C:(Polynomial K)→+*(Polynomial K)[X]) h
    simp only [map_add,map_sub,map_mul,map_pow,map_zero] at hv ⊢
    linear_combination hv
  have hl' := ne_zero_of_natDegree_gt (by omega : 0<L.natDegree)
  have hn : ¬Q∣L := fun h => by have := natDegree_le_of_dvd h hl';omega
  have h₀ := (hi.isRelPrime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right hd
  have h₁ := natDegree_le_of_dvd h₀ (C_ne_zero.mpr (pow_ne_zero 3 ha))
  rw [natDegree_C] at h₁
  omega

theorem flint_zero {a b c d:(Polynomial K)}
    (hq:Q.natDegree=3) (hi:Irreducible Q)
    (hx:b^2-a*c=0) (hy:flint a b c d=0)
    (hz:Q.coeff 0*a-Q.coeff 1*b+Q.coeff 2*c-Q.coeff 3*d=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have hb := sub_eq_zero.mp hx
  have hd:a*d=b*c:=by
    apply sub_eq_zero.mp
    have h : (a*d-b*c)^2=0 := by
      calc
        _ = a*flint a b c d+(b^2-a*c)*c^2 := by unfold flint;ring
        _ = 0 := by rw [hy,hx];ring
    exact eq_zero_of_pow_eq_zero h
  have ha:a=0:=by
    by_contra hn
    apply flint_root a b hn hq hi
    have hm:a^2*d=b^3:=by rw [pow_two,mul_assoc,hd,mul_left_comm,←hb];ring
    calc
      _ = a^2*(Q.coeff 0*a-Q.coeff 1*b+Q.coeff 2*c-Q.coeff 3*d)+
          Q.coeff 2*a*(b^2-a*c)+Q.coeff 3*(a^2*d-b^3) := by ring
      _ = 0 := by rw [hz,hx,hm];ring
  rw [ha,zero_mul] at hb
  have hb' := eq_zero_of_pow_eq_zero hb
  simp only [flint,ha,hb',zero_mul,mul_zero,sub_zero,zero_add] at hy
  have hc:=eq_zero_of_pow_eq_zero hy
  have hq' : Q.coeff 3≠0 := by
    rw [←hq,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hi.ne_zero
  rw [ha,hb',hc,mul_zero,mul_zero,mul_zero,sub_zero,add_zero,zero_sub,neg_eq_zero] at hz
  exact ⟨ha,hb',hc,(mul_eq_zero.mp hz).resolve_left hq'⟩

end
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u w p t:ℕ} {s:Bool} {j : Fin 4}
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
theorem ivory_line (hq:Q.natDegree=3) (hi:Irreducible Q) (he:E.natDegree=3)
    (hd:D.natDegree≤3) (hne:¬Q∣E) (hres:resultant E D 3 3=0)
    (hn:slateTest Q E D=0) (ht:flintTest Q E D=0) : InPencil E D := by
  unfold slateTest at hn
  unfold flintTest at ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := flint_zero hq hi hn ht (by unfold slate tilePair;ring)
  unfold slate tilePair at h₁ h₂ h₃
  have hx : ∀i j:ℕ,slate Q E D i 3 j=0 := by
    intro i j
    by_cases hi:i≤3
    · by_cases hj:j≤3
      · interval_cases i <;> interval_cases j <;> unfold slate tilePair
        all_goals first | ring1 | linear_combination h₁ | linear_combination -h₁ |
          linear_combination h₂ | linear_combination -h₂ |
          linear_combination h₃ | linear_combination -h₃
      simp only [slate,tilePair,coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : E.natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < j)];ring
    simp only [slate,tilePair,coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : E.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < i)];ring
  have hr := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<E.natDegree) hq.le
    (hi.isRelPrime_iff_not_dvd.mpr hne).symm
  rw [he] at hr
  have hu (i:ℕ) : tilePair E D i 3=0 := by
    let a:=tilePair E D i 3
    let b:=tilePair Q D i 3
    let c:=-tilePair Q E i 3
    have hm : C c*D+E*C b=C a*Q := by
      apply Polynomial.ext;intro j
      rw [coeff_add,coeff_C_mul,coeff_mul_C,coeff_C_mul]
      dsimp [a,b,c]
      have hh:=hx i j
      unfold slate tilePair at hh
      unfold tilePair
      linear_combination -hh
    have hr' := resultant_add_mul_right E (C c*D) (C b) 3 3 (by rw [natDegree_C]) he.le
    rw [hm,resultant_C_mul_right,resultant_C_mul_right,hres,mul_zero] at hr'
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hr').resolve_right hr)
  refine ⟨E.coeff 3,?_,D.coeff 3,?_⟩
  · rw [←he,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<E.natDegree))
  apply Polynomial.ext;intro i
  rw [coeff_C_mul,coeff_C_mul]
  have hh:=hu i
  unfold tilePair at hh
  linear_combination -hh

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2600000
set_option maxRecDepth 25000
theorem Firm.ivory_high (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=4) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
    (hs : fixedPlane k P₀=Q*R) (hq:Q.natDegree=3) (hr:R.natDegree=1)
    (hσ:Tensor.Forward σ) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : Tensor.swing σ U (polar k A)=Q*E) (hD : Tensor.swing τ U (polar k A)=Q*D)

    (heE:E.natDegree=3) (hD₀:D≠0) (hrl:IsRelPrime R E ∨ IsRelPrime R D) :
    ¬Q∣E ∧ D.natDegree=3 ∧ Tensor.InPencil E D := by
  have hfee (j:Fin 4) (hz:Tensor.IvoryCase j Q R E D) : False :=
    h.no_ivory hd hp hf hB hs hq hr hσ.1 hτ hE hD heE hD₀ hz hrl (fun _=>hσ)
  have hflat : ¬IsRelPrime R (hasseDeriv 2 Q) := by
    intro hc
    apply hfee 3
    exact ⟨by intro heq;exact absurd heq Dp,by intro heq;exact absurd heq Dp,by intro heq;exact absurd heq Dp,fun _=>hc,fun hn=>False.elim (hn rfl)⟩
  have hres : resultant E D 3 3=0 := by
    by_contra hn
    apply hfee 0
    exact ⟨fun _=>hn,by intro heq;exact absurd heq Dp,by intro heq;exact absurd heq Dp,by intro heq;exact absurd heq Dp,fun _=>hflat⟩
  have hzero : Tensor.slateTest Q E D=0 := by
    by_contra hn
    apply hfee 1
    exact ⟨by intro heq;exact absurd heq Dp,fun _=>hn,by intro heq;exact absurd heq Dp,by intro heq;exact absurd heq Dp,fun _=>hflat⟩
  have hne : ¬Q∣E := by
    intro hn
    apply hfee 2
    exact ⟨by intro heq;exact absurd heq Dp,by intro heq;exact absurd heq Dp,fun _=>hn,by intro heq;exact absurd heq Dp,fun _=>hflat⟩
  have ht : Tensor.flintTest Q E D=0 := by
    by_contra hn
    exact h.no_flint hd hp hf hB hs hq hr hσ.1 hτ hE hD hzero hn
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  have hi:=h.low_irreducible hd hp hf hB (show Q∣fixedPlane k P₀ by rw [hs];exact dvd_mul_right ..) hq
  have hh:=Tensor.ivory_line hq hi heE (Tensor.branch_degrees ha hq hD) hne hres hzero ht
  refine ⟨hne,?_,hh⟩
  obtain ⟨a,ha,b,hb⟩:=hh
  have hb₀:b≠0:=by
    intro hx
    rw [hx,map_zero,zero_mul] at hb
    exact mul_ne_zero (C_ne_zero.mpr ha) hD₀ hb
  have hdeg:=congrArg Polynomial.natDegree hb
  rw [natDegree_C_mul ha,natDegree_C_mul hb₀,heE] at hdeg
  exact hdeg

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset
open QuadTaylor.Singular.Fine.Arrow QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
variable {k:Type} [Field k] {P₀:k[X][X]} {U:(Frozen k)[X]}
    {A B:MvPolynomial (Fin 4) k} {Q R E D:(Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 850000
set_option maxRecDepth 23000
theorem ivory_anchor (hp:(fixedPlane k P₀).natDegree=4) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hm:∀V:MvPolynomial (Fin 4) k,(polar k V).map (mapRingHom σ)=polar k (nudge k V))
    (ha:MvPolynomial.degreeOf 2 A≤1) (hb:MvPolynomial.degreeOf 2 B≤1) :
    (swing σ U (polar k A)).map (mapRingHom σ)=swing σ U (polar k A) := by
  have hslide:Slides σ (-1) := by
    refine ⟨hσ,fun V=>?_⟩
    rw [hm]
    simp only [slide,neg_neg,map_one,nudge]
  have hi := angular_invariant hslide ha hb 4
  have hh : angular k A B 4=C ((fixedPlane k P₀).coeff 4)*swing σ U (polar k A) :=
    panel_map hσ hB (hm A) (hm B) 4
  rw [hh,Polynomial.map_mul,map_C,←coeff_map,fixed_plane_map hσ] at hi
  apply mul_left_cancel₀ _ hi
  rw [←hp,coeff_natDegree]
  exact C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf.ne_zero)

theorem ivory_axis
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hb : MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hp:(fixedPlane k P₀).natDegree=4) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hu:U≠0)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hm:∀V:MvPolynomial (Fin 4) k,(polar k V).map (mapRingHom σ)=polar k (nudge k V))
    (ho:∀V:MvPolynomial (Fin 4) k,(polar k V).map (mapRingHom τ)=polar k (nudgeT k V))
    (h:InPencil (swing σ U (polar k A)) (swing τ U (polar k A))) :
    UniformAxis (swing σ U (polar k A)) U A := by
  have h₀:=ivory_anchor hp hf hB hσ hm hA.1 hb.1
  have h₁:=canal_joint hu hσ h₀ h
  have hmove (P:MvPolynomial (Fin 4) k) :
      (polar k P).map (mapRingHom (σ.comp τ))=polar k (nudgeT k (nudge k P)) := by
    rw [←mapRingHom_comp,←Polynomial.map_map,ho,hm]
    change planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) (nudge k (nudgeT k P))=
      planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) (nudgeT k (nudge k P))
    rw [pane_s,pane_t,pane_t,pane_s]
  intro ρ hρ
  have hp₀:(fixedPlane k P₀).coeff 4≠0:=by
    rw [←hp,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf.ne_zero
  apply InPencil.unscale _ hp₀
  rw [←panel_pull hρ hB,branch_shift hρ hA,branch_shift hρ hb,panel_span]
  apply InPencil.span
  · rw [panel,sub_self]
    exact InPencil.zero _
  · rw [panel_map hσ hB (hm A) (hm B)]
    exact (InPencil.self _).scale _
  · rw [panel_map hτ hB (ho A) (ho B)]
    exact h.scale _
  rw [panel_map (fun x=>by simp only [RingHom.comp_apply,hσ,hτ]) hB (hmove A) (hmove B)]
  exact h₁.scale _

theorem ivory_lead (hp:(fixedPlane k P₀).natDegree=4) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hn:angular k A B 4≠0) (hs:fixedPlane k P₀=Q*R)
    (h₀:Q∣angular k A B 4) (h₁:IsRelPrime R (angular k A B 4)) :
    ∃ (σ: Frozen k→+*Frozen k) (E:(Frozen k)[X][X]),
      (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧
      (∀V:MvPolynomial (Fin 4) k,(polar k V).map (mapRingHom σ)=polar k (nudge k V)) ∧ swing σ U (polar k A)=Q*E ∧
        E≠0 ∧ IsRelPrime R E := by
  obtain ⟨σ,hσ,hm⟩ := nudge_lift k
  have hp₀ : (fixedPlane k P₀).coeff 4≠0 := by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have hq : Q.IsPrimitive := fun g hg=>hf _ (hg.trans (by rw [hs];exact dvd_mul_right ..))
  have h₂ : angular k A B 4=C ((fixedPlane k P₀).coeff 4)*swing σ U (polar k A) :=
    panel_map hσ hB (hm A) (hm B) 4
  rw [h₂] at h₀ hn h₁
  obtain ⟨E,hE⟩ := (prim_relConst hq hp₀).dvd_of_dvd_mul_left h₀
  rw [hE] at hn h₁
  exact ⟨σ,E,hσ,hm,hE,right_ne_zero_of_mul (right_ne_zero_of_mul hn),
    h₁.of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left E Q) _)⟩


theorem ivory_next (hp:(fixedPlane k P₀).natDegree=4) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hn:angularT k A B 4≠0)
    (hs:fixedPlane k P₀=Q*R) (h₀:Q∣angularT k A B 4) :
    ∃ (τ: Frozen k→+*Frozen k) (D:(Frozen k)[X][X]),
      (∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧
      (∀V:MvPolynomial (Fin 4) k,(polar k V).map (mapRingHom τ)=polar k (nudgeT k V)) ∧
      swing τ U (polar k A)=Q*D ∧ D≠0 := by
  obtain ⟨τ,hτ,hm⟩:=nudgeT_lift k
  have hp₀ : (fixedPlane k P₀).coeff 4≠0 := by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have hq : Q.IsPrimitive := fun g hg=>hf _ (hg.trans (by rw [hs];exact dvd_mul_right ..))
  have h₂ : angularT k A B 4=C ((fixedPlane k P₀).coeff 4)*swing τ U (polar k A) :=
    panel_map hτ hB (hm A) (hm B) 4
  rw [h₂] at h₀ hn
  obtain ⟨D,hD⟩ := (prim_relConst hq hp₀).dvd_of_dvd_mul_left h₀
  rw [hD] at hn
  exact ⟨τ,D,hτ,hm,hD,right_ne_zero_of_mul (right_ne_zero_of_mul hn)⟩

variable {φ:Frozen k→+*Frozen k}

theorem ivory_rel (hφ:Mirrors φ) (h:IsRelPrime R E) :
    IsRelPrime (R.map (mapRingHom φ)) (E.map (mapRingHom φ)) := by
  intro D hd he
  have h₁:=Polynomial.map_dvd (mapRingHom φ) hd
  have h₂:=Polynomial.map_dvd (mapRingHom φ) he
  rw [hφ.involutive] at h₁ h₂
  have h₃:=(h h₁ h₂).map (mapRingHom (mapRingHom φ))
  change IsUnit ((D.map (mapRingHom φ)).map (mapRingHom φ)) at h₃
  rwa [hφ.involutive] at h₃

theorem ivory_move (hφ:Mirrors φ)
    (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hm:∀V:MvPolynomial (Fin 4) k,(polar k V).map (mapRingHom τ)=polar k (nudgeT k V)) :
    Forward (φ.comp (τ.comp φ)) := by
  refine ⟨fun x=>by simp only [RingHom.comp_apply,hφ.1,hτ],fun V=>?_⟩
  rw [←mapRingHom_comp,←mapRingHom_comp,←Polynomial.map_map,←Polynomial.map_map,
    hφ.2.2,hm,hφ.2.2,nudgeT,RingHom.comp_apply,RingHom.comp_apply,twice_flip,twice_flip]

theorem ivory_mirror (hφ:Mirrors φ) (hE:swing σ U (polar k A)=Q*E) :
    swing (φ.comp (σ.comp φ)) (U.map φ) (polar k (flip23 A)) =
      Q.map (mapRingHom φ)*E.map (mapRingHom φ) := by
  have hu:(U.map φ).map φ=U := by
    ext i
    rw [coeff_map,coeff_map,hφ.2.1]
  rw [←Polynomial.map_mul,←hE,swing,swing,←hφ.2.2,
    ←mapRingHom_comp,←mapRingHom_comp,←Polynomial.map_map,←Polynomial.map_map,hφ.involutive,
    ←Polynomial.map_map,←Polynomial.map_map,hu,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_mul,map_C,map_C]
  rfl

end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2600000
set_option maxRecDepth 25000
theorem Firm.ivory_turn (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=4) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
    (hs : fixedPlane k P₀=Q*R) (hq:Q.natDegree=3) (hr:R.natDegree=1)
    (hσ:Tensor.Forward σ) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : Tensor.swing σ U (polar k A)=Q*E) (hD : Tensor.swing τ U (polar k A)=Q*D)


    (hm:∀V:Form k,(polar k V).map (mapRingHom τ)=polar k (nudgeT k V))
    (hdD:D.natDegree=3) (he:E≠0) (hrl:IsRelPrime R E) : E.natDegree=3 := by
  obtain ⟨φ,hφ⟩:=flip23_lift k
  have hd' : 6=max (degreeOf 1 (flip23 A)) (degreeOf 1 (flip23 B)+1) := by
    rw [show degreeOf 1 (flip23 A)=degreeOf 1 A from flip_degree A 1,
        show degreeOf 1 (flip23 B)=degreeOf 1 B from flip_degree B 1,←hd]
  have hs' := congrArg (fun P:(Frozen k)[X][X]=>P.map (mapRingHom φ)) hs
  rw [Tensor.fixed_plane_map hφ.1,Polynomial.map_mul] at hs'
  have hi : Function.Injective (mapRingHom φ) := Polynomial.map_injective φ φ.injective
  have hdeg (P:(Frozen k)[X][X]): (P.map (mapRingHom φ)).natDegree=P.natDegree :=
    natDegree_map_eq_of_injective hi P
  have ht : ∀x,(φ.comp (σ.comp φ)) (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x :=
    fun x=>by simp only [RingHom.comp_apply,hφ.1,hσ.1]
  have hh:=h.flip_tensor.ivory_high hd' hp hf (hφ.static hB) hs' ((hdeg Q).trans hq)
    ((hdeg R).trans hr) (Tensor.ivory_move hφ hτ hm) ht
    (Tensor.ivory_mirror hφ hD) (Tensor.ivory_mirror hφ hE)
    ((hdeg D).trans hdD) ((Polynomial.map_ne_zero_iff hi).mpr he) (Or.inr (Tensor.ivory_rel hφ hrl))
  exact (hdeg E).symm.trans hh.2.1

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u w p t:ℕ} {s:Bool} {j : Fin 4}
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
def ivoryPair (D:(Polynomial K)[X]) := (D.coeff 1)^2-4*(D.coeff 0*D.coeff 2)

theorem ivory_pair_scale (D:(Polynomial K)[X]) (f:(Polynomial K)) :
    ivoryPair (C f*D)=f^2*ivoryPair D := by
  simp only [ivoryPair,coeff_C_mul]
  ring

theorem ivory_pair_order {v:ℕ} (hD:Koala29.Contact.Syl.ordinary D v) (hd:D.natDegree≤2) (E:(Polynomial K)[X]) :
    «X»^(chalkRate w v) ∣ chalkTest E D := by
  have h (i:ℕ) : «X»^(v-i) ∣ tilePair E D 3 i := by
    rw [tilePair,coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < 3),zero_mul,sub_zero]
    exact dvd_mul_of_dvd_right (hD i) _
  refine dvd_sub (by rw [chalkRate,pow_mul];exact pow_dvd_pow_of_dvd (h 1) _) ?_
  apply dvd_mul_of_dvd_right
  exact (pow_dvd_pow _ (show chalkRate w v≤v-0+(v-2) by unfold chalkRate;omega)).trans
    (by rw [pow_add];exact mul_dvd_mul (h 0) (h 2))

theorem ivory_pair_local {v:ℕ} (hD:Koala29.Contact.Syl.ordinary (moved a b D) v) (hd:D.natDegree≤2) :
    («X»-C a)^(chalkRate w v) ∣ ivoryPair D := by
  have hh := ivory_pair_order (w:=w) hD (by rw [moved_natDegree];exact hd)
    (moved a b («X»^3))
  rw [chalk_move (by rw [natDegree_X_pow]) (by omega)] at hh
  have h:chalkTest («X»^3) D=ivoryPair D := by
    norm_num [chalkTest,ivoryPair,tilePair,coeff_X_pow]
  rw [h] at hh
  rw [←xd_taylor]
  exact hh

theorem ivory_pair_height {N z:ℕ} (hD:weighted D N (3*N+z)) :
    (ivoryPair D).natDegree ≤ 4*N+2*z := by
  have hh {F:(Polynomial K)[X]} {i:ℕ} (hf:weighted F N (3*N+z)) (hi:i≤3) :
      (F.coeff i).natDegree+i*N ≤ 3*N+z := by
    by_cases hx:F.coeff i=0
    · rw [hx,natDegree_zero,zero_add]
      exact (Nat.mul_le_mul_right N hi).trans (Nat.le_add_right ..)
    have :=hf i hx
    omega

  have h₀:=hh hD (by decide : 0≤3)
  have h₁:=hh hD (by decide : 1≤3)
  have h₂:=hh hD (by decide : 2≤3)
  unfold ivoryPair
  refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
  · rw [natDegree_pow]
    omega
  refine natDegree_mul_le.trans ?_
  have h₃ := natDegree_mul_le (p:=D.coeff 0) (q:=D.coeff 2)
  rw [show (4:(Polynomial K))=↑(4:ℕ) by norm_num,natDegree_natCast]
  omega

end
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
theorem ivory_pair_point (hu : u≤6)
    (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hD : D.natDegree≤2) (ha:A.natDegree≤6)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (hU : U≠0)
    
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₓ : Koala29.Contact.Syl.ordinary (moved a b (Q*D)) u) :
    («X»-C a)^(chalkCost u-14*U.rootMultiplicity a) ∣ chalkCharge Q R A (ivoryPair D) := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  rw [map_mul,moved_cast,map_mul] at hB
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (cordV s w)) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low hk₁
  rw [map_mul] at hₓ
  have h₂ := low_line hR (D:=Q) (by omega) ha hp hp'
    (U:=U) (u:=u) (by rw [mul_comm R];exact hc)
  have h₄ := ivory_pair_local (w:=w) (exact_cut hw hₓ) hD
  have hfee := chalk_bound hu hw' hp' hk hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (by
      intro hx ht'
      by_contra! hh
      have hm := hv ⟨hx,ht',by omega⟩
      omega)
  have h₅ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 6)
    (pow_dvd_pow_of_dvd h₂ 2)) (pow_dvd_pow_of_dvd h₄ 7)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add] at h₅
  exact dvd_trans (pow_dvd_pow _ (by omega)) h₅

end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
theorem ivory_pair_total {D:(Polynomial K)[X]}
    (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hD : D.natDegree≤2) (ha:A.natDegree≤6)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x))
    (hz:ivoryPair D≠0)
    (hdisc : polarDisc 3 Q≠0) (hl : resultant R A 1 6≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hd : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i)) :
    (∑i∈I,chalkCost (μ i)) ≤ 6*(2*(3*N+2*x))+2*(resultant R A 1 6).natDegree+
      7*(ivoryPair D).natDegree+14*(∑i∈I,U.rootMultiplicity (site i)) := by
  have hn₁ := mul_ne_zero (pow_ne_zero 6 hdisc) (pow_ne_zero 2 hl)
  have hn : chalkCharge Q R A (ivoryPair D)≠0 := mul_ne_zero hn₁ (pow_ne_zero _ hz)
  let s (i:ι):=14*U.rootMultiplicity (site i)
  let f (i:ι):=chalkCost (μ i)-s i
  have hh : (∑i∈I,f i) ≤ (chalkCharge Q R A (ivoryPair D)).natDegree :=
    charge_length hn hi (fun i h =>
      ivory_pair_point (hμ i h) hQ hR hD ha hq hr he hU
        (hc i h).2.1 (hc i h).2.2 (hd i h))
  rw [chalkCharge,natDegree_mul hn₁ (pow_ne_zero _ hz),
    natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hl),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have hs : (∑i∈I,chalkCost (μ i)) ≤ (∑i∈I,f i)+14*(∑i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _ => by unfold f s;omega
  omega

end
section
variable {K : Type} [Field K] {E D R Q A L : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
theorem ivory_pair_budget
    (hQ : Q.natDegree=3) (hR : R.natDegree=1)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hD : weighted (Q*D) N (H+G.natDegree))
    (hd : D.natDegree≤2)
    (hdisc : polarDisc 3 Q≠0)
    (hz:ivoryPair D≠0) (ha:A.natDegree≤6) (hrl:IsRelPrime R A)
    (hwa:weighted A N H)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree) :
    chalkBill I μ H N := by
  have hq₀ := hq.ne_zero
  have hd₀ : D≠0 := by
    intro h
    apply hz
    simp [ivoryPair,h]
  have hr₀ := hr.ne_zero
  have hrl' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hrl
  rw [hR] at hrl'
  have h₄' := crest_weighted_iff.mpr hD
  rw [crest_mul hq₀ hd₀] at h₄'
  have h₁ := crest_weighted_iff.mpr hB
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz'⟩ := Nat.exists_eq_add_of_le hH
  have hf : («X»:(Polynomial K))^x≠0 := pow_ne_zero x X_ne_zero
  have hcf : Aster71.Plane.Cramer.crest N (C ((«X»:(Polynomial K))^x))≤x := by
    apply crest_weighted_iff.mpr
    intro i hi
    by_cases h:i=0
    · rw [h,coeff_C_zero,natDegree_X_pow];omega
    simp only [coeff_C,h,if_false,ne_eq,not_true_eq_false] at hi
  have hw' : weighted (C («X»^x)*D) N (3*N+(z+G.natDegree)) := by
    apply crest_weighted_iff.mp
    rw [crest_mul (C_ne_zero.mpr hf) hd₀]
    omega
  have ht := ivory_pair_total hQ hR hd ha hq hr he hU (crest_weighted_iff.mp hx.le)
    hz hdisc hrl' hi hμ hc hn
  rw [hz'] at hwa
  have hh₁ := degree_resultant (crest_weighted_iff.mp hy.le) hwa
  have hh₂ := ivory_pair_height hw'
  rw [ivory_pair_scale,natDegree_mul (pow_ne_zero _ hf) hz,natDegree_pow,natDegree_X_pow] at hh₂
  unfold chalkBill
  omega

end
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u w p t:ℕ} {s:Bool} {j : Fin 4}
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
theorem ivory_knot {b c f e p q : (Polynomial K)} (ht:(2:(Polynomial K))≠0)
    (h₁:b^2-4*(c*p)=0) (h₂:e^2-4*(f*q)=0)
    (h₃:(b+e)^2-4*((c+f)*(p+q))=0) :
    p*e=q*b ∧ p*f=q*c ∧ c*e=f*b := by
  have h:b*e-2*(c*q+p*f)=0 := by
    apply (mul_eq_zero.mp (show 2*(b*e-2*(c*q+p*f))=0 by
      linear_combination h₃-h₁-h₂)).resolve_left ht
  have hv:p*e-q*b=0:= by
    apply eq_zero_of_pow_eq_zero (n:=2)
    linear_combination p^2*h₂+q^2*h₁-2*p*q*h
  have hu:c*e-f*b=0:= by
    apply eq_zero_of_pow_eq_zero (n:=2)
    linear_combination c^2*h₂+f^2*h₁-2*c*f*h
  refine ⟨sub_eq_zero.mp hv,sub_eq_zero.mp ?_,sub_eq_zero.mp hu⟩
  by_cases hp:p=0
  · rw [hp,mul_zero,mul_zero,sub_zero] at h₁
    rw [eq_zero_of_pow_eq_zero h₁,zero_mul,hp,zero_mul,add_zero,zero_sub,neg_eq_zero] at h
    rw [hp,zero_mul,mul_comm q c,(mul_eq_zero.mp h).resolve_left ht,sub_zero]
  apply (mul_eq_zero.mp (show 2*p*(p*f-q*c)=0 by
    linear_combination q*h₁-p*h+b*hv)).resolve_left (mul_ne_zero ht hp)

theorem ivory_cone (ht:(2:(Polynomial K))≠0) (he:E.natDegree≤2) (hd:D.natDegree≤2) (hen:E≠0)
    (h₁:ivoryPair E=0) (h₂:ivoryPair D=0) (h₃:ivoryPair (E+D)=0) : InPencil E D := by
  unfold ivoryPair at h₁ h₂ h₃
  simp only [coeff_add] at h₃
  obtain ⟨h₄,h₅,h₆⟩:=ivory_knot ht h₁ h₂ h₃
  refine ⟨E.coeff E.natDegree,?_,D.coeff E.natDegree,?_⟩
  · rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hen
  apply Polynomial.ext
  intro i
  rw [coeff_C_mul,coeff_C_mul]
  by_cases hi:i≤2
  · generalize hh:E.natDegree=j
    rw [hh] at he
    interval_cases i <;> interval_cases j
    all_goals first | ring1 | linear_combination h₄ | linear_combination -h₄ |
      linear_combination h₅ | linear_combination -h₅ | linear_combination h₆ | linear_combination -h₆
  rw [coeff_eq_zero_of_natDegree_lt (by omega : E.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < i),mul_zero,mul_zero]

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_pair [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=3) (hrd:R.natDegree=1)
    (hf:(fixedPlane k P₀).IsPrimitive)
    (ha : (polar k A).natDegree≤6)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hU : U≠0)
    (hH : 6*N≤ altitude N (law A B))
    (hwa : weighted (polar k A) N (altitude N (law A B)))
    (hrel : IsRelPrime (polar k A) (polar k B))
    (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤6)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=Q*E) (hD : swing τ U (polar k A)=Q*D)
    (he:E.natDegree≤2) (hd:D.natDegree≤2) (hen:E≠0) (hz:¬InPencil E D)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    chalkBill I μ (altitude N (law A B)) N := by
  have hks : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₃ : ((3:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤3) hqd he₃ hks
  have hfr:R.IsPrimitive := fun g h=> hf _ (h.trans (by rw [hsplit];exact dvd_mul_left ..))
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw hrel
  have hra : IsRelPrime R (polar k A) :=
    fun _ h h' => hrel h' (h.trans (dvd_mul_of_dvd_right (dvd_mul_left R Q) (C (F.map (Aster71.Plane.Cramer.incl k)*G))))
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨L,hL,rfl⟩ := tile_trim hσ hfq hU hE
  obtain ⟨M,hM,rfl⟩ := tile_trim hτ hfq hU hD
  obtain ⟨hl,hW,hM₁⟩ := tile_normal N hσ ha hqd hB hL hfq.ne_zero ht
  obtain ⟨hm,hZ,hM₂⟩ := tile_normal N hτ ha hqd hB hM hfq.ne_zero ht
  rw [natDegree_C_mul (left_ne_zero_of_mul hU)] at he hd
  have hl' : L≠0 := right_ne_zero_of_mul hen
  have he₂ : (2:(Frozen k)[X])≠0 := by
    have hh : ((2:ℕ):Frozen k)≠0 := small_degree Dp Dp
    have hh₁:=C_ne_zero.mpr hh
    rw [map_natCast] at hh₁
    simpa using hh₁
  by_contra hn
  have he₁ : ivoryPair L=0 := by
    by_contra hx
    exact hn (ivory_pair_budget hqd hrd hfq hfr he₃ hU hw hH hW he hdq hx ha hra hwa hi' hμ hc hM₁ hu)
  have hd₁ : ivoryPair M=0 := by
    by_contra hx
    exact hn (ivory_pair_budget hqd hrd hfq hfr he₃ hU hw hH hZ hd hdq hx ha hra hwa hi' hμ hc hM₂ hu)
  have hf₁ : ivoryPair (L+M)=0 := by
    by_contra hx
    apply hn
    refine ivory_pair_budget hqd hrd hfq hfr he₃ hU hw hH ?_
      ((natDegree_add_le ..).trans (max_le he hd)) hdq hx ha hra hwa hi' hμ hc ?_ hu
    · rw [mul_add]
      intro i hi
      rw [coeff_add] at hi ⊢
      by_cases h₁:(Q*L).coeff i=0
      · rw [h₁,zero_add] at hi ⊢
        exact hZ i hi
      by_cases h₂:(Q*M).coeff i=0
      · rw [h₂,add_zero]
        exact hW i h₁
      have hx₁ := hW i h₁
      have hx₂ := hZ i h₂
      have hx₃ := natDegree_add_le ((Q*L).coeff i) ((Q*M).coeff i)
      omega
    intro i hi
    rw [mul_add,map_add]
    intro j
    rw [coeff_add]
    exact dvd_add (hM₁ i hi j) (hM₂ i hi j)
  obtain ⟨a,ha,b,hb⟩:=ivory_cone he₂ he hd hl' he₁ hd₁ hf₁
  apply hz
  exact ⟨a,ha,b,by rw [mul_left_comm,hb,mul_left_comm]⟩

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
set_option maxHeartbeats 2600000
set_option maxRecDepth 25000
theorem Firm.ivory_low (h : Firm Γ g S T I site value A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=4) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    {Q R E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
    (hs : fixedPlane k P₀=Q*R) (hq:Q.natDegree=3) (hr:R.natDegree=1)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : Tensor.swing σ U (polar k A)=Q*E) (hD : Tensor.swing τ U (polar k A)=Q*D)
    (heE:E.natDegree≤2) (hdD:D.natDegree≤2) (hen:E≠0) : Tensor.InPencil E D := by
  by_contra hn
  have hk := (h.low_tail (e:=4) hd Dp Dp hp hf hB).1
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hU' := C_ne_zero.mp (left_ne_zero_of_mul hU)
  have he : degreeOf 1 B+2≤6 := by rw [←polar_natDegree,hB,natDegree_C_mul hU',hp]
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hcap := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) he h.sites
    (fun i _ => (hμ i).1) 132162).1
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  have hh' : 6*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  have hfee := Tensor.protected_pair 132162 hs hq hr hf ha hB hk hU' hh'
    (polar_weights A B 132162).1 (polar_prime h.reduced) (polar_weights A B 132162).2
    h.sites hcap hσ hτ hE hD heE hdD hen hn (fun i _ => (hμ i).1)
  obtain ⟨q₀,_⟩ := h.sieve_data hd hμ
  have hw₀ : Lens.Sieve.Data Γ g S T I site value (law A B) 6 1 132162 μ :=
    ⟨q₀.ne,Lens.law_slope h.num.2 h.den.2 h.live hd he,q₀.velocity,q₀.fst,q₀.snd,
     q₀.lower,q₀.upper,q₀.inj,h.degrees,q₀.zero⟩
  have ht₀ : 178305≤I.card := by
    have := h.large
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hw₁ := Lens.Sieve.River.idle_rich (D:=734) (B:=225) (L:=11955) (n:=393) hw₀
    ⟨by decide,by decide,by decide,by decide,by decide⟩ Dp Dp
    (Lens.Sieve.River.cuts_of_firm h hd _ _ _ Dp) h.hits
    (fun i hi => (hcap i hi).trans Dp) ht₀
  exact Lens.Sieve.River.rich_chalk h.size hcap hh' hw₁ hfee

end
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cubic.Grid.Generic
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k}
    {P₀ : k[X][X]} {U : (Frozen k)[X]}
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000
private theorem ivory_pick {K:Type} [Field K] {P «Z»:(Polynomial K)[X]}
    (h:IsRelPrime P P.derivative) (ho:overlap P «Z»=3) :
    ∃ Q R,P=Q*R ∧ Q.natDegree=3 ∧ Q∣«Z» ∧ IsRelPrime R «Z» :=
  Tensor.split_quantity h ho


theorem Firm.no_low_three (h : Firm Γ g S T I site value A B) (hs:Coal.Seal A B)
    (hd : 6=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hp : (fixedPlane k P₀).natDegree=4) (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k B=C U*fixedPlane k P₀)
    (ho:overlap (fixedPlane k P₀) (angular k A B 4)=3) : False := by
  have hk := (h.low_tail (e:=4) hd Dp Dp hp hf hB).1
  have hU := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hU
  have hu := C_ne_zero.mp (left_ne_zero_of_mul hU)
  obtain ⟨Q,R,hqr,hq,h₀,h₁⟩:=ivory_pick hk ho
  have hq' : Q∣fixedPlane k P₀ := by rw [hqr];exact dvd_mul_right ..
  have hi := h.low_irreducible hd hp hf hB hq' hq
  have hr : R.natDegree=1 := by
    have hn:=hf.ne_zero
    rw [hqr] at hn
    rw [hqr,natDegree_mul hi.ne_zero (right_ne_zero_of_mul hn),hq] at hp
    omega
  have ht:=h.low_turn hd hp hf hB hq' hq
  have han : angularT k A B 4≠0 := by
    obtain ⟨φ,hφ⟩:=flip23_lift k
    rw [←hφ.back]
    exact (Polynomial.map_ne_zero_iff (show Function.Injective (mapRingHom φ)
      from Polynomial.map_injective φ φ.injective)).mpr (h.flip_tensor.angular_ne hp (hφ.static hB))
  obtain ⟨σ,E,hσ,hm,hE,hen,he⟩:=Tensor.ivory_lead hp hf hB (h.angular_ne hp hB) hqr h₀ h₁
  obtain ⟨τ,D,hτ,hw,hD,hdn⟩:=Tensor.ivory_next hp hf hB han hqr ht
  have ha : (polar k A).natDegree≤6 := by rw [polar_natDegree];omega
  have hb₀:=Tensor.branch_degrees ha hq hE
  have hb₁:=Tensor.branch_degrees ha hq hD
  have hh : ¬Q∣E ∧ Tensor.InPencil E D := by
    by_cases htop:E.natDegree=3
    · have hh:=h.ivory_high hd hp hf hB hqr hq hr ⟨hσ,hm⟩ hτ hE hD htop hdn (Or.inl he)
      exact ⟨hh.1,hh.2.2⟩
    have ht':D.natDegree≠3 := fun ht₀=>htop
      (h.ivory_turn hd hp hf hB hqr hq hr ⟨hσ,hm⟩ hτ hE hD hw ht₀ hen he)
    exact ⟨fun hx=>by have := natDegree_le_of_dvd hx hen;omega,
      h.ivory_low hd hp hf hB hqr hq hr hσ hτ hE hD (by omega) (by omega) hen⟩
  have hrel : IsRelPrime (fixedPlane k P₀) E := by
    rw [hqr]
    have hx:IsRelPrime Q E:=hi.isRelPrime_iff_not_dvd.mpr hh.1
    exact IsRelPrime.mul_left (x:=Q) (y:=R) (z:=E) hx he
  refine h.no_uniform_axis hs hp hf hk hB hq' hrel ?_ Dp (by omega) (by omega)
  rw [←hE]
  apply Tensor.ivory_axis h.num.2 h.den.2 hp hf hB hu hσ hτ hm hw
  obtain ⟨a,ha,b,hb⟩:=hh.2
  exact ⟨a,ha,b,by rw [hD,hE,mul_left_comm,hb,mul_left_comm]⟩

end
section
open Polynomial Finset Freeze Cramer Cramer.Sieve Cramer.Sieve.River
open MvPolynomial (degreeOf)
open scoped Classical
open Tensor (fixedPlane angular)
open Origin
open Euler.Simple (applyTo)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B : Form k} {d e : ℕ}
    {P₀ : k[X][X]} {U : (Frozen k)[X]} {L : (Frozen k)[X][X]}
open Cubic.Grid.Generic
section
variable {Q R E:(Frozen k)[X][X]} {σ:Frozen k→+*Frozen k}
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem crown_three : ThreeLimit k := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ h hs hd hp hf hB ho
  exact h.no_low_three hs hd hp hf hB ho

theorem Firm.crown_ends (h:Firm Γ g S T I site value A B)
    (h₀:Coal.Seal A B) (hflat:Cross.Flat B)
    (hd:e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl:4≤e) (hu:e≤5)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) :
    Tensor.Sailed (fixedPlane k P₀) (angular k A B e) e ∧
    Tensor.Sailed (fixedPlane k P₀) (angularT k A B e) e := by
  refine ⟨h.crown_side crown_three h₀ hflat hd hl hu hp hf hB,?_⟩
  obtain ⟨σ,hσ⟩:=flip23_lift k
  have hd' : e+2=max (degreeOf 1 (flip23 A)) (degreeOf 1 (flip23 B)+1) := by
    rw [show degreeOf 1 (flip23 A)=degreeOf 1 A from flip_degree A 1,
        show degreeOf 1 (flip23 B)=degreeOf 1 B from flip_degree B 1,←hd]
  have h₂:=h.flip_tensor.crown_side crown_three h₀.flip hflat.flipped hd' hl hu hp hf (hσ.static hB)
  constructor
  · have h' := Polynomial.map_dvd (mapRingHom σ) h₂.1
    rwa [Tensor.fixed_plane_map hσ.1,hσ.back] at h'
  intro hx
  rw [←hσ.back,coeff_map,h₂.2 hx,map_zero]

theorem Firm.crown_strip (h:Firm Γ g S T I site value A B)
    (hd:e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl:4≤e) (hu:e≤5)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hs:Tensor.Sailed (fixedPlane k P₀) (angular k A B e) e)
    (ht:Tensor.Sailed (fixedPlane k P₀) (angularT k A B e) e) :
    ∃ (F:k[X]) (G:(Frozen k)[X]), U=F.map (Aster71.Plane.Cramer.incl k)*G ∧ (∀a:k,G.eval (Aster71.Plane.Cramer.incl k a)≠0) ∧
      (e+2=6 → G.natDegree+(e+2)*132162≤altitude 132162 (law A B)) := by
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hU := C_ne_zero.mp (left_ne_zero_of_mul hn)
  by_cases he:e=4
  · subst he
    have hb:degreeOf 1 B=4:=by rw [←polar_natDegree,hB,natDegree_C_mul hU,hp]
    have ha:(polar k A).natDegree=6:=by rw [polar_natDegree];omega
    have hv:(polar k A).coeff 6≠0:=by
      rw [←ha,←leadingCoeff]
      exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega:0<(polar k A).natDegree))
    obtain ⟨F,G,hg,hx,hy⟩:=Tensor.sail_height h.num.2 h.den.2 hp hf hB hU hs ht hv
    exact ⟨F,G,hg,hx,fun _=>(Nat.add_le_add_right hy _).trans (Tensor.numerator_weight A B 132162 6 hv)⟩
  obtain ⟨F,G,hg,hx⟩:=Tensor.extract_constants U hU
  exact ⟨F,G,hg,hx,by omega⟩

theorem Firm.crown_repeat (h:Firm Γ g S T I site value A B)
    (h₀:Coal.Seal A B)
    (hd:e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl:4≤e) (hu:e≤5)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hs:Tensor.Sailed (fixedPlane k P₀) (angular k A B e) e)
    (ht:Tensor.Sailed (fixedPlane k P₀) (angularT k A B e) e) :
    ∃ (Q R L:(Frozen k)[X][X]) (σ:Frozen k→+*Frozen k),
      fixedPlane k P₀=Q*R ∧ 1≤Q.natDegree ∧ Q.natDegree+L.natDegree≤e-3 ∧ L≠0 ∧
      (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧ Tensor.swing σ U (polar k A)=fixedPlane k P₀*Q*L := by
  have hk:=(h.low_tail hd hl hu hp hf hB).1
  obtain ⟨σ,hσ,hm⟩:=nudge_lift k
  have hn:=h.angular_ne hp hB
  have hb:angular k A B e=C ((fixedPlane k P₀).coeff e)*Tensor.swing σ U (polar k A):=
    Tensor.panel_map hσ hB (hm A) (hm B) e
  have hc:=hs.1
  rw [hb] at hn hc
  obtain ⟨E,hE⟩:=(Tensor.prim_relConst hf (C_ne_zero.mp (left_ne_zero_of_mul hn))).dvd_of_dvd_mul_left hc
  rw [hE] at hn
  have hen:=right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  have he:=h.rim_pencil hd hl hu hp hf hB hs ht hσ hE hen
  have hr:¬IsRelPrime (fixedPlane k P₀) E:=fun hx=>
    h.no_uniform_axis h₀ hp hf hk hB (dvd_refl _) hx he (by omega) (by omega) (by omega)
  have hu₀:U≠0:=by
    have h' := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
    rw [hB] at h'
    exact C_ne_zero.mp (left_ne_zero_of_mul h')
  have hh:=h.rim_narrow hd hl hu hp hf hE (Tensor.sail_all h.num.2 h.den.2 hp hf hB hu₀ hs ht hσ).2
  obtain ⟨Q,R,L,hr₀,hs₀,hq,hl',hnl⟩:=Tensor.sail_parts hf hen hh hr
  exact ⟨Q,R,L,σ,hr₀,hq,hl',hnl,hσ,by rw [hE,hs₀,mul_assoc]⟩

end
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 25000
theorem Firm.static_low (h:Firm Γ g S T I site value A B)
    (h₀:Coal.Seal A B) (hd:e+2=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hl:4≤e) (hu:e≤5) (he:degreeOf 1 B=e) (hflat:Cross.Flat B) : False:=by
  obtain ⟨P₀,U,hp,hf,hB⟩:=h.still_den hflat
  rw [he] at hp
  obtain ⟨hs,ht⟩:=h.crown_ends h₀ hflat hd hl hu hp hf hB
  obtain ⟨Q,R,L,σ,hqr,hq,hl',hnl,hσ,hE⟩:=h.crown_repeat h₀ hd hl hu hp hf hB hs ht
  obtain ⟨F,G,hg,hx,hy⟩:=h.crown_strip hd hl hu hp hf hB hs ht
  subst hg
  have hn := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
  rw [hB] at hn
  have hU := C_ne_zero.mp (left_ne_zero_of_mul hn)
  have hk:=(h.low_tail hd hl hu hp hf hB).1
  obtain ⟨μ,hμ⟩:=tube_powers site value (law_ne (A:=A) h.live)
  have hb:degreeOf 1 B+2≤e+2:=by omega
  have hcap:=(radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree B) hb h.sites
    (fun i _=>(hμ i).1) 132162).1
  have ha:(polar k A).natDegree≤e+2:=by rw [polar_natDegree];omega
  have hH:=(resultant_altitude h.live hd 132162).2
  have hd₀:6≤e+2:=by omega
  have hd₁:e+2≤7:=by omega
  have hql:Q.natDegree+L.natDegree≤e+2-5:=by omega
  have hh:=Tensor.quay_main (Q:=Q) (R:=R) (L:=L) (P₀:=P₀) (F:=F) (G:=G) (A:=A) (B:=B)
    (I:=I) (site:=site) (value:=value) (μ:=μ) (σ:=σ) 132162 (d:=e+2) (l:=L.natDegree) (q:=Q.natDegree)
    hd₀ hd₁ hq hql (hp.trans (by omega)) hf hqr rfl rfl hnl
    ha hB hk (polar_prime h.reduced) hU hx hy hH h.sites hcap hσ hE (fun i _=>(hμ i).1)
  refine Lens.quay_price hd₀ hd₁ hq hql ?_ ?_ h.size hH hcap hh
  · intro h₆
    rw [h₆] at hd hb hcap ⊢
    exact h.lens_wide hflat hd hb hμ Γ (by rfl) _ _ _ _ _ Dp Dp
      Dp Dp Dp
      (lt_of_lt_of_le Dp (Nat.mul_le_mul_left 2 h.large))
      (fun i hi=> (hcap i hi).trans Dp) (fun z hz=>by
        rw [sum_const,smul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_right _ (h.hits z hz))
  intro h₇
  rw [h₇] at hd hb hcap ⊢
  exact h.lens_wide hflat hd hb hμ Γ (by rfl) _ _ _ _ _ Dp Dp
    Dp Dp Dp
    (lt_of_lt_of_le Dp (Nat.mul_le_mul_left 2 h.large))
    (fun i hi=> (hcap i hi).trans Dp) (fun z hz=>by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (h.hits z hz))

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Flux
section
open Polynomial Filter Finset Tensor Koala29.Contact.Syl
open scoped Classical
section
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
section
namespace Seven

def forceFee (s r l:ℕ) := s*r+(if l=3 then 3-s else 0)
def loose (s v e:ℕ) := (if v=3 then s-1 else 0)+(if 2≤v ∧ 0<e then 1 else 0)
def tight (s v e:ℕ) := 2*(e-1)+(if s=2 ∧ v=2 then 2 else 0)+
  (if v=3 ∧ 0<e then s-1 else 0)
def work (a:Mark) := forceFee a.s a.r a.l

def fee1 (b:Bool) (u s r v:ℕ) :=
  if b then loose s v (u-2*s) else tight s v (u-2*s)
def fee2 (b:Bool) (u s r v:ℕ) :=
  if b then r*(u-2*s) else if v=3 then s else 0

structure Ticket {ι:Type} (b:Bool) (I:Finset ι) (μ:ι→ℕ) (N h m:ℕ) (a:ι→Mark) (x w:ℕ) : Prop where
  sites : ∀i∈I,(a i).good 3 3 (μ i)
  limit : x+(∑i∈I,(a i).t) ≤ h
  disc : (∑i∈I,(a i).fee) ≤ 6*N+4*x
  joint : (∑i∈I,work (a i))+4*x+6*(∑i∈I,(a i).t)+3*w ≤ 9*N+6*h
  turn : (∑i∈I,(a i).boost (μ i)) ≤ m+3*w
  coat : (∑i∈I,fee1 b (μ i) (a i).s (a i).r (a i).v)+(if b then 0 else 3)*x ≤
    (if b then 3 else 2)*N+(if b then 1 else 2)*h+(if b then 1 else 2)*w
  slip : (∑i∈I,fee2 b (μ i) (a i).s (a i).r (a i).v)+
      (if b then 7 else 0)*x+(if b then 1 else 0)*(∑i∈I,(a i).t) ≤
    3*N+(if b then 4 else 0)*h+(if b then 3 else 0)*w+(if b then 0 else 4)*x

structure Bill where
  p:ℕ
  u:ℕ
  c:ℕ
  d:ℕ
  k:ℕ
  t:ℕ
  f:ℕ

abbrev Bill.valid (z:Bill) (b:Bool) :=
  4*z.p+(if b then 0 else 4)*z.d≤4*z.u+(if b then 0 else 3)*z.c+
    (if b then 7 else 0)*z.d+z.f ∧
  (if b then 1 else 2)*z.c+(if b then 3 else 0)*z.d+3*z.k≤3*z.u ∧
  z.t≤6*z.u+(if b then 1 else 0)*z.d+z.f

def Bill.charge (z:Bill) (b:Bool) (j:ℕ) (a:Mark) :=
  z.t*a.t+z.p*a.fee+z.u*work a+z.k*a.boost j+
    z.c*fee1 b j a.s a.r a.v+z.d*fee2 b j a.s a.r a.v
def Bill.total (z:Bill) (b:Bool) (N h m:ℕ) :=
  z.p*(6*N)+z.u*(9*N+6*h)+z.k*m+z.f*h+
    z.c*((if b then 3 else 2)*N+(if b then 1 else 2)*h)+z.d*(3*N+(if b then 4 else 0)*h)

variable {ι:Type} {I:Finset ι} {μ:ι→ℕ} {a:ι→Mark} {x w N h m:ℕ} {b:Bool} {z:Bill}

theorem Ticket.sum (q:Ticket b I μ N h m a x w) (hz:z.valid b) :
    (∑i∈I,z.charge b (μ i) (a i))≤z.total b N h m := by
  have h₀:=Nat.mul_le_mul_left z.f q.limit
  have h₁:=Nat.mul_le_mul_left z.p q.disc
  have h₂:=Nat.mul_le_mul_left z.u q.joint
  have h₃:=Nat.mul_le_mul_left z.k q.turn
  have h₄:=Nat.mul_le_mul_left z.c q.coat
  have h₅:=Nat.mul_le_mul_left z.d q.slip
  have hx:=Nat.mul_le_mul_right x hz.1
  have hw:=Nat.mul_le_mul_right w hz.2.1
  have ht:=Nat.mul_le_mul_right (∑i∈I,(a i).t) hz.2.2
  simp only [Bill.charge,Bill.total,sum_add_distrib,←mul_sum]
  simp only [mul_add,add_mul,←mul_assoc,
    mul_comm (if b then 1 else 2) z.c,mul_comm (if b then 3 else 0) z.d,
    mul_comm (if b then 0 else 4) z.d,mul_comm (if b then 7 else 0) z.d,
    mul_comm (if b then 0 else 3) z.c,mul_comm (if b then 1 else 0) z.d,
    mul_comm 3 z.k,mul_comm 4 z.p,mul_comm 3 z.u,mul_comm 4 z.u,mul_comm 6 z.u]
    at h₀ h₁ h₂ h₃ h₄ h₅ hx hw ht ⊢
  omega
end Seven
end
section
namespace Seven


variable {K ι:Type} [Field K] {P Q J A:(Polynomial K)[X]} {U:(Polynomial K)} {s v e x y w h N H:ℕ}
  {I:Finset ι} {site value:ι→K} {a:ι→Mark} {μ:ι→ℕ}

def strike (D F:(Polynomial K)[X]) := C (D.coeff 3)*F-C (F.coeff 3)*D

theorem strike_low (hp:P.natDegree≤3) (hq:Q.natDegree≤3) :
    (strike P Q).natDegree≤2 := by
  by_contra! h
  have h₀: strike P Q≠0:=ne_zero_of_natDegree_gt (by omega:0<(strike P Q).natDegree)
  have hn:=leadingCoeff_ne_zero.mpr h₀
  rw [←coeff_natDegree] at hn
  apply hn
  generalize e:(strike P Q).natDegree=j at h ⊢
  rw [strike,coeff_sub,coeff_C_mul,coeff_C_mul]
  by_cases hj:j=3
  · rw [hj,mul_comm,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<j),
    coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<j),mul_zero,mul_zero,sub_zero]

theorem strike_height (hp:P.natDegree=3) (hq:Q.natDegree=3)
    (h₁:weighted P N (3*N+y)) (h₂:weighted Q N (3*N+y)) :
    weighted (strike P Q) N (3*N+2*y) := by
  intro i hi
  have hi' : i≤3:= (le_natDegree_of_ne_zero hi).trans ((strike_low hp.le hq.le).trans Dp)
  have H (T:(Polynomial K)[X]) (ht:weighted T N (3*N+y)) (j:ℕ) (hj:j≤3) :
      (T.coeff j).natDegree+j*N≤3*N+y := by
    by_cases h:T.coeff j=0
    · rw [h,natDegree_zero,zero_add]
      exact (Nat.mul_le_mul_right N hj).trans (Nat.le_add_right ..)
    exact ht j h
  have ha:=H P h₁ 3 le_rfl
  have hb:=H Q h₂ 3 le_rfl
  have hc:=H P h₁ i hi'
  have hd:=H Q h₂ i hi'
  have hu := natDegree_mul_le (p:=P.coeff 3) (q:=Q.coeff i)
  have hv := natDegree_mul_le (p:=Q.coeff 3) (q:=P.coeff i)
  have hm := natDegree_sub_le (P.coeff 3*Q.coeff i) (Q.coeff 3*P.coeff i)
  rw [strike,coeff_sub,coeff_C_mul,coeff_C_mul]
  omega

theorem strike_live (hp:P.natDegree=3)
    (hi:∃i j,(A*P).coeff i * (A*Q).coeff j - (A*Q).coeff i * (A*P).coeff j≠0) :
    strike P Q≠0 := by
  intro he
  have h₃:P.coeff 3≠0:=by
    rw [←hp,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<P.natDegree))
  have hm:C (P.coeff 3)*(A*Q)=C (Q.coeff 3)*(A*P):=by
    rw [mul_left_comm,show C (P.coeff 3)*Q=C (Q.coeff 3)*P from sub_eq_zero.mp he,mul_left_comm]
  have h (n:ℕ) : P.coeff 3*(A*Q).coeff n=Q.coeff 3*(A*P).coeff n := by
    simpa only [coeff_C_mul] using congrArg (fun p:(Polynomial K)[X]=>p.coeff n) hm
  obtain ⟨i,j,hij⟩:=hi
  apply hij
  apply mul_left_cancel₀ h₃
  rw [mul_sub,mul_left_comm (P.coeff 3),←mul_assoc (P.coeff 3),h i,h j]
  ring

end Seven
end
section
namespace Seven

open Directions

variable {K ι:Type} [Field K] {P Q J A:(Polynomial K)[X]} {U:(Polynomial K)} {s v e x y w h N H:ℕ}
  {I:Finset ι} {site value:ι→K} {a:ι→Mark} {μ:ι→ℕ}

variable {r l:ℕ} {a₀ b₀:K} {V:(Polynomial K)}

private theorem peel (hp:Koala29.Contact.Syl.ordinary (C («X»:(Polynomial K))*P) r) : Koala29.Contact.Syl.ordinary P (r-1) := by
  intro j
  have h:=hp j
  rw [coeff_C_mul] at h
  by_cases hh:r≤j
  · simp [show r-1-j=0 by omega]
  rw [show r-j=r-1-j+1 by omega,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at h
  exact h

theorem vertical_gain (hp:Koala29.Contact.Syl.ordinary P s) (hs:s≤3) (hq:Koala29.Contact.Syl.ordinary Q r)
    (hv:vertical_order Q 3) (hd:Q.natDegree≤2) (hr:r≠0) :
    («X»:(Polynomial K))^(s*r+(3-s)) ∣ resultant P Q 3 2 := by
  have h:C («X»:(Polynomial K)) ∣ Q:=by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    by_cases hj:j<3
    · exact hv j hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<j)]
    exact dvd_zero _
  obtain ⟨U,rfl⟩:=h
  rw [resultant_C_mul_right,show s*r+(3-s)=3+s*(r-1) by
    nth_rw 1 [show r=r-1+1 by omega]
    rw [mul_add,mul_one]
    omega,pow_add]
  exact mul_dvd_mul_left _ (order_resultant hs hp (peel hq))

theorem strike_order (σ:K→+*K) (ha:σ a₀=a₀) (hb:σ b₀=b₀)
    (hp:P.natDegree=3) (hq:Q.natDegree=3) (hf:Q.IsPrimitive)
    (h₀:At (moved a₀ b₀ P) s v) (h₁:At (moved a₀ b₀ Q) r l)
    (hs:s≤3) :
    («X»-C a₀)^forceFee s r l ∣ resultant P (strike Q (Q.map (mapRingHom σ))) 3 2 := by
  have hd:=strike_low hq.le ((natDegree_map_le ..).trans hq.le : (Q.map (mapRingHom σ)).natDegree≤3)
  have hx:=moved_resultant (R:=P) a₀ b₀ hd
  rw [hp] at hx
  rw [←xd_taylor,←hx]
  have ho:=ordinary_map σ h₁.ord.low
  have hv:vertical_order ((moved a₀ b₀ Q).map (mapRingHom σ)) l:=by
    intro j hj
    rw [coeff_map]
    simpa using map_dvd (mapRingHom σ) (h₁.vertical j hj)
  have h₂ : Koala29.Contact.Syl.ordinary (moved a₀ b₀ (strike Q (Q.map (mapRingHom σ)))) r := by
    intro j
    rw [strike,map_sub,map_mul,map_mul,moved_cast,moved_cast,moved_map σ ha hb,
      coeff_sub,coeff_C_mul,coeff_C_mul]
    exact dvd_sub (dvd_mul_of_dvd_right (ho j) _) (dvd_mul_of_dvd_right (h₁.ord.low j) _)
  by_cases hl:l=3
  · rw [forceFee,if_pos hl]
    have hr:=h₁.bounds (moved_full _ _ hf)
    refine vertical_gain h₀.ord.low hs h₂ ?_ (by rw [moved_natDegree];exact hd) (by omega)
    intro j hj
    rw [strike,map_sub,map_mul,map_mul,moved_cast,moved_cast,moved_map σ ha hb,
      coeff_sub,coeff_C_mul,coeff_C_mul]
    exact dvd_sub (dvd_mul_of_dvd_right (hv j (by omega)) _)
      (dvd_mul_of_dvd_right (h₁.vertical j (by omega)) _)
  rw [forceFee,if_neg hl,add_zero]
  exact order_resultant hs h₀.ord.low h₂

end Seven
end
section
namespace Seven


variable {K ι:Type} [Field K] {P Q J A:(Polynomial K)[X]} {U:(Polynomial K)} {s v e x y w h N H:ℕ}
  {I:Finset ι} {site value:ι→K} {a:ι→Mark} {μ:ι→ℕ}

variable {r l:ℕ} {a₀ b₀:K} {V W:(Polynomial K)}

theorem strike_factor (u v:(Polynomial K)) (P Q:(Polynomial K)[X]) :
    strike (C u*P) (C v*Q)=C (u*v)*strike P Q := by
  simp only [strike,coeff_C_mul,map_mul]
  ring

theorem strike_bill (σ:K→+*K) (ha:σ a₀=a₀) (hb:σ b₀=b₀)
    (hp:P.natDegree=3) (hq:Q.natDegree=3) (hf:Q.IsPrimitive)
    (h₀:At (moved a₀ b₀ P) s v) (h₁:At (moved a₀ b₀ Q) r l)
    (hs:s≤3) (U:(Polynomial K)) :
    («X»-C a₀)^(6*U.rootMultiplicity a₀+forceFee s r l) ∣
      resultant P (strike (C U*Q) ((C U*Q).map (mapRingHom σ))) 3 2 := by
  have ht : («X»-C a₀)^U.rootMultiplicity a₀ ∣ U := pow_rootMultiplicity_dvd U a₀
  have hv := map_dvd (mapRingHom σ) ht
  simp only [map_pow,map_sub] at hv
  have hv' : («X»-C a₀)^U.rootMultiplicity a₀ ∣ (mapRingHom σ) U := by simpa [ha] using hv
  rw [Polynomial.map_mul,Polynomial.map_C,strike_factor,resultant_C_mul_right,
    show 6*U.rootMultiplicity a₀=(U.rootMultiplicity a₀+U.rootMultiplicity a₀)*3 by omega,
    pow_add,pow_mul,pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (mul_dvd_mul ht hv') 3)
    (strike_order σ ha hb hp hq hf h₀ h₁ hs)

theorem strike_common (h:Wedge P Q W) (A:(Polynomial K)[X]) :
    W^3 ∣ resultant A (strike P Q) 3 2 := by
  have hh:C W ∣ strike P Q:=by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    rw [strike,coeff_sub,coeff_C_mul,coeff_C_mul]
    exact h 3 j
  obtain ⟨U,hu⟩:=hh
  rw [hu,resultant_C_mul_right]
  exact dvd_mul_right ..

theorem strike_result (hp:P.natDegree=3) (hr:Irreducible P) (hq:Q.natDegree≤2) (hn:Q≠0) :
    resultant P Q 3 2≠0 := by
  have hs:IsRelPrime P Q:=by
    intro L hl hq'
    obtain ⟨R,hr'⟩:=hl
    rcases hr.isUnit_or_isUnit hr' with hh|hh
    · exact hh
    have ht:=natDegree_le_of_dvd hq' hn
    have hz:=natDegree_eq_zero_of_isUnit hh
    rw [hr'] at hp
    have :=natDegree_mul_le (p:=L) (q:=R)
    omega
  have hb:=Koala29.Contact.resultant_ne_of_isRelPrime (by omega:0<P.natDegree) hq hs
  rwa [hp] at hb
end Seven
end
section
namespace Seven


variable {K ι:Type} [Field K] {P Q J A:(Polynomial K)[X]} {U:(Polynomial K)} {s v e x y w h N H:ℕ}
  {I:Finset ι} {site value:ι→K} {a:ι→Mark} {μ:ι→ℕ}

variable {W:(Polynomial K)}

theorem joint (σ:K→+*K) (hσ:∀i∈I,σ (site i)=site i ∧ σ (value i)=value i)
    (hi:Set.InjOn site ↑I) (hp:P.IsPrimitive) (hq:Q.IsPrimitive) (hu:U≠0)
    (hd:P.natDegree=3) (he:Q.natDegree=3) (hr:Irreducible P)
    (r:Records I site value P Q U a) (hw:w≤W.natDegree) (hv:∀i∈I,W.eval (site i)≠0)
    (ht:Wedge (C U*Q) ((C U*Q).map (mapRingHom σ)) W)
    (hj:∃i j,(P*(C U*Q)).coeff i * (P*((C U*Q).map (mapRingHom σ))).coeff j -
      (P*((C U*Q).map (mapRingHom σ))).coeff i * (P*(C U*Q)).coeff j ≠ 0)
    (hx:weighted P N (3*N+x)) (hy:weighted (C U*Q) N (3*N+y)) (hh:x+y≤h) :
    (∑i∈I,work (a i))+4*x+6*(∑i∈I,(a i).t)+3*w≤9*N+6*h := by
  have h₀ : (C U*Q).natDegree=3:=by rw [natDegree_C_mul hu,he]
  have h₁ : ((C U*Q).map (mapRingHom σ)).natDegree=3:=by
    rw [natDegree_map_eq_of_injective (show Function.Injective (mapRingHom σ) from
      Polynomial.map_injective _ σ.injective) _,h₀]
  have h₂ : weighted ((C U*Q).map (mapRingHom σ)) N (3*N+y):=by
    intro j hj
    rw [coeff_map] at hj ⊢
    have hn:(C U*Q).coeff j ≠ 0:=by intro e;exact hj (by rw [e,map_zero])
    exact (Nat.add_le_add_right natDegree_map_le _).trans (hy j hn)
  have hn:=strike_result hd hr (strike_low h₀.le h₁.le) (strike_live h₀ hj)
  have hf:=strike_height h₀ h₁ hy h₂
  rw [show 3*N+2*y=2*N+(N+2*y) by omega] at hf
  have hm (i:ι) (hI:i∈I) :
      («X»-C (site i))^(6*(a i).t+work (a i))∣
        resultant P (strike (C U*Q) ((C U*Q).map (mapRingHom σ))) 3 2:=by
    obtain ⟨h₃,h₄,he'⟩:=r i hI
    have h₅:=(h₃.bounds (moved_full _ _ hp)).2.1
    rw [moved_natDegree,hd] at h₅
    rw [he']
    exact strike_bill σ (hσ i hI).1 (hσ i hI).2 hd he hq h₃ h₄ ((h₃.bounds (moved_full _ _ hp)).1.trans h₅) U
  have hk:=(charge_less (m:=fun i=>6*(a i).t+work (a i)) hn hi hm hv (strike_common ht P)).trans
    (degree_resultant hx hf)
  rw [sum_add_distrib,←mul_sum] at hk
  omega

end Seven
end
section
namespace Seven


variable {K ι:Type} [Field K] {P Q J A:(Polynomial K)[X]} {U:(Polynomial K)} {s v e x y w h N H:ℕ}
  {I:Finset ι} {site value:ι→K} {a:ι→Mark} {μ:ι→ℕ}

theorem width (hq:weighted Q N (3*N+y)) (hj:weighted J N H)
    (hn:resultant Q J 3 1≠0) : (resultant Q J 3 1).natDegree≤3*H+y := by
  have he:weighted (C («X»^N)*J) N (1*N+H) := by
    intro i hi
    rw [coeff_C_mul] at hi ⊢
    have ht:=hj i (right_ne_zero_of_mul hi)
    rw [natDegree_mul (left_ne_zero_of_mul hi) (right_ne_zero_of_mul hi),natDegree_X_pow]
    omega
  have hv:=degree_resultant hq he
  have hw:(«X»:(Polynomial K))^N≠0:=pow_ne_zero _ X_ne_zero
  rw [resultant_C_mul_right,natDegree_mul (pow_ne_zero _ hw) hn,natDegree_pow,natDegree_X_pow] at hv
  omega

theorem right_fee (hi:Set.InjOn site ↑I) (r:Records I site value P Q U a)
    (hp:Q.IsPrimitive) (hd:Q.natDegree=3) (hj:J.natDegree≤1)
    (hq:weighted Q N (3*N+y)) (hy:weighted J N H) (hk:H+2*x=N+h+w)
    (hs:x+y+(∑i∈I,(a i).t)≤h) (hr:IsRelPrime Q J)
    (he:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) J) (μ i-2*(a i).s)) :
    (∑i∈I,fee2 true (μ i) (a i).s (a i).r (a i).v)+7*x+(∑i∈I,(a i).t)≤3*N+4*h+3*w := by
  have hn:=Koala29.Contact.resultant_ne_of_isRelPrime (by omega:0<Q.natDegree) hj hr
  rw [hd] at hn
  have hu:=width hq hy hn
  have hm i (hI:i∈I) :
      («X»-C (site i))^fee2 true (μ i) (a i).s (a i).r (a i).v∣resultant Q J 3 1:=by
    have h₀:=(r i hI).2.1
    have h₁:=h₀.bounds (moved_full _ _ hp)
    rw [moved_natDegree,hd] at h₁
    have ht:=moved_resultant (R:=Q) (site i) (value i) hj
    rw [hd] at ht
    rw [←xd_taylor,←ht]
    exact order_resultant (h₁.1.trans h₁.2.1) h₀.ord.low (he i hI)
  have hv:=(charge_length hn hi hm).trans hu
  omega
end Seven
end
end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace Seven

variable {K:Type} [Field K] {P J:(Polynomial K)[X]}
def axis (P:(Polynomial K)[X]) := 6*P.coeff 3*P.coeff 1-2*P.coeff 2*P.coeff 2
def base (P:(Polynomial K)[X]) := 9*P.coeff 3*P.coeff 0-P.coeff 2*P.coeff 1
def line (P J:(Polynomial K)[X]) := axis P*J.coeff 0-base P*J.coeff 1
def curve (P J:(Polynomial K)[X]) :=
  3*P.coeff 3*J.coeff 0*J.coeff 0-2*P.coeff 2*J.coeff 0*J.coeff 1+
  P.coeff 1*J.coeff 1*J.coeff 1

theorem cubic_coeff {P:(Polynomial K)[X]} (h:P.natDegree≤3) (a b:K) :
    (moved a b P).coeff 0=taylor a (P.coeff 0)+taylor a (P.coeff 1)*(C b)^1+taylor a (P.coeff 2)*(C b)^2+taylor a (P.coeff 3)*(C b)^3 ∧
    (moved a b P).coeff 1=taylor a (P.coeff 1)+2*taylor a (P.coeff 2)*(C b)^1+3*taylor a (P.coeff 3)*(C b)^2 ∧
    (moved a b P).coeff 2=taylor a (P.coeff 2)+3*taylor a (P.coeff 3)*(C b)^1 ∧
    (moved a b P).coeff 3=taylor a (P.coeff 3) := by
  have hx : P=∑ j∈range 4,monomial j (P.coeff j) := by
    simpa only [C_mul_X_pow_eq_monomial] using
      as_sum_range_C_mul_X_pow' P (show P.natDegree<4 by omega)
  have h₁ := congrArg (moved a b) hx
  rw [h₁]
  simp only [moved_def,taylor_coeff,Polynomial.map_sum,map_monomial,
    map_sum,hasseDeriv_monomial,eval_finsetSum,eval_monomial,sum_range_succ]
  norm_num [Nat.choose]
  repeat' apply And.intro
  all_goals first | ring1 | rw [hasseDeriv_C _ _ Dp,eval_zero]


theorem transports (hp:P.natDegree≤3) (hj:J.natDegree≤1) (a b:K) :
    line (moved a b P) (moved a b J)=taylor a (line P J) ∧
    curve (moved a b P) (moved a b J)=taylor a (curve P J) := by
  obtain ⟨p₀,p₁,p₂,p₃⟩:=cubic_coeff hp a b
  obtain ⟨q₀,q₁,_,_⟩:=cubic_coeff (P:=J) (by omega) a b
  have h (n:ℕ):taylor a (n:(Polynomial K))=n:=by exact map_natCast (taylorAlgHom a).toRingHom n
  have h₂ : taylor a (2:(Polynomial K))=2 := by simpa using h 2
  have h₃ : taylor a (3:(Polynomial K))=3 := by simpa using h 3
  have h₆ : taylor a (6:(Polynomial K))=6 := by simpa using h 6
  have h₉ : taylor a (9:(Polynomial K))=9 := by simpa using h 9
  simp only [line,axis,base,curve,p₀,p₁,p₂,p₃,q₀,q₁,taylor_mul,map_sub,map_add,h₂,h₃,h₆,h₉,
    coeff_eq_zero_of_natDegree_lt (by omega : J.natDegree<2),
    coeff_eq_zero_of_natDegree_lt (by omega : J.natDegree<3),map_zero]
  constructor <;> ring

end Seven
end
section
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
section
namespace Seven

variable {K:Type} [Field K] {P J:(Polynomial K)[X]} {s v e:ℕ}

theorem pp {i j r:ℕ} {f g:(Polynomial K)} (hf:(«X»:(Polynomial K))^i∣f) (hg:(«X»:(Polynomial K))^j∣g) (h:r ≤ i+j) :
    («X»:(Polynomial K))^r∣f*g := by
  refine (pow_dvd_pow «X» h).trans ?_
  rw [pow_add]
  exact mul_dvd_mul hf hg

theorem last_base (hp:At P s 3) (hs:s≤3) :
    («X»:(Polynomial K))^(s-1)∣axis P ∧ («X»:(Polynomial K))^s∣base P := by
  have hb:(«X»:(Polynomial K))^1∣P.coeff 2:=by simpa using hp.vertical 2 Dp
  have hc:=hp.ord.low 1
  have hd:=hp.ord.low 0
  rw [Nat.sub_zero] at hd
  exact ⟨dvd_sub (dvd_mul_of_dvd_right hc _) (pp (dvd_mul_of_dvd_right hb _) hb (by omega)),
    dvd_sub (dvd_mul_of_dvd_right hd _) (pp hb hc (by omega))⟩

theorem mid_base (hp:At P s 2) : («X»:(Polynomial K))∣base P :=
  dvd_sub (dvd_mul_of_dvd_right (hp.vertical 0 Dp) _)
    (dvd_mul_of_dvd_right (hp.vertical 1 Dp) _)

theorem loose_fee (hp:At P s v) (hs:s≤v) (hv:v≤3) (hj:Koala29.Contact.Syl.ordinary J e) :
    («X»:(Polynomial K))^loose s v e ∣ line P J := by
  by_cases h:v=3
  · subst v
    obtain ⟨h₀,h₁⟩:=last_base hp hs
    have hv₀ : 0< s := by
      by_contra hz
      apply hp.ord.high
      intro j
      by_cases hj:j=0
      · subst j
        simpa [show s=0 by omega] using hp.vertical 0 Dp
      simp [show s+1-j=0 by omega]
    refine dvd_sub (pp h₀ (hj 0) ?_) (dvd_mul_of_dvd_left ((pow_dvd_pow _ ?_).trans h₁) _)
    · unfold loose;split_ifs <;> omega
    unfold loose;split_ifs <;> omega
  by_cases h':2≤v ∧ 0<e
  · have hv':v=2:=by omega
    subst v
    rw [loose,if_neg h,if_pos h',zero_add,pow_one]
    exact dvd_sub (dvd_mul_of_dvd_right ((dvd_pow_self «X» (by omega : e-0≠0)).trans (hj 0)) _)
      (dvd_mul_of_dvd_left (mid_base hp) _)
  rw [loose,if_neg h,if_neg h']
  simp

end Seven
end
section
namespace Seven

variable {K:Type} [Field K] {P J:(Polynomial K)[X]} {s v e:ℕ}

private theorem force_two (hp:At P 2 2) (hf:fiber P≠0) (h₂:(2:(Polynomial K))≠0) :
    ¬(«X»:(Polynomial K))∣axis P := by
  have hk:=CubicFee.At_two hp hf
  have h₀:¬(«X»:(Polynomial K))∣2:=by
    intro hh
    have hu:=natDegree_le_of_dvd hh h₂
    rw [natDegree_X,show (2:(Polynomial K))=↑(2:ℕ) by norm_num,natDegree_natCast] at hu
    omega
  intro h
  have h₃:=(dvd_sub_right (dvd_mul_of_dvd_right (hp.vertical 1 Dp)
    (6*P.coeff 3))).mp h
  exact h₀ (((prime_X (R:=K)).dvd_or_dvd (((prime_X (R:=K)).dvd_or_dvd h₃).resolve_right hk)).resolve_right hk)

private theorem pair_eq (he:line P J=0) :
    axis P*curve P J=
    3*P.coeff 3*axis P*(J.coeff 0*J.coeff 0)+
    (6*P.coeff 3*(P.coeff 1*P.coeff 1)-18*P.coeff 3*P.coeff 2*P.coeff 0)*
      (J.coeff 1*J.coeff 1) := by
  unfold line axis base at he
  unfold axis curve
  linear_combination -2*P.coeff 2*J.coeff 1*he

theorem middle_fee (hp:At P 2 2) (hf:fiber P≠0) (h₂:(2:(Polynomial K))≠0)
    (he:line P J=0) (hj:Koala29.Contact.Syl.ordinary J e) :
    («X»:(Polynomial K))^(2*(e-1)+2)∣curve P J := by
  have hk:=force_two hp hf h₂
  have h₀:(«X»:(Polynomial K))∣J.coeff 0:=by
    have h':(«X»:(Polynomial K))∣axis P*J.coeff 0 := by
      rw [show axis P*J.coeff 0=base P*J.coeff 1 from sub_eq_zero.mp he]
      exact dvd_mul_of_dvd_left (mid_base hp) _
    exact ((prime_X (R:=K)).dvd_or_dvd h').resolve_left hk
  have hq:(«X»:(Polynomial K))^(e-1+1)∣J.coeff 0 := by
    by_cases hz:e=0
    · simpa [hz] using h₀
    exact (pow_dvd_pow _ (by omega : e-1+1≤e-0)).trans (hj 0)
  have h₁:(«X»:(Polynomial K))^1∣P.coeff 1:=by simpa using hp.vertical 1 Dp
  have h₃:(«X»:(Polynomial K))^2∣P.coeff 1*P.coeff 1:=pp h₁ h₁ Dp
  have h₄:(«X»:(Polynomial K))^2∣P.coeff 0:=hp.ord.low 0
  apply prime_X.pow_dvd_of_dvd_mul_left _ hk
  rw [pair_eq he]
  exact dvd_add (dvd_mul_of_dvd_right (pp hq hq (by omega)) _)
    (pp (dvd_sub (dvd_mul_of_dvd_right h₃ _) (dvd_mul_of_dvd_right h₄ _))
      (pp (hj 1) (hj 1) (le_refl _)) (by omega))

end Seven
end
section
namespace Seven

variable {K:Type} [Field K] {P J:(Polynomial K)[X]} {s v e:ℕ}

theorem tight_fee (hp:At P s v) (hs:s≤v) (hv:v≤3) (hj:Koala29.Contact.Syl.ordinary J e)
    (hf:fiber P≠0) (h₂:(2:(Polynomial K))≠0) (he:line P J=0) :
    («X»:(Polynomial K))^tight s v e ∣ curve P J := by
  by_cases h:s=2 ∧ v=2
  · obtain ⟨rfl,rfl⟩:=h
    simpa [tight] using middle_fee hp hf h₂ he hj
  have h₀:=hj 0
  have h₁:=hj 1
  have h₃:(«X»:(Polynomial K))^(if v=3 then 1 else 0)∣P.coeff 2:=by
    split
    · rename_i ht
      simpa using hp.vertical 2 (by omega)
    simp
  have h₄:=hp.ord.low 1
  rw [curve]
  refine dvd_add (dvd_sub (pp (dvd_mul_of_dvd_right h₀ _) h₀ ?_)
    (pp (pp (dvd_mul_of_dvd_right h₃ _) h₀ (le_refl _)) h₁ ?_))
    (pp (pp h₄ h₁ (le_refl _)) h₁ ?_)
  all_goals unfold tight;split_ifs <;> omega

end Seven
end
section
namespace Seven

variable {K:Type} [Field K] {P J:(Polynomial K)[X]} {N x w h H:ℕ}

private theorem sub_height {u v:(Polynomial K)} {d:ℕ} (hu:u.natDegree≤d) (hv:v.natDegree≤d) :
    (u-v).natDegree≤d := (natDegree_sub_le _ _).trans (max_le hu hv)

private theorem term {U V Vv:(Polynomial K)[X]} {A B C:ℕ} {i j l:ℕ} (n:ℕ)
    (hu:weighted U N A) (hv:weighted V N B) (hz:weighted Vv N C)
    (hi:(i+j+l)*N+H≤A+B+C) :
    ((n:(Polynomial K))*U.coeff i*V.coeff j*Vv.coeff l).natDegree+(i+j+l)*N+H≤A+B+C+H := by
  by_cases h₁:U.coeff i=0
  · simpa [h₁] using hi.trans (Nat.le_add_right _ H)
  by_cases h₂:V.coeff j=0
  · simpa [h₂] using hi.trans (Nat.le_add_right _ H)
  by_cases h₃:Vv.coeff l=0
  · simpa [h₃] using hi.trans (Nat.le_add_right _ H)
  have H₁:=hu i h₁
  have H₂:=hv j h₂
  have H₃:=hz l h₃
  have hh:=natDegree_mul_le (p:=(n:(Polynomial K))) (q:=U.coeff i)
  rw [natDegree_natCast] at hh
  have hh':=natDegree_mul_le (p:=(n:(Polynomial K))*U.coeff i) (q:=V.coeff j)
  have hh'':=natDegree_mul_le (p:=(n:(Polynomial K))*U.coeff i*V.coeff j) (q:=Vv.coeff l)
  simp only [add_mul]
  omega

theorem line_bound (hp:weighted P N (3*N+x)) (hj:weighted J N H)
    (hk:H+2*x=N+h+w) :
    (line P J).natDegree≤3*N+h+w := by
  have H₀ (n:ℕ) {i j l:ℕ} (hi:i+j+l=4) :
      ((n:(Polynomial K))*P.coeff i*P.coeff j*J.coeff l).natDegree≤3*N+h+w := by
    have he:=term (i:=i) (j:=j) (l:=l) (H:=0) n hp hp hj (by rw [hi];omega)
    rw [hi] at he
    omega
  rw [line,axis,base,sub_mul,sub_mul]
  refine sub_height (sub_height ?_ ?_)
    (sub_height ?_ ?_)
  · simpa using H₀ 6 (i:=3) (j:=1) (l:=0) rfl
  · simpa using H₀ 2 (i:=2) (j:=2) (l:=0) rfl
  · simpa using H₀ 9 (i:=3) (j:=0) (l:=1) rfl
  simpa using H₀ 1 (i:=2) (j:=1) (l:=1) rfl

theorem curve_bound (hp:weighted P N (3*N+x)) (hj:weighted J N H)
    (hk:H+2*x=N+h+w) :
    (curve P J).natDegree+3*x≤2*N+2*h+2*w := by
  have H₀ (n:ℕ) {i j l:ℕ} (hi:i+j+l=3) :
      ((n:(Polynomial K))*P.coeff i*J.coeff j*J.coeff l).natDegree≤2*H+x := by
    have he:=term (i:=i) (j:=j) (l:=l) (H:=0) n hp hj hj (by rw [hi];omega)
    rw [hi] at he
    omega
  have hv:(curve P J).natDegree≤2*H+x := by
    refine natDegree_add_le_of_degree_le (sub_height ?_ ?_) ?_
    · simpa using H₀ 3 (i:=3) (j:=0) (l:=0) rfl
    · simpa using H₀ 2 (i:=2) (j:=0) (l:=1) rfl
    simpa using H₀ 1 (i:=1) (j:=1) (l:=1) rfl
  omega

end Seven
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
namespace Seven

variable {K:Type} [Field K] {P J:(Polynomial K)[X]}

private theorem cubic_def (hp:P.natDegree=3) :
    P=C (P.coeff 0) + C (P.coeff 1) * «X» + C (P.coeff 2)*«X»^2 + C (P.coeff 3)*«X»^3 := by
  simpa [sum_range_succ] using as_sum_range_C_mul_X_pow' P (show P.natDegree<4 by omega)
private theorem linear_def (hj:J.natDegree≤1) :
    J=C (J.coeff 0)+C (J.coeff 1)*«X» := by
  simpa [sum_range_succ] using as_sum_range_C_mul_X_pow' J (show J.natDegree<2 by omega)

private theorem no_share (hp:Prime P) (hd:P.natDegree=3) (hj:J.natDegree≤1)
    (hi:J.coeff 1≠0)
    (ht:-P.coeff 3*(J.coeff 0)^3+P.coeff 2*(J.coeff 0)^2*J.coeff 1-
       P.coeff 1*J.coeff 0*(J.coeff 1)^2+P.coeff 0*(J.coeff 1)^3=0) : False := by
  let a:=P.coeff 3
  let b:=P.coeff 2
  let c:=P.coeff 1
  let i:=J.coeff 0
  let j:=J.coeff 1
  let L:=C (c*j^2-b*i*j+a*i^2)+C (b*j^2-a*i*j)*«X»+C (a*j^2)*«X»^2
  have he:J*L=P*C (j^3) := by
    have h:=congrArg (C:(Polynomial K)→+*(Polynomial K)[X]) ht
    simp only [map_add,map_neg,map_sub,map_mul,map_pow,map_zero] at h
    conv_lhs => lhs;rw [linear_def hj]
    conv_rhs => lhs;rw [cubic_def hd]
    simp only [L,a,b,c,i,j,map_sub,map_add,map_mul,map_pow]
    linear_combination -h
  have hn:J*L≠0:=by rw [he];exact mul_ne_zero hp.ne_zero (C_ne_zero.mpr (pow_ne_zero _ hi))
  have hl:=natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  rw [he,natDegree_mul hp.ne_zero (C_ne_zero.mpr (pow_ne_zero _ hi)),natDegree_C] at hl
  have hs:J.natDegree≠0 := by intro e;exact hi (coeff_eq_zero_of_natDegree_lt (by omega))
  rcases hp.dvd_or_dvd (show P∣J*L by rw [he];exact dvd_mul_right ..) with h|h
  · have :=natDegree_le_of_dvd h (left_ne_zero_of_mul hn);omega
  have :=natDegree_le_of_dvd h (right_ne_zero_of_mul hn)
  omega

theorem one_live (hp:Prime P) (hd:P.natDegree=3) (hj:J.natDegree≤1) (hn:J≠0)
    (h₃:(3:(Polynomial K))≠0) (he:line P J=0) : curve P J≠0 := by
  intro hz
  have ha:P.coeff 3≠0:=by rw [←hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp.ne_zero
  have hi:J.coeff 1≠0:=by
    intro h
    have hu:J.coeff 0≠0:=by
      intro h₀
      exact hn ((linear_def hj).trans (by rw [h₀,h];simp))
    simp only [curve,h,mul_zero,sub_zero,add_zero] at hz
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₃ ha) hu) hu hz
  refine no_share hp hd hj hi ?_
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h₃ h₃) ha)
  unfold line axis base at he
  unfold curve at hz
  linear_combination - (J.coeff 1)^2 * he + (P.coeff 2*J.coeff 1-3*P.coeff 3*J.coeff 0)*hz
end Seven
end
section
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
namespace Seven


variable {K ι:Type} [Field K] {P Q J A:(Polynomial K)[X]} {U:(Polynomial K)} {s v e x y w h N H:ℕ}
  {I:Finset ι} {site value:ι→K} {a:ι→Mark} {μ:ι→ℕ}

theorem line_payment (hi:Set.InjOn site ↑I) (r:Records I site value P Q U a)
    (hp:P.IsPrimitive) (hd:P.natDegree=3) (hj:J.natDegree≤1)
    (hx:weighted P N (3*N+x)) (hy:weighted J N H) (hk:H+2*x=N+h+w)
    (hn:line P J≠0)
    (he:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) J) (μ i-2*(a i).s)) :
    (∑i∈I,fee1 true (μ i) (a i).s (a i).r (a i).v)≤3*N+h+w := by
  refine (charge_length hn hi ?_).trans (line_bound hx hy hk)
  intro i hI
  have hm:=(r i hI).1
  have hl:=hm.bounds (moved_full (site i) (value i) hp)
  rw [moved_natDegree,hd] at hl
  rw [←xd_taylor,← (transports hd.le hj (site i) (value i)).1]
  exact loose_fee hm hl.1 hl.2.1 (he i hI)

theorem curve_payment (hi:Set.InjOn site ↑I) (r:Records I site value P Q U a)
    (hp:P.IsPrimitive) (hd:P.natDegree=3) (hj:J.natDegree≤1)
    (hx:weighted P N (3*N+x)) (hy:weighted J N H) (hk:H+2*x=N+h+w)
    (h₂:(2:(Polynomial K))≠0) (hl:line P J=0) (hn:curve P J≠0)
    (he:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) J) (μ i-2*(a i).s)) :
    (∑i∈I,fee1 false (μ i) (a i).s (a i).r (a i).v)+3*x≤2*N+2*h+2*w := by
  refine (Nat.add_le_add_right (charge_length hn hi ?_) _).trans (curve_bound hx hy hk)
  intro i hI
  have hm:=(r i hI).1
  have hf:=moved_full (site i) (value i) hp
  have hv:=hm.bounds hf
  rw [moved_natDegree,hd] at hv
  obtain ⟨h₁,h₃⟩:=transports hd.le hj (site i) (value i)
  rw [←xd_taylor,←h₃]
  exact tight_fee hm hv.1 hv.2.1 (he i hI) hf h₂ (by rw [h₁,hl,map_zero])

end Seven
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
namespace Seven


variable {K ι:Type} [Field K] {P Q J A:(Polynomial K)[X]} {U:(Polynomial K)} {s v e x y w h N H:ℕ}
  {I:Finset ι} {site value:ι→K} {a:ι→Mark} {μ:ι→ℕ}

def Certified {ι:Type} (I:Finset ι) (μ:ι→ℕ) (N h m:ℕ) :=
  ∃ b a x w, Ticket b I μ N h m a x w

variable {E:(Polynomial K)[X]} {m:ℕ}

theorem finish (hi:Set.InjOn site ↑I) (r:Records I site value P Q U a)
    (hp:P.IsPrimitive) (hq:Q.IsPrimitive) (hd:P.natDegree=3) (hd':Q.natDegree=3)
    (hr:Irreducible P) (h₂:(2:(Polynomial K))≠0) (h₃:(3:(Polynomial K))≠0)
    (hs:∀i∈I,(a i).good 3 3 (μ i))
    (hb:x+y+(∑i∈I,(a i).t)≤h) (hx:Aster71.Plane.Cramer.crest N P=3*N+x) (hy:weighted Q N (3*N+y))
    (hf:(∑i∈I,(a i).fee)≤6*N+4*x)
    (hu:(∑i∈I,work (a i))+4*x+6*(∑i∈I,(a i).t)+3*w≤9*N+6*h)
    (hk:(∑i∈I,(a i).boost (μ i)) ≤ m+3*w)
    (hz:(∑i∈I,(a i).crux 3)≤3*N+4*x)
    (hne:E≠0) (he:P^2∣E) (heq:IsRelPrime Q E) (he₀:E.natDegree≤7)
    (he₁:weighted E N (7*N+h+w))
    (ho:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) E) (μ i)) :
    Certified I μ N h m := by
  obtain ⟨J,hJ⟩:=he
  rw [hJ] at hne ho he₀ he₁ heq
  have hn:=right_ne_zero_of_mul hne
  rw [natDegree_mul (left_ne_zero_of_mul hne) hn,natDegree_pow,hd] at he₀
  rw [←crest_weighted_iff,crest_mul (left_ne_zero_of_mul hne) hn,pow_two,
    crest_mul hp.ne_zero hp.ne_zero,hx] at he₁
  have hj:J.natDegree≤1:=by omega
  have hH:N+h+w-2*x+2*x=N+h+w:=by omega
  have h₀:weighted P N (3*N+x):=crest_weighted_iff.mp hx.le
  have h₁:weighted J N (N+h+w-2*x):=crest_weighted_iff.mp (by omega)
  have ht (i:ι) (hI:i∈I) : Koala29.Contact.Syl.ordinary (moved (site i) (value i) J) (μ i-2*(a i).s):=by
    refine exact_cut ((r i hI).1.ord.pow 2) ?_
    rw [←map_pow,←map_mul]
    exact ho i hI
  by_cases hl:line P J=0
  · have hz':=one_live hr.prime hd hj hn h₃ hl
    refine ⟨false,a,x,w,hs,by omega,hf,hu,hk,?_,?_⟩
    · exact curve_payment hi r hp hd hj h₀ h₁ hH h₂ hl hz' ht
    simpa only [fee2,if_false,Bool.false_eq_true,Mark.crux,zero_mul,add_zero] using hz
  refine ⟨true,a,x,w,hs,by omega,hf,hu,hk,?_,?_⟩
  · simpa using line_payment hi r hp hd hj h₀ h₁ hH hl ht
  simpa using right_fee hi r hq hd' hj hy h₁ hH hb (heq.of_dvd_right (dvd_mul_left ..)) ht

end Seven
end
end
section
open Polynomial Filter
open scoped Classical
open Tensor Koala29.Contact.Syl Finset
variable {p q N h : ℕ} {ι : Type}
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433] {B : Form4 k} {T : Fin 4 → Fin 4 → k[X]} {w : ℕ}
    {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
    {H : k[X][X]} {D A : (R k)[X]} {F : R k} {m : ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem Parts.grantSeven (z:Parts I site value B w H D F) (g:Plucker B T w)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hi:Set.InjOn site ↑I) (hd:(liftPlane H).natDegree=3) (he:D.natDegree=3)
    (hs₀:Solid H) (hs₁:Irreducible (liftPlane H))
    (hc:gates I (fun i=>Aster71.Plane.Cramer.incl k (site i)) (fun i=>Aster71.Plane.Cramer.incl k (value i)) μ A (polar k B))
    (hh:weighted (polar k B) N ((3+3+1)*N+h-N))
    (ht:∀j:ℕ,0<j → j≤6 → (j:Frozen k)≠0)
    (hf:IsRelPrime (liftPlane H) (liftPlane H).derivative)
    (hy:(I.filter fun i=>boundPoint (liftPlane H*D) D F (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i))
      (μ i)).card ≤ m+3*w)
    {E:(R k)[X]} (hne:E≠0) (hE:liftPlane H^2∣E) (heq:IsRelPrime D E)
    (he₀:E.natDegree≤7) (he₁:weighted E N (7*N+h+w))
    (ho:∀i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) E) (μ i)) :
    Seven.Certified I μ N h m := by
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy hxy => hi hx hy ((Aster71.Plane.Cramer.incl k).injective hxy)
  rw [z.eq] at hc hh
  obtain ⟨x',y,hx',hy',h₁,h₂⟩ := divide_weight1 z.hp.ne_zero z.hq.ne_zero z.hu hd he hh
  obtain ⟨a,ha⟩ := records z.hp z.hq I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) F
  obtain ⟨h₃,h₄⟩:=ha.call z.hp z.hq hd he z.hu Dp hc
  have hlo:=crest_floor (N:=N) z.hp.ne_zero
  rw [hd] at hlo
  obtain ⟨x,hx⟩:=Nat.exists_eq_add_of_le hlo
  rw [←crest_weighted_iff,hx] at hx'
  have h₅:=crest_weighted_iff.mp hx.le
  have hc₂:(2:(R k))≠0:=by
    have hh₂:(2:Frozen k)≠0:=by simpa using ht 2 Dp Dp
    simpa only [map_ofNat] using (C_ne_zero.mpr hh₂)
  have hc₃:(3:(R k))≠0:=by
    have hh₃:(3:Frozen k)≠0:=by simpa using ht 3 Dp Dp
    simpa only [map_ofNat] using (C_ne_zero.mpr hh₃)
  have h₆:(∑i∈I,(a i).t)≤F.natDegree:=by
    refine charge_length z.hu hi' ?_
    intro i hI
    rw [(ha i hI).2.2]
    exact pow_rootMultiplicity_dvd F _
  refine Seven.finish hi' ha z.hp z.hq hd he hs₁ hc₂ hc₃ h₃ (by omega) hx hy' ?_ ?_
    (h₄.trans hy) ?_ hne hE heq he₀ he₁ ho
  · have hv:=ha.stat hi' z.hp hd h₅ (fun _=>ht 3 Dp Dp) (fun _=>hf)
    omega
  · obtain ⟨W,σ,hσ,hw,hw₀,hI,hp,hq⟩:=g.pair (I.image site) hb
    have h₇:=z.eq.trans (mul_left_comm (C F) (liftPlane H) D)
    rw [h₇,Polynomial.map_mul,lift_fixed _ hσ] at hp hq
    exact Seven.joint σ (fun i _=>⟨hσ (site i),hσ (value i)⟩) hi' z.hp z.hq z.hu hd he hs₁ ha
      hw₀ (fun i h=>hI _ (mem_image_of_mem _ h)) (hp.strip z.hp hw) hq h₅ h₁ (by omega)
  have ht' : H.natDegree=3 := (lift_nat H).symm.trans hd
  have hC : ((2+1:ℕ):k)≠0 := by rw [Ne,CharP.cast_eq_zero_iff k 2130706433];decide
  exact Records.center ha z.hp (p:=2) ht' Dp hC (ht 3 Dp Dp) hi' h₅ hs₀

end
section
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Sieve Koala29.Contact.Syl Tensor
open MvPolynomial (degreeOf)
open QuadTaylor.Singular.Fine.Arrow (Firm)
open scoped Classical
variable {k ι : Type} [Field k] [CharP k 2130706433] [Infinite k]
    {Γ : Finset k} {g : k → k[X]} {S T : k → k} {I : Finset ι} {site value : ι → k}
    {A B : Form4 k} {e w r m p q : ℕ} {W : Fin 4 → Fin 4 → k[X]}
    {H : k[X][X]} {D E : (R k)[X]} {F : R k} {μ : ι → ℕ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
theorem Parts.sevenRiver (z : Parts I site value B w H D F)
    (h : Firm Γ g S T I site value A B) (hp : Plucker B W w)
    (t : Track A B E w) (he : 4≤e) (he' : e≤6)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hB : (polar k B).natDegree=e)
    (hn : IsRelPrime D E) (hp' : (liftPlane H).natDegree=3) (hq' : D.natDegree=3)
    (hs₀:Solid H) (hs₁:Irreducible (liftPlane H))
    (hE : E ≠ 0) (hsq : liftPlane H ^ 2 ∣ E)
    (u v : Frame) (hu : u.ready e) (hv : v.ready e) :
    ∃ (μ : ι→ℕ) (r m : ℕ), (∀i∈I,μ i≤e+2) ∧ 178305≤I.card ∧
      Seven.Certified I μ 132162 r m ∧
      u.draw I μ (e+1) r m ∧ v.draw I μ (e+1) r m := by
  have h₁ : liftPlane H * D ∣ polar k B :=
    z.eq.symm ▸ dvd_mul_left (liftPlane H * D) (Polynomial.C F)
  have h₂ := (dvd_mul_right (liftPlane H) D).trans h₁
  have hs := h.simple_all hd (by omega) (by omega) (by rw [hB]) h₁ (z.hp.mul z.hq)
  have hs' := h.simple_all hd (by omega) (by omega) (by rw [hB]) h₂ z.hp
  have hd' : (liftPlane H).natDegree+D.natDegree=e := by
    rwa [z.eq,natDegree_C_mul z.hu,natDegree_mul z.hp.ne_zero z.hq.ne_zero] at hB
  have hw' : (liftPlane H*D).natDegree=e :=
    (natDegree_mul z.hp.ne_zero z.hq.ne_zero).trans hd'
  have hA : (polar k A).natDegree≤e+1 := by rw [polar_natDegree];omega
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hm := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  have ht : (e+1)*132162≤altitude 132162 (law A B) := hd ▸ law_altitude A h.live 132162
  rw [mul_comm] at ht
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ht
  have h₃ := z.extended t h.num.2 h.den.2 h.sites rfl rfl (by omega)
    (by rw [hd'];exact hA) (polar_prime h.reduced) (Tensor.small_degree (by omega) (by omega))
    hs hn (mul_ne_zero (u.bar_ne I site) (v.bar_ne I site))
    (h.size.trans (by decide : 262144≤2*132162)) (μ:=μ) (fun i _ => (hμ i).1)
  dsimp only at h₃
  rw [hd'] at h₃
  obtain ⟨f,hf,hq,hl,hk,hU,hZ,hc⟩ := h₃
  rw [Polynomial.map_mul,IsCoprime.mul_left_iff] at hZ
  have hu' : 178305≤I.card := by
    have := h.large
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits a ha).trans (card_filter_le ..)
  obtain ⟨ha,_⟩ := h.sieve_data hd hμ
  refine ⟨μ,r,min f.natDegree (2*132162),hm,hu',?_,?_,?_⟩
  · obtain ⟨hx,hy⟩ := polar_weights A B 132162
    rw [hr,mul_comm 132162] at hx hy
    obtain ⟨o⟩ := t.orbit h.num.2 h.den.2
    have he₀ : e=6 := by omega
    have ho : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) E) (μ i) := by
      intro i hI
      by_cases hz : μ i=0
      · rw [hz]
        exact ordinary_zero _
      apply o.radial
      simpa [show μ i-1+2=μ i+1 by omega] using (center_contact_pow (hμ i).1).2.2 (by omega)
    refine z.grantSeven hp h.den.2 h.sites hp' hq' hs₀ hs₁
      (fun i _ => center_contact_pow (hμ i).1) (by rw [he₀] at hy;exact hy)
      (fun j hl hu => Tensor.small_degree hl (by omega)) hs' ?_ hE hsq hn
      (o.dash (by rw [he₀] at hA;exact hA)) (o.weight (by rw [he₀] at hx;exact hx)) ho
    rwa [hq'] at hc
  · exact u.pull hu h hd ha hu' hr
      (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.1 u.L 132162)
  exact v.pull hv h hd ha hu' hr
    (Gulf.grant hf (by omega) hw' z.eq hA hq hl hk hU hZ.2 v.L 132162)
end
section
open Polynomial Filter Finset Tensor Koala29.Contact.Syl
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
namespace Seven

abbrev Test (w:Bill) (b:Bool) (v : ℕ → ℕ) :=
  ∀ u : Fin (9), ∀ s l : Fin 4, ∀ r j : Fin 4, ∀ z : Bool,
    s.val ≤ l.val → (s.val=0 → l.val=0) → r.val ≤ j.val → (r.val=0 → j.val=0) →
    (z=true → u.val-1 ≤ s.val+r.val ∧ u.val ≤ l.val+j.val) →
    v u.val ≤ w.charge b u.val ⟨s,r,l,j,minimumT u s r z⟩

theorem Test.le {w:Bill} {b:Bool} {v : ℕ → ℕ} (hc : Test w b v) {u : ℕ} {a : Mark}
    (hu : u ≤ 8) (ha : a.good 3 3 u) :
    v u ≤ w.charge b u a := by
  obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,h₇,h₈⟩ := ha
  specialize hc ⟨u,by omega⟩ ⟨a.s,by omega⟩ ⟨a.v,by omega⟩
    ⟨a.r,by omega⟩ ⟨a.l,by omega⟩
  dsimp only at hc
  by_cases ht : a.t=0
  · have hh := hc true h₁ h₃ h₄ h₆ (fun _ => ⟨by omega,h₈ ht⟩)
    simpa only [minimumT,if_true,← ht] using hh
  have hh := hc false h₁ h₃ h₄ h₆ (by simp)
  have h' : minimumT u a.s a.r false ≤ a.t := by simp [minimumT];omega
  have hn : minimumT u a.s a.r false ≠ 0 := by simp [minimumT]
  refine hh.trans ?_
  simp only [Bill.charge,Mark.fee,work,Mark.boost,ht,hn,
    false_and,and_false,if_false]
  have h := Nat.mul_le_mul_left w.t h'
  omega

section
variable {ι : Type} {I : Finset ι} {μ : ι → ℕ} {h m f g c x w : ℕ}
    {u v : Frame} {z : Bill} {b:Bool} {a:ι→Mark} {r : ℕ → ℕ}

theorem Ticket.dual (q : Ticket b I μ 132162 h m a x w)
    (hu : ∀i∈I,μ i≤8)
    (h₁ : u.draw I μ 7 h m) (h₂ : v.draw I μ 7 h m)
    (hb : z.valid b) (hc : Test z b r)
    (hf : ∀ i:ℕ, i ≤ 8 →
      f*u.right 7 i + g*v.right 7 i ≤
      f*u.left 7 i + g*v.left 7 i + r i + c) :
    f*u.start 7 h m I.card + g*v.start 7 h m I.card ≤
    f*u.finish 7 h I.card + g*v.finish 7 h I.card +
      z.total b 132162 h m + I.card*c := by
  have ht := q.sum hb
  have h₃ := sum_le_sum (s:=I) fun i hi => (hf _ (hu i hi)).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (hc.le (hu i hi) (q.sites i hi)) _) _)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at h₃
  unfold Frame.draw at h₁ h₂
  have h₄ := Nat.mul_le_mul_left f h₁
  have h₅ := Nat.mul_le_mul_left g h₂
  simp only [mul_add] at h₄ h₅
  omega
end

end Seven
end
end Aster71.Plane.Cramer.Flux
end
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.Cramer.Flux
open Polynomial Filter Finset Tensor Koala29.Contact.Syl
open scoped Classical
namespace Seven

private def u : Frame := ⟨65,59,10522,46,140,18⟩
private def v : Frame := ⟨232,226,10265,168,289,0⟩
private def b : Bill := ⟨8065913123961121792,10511485971354523648,7389074706594675712,3104959209955016192,4943501836903001520,83296048064565814599,17122173026483656519⟩
private def r (i:ℕ) := [0,0,8065913123961121792,18559947018212541360,42098300027534292400,87231751068102571440,131186045821986225584,208341983708159545159,267091879930037382471].getD i 0

private theorem test : Test b true r := by decide +kernel
private theorem check (i:ℕ) (hi:i≤8) :
    62004479*u.right 7 i + 32508250*v.right 7 i ≤
    62004479*u.left 7 i + 32508250*v.left 7 i + r i + 62938841031673477805782 := by
  interval_cases i <;> decide +kernel

variable {ι:Type} {I:Finset ι} {μ:ι→ℕ} {a:ι→Mark} {x w h m:ℕ}

theorem Ticket.odd7 (q:Ticket true I μ 132162 h m a x w)
    (hu : ∀i∈I,μ i≤8) (hl : 178305≤I.card) (hs : I.card≤262144)
    (h₁ : Frame.draw ⟨65,59,10522,46,140,18⟩ I μ 7 h m)
    (h₂ : Frame.draw ⟨232,226,10265,168,289,0⟩ I μ 7 h m) : False := by
  have ht := q.dual (u:=u) (v:=v) hu h₁ h₂ (by decide : b.valid true) test check
  norm_num [Frame.start,Frame.finish,slice,cells,degrees,toll,tri,sq,price,b,Bill.total,u,v] at ht
  omega

end Seven
end Aster71.Plane.Cramer.Flux
end
