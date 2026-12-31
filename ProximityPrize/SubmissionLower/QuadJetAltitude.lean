import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import Mathlib.Data.Nat.Prime.Factorial
import ProximityPrize.SubmissionLower.ContactOrders
import ProximityPrize.SubmissionLower.QuadLoomSmallCenter
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.BigOperators.Fin
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
section
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
private theorem cost_mono {d δ N H R : ℕ} (h₀ : 1≤d) (h : d≤δ) (hc : N*δ≤H)
    (hp : R + d^2*N ≤ (2*d-1)*H) : R + δ^2*N ≤ (2*δ-1)*H := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
  have hh := Nat.mul_le_mul_left (2*e) hc
  have he : (d+e)^2*N ≤ d^2*N+2*e*H := by
    refine le_trans ?_ (Nat.add_le_add_left hh _)
    have ht : (d+e)^2*N + e^2*N = d^2*N+2*e*(N*(d+e)) := by ring
    omega
  exact (Nat.add_le_add_left he R).trans (by
    rw [←add_assoc,show 2*(d+e)-1=2*d-1+2*e by omega,add_mul]
    exact Nat.add_le_add_right hp _)

def charge (j : ℕ) := (j-1)^2-(j-1)-1

theorem circle_resultant [CharP k 2130706433] (hp : Prime F) (hd : degreeOf 1 F=2)
    (hs : Set.InjOn site ↑I) (μ : α → ℕ)
    (hμ : ∀ i∈I,C (px-pc (site i))^(μ i) ∣ tube (site i) (value i) F) (N : ℕ) :
    (∑ i∈I,charge (μ i)) + (weightedTotalDegree total F)^2*N ≤
       (2*weightedTotalDegree total F-1)*altitude N F ∧
      ∀i∈I, μ i≤weightedTotalDegree total F+2 := by
  let E := FractionRing (Polynomial k)
  let κ := algebraMap (Polynomial k) E
  let e := κ.comp pc
  let ξ := κ px
  let A := start e ξ F
  let B := finish e ξ F
  let d := max (degreeOf 1 A) (degreeOf 1 B+1)
  obtain ⟨hr,hb⟩ : IsRelPrime A B ∧ B≠0 := split_reduced hp hd
  have hw : d ≤ weightedTotalDegree total F := by
    let n := altitude 0 F+1
    have h := law_altitude A hb n
    change d*n≤altitude n (law (start e ξ F) (finish e ξ F)) at h
    rw [←split_law e ξ hd] at h
    have hh := h.trans ((split_altitude e ξ hd n).trans (alt_shift F n))
    by_contra! h'
    have hg := Nat.mul_le_mul_right n (show weightedTotalDegree total F+1≤d from h')
    rw [add_mul,one_mul,mul_comm (weightedTotalDegree total F)] at hg
    unfold n at *
    omega
  have hi : Set.InjOn (fun i => e (site i)) ↑I := fun _ hx _ hy he => hs hx hy (e.injective he)
  obtain ⟨hl,hu⟩ := contact_budget (value:=fun i => e (value i)) (δ:=d)
    (μ:=fun i => μ i-1) hr hb rfl hi (fun i hx => split_power e ξ hd (hμ i hx))
  refine ⟨cost_mono (show 1≤d by unfold d;omega) hw (min_altitude F N) ?_,?_⟩
  · have hm := (resultant_altitude (A:=A) (δ:=d) hb rfl N).1
    have hc : altitude N (law A B) ≤ altitude N F := by
      rw [show law A B=splitLine e ξ F from (split_law e ξ hd).symm]
      exact split_altitude e ξ hd N
    exact (Nat.add_le_add_right hl _).trans (hm.trans (Nat.mul_le_mul_left _ hc))
  intro i hx
  have := hu i hx
  omega

end
section
open Polynomial Koala29.Contact.Syl
variable {K : Type} [Field K] {P Q R : Polynomial (Polynomial K)} {n b : ℕ}
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
def rise (b n : ℕ) :=
  if n≤b then 0 else if n≤b+2 then 1 else max 2 (n-b-2)

structure Second (P Q R : Polynomial (Polynomial K)) (n : ℕ) : Prop where
  leading : Koala29.Contact.Syl.ordinary P (n-2)
  middle : Koala29.Contact.Syl.ordinary (Polynomial.X*P+Polynomial.X*P+pc px*Q) n
  low : Koala29.Contact.Syl.ordinary (Polynomial.X*(Polynomial.X*P+pc px*Q)+pc (px^2)*R) (n+2)

theorem Second.coefficient (h : Second P Q R n) (b : ℕ) :
    (px : Polynomial K)^(rise b n) ∣ P.coeff b := by
  have ha := h.leading b
  have hb := h.middle (b+1)
  have hc := h.low (b+1+1)
  rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_X_mul,Polynomial.coeff_C_mul] at hb
  rw [Polynomial.coeff_add,Polynomial.coeff_X_mul,Polynomial.coeff_add,
    Polynomial.coeff_X_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul] at hc
  unfold rise
  split
  · simp
  rename_i hn
  split
  · rw [pow_one]
    have hv := dvd_trans (dvd_pow_self _ (by omega : n+2-(b+1+1)≠0)) hc
    simpa only [add_sub_cancel_right] using dvd_sub
      (dvd_sub hv (dvd_mul_of_dvd_left (dvd_pow_self px (by decide : 2≠0)) (R.coeff (b+1+1))))
      (dvd_mul_right px (Q.coeff (b+1)))
  · by_cases hlarge : 2≤n-b-2
    · rw [max_eq_right hlarge,show n-b-2=n-2-b by omega]
      exact ha
    rw [max_eq_left (by omega)]
    have hd := dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ n-(b+1))) hb
    have he := dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ n+2-(b+1+1))) hc
    convert dvd_sub hd (dvd_sub he (dvd_mul_right (px^2) (R.coeff (b+1+1)))) using 1
    ring

theorem Second.leading_pow {a r : K} {Q R : Polynomial (Polynomial K)}
    (h : Second (moved a r P) Q R n) :
    (px-pc a)^rise P.natDegree n ∣ P.leadingCoeff := by
  have he := h.coefficient P.natDegree
  have hd : (moved a r P).coeff P.natDegree = taylor a P.leadingCoeff := by
    have hd : (P.map (taylorAlgHom a).toRingHom).natDegree = P.natDegree :=
      natDegree_map_eq_of_injective (f:=(taylorAlgHom a).toRingHom) (taylor_injective a) P
    rw [moved_def,← hd,coeff_taylor_natDegree,Polynomial.leadingCoeff,hd,Polynomial.coeff_map]
    rfl
  rw [hd] at he
  obtain ⟨p,hp⟩ := he
  refine ⟨taylor (-a) p,?_⟩
  have hz := congrArg (taylor (-a)) hp
  simpa only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
    map_neg,← sub_eq_add_neg] using hz

end
end
section
open Cramer
open Polynomial Koala29.Contact.Syl QuadTaylor.Euler.Simple
variable {k : Type} [Field k] {μ : ℕ} {α r : k}
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
private def crossing (α : k) (w v : (Frozen k)[X][X]) : Poly k →+* (Frozen k)[X][X] :=
  MvPolynomial.eval₂Hom
    (Polynomial.eval₂RingHom (C.comp (C.comp (Aster71.Plane.Cramer.incl k))) (C («X» + C (Aster71.Plane.Cramer.incl k α))))
    ![w,v,C (C (algebraMap (Salt k) (Frozen k) (mx 0))),
      C (C (algebraMap (Salt k) (Frozen k) (mx 1)))]

private theorem crossing_dx (α : k) (w v : (Frozen k)[X][X]) :
    crossing α w v (mc («X»-C α)) = C «X» := by
  rw [map_sub,map_sub]
  simp [crossing]
  ring

private theorem crossing_embed (α r : k) (w v : (Frozen k)[X][X])
    (hv : C «X» * v + (C «X»)^2*w = C «X» * «X») (A : Four k) :
    crossing α w v (tube α r (embed k A)) =
      (moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r) (polar k A)).comp (C «X» * «X») := by
  have he : (crossing α w v).comp ((tube α r).comp (embed k)) =
      (compRingHom (C «X» * «X»)).comp ((moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r)).comp (polar k)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [crossing,tube,embed,polar,moved_cast]
    intro i
    fin_cases i
    · simp [crossing,tube,embed,polar,moved_cast]
    · have hx : moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r) «X» = «X» + C (C (Aster71.Plane.Cramer.incl k r)) := by
        rw [moved_def,map_X,taylor_X]
      simp [crossing,tube,embed,polar,hx,add_comp]
      have hd := crossing_dx α w v
      simp [crossing] at hd
      rw [hd,add_assoc,hv,add_comm]
    · simp [crossing,tube,embed,polar,moved_cast]
    · simp [crossing,tube,embed,polar,moved_cast]
  exact DFunLike.congr_fun he A

private theorem second_of_cross {K : Type} [Field K] {P Q R : K[X][X]}
    (h₀ : (C «X»)^(μ-2) ∣ P.comp (C «X»*«X»))
    (h₁ : (C «X»)^(μ-1) ∣ Q.comp (C «X»*«X»)+2*P.comp (C «X»*«X»)*«X»)
    (h₂ : (C «X»)^μ ∣ R.comp (C «X»*«X»)+Q.comp (C «X»*«X»)*«X»+P.comp (C «X»*«X»)*«X»^2) :
    Second P Q R μ := by
  refine ⟨ordinary_of_dilate h₀,ordinary_of_dilate ?_,ordinary_of_dilate ?_⟩
  · cases μ with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one] at h₁
      rw [pow_succ',add_comp,add_comp,mul_comp,mul_comp,X_comp,C_comp]
      convert mul_dvd_mul_left (C «X») h₁ using 1
      ring
  · simp only [add_comp,mul_comp,X_comp,C_comp,pow_comp,map_pow,pow_add]
    convert mul_dvd_mul_right h₂ ((C «X»)^2) using 1
    ring

private theorem sections {F : Poly k} (h : mc («X»-C α)^μ ∣ tube α r F) :
    (C «X»)^μ ∣ crossing α 0 «X» (tube α r F) := by
  have he := map_dvd (crossing α 0 «X») h
  rw [map_pow,crossing_dx] at he
  exact he

theorem contact_second [CharP k 2130706433] {F : Poly k} (hd : MvPolynomial.degreeOf 1 F=2)
    (h : mc («X»-C α)^μ ∣ tube α r F) :
    Second (moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r) (polar k (lead F)))
      (moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r) (polar k ((velocity k F).coeff 1)))
      (moved (Aster71.Plane.Cramer.incl k α) (Aster71.Plane.Cramer.incl k r) (polar k ((velocity k F).coeff 0))) μ := by
  let A := (velocity k F).coeff 0
  let B := (velocity k F).coeff 1
  let D := lead F
  have hF : F=embed k A+embed k B*mx 1+embed k D*mx 1^2 := by
    have he := Polynomial.as_sum_range_C_mul_X_pow (velocity k F)
    rw [veldeg F,hd] at he
    simp only [D,lead,leadingCoeff,veldeg F,hd]
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,
      pow_one,map_add,map_mul,map_pow,from_C,from_X,RingEquiv.symm_apply_apply] using
        congrArg (velocity k).symm he
  have hz (P : Four k) : MvPolynomial.pderiv 1 (embed k P)=0 :=
    part_static (Nat.eq_zero_of_le_zero (degree_embed P 1))
  have h₁ : MvPolynomial.pderiv 1 F=embed k B+2*embed k D*mx 1 := by
    rw [hF]
    simp [MvPolynomial.pderiv_mul,hz,MvPolynomial.pderiv_X,MvPolynomial.pderiv_pow] <;> ring
  have h₂ : MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 F)=2*embed k D := by
    rw [h₁]
    simp [two_mul,MvPolynomial.pderiv_mul,hz,MvPolynomial.pderiv_X] <;> ring
  have hcross (P : Four k) := crossing_embed α r 0 «X» (by ring) P
  have hvel : crossing α 0 «X» (tube α r (mx 1)) = «X» := by simp [crossing,tube]
  have hn : (2:k)≠0 := by
    exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  apply second_of_cross
  · have ht := tube_part (tube_part h)
    rw [Nat.sub_sub,h₂] at ht
    have hh : IsUnit (2:Poly k) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hn).map ((mc).comp C : k →+* Poly k)
    rw [map_mul] at ht
    have hc := sections ((hh.map (tube α r)).dvd_mul_left.mp ht)
    rw [hcross] at hc
    exact hc
  · have ht := sections (tube_part h)
    rw [h₁] at ht
    simp only [map_add,map_mul,map_ofNat,hcross,hvel] at ht
    exact ht
  have ht := sections h
  rw [hF] at ht
  simp only [map_add,map_mul,map_pow,hcross,hvel] at ht
  exact ht

end
section
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
def lowerDegree (F : Poly k) := (polar k (lead F)).natDegree

theorem lead_height (hf : F≠0) (hd : degreeOf 1 F=2) (N : ℕ) :
    (polar k (lead F)).leadingCoeff.natDegree+(lowerDegree F+2)*N≤altitude N F := by
  have he : (velocity k F).coeff 2=lead F := by rw [lead,Polynomial.leadingCoeff,veldeg,hd]
  have hp : polar k (lead F)≠0 := (map_ne_zero_iff _ (polar_injective k)).mpr (lead_ne hf)
  have h := polar_height F N 2 (lowerDegree F)
    (by rw [he,lowerDegree,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hp)
  rwa [he,lowerDegree,Polynomial.coeff_natDegree] at h

theorem lead_weight (hf : F≠0) (hd : degreeOf 1 F=2) :
    lowerDegree F+2 ≤ weightedTotalDegree total F := by
  let n := altitude 0 F+1
  have hh := (lead_height hf hd n).trans (alt_shift F n)
  by_contra! he
  have h := Nat.mul_le_mul_right n (show weightedTotalDegree total F+1 ≤ lowerDegree F+2 from he)
  rw [add_mul,one_mul,mul_comm (weightedTotalDegree total F)] at h
  unfold n at *
  omega

theorem contact_rise [CharP k 2130706433] (hf : F≠0) (hd : degreeOf 1 F=2)
    (hs : Set.InjOn site ↑I) (μ : α → ℕ)
    (hμ : ∀ i∈I,C (px-pc (site i))^(μ i) ∣ tube (site i) (value i) F) (N : ℕ) :
    (∑ i∈I,rise (lowerDegree F) (μ i)) + (lowerDegree F+2)*N ≤ altitude N F := by
  have hp : polar k (lead F)≠0 := (map_ne_zero_iff _ (polar_injective k)).mpr (lead_ne hf)
  have hi : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hu _ hv e => hs hu hv ((Aster71.Plane.Cramer.incl k).injective e)
  exact (Nat.add_le_add_right (charge_length (Polynomial.leadingCoeff_ne_zero.mpr hp) hi
    (fun i h => (contact_second hd (hμ i h)).leading_pow)) _).trans (lead_height hf hd N)

def SmallPrice (δ b : ℕ) : Prop :=
  let K := cells (432-δ) 114 3499
  let q := fun i => rise b i*K + toll (432-δ) 114 3499 (246-i)
  let e := (Finset.univ : Finset (Fin 8)).sup fun i => toll 432 116 3500 246 - q i.val
  132162*degrees 432 116 3500 + 262144*e <
    (b+2)*132162*K + 132162*degrees (432-δ) 114 3499 +
      246*178305*(cells 432 116 3500-K)

private instance (δ b : ℕ) : Decidable (SmallPrice δ b) := by unfold SmallPrice;infer_instance

private theorem prices {δ b : ℕ} (hb : b+2≤δ) (hd : δ≤5) : SmallPrice δ b := by
  have chk : ∀ (x y : Fin 6),y.val+2≤x.val → SmallPrice x.val y.val := by decide +kernel
  exact chk ⟨δ,by omega⟩ ⟨b,by omega⟩ hb

private theorem small_count {K R a b m h J P «X» M : ℕ}
    (hu : a+P≤h) (hr : h*K+b+J≤R+M*m)
    (he : M*m≤P*K+J+M*«X») (hm : M≤262144) (hc : R+262144*«X»<a*K+b) : False := by
  have hg := Nat.mul_le_mul_right K hu
  rw [add_mul] at hg
  have hh := Nat.mul_le_mul_right «X» hm
  omega

private theorem small_index (m : ℕ) (q : ℕ → ℕ) (u : ℕ) (hu : u<8) :
    m ≤ q u + (Finset.univ : Finset (Fin 8)).sup (fun i => m - q i.val) := by
  have ht := Finset.le_sup (f:=fun i : Fin 8 => m-q i.val) (mem_univ (⟨u,hu⟩ : Fin 8))
  change m - q u ≤ _ at ht
  omega

theorem Scene.six [CharP k 2130706433] (h : Scene Γ g S T I site value F) :
    6≤weightedTotalDegree total F := by
  by_contra! he
  let δ := weightedTotalDegree total F
  let b := lowerDegree F
  have hδ : δ≤5 := by unfold δ;omega
  obtain ⟨μ,hμ,hres⟩ := h.costs
  have hμ₁ (i) (hi : i∈I) := (hμ i).1
  have hx := contact_rise h.prime.ne_zero h.velocity h.sites μ hμ₁ 132162
  have hu := (circle_resultant h.prime h.velocity h.sites μ hμ₁ 132162).2
  have hv : bound δ 432 116 3500 < Γ.card := by
    refine lt_of_lt_of_le ?_ h.count
    unfold bound
    omega
  have hc := hres 432 116 3500 (246*178305) 246 (fun _=> 246) (fun _ _ => le_rfl)
    (show δ≤432 by omega) Dp Dp (show 114≤432-δ by omega) Dp
    hv (by
      intro z hz
      simp only [sum_const,smul_eq_mul]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (h.hits z hz))
  let K := cells (432-δ) 114 3499
  let q := fun i => rise b i*K + toll (432-δ) 114 3499 (246-i)
  let e := (Finset.univ : Finset (Fin 8)).sup fun i => toll 432 116 3500 246 - q i.val
  have hi : I.card*toll 432 116 3500 246 ≤ (∑i∈I,rise b (μ i))*K +
      (∑i∈I,toll (432-δ) 114 3499 (246-μ i)) + I.card*e := by
    have h₀ (i) (hi : i∈I) : toll 432 116 3500 246 ≤ q (μ i)+e := by
      have hh : μ i<8 := (hu i hi).trans_lt (by change δ+2<8;omega)
      exact small_index _ q _ hh
    simpa only [q,sum_const,smul_eq_mul,sum_add_distrib,←Finset.sum_mul] using
      Finset.sum_le_sum (s:=I) h₀
  rw [sum_const,smul_eq_mul,add_assoc (_*_) (132162*_)] at hc
  rw [add_comm] at hx
  exact small_count hx hc hi h.size (by
    have hp := prices (lead_weight h.prime.ne_zero h.velocity) hδ
    unfold SmallPrice at hp
    simpa only [add_assoc] using hp)

end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Cramer.Circle
open Finset Cubic.Grid.Arc
open scoped Classical
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
def PoleGap (δ D B L : ℕ) :=
  cells D B L - cells (D-δ) (B-2) (L-1)

def rebate (δ D B L n k p u : ℕ) :=
  (k*PoleGap δ (D+p) B L + toll D B L (n+k) + toll (D+p) B L (n+p)
      + toll (D+p-δ) (B-2) (L-1) (n+k+p-u)) -
    (k*PoleGap δ D B L + toll (D+p) B L (n+k+p)
      + (toll (D-δ) (B-2) (L-1) (n+k-u) + toll (D+p-δ) (B-2) (L-1) (n+p-u)))

def PoleFee (δ D B L n k p : ℕ) :=
  let fee := (Finset.univ : Finset (Fin 57)).sup fun u => rebate δ D B L n k p u.val
  132162*degrees D B L + 262144*fee <
    δ*132162*cells (D-δ) (B-2) (L-1) + 132162*degrees (D-δ) (B-2) (L-1) +
    n*178305*PoleGap δ D B L

instance (δ D B L n k p : ℕ) : Decidable (PoleFee δ D B L n k p) := by unfold PoleFee; infer_instance

def PoleValid (δ D B L n k p : ℕ) : Prop :=
  δ≤D ∧ 2≤B ∧ 1≤L ∧ B-2≤D-δ ∧ B≤D ∧
  bound δ (D+p) B L < 45000000000000000 ∧ PoleFee δ D B L n k p

private def check (δ D B n k p : ℕ) : Bool :=
  let L := (148981-4*(D+p)-3*δ*B)/(8*δ)
  let P := PoleValid δ D B L n k p
  @decide P (by unfold P PoleValid;infer_instance)

theorem pole_certificate {δ : ℕ} (hl : 17≤δ) (hu : δ≤54) :
    ∃ D B L n k p, PoleValid δ D B L n k p := by
  by_cases h : δ≤20
  · have chk : ∀ i : Fin 4, check (i.val+17) 156 119 75 294 294=true := by decide +kernel
    have hv := chk ⟨δ-17,by omega⟩
    rw [show (⟨δ-17,by omega⟩:Fin 4).val+17=δ by simp;omega] at hv
    refine ⟨156,119,(148981-4*(156+294)-3*δ*119)/(8*δ),75,294,294,?_⟩
    unfold check at hv
    unfold PoleValid
    exact @of_decide_eq_true _ _ hv
  have chk : ∀ i : Fin 34, check (i.val+21) 189 133 88 350 350=true := by decide +kernel
  have hv := chk ⟨δ-21,by omega⟩
  rw [show (⟨δ-21,by omega⟩:Fin 34).val+21=δ by simp;omega] at hv
  refine ⟨189,133,(148981-4*(189+350)-3*δ*133)/(8*δ),88,350,350,?_⟩
  unfold check at hv
  unfold PoleValid
  exact @of_decide_eq_true _ _ hv

end
section
variable {κ : Type} {I : Finset κ} {μ : κ → ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
private theorem rebate_exclude {H C R k n U V W «X» «Y» D δ E : ℕ} {p q : κ → ℕ}
    (hcard : I.card≤262144) (hH : δ*132162 ≤ H)
    (h₀ : H*C + R + (k*I.card+n*178305)*U + I.card*V + (∑ i∈I,p i) ≤
      W + I.card*«X» + k*I.card*«Y» + I.card*D + (∑ i∈I,q i))
    (h₁ : ∀ i∈I,k*«Y»+«X»+D+q i-(k*U+V+p i) ≤ E)
    (h₂ : W+262144*E < δ*132162*C + R+n*178305*U) : False := by
  have h₃ : (∑i∈I,(k*«Y»+«X»+D+q i)) ≤ ∑i∈I,(k*U+V+p i+E) :=
    sum_le_sum (fun i hi => by have := h₁ i hi;omega)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at h₃
  rw [add_mul,show k*I.card*U=I.card*(k*U) by ring,
    show k*I.card*«Y»=I.card*(k*«Y») by ring] at h₀
  have h₄ := Nat.mul_le_mul_right C hH
  have h₅ := Nat.mul_le_mul_right E hcard
  omega

private theorem rebate_le (r : ℕ → ℕ) (u : ℕ) (hu : u≤56) :
    r u ≤
      (Finset.univ : Finset (Fin 57)).sup fun v => r v.val :=
  Finset.le_sup (f:=fun v : Fin 57 => r v.val)
    (mem_univ (⟨u,Nat.lt_succ_of_le hu⟩ : Fin 57))

theorem PoleFee.exclude {δ D B L n k₀ p H : ℕ} (h : PoleFee δ D B L n k₀ p)
    (hsize : I.card≤262144) (hH : δ*132162 ≤ H)
    (hμ : ∀ i∈I, μ i≤56)
    (hc : H*cells (D-δ) (B-2) (L-1) + 132162*degrees (D-δ) (B-2) (L-1) +
    (k₀*I.card+n*178305)*PoleGap δ D B L +
    I.card*toll (D+p) B L (n+k₀+p) +
    (∑ i∈I,(toll (D-δ) (B-2) (L-1) (n+k₀-μ i) +
      toll (D+p-δ) (B-2) (L-1) (n+p-μ i))) ≤
    132162*degrees D B L + I.card*toll D B L (n+k₀) +
    k₀*I.card*PoleGap δ (D+p) B L +
    I.card*toll (D+p) B L (n+p) +
    (∑ i∈I,toll (D+p-δ) (B-2) (L-1) (n+k₀+p-μ i))) : False := by
  unfold PoleFee at h
  refine rebate_exclude (I:=I) (k:=k₀) (n:=n)
    (H:=H) (δ:=δ) (C:=cells (D-δ) (B-2) (L-1))
    (R:=132162*degrees (D-δ) (B-2) (L-1)) (U:=PoleGap δ D B L)
    (V:=toll (D+p) B L (n+k₀+p)) (W:=132162*degrees D B L)
    («X»:=toll D B L (n+k₀)) («Y»:=PoleGap δ (D+p) B L)
    (D:=toll (D+p) B L (n+p))
    (p:=fun i => toll (D-δ) (B-2) (L-1) (n+k₀-μ i) +
      toll (D+p-δ) (B-2) (L-1) (n+p-μ i))
    (q:=fun i => toll (D+p-δ) (B-2) (L-1) (n+k₀+p-μ i))
    (E:=(Finset.univ : Finset (Fin 57)).sup fun u => rebate δ D B L n k₀ p u.val)
    hsize hH hc ?_ h
  intro i hi
  exact rebate_le (rebate δ D B L n k₀ p) (μ i) (hμ i hi)

end
end Aster71.Plane.Cramer.Circle
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Finset
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000
structure Scale {R : Type} [CommRing R] (π : R) (w : R → ℕ) : Prop where
  prime : Prime π
  one : w π=1
  mul : ∀ {x y:R}, x≠0 → y≠0 → w (x*y)=w x+w y
  sub : ∀ x y:R,w (x-y)≤max (w x) (w y)
  zero : w 0=0

namespace Scale
variable {R I J : Type} [CommRing R] [IsDomain R] {π : R} {w : R → ℕ}

theorem cancel (p : Scale π w) {a x : R} (ha : a≠0) {n : ℕ} (h : π^n ∣ a*x) :
    π^(n-w a) ∣ x := by
  induction n generalizing a x with
  | zero => simp
  | succ n ih =>
    rcases p.prime.dvd_or_dvd (dvd_trans (dvd_pow_self π (Nat.succ_ne_zero n)) h)
      with ⟨b,rfl⟩|⟨y,rfl⟩
    · have hb := right_ne_zero_of_mul ha
      rw [pow_succ',mul_assoc] at h
      rw [p.mul p.prime.ne_zero hb,p.one,show n+1-(1+w b)=n-w b by omega]
      exact ih hb ((mul_dvd_mul_iff_left p.prime.ne_zero).mp h)
    rw [pow_succ',mul_left_comm a] at h
    exact dvd_trans (pow_dvd_pow _ (show n+1-w a≤n-w a+1 by omega))
      (by rw [pow_succ'];exact mul_dvd_mul_left _ (ih ha ((mul_dvd_mul_iff_left p.prime.ne_zero).mp h)))

def Full (s : Finset I) (M : I → J → R) :=
  ∀ v : I → R, (∀ j, ∑i∈s,M i j*v i=0) → ∀ i∈s,v i=0

theorem Full.row {s : Finset I} {M : I → J → R} (h : Full s M) {i:I} (hi : i∈s) :
    ∃ j, M i j≠0 := by
  by_contra! hn
  apply one_ne_zero (α:=R)
  have he := h (fun t => if t=i then 1 else 0) (by
    intro j
    simp [mul_ite,hi,hn]) i hi
  simpa using he

def cut (M : I → J → R) (a : I) (b : J) (i : I) (j : J) :=
  M a b * M i j - M i b * M a j

theorem cut_eq (s : Finset I) (M : I → J → R) (a : I) (b : J) (v : I → R) (j : J) :
    ∑i∈s.erase a,cut M a b i j*v i =
      M a b * (∑i∈s,M i j*v i) - (∑i∈s,M i b*v i)* M a j := by
  have e : ∑i∈s.erase a,cut M a b i j*v i = ∑i∈s,cut M a b i j*v i := by
    refine Finset.sum_subset (Finset.erase_subset ..) ?_
    intro i hi hn
    have he : i=a := by by_contra hh; exact hn (mem_erase.mpr ⟨hh,hi⟩)
    simp [he,cut]
  rw [e,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by unfold cut; ring)


theorem Full.cut {s : Finset I} {M : I → J → R} (h : Full s M)
    {a : I} (ha : a∈s) {b : J} (hb : M a b ≠0) :
    Full (s.erase a) (Scale.cut M a b) := by
  intro v hv i hi
  let z : I → R := fun t => M a b * v t - if t=a then ∑u∈s, M u b * v u else 0
  have hz : ∀ j, ∑t∈s,M t j*z t=0 := by
    intro j
    have he := (cut_eq s M a b v j).symm.trans (hv j)
    simp only [z,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
      if_pos ha,← mul_assoc]
    rw [mul_comm (M a j)]
    convert he using 2
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun t _ => by ring)
  have hi' := h z hz i (mem_erase.mp hi).2
  simp only [z,if_neg (mem_erase.mp hi).1,sub_zero] at hi'
  exact (mul_eq_zero.mp hi').resolve_left hb

theorem bound (p : Scale π w) (n : ℕ) {s : Finset I} {M : I → J → R}
    (h : Full s M) (v : I → R) {d : ℕ} (hd : ∀i∈s,∀j,w (M i j)≤d)
    (hv : ∀j, π^n∣∑i∈s,M i j*v i) (a : I) (ha : a∈s) :
    π^(n-2^s.card*d) ∣ v a := by
  induction s using Finset.strongInductionOn generalizing M d with
  | _ s ih =>
    by_cases hh : ∃ i∈s,i≠a
    · obtain ⟨i,hi,hia⟩ := hh
      obtain ⟨b,hb⟩ := h.row hi
      have hb' : ∀t∈s.erase i,∀j, w (cut M i b t j)≤2*d := by
        intro t ht j
        have hl (x y : R) (hx : w x≤d) (hy : w y≤d) : w (x*y)≤2*d := by
          by_cases hxn : x=0
          · simp [hxn,p.zero]
          by_cases hyn : y=0
          · simp [hyn,p.zero]
          rw [p.mul hxn hyn]
          omega
        exact (p.sub ..).trans (max_le
          (hl _ _ (hd i hi b) (hd t (mem_erase.mp ht).2 j))
          (hl _ _ (hd t (mem_erase.mp ht).2 b) (hd i hi j)))
      have hv' : ∀j, π^n∣∑t∈s.erase i, cut M i b t j*v t := by
        intro j
        rw [cut_eq]
        exact dvd_sub (dvd_mul_of_dvd_right (hv j) _) (dvd_mul_of_dvd_left (hv b) _)
      have he := ih (s.erase i) (erase_ssubset hi) (h.cut hi hb) hb' hv'
        (mem_erase.mpr ⟨Ne.symm hia,ha⟩)
      rwa [←mul_assoc,←pow_succ,card_erase_add_one hi] at he
    push Not at hh
    obtain ⟨j,hj⟩ := h.row ha
    have ht := hv j
    rw [Finset.sum_eq_single_of_mem a ha (fun i hi hn => (hn (hh i hi)).elim)] at ht
    apply dvd_trans _ (p.cancel hj ht)
    exact pow_dvd_pow _ (Nat.sub_le_sub_left ((hd a ha j).trans
      (Nat.le_mul_of_pos_left _ (by positivity))) _)

end Scale
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Match
section
open Finset Polynomial
open scoped Classical
variable {R : Type} [CommRing R] [IsDomain R] {π : R} {w : R → ℕ}
  {d e n : ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
def Cap (w : R → ℕ) (d : ℕ) (P : R[X]) := ∀ j, w (P.coeff j)≤d
variable {P Q : R[X]}

theorem Cap.mono (h : Cap w d P) (he : d≤e) : Cap w e P := fun j => (h j).trans he

theorem cap_C (p : Scale π w) {a : R} (ha : w a≤d) : Cap w d (C a) := by
  intro j
  rw [coeff_C]
  split
  · exact ha
  · simp [p.zero]

theorem cap_X (p : Scale π w) : Cap w 0 «X» := by
  have h1 : w 1=0 := by
    have := p.mul one_ne_zero one_ne_zero
    rw [one_mul] at this
    omega
  intro j
  rw [coeff_X]
  split <;> simp [h1,p.zero]

theorem cap_sub (p : Scale π w) (h : Cap w d P) (g : Cap w d Q) : Cap w d (P-Q) :=
  fun i => by rw [coeff_sub];exact (p.sub ..).trans (max_le (h i) (g i))

theorem cap_neg (p : Scale π w) (h : Cap w d P) : Cap w d (-P) := by
  rw [←zero_sub]
  exact cap_sub p (fun i => by simp [p.zero]) h

theorem cap_add (p : Scale π w) (h : Cap w d P) (g : Cap w d Q) : Cap w d (P+Q) := by
  rw [←sub_neg_eq_add]
  exact cap_sub p h (cap_neg p g)

theorem cap_mul (p : Scale π w) (h : Cap w d P) (g : Cap w e Q) : Cap w (d+e) (P*Q) := by
  intro j
  rw [coeff_mul]
  let s := Finset.antidiagonal j
  change w (∑x∈s,P.coeff x.1*Q.coeff x.2)≤d+e
  induction s using Finset.induction_on with
  | empty => simp [p.zero]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have hn : w (P.coeff a.1*Q.coeff a.2)≤d+e := by
      by_cases hP : P.coeff a.1=0
      · simp [hP,p.zero]
      by_cases hQ : Q.coeff a.2=0
      · simp [hQ,p.zero]
      rw [p.mul hP hQ]
      exact Nat.add_le_add (h _) (g _)
    have ht := (p.sub 0 _).trans (max_le (p.zero.le.trans (Nat.zero_le _)) ih)
    rw [zero_sub] at ht
    rw [←sub_neg_eq_add]
    exact (p.sub ..).trans (max_le hn ht)

def fills (A : Fin 6 → R[X]) := ∀ v : Fin 6 → R,
  (∑ i, A i * C (v i))=0 → ∀ i,v i=0

theorem peel (p : Scale π w) {A : Fin 6 → R[X]} (h : fills A)
    (v : Fin 6 → R) (ha : ∀ i, Cap w d (A i))
    (hv : C π ^ n ∣ ∑ i, A i * C (v i)) :
    ∀ i, π ^ (n-64*d) ∣ v i := by
  let M : Fin 6 → ℕ → R := fun i j => (A i).coeff j
  have hm : Scale.Full univ M := by
    intro z hz i _
    apply h z _ i
    ext j
    simpa [M,Polynomial.finsetSum_coeff,coeff_mul_C] using hz j
  obtain ⟨B,hB⟩ := hv
  have hd : ∀j,π^n∣∑i∈univ,M i j*v i := by
    intro j
    have he := congrArg (fun f : R[X] => f.coeff j) hB
    simp only [Polynomial.finsetSum_coeff,coeff_mul_C,← map_pow,coeff_C_mul] at he
    exact ⟨_,he⟩
  intro i
  exact p.bound n hm v (fun i _ => ha i) hd i (mem_univ _)

end
section
open Polynomial
open scoped Classical
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
def liftV : R[X] →+* R[X][X] := mapRingHom C
def switch : R[X][X] →+* R[X][X] := eval₂RingHom liftV (C «X»)

@[simp] theorem liftV_X : liftV (R:=R) «X» = «X» := map_X _
@[simp] theorem liftV_C (x : R) : liftV (C x) = C (C x) := map_C ..
@[simp] theorem switch_X : switch (R:=R) «X» = C «X» := eval₂_X ..
@[simp] theorem switch_C (x:R[X]) : switch (C x) = liftV x := eval₂_C ..

@[simp] theorem switch_liftV (x:R[X]) : switch (liftV x) = C x := by
  induction x using Polynomial.induction_on' with
  | add => simp_all
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

def quad (a b c : R) : R[X] := C a * «X»^2 + C b * «X» + C c
def flat (a b : R) : R[X] := C a + C b * «X»

@[simp] theorem quad_zero {a b c : R} : quad a b c=0 ↔ a=0 ∧ b=0 ∧ c=0 := by
  constructor
  · intro h
    have h₂ := congrArg (fun T : R[X] => T.coeff 2) h
    have h₁ := congrArg (fun T : R[X] => T.coeff 1) h
    have h₀ := congrArg (fun T : R[X] => T.coeff 0) h
    simp [quad,coeff_C_mul_X_pow] at *
    exact ⟨h₂,h₁,h₀⟩
  rintro ⟨rfl,rfl,rfl⟩
  simp [quad]

theorem quad_flat (a b c d e f : R) :
    quad (flat a d) (flat b e) (flat c f) =
      liftV (quad a b c) + C «X»*liftV (quad d e f) := by
  simp [quad,flat]
  ring

variable [IsDomain R]
theorem no_top {L M : R[X]} (h : M≠0) :
    ¬ (liftV L+C «X»*liftV M) ∣ liftV M := by
  intro hd
  have he := map_dvd switch hd
  simp only [map_add,map_mul,switch_liftV,switch_C,liftV_X] at he
  rw [mul_comm «X»,add_comm] at he
  have hw := natDegree_le_of_dvd he (C_ne_zero.mpr h)
  rw [natDegree_linear h,natDegree_C] at hw
  omega

theorem line_dvd {G:R[X]} (h : G.natDegree=2) (a b : R) (hd : G ∣ C a + C b * «X») :
    a=0 ∧ b=0 := by
  have hv : C a+C b*«X»=0 := by
    by_contra hn
    have hi := (natDegree_le_of_dvd hd hn).trans (natDegree_add_le ..)
    have hu := @natDegree_mul_le R _ (C b) «X»
    rw [natDegree_C,natDegree_X] at hu
    rw [h,natDegree_C] at hi
    omega
  have ha := congrArg (fun T:R[X] => T.coeff 0) hv
  have hb := congrArg (fun T:R[X] => T.coeff 1) hv
  simp at ha hb
  exact ⟨ha,hb⟩

end
section
open Polynomial Finset
open scoped Classical
section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000
def once (L M:R[X]) (a b:R) := C a*M-C b*L
def twice (L M:R[X]) (a b c:R) := C a*M^2-C b*L*M+C c*L^2

def slots (L M A B : R[X]) : Fin 6 → R[X] :=
  ![A*M^2, -(A*L*M), A*L^2,B*M^2,-(B*L*M),B*L^2]

theorem slot_sum (L M A B : R[X]) (v : Fin 6 → R) :
    (∑ i, slots L M A B i*C (v i)) =
       A*twice L M (v 0) (v 1) (v 2)+B*twice L M (v 3) (v 4) (v 5) := by
  simp [Fin.sum_univ_succ,slots,twice]
  ring

theorem cap_slots [IsDomain R] {π:R} {w:R→ℕ} {d:ℕ} (p : Scale π w) {L M A B:R[X]}
    (hL : Cap w d L) (hM : Cap w d M) (a : Cap w (2*d) A) (b : Cap w (2*d) B) :
    ∀ i, Cap w (4*d) (slots L M A B i) := by
  have left (P Q : R[X]) (hP : Cap w (2*d) P) (hQ : Cap w d Q) :
      Cap w (4*d) (P * Q^2) := by
    rw [pow_two]; exact (cap_mul p hP (cap_mul p hQ hQ)).mono (by omega)
  have mid (P:R[X]) (hP : Cap w (2*d) P) :
      Cap w (4*d) (-(P*L*M)) := (cap_neg p (cap_mul p (cap_mul p hP hL) hM)).mono (by omega)
  intro i
  fin_cases i
  · exact left _ _ a hM
  · exact mid _ a
  · exact left _ _ a hL
  · exact left _ _ b hM
  · exact mid _ b
  · exact left _ _ b hL

theorem once_congr {T : Type} [CommRing T] (m : R[X][X] →+* T)
    {L M:R[X]} (h : m (liftV L + C «X»*liftV M)=0) (a b:R) :
    m (liftV (once L M a b))=m (liftV M)*m (C (flat a b)) := by
  simp only [once,flat,map_add,map_sub,map_mul,liftV_C] at *
  linear_combination -m (C (C b)) * h

private theorem twice_congr {T : Type} [CommRing T] (m : R[X][X] →+* T)
    {L M:R[X]} (h : m (liftV L + C «X»*liftV M)=0) (a b c:R) :
    m (liftV (twice L M a b c))=m (liftV M)^2*m (C (quad c b a)) := by
  simp only [twice,quad,map_add,map_sub,map_mul,map_pow,liftV_C] at *
  rw [eq_neg_of_add_eq_zero_left h]
  ring

variable [IsDomain R] {G:R[X][X]} {L M:R[X]}

theorem inject_slots {A B:R[X]} {a b:R[X][X]} {n:ℕ}
    (hp : Prime G) (he : G=liftV L+C «X»*liftV M) (hm : M≠0)
    (hu : ∀ x y:R[X], G∣a*C x+b*C y → x=0 ∧ y=0)
    (hr : ∀ {T : Type} [CommRing T] (m : R[X][X] →+* T),m G=0 →
        m (liftV A)=m (liftV M)^n*m a ∧ m (liftV B)=m (liftV M)^n*m b) :
    fills (slots L M A B) := by
  intro v hv i
  suffices aux : ∀ {T : Type} [CommRing T] [IsDomain T]
      (m:R[X][X] →+* T), (∀ x, m x=0 ↔ G∣x) → v i=0 by
    let I : Ideal R[X][X] := Ideal.span {G}
    haveI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    exact aux (T:=R[X][X] ⧸ I) (Ideal.Quotient.mk I)
      (fun x => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
  intro T _ _ m hz
  have hz' : m G=0 := (hz _).mpr (dvd_refl _)
  have hn : m (liftV M)≠0 := fun h => no_top hm (he ▸ (hz _).mp h)
  obtain ⟨h₁,h₂⟩ := hr (T:=T) m hz'
  rw [slot_sum] at hv
  have hq := congrArg (m.comp liftV) hv
  simp only [RingHom.comp_apply,map_add,map_mul,map_zero,h₁,h₂,twice_congr (L:=L) (M:=M) m (he ▸ hz')] at hq
  have hw : m (a*C (quad (v 2) (v 1) (v 0))+b*C (quad (v 5) (v 4) (v 3)))=0 := by
    apply mul_left_cancel₀ (pow_ne_zero (n+2) hn)
    rw [mul_zero,pow_add,map_add,map_mul,map_mul]
    convert hq using 1
    ring
  have hi := hu _ _ ((hz _).mp hw)
  simp only [quad_zero] at hi
  rcases hi with ⟨⟨h₂,h₁,h₀⟩,h₅,h₄,h₃⟩
  fin_cases i <;> assumption

end
section
variable {R : Type} [CommRing R] [IsDomain R] {G : R[X][X]} {L M : R[X]}
set_option maxHeartbeats 750000
set_option maxRecDepth 15000
theorem slots_up (hp : Prime G) (he : G=liftV L+C «X»*liftV M) (hm : M≠0) (hd : G.natDegree=2) :
    fills (slots L M «X» 1) := by
  refine inject_slots (n:=0) (a:=«X») (b:=1) hp he hm ?_ ?_
  · intro x y hh
    rw [one_mul,add_comm,mul_comm «X»] at hh
    exact (line_dvd hd y x hh).symm
  intro T _ m _
  simp

theorem slots_down {a b c d : R} (hp : Prime G) (he : G=liftV L+C «X»*liftV M)
    (hm : M≠0) (hd : G.natDegree=2) (ha : flat a b≠0) :
    fills (slots L M (-(«X»*once L M a b+once L M c d)) (once L M a b)) := by
  refine inject_slots (n:=1) (a:=-(«X»*C (flat a b)+C (flat c d))) (b:=C (flat a b)) hp he hm ?_ ?_
  · intro x y hh
    have heq : -(«X»*C (flat a b)+C (flat c d))*C x+C (flat a b)*C y =
        C (flat a b*y-flat c d*x)+C (-(flat a b*x))*«X» := by simp;ring
    rw [heq] at hh
    obtain ⟨h₁,h₂⟩ := line_dvd hd _ _ hh
    have hx := (mul_eq_zero.mp (neg_eq_zero.mp h₂)).resolve_left ha
    rw [hx,mul_zero,sub_zero] at h₁
    exact ⟨hx,(mul_eq_zero.mp h₁).resolve_left ha⟩
  intro T _ m h
  have h₁ := once_congr m (L:=L) (M:=M) (he ▸ h) a b
  have h₂ := once_congr m (L:=L) (M:=M) (he ▸ h) c d
  simp only [map_neg,map_add,map_mul,liftV_X,h₁,h₂,pow_one]
  exact ⟨by ring,trivial⟩

end
section
variable {R K : Type} [CommRing R] [CommRing K] {L M:R[X]}
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
theorem eval_lift (m e : R[X] →+* K) (h : ∀ x:R, e (C x)=m (C x))
    (h₁ : e «X»*m M= -m L) {P:R[X]} {n:ℕ} (hp : P.natDegree≤n) :
    ∃ q : R[X], m q=m M^n*e P := by
  refine ⟨∑i∈range (n+1),C (P.coeff i)*(-L)^i*M^(n-i),?_⟩
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow' (show P.natDegree<n+1 by omega),map_sum,Finset.mul_sum]
  rw [map_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : m M^n=m M^i*m M^(n-i) := by rw [←pow_add,Nat.add_sub_of_le (by have := mem_range.mp hi;omega)]
  simp only [map_mul,map_pow,h,map_neg,he,←h₁,mul_pow]
  ring

theorem eval_once (m e : R[X] →+* K) (h : ∀ x:R, e (C x)=m (C x))
    (h₁ : e «X»*m M= -m L) (a b:R) :
    m (once L M a b)=m M*e (flat a b) := by
  simp only [once,flat,map_sub,map_add,map_mul,h]
  linear_combination -m (C b)*h₁

theorem eval_twice (m e : R[X] →+* K) (h : ∀ x:R, e (C x)=m (C x))
    (h₁ : e «X»*m M= -m L) (a b c:R) :
    m (twice L M a b c)=m M^2*e (quad c b a) := by
  simp only [twice,quad,map_sub,map_add,map_mul,map_pow,h]
  rw [show m L= -(e «X»*m M) by rw [h₁,neg_neg]]
  ring

def balance (A B D P Q:R[X]) := A*Q^2-B*P*Q+D*P^2

theorem eval_balance (m e : R[X] →+* K) (h : ∀ x:R, e (C x)=m (C x))
    (h₁ : e «X»*m M= -m L) (a b c d f g p q r u v w:R) :
    m (balance (once L M a b) (once L M c d) (once L M f g)
      (twice L M p q r) (twice L M u v w)) =
    m M^5*e (balance (flat a b) (flat c d) (flat f g) (quad r q p) (quad w v u)) := by
  simp only [balance,map_add,map_sub,map_mul,map_pow,eval_once m e h h₁,eval_twice m e h h₁]
  ring

variable [Nontrivial R]
theorem small_quad (p q r:R) : (quad p q r).natDegree≤2 := by
  unfold quad
  apply (natDegree_add_le ..).trans
  refine max_le ((natDegree_add_le ..).trans (max_le ?_ ?_)) (by simp)
  · apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add,pow_two]
    exact natDegree_mul_le.trans (by simp)
  · apply natDegree_mul_le.trans
    simp

theorem small_flat (a b:R) : (flat a b).natDegree≤1 := by
  unfold flat
  apply (natDegree_add_le ..).trans
  refine max_le (by simp) ?_
  apply natDegree_mul_le.trans
  simp

theorem small_balance (a b c d f g p q r u v w:R) :
    (balance (flat a b) (flat c d) (flat f g) (quad r q p) (quad w v u)).natDegree ≤ 5 := by
  unfold balance
  simp only [pow_two]
  apply (natDegree_add_le ..).trans
  have mul {A B:R[X]} {h l:ℕ} (ha:A.natDegree≤h) (hb:B.natDegree≤l) :
      (A*B).natDegree≤h+l := natDegree_mul_le.trans (Nat.add_le_add ha hb)
  exact max_le ((natDegree_sub_le ..).trans (max_le
    (mul (small_flat ..) (mul (small_quad ..) (small_quad ..)))
    (mul (mul (small_flat ..) (small_quad ..)) (small_quad ..))))
    (mul (small_flat ..) (mul (small_quad ..) (small_quad ..)))

end
section
variable {R : Type} [CommRing R] [IsDomain R] {L M:R[X]} {n : ℕ}
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
theorem lift_power {π:R} (a b c d f g p q r u v w:R) (hπ : π≠0) (hm : M≠0)
    (hd : C π^n ∣ balance (flat a b) (flat c d) (flat f g) (quad r q p) (quad w v u)) :
    C π^n ∣ balance (once L M a b) (once L M c d) (once L M f g)
      (twice L M p q r) (twice L M u v w) := by
  let E := FractionRing R[X]
  let m : R[X] →+* E := algebraMap R[X] E
  have hi : Function.Injective m := IsFractionRing.injective ..
  let e := eval₂RingHom (m.comp C) (-m L/m M)
  have h₀ (x:R) : e (C x)=m (C x) := eval₂_C ..
  have h₁ : e «X»*m M= -m L := by
    rw [show e «X»= -m L/m M from eval₂_X ..]
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ hi).mpr hm)
  obtain ⟨P,hP⟩ := hd
  have hsmall : P.natDegree≤5 := by
    have hs := small_balance a b c d f g p q r u v w
    rw [hP] at hs
    have h := pow_ne_zero n (C_ne_zero.mpr hπ)
    by_cases h' : P=0
    · simp [h']
    rw [natDegree_mul h h'] at hs
    omega
  obtain ⟨B,hB⟩ := eval_lift m e h₀ h₁ hsmall
  refine ⟨B,hi ?_⟩
  rw [eval_balance m e h₀ h₁,hP,map_mul,map_mul,hB,map_pow,map_pow,h₀]
  ring

theorem factor_balance (a b c p q:R) (h:a*p^2+b*p+c=0) (u:R) :
    a*u^2-b*q*u+c*q^2=(u+p*q)*(a*u-(p*a+b)*q) := by
  linear_combination q^2*h

theorem mark (a b c d e f:R) :
    once (quad a c e) (quad b d f) a b * «X»^2+
      once (quad a c e) (quad b d f) c d * «X»+
      once (quad a c e) (quad b d f) e f=0 := by
  unfold once quad
  ring

private theorem half_step {a b g : R} (hg : Prime g) (m n : ℕ)
    (h : g^(m+n) ∣ a*b) : g^m ∣ a ∨ g^n ∣ b := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    by_cases ha : g∣a
    · obtain ⟨a,rfl⟩ := ha
      rw [Nat.succ_add,pow_succ',mul_assoc] at h
      rcases ih ((mul_dvd_mul_iff_left hg.ne_zero).mp h) with he|he
      · exact Or.inl (by rw [pow_succ'];exact mul_dvd_mul_left _ he)
      exact Or.inr he
    exact Or.inr (hg.pow_dvd_of_dvd_mul_left n ha
      (dvd_trans (pow_dvd_pow _ (by omega : n≤m+1+n)) h))

theorem disjoin {a b g : R} (hg : Prime g) (n:ℕ)
    (h : g^n ∣ a*b) : g^(n/2) ∣ a ∨ g^(n/2) ∣ b :=
  half_step hg _ _ (dvd_trans (pow_dvd_pow _ (by omega : n/2+n/2≤n)) h)

end
section
variable {R : Type} [CommRing R] [IsDomain R] {n h : ℕ} {π:R} {w:R→ℕ}
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
theorem cap_quad (p : Scale π w) {a b c:R} (ha:w a≤h) (hb:w b≤h) (hc:w c≤h) :
    Cap w h (quad a b c) := by
  have hx := cap_X p
  exact cap_add p (cap_add p
    ((cap_mul p (cap_C p ha) (by rw [pow_two];exact cap_mul p hx hx)).mono (by omega))
    ((cap_mul p (cap_C p hb) hx).mono (by omega))) (cap_C p hc)

theorem cap_once (p : Scale π w) {a b:R} {L M : R[X]} (ha:w a≤h) (hb:w b≤h)
    (hl : Cap w h L) (hm : Cap w h M) : Cap w (2*h) (once L M a b) :=
  (cap_sub p (cap_mul p (cap_C p ha) hm) (cap_mul p (cap_C p hb) hl)).mono (by omega)

theorem cap_unit (p : Scale π w) : Cap w 0 1 := by
  have hi : w 1=0 := by
    have := p.mul one_ne_zero one_ne_zero
    rw [one_mul] at this
    omega
  simpa using cap_C p hi.le

theorem divided (scale : Scale π w) {G : R[X][X]} {a b c d e f:R}
    (hp : Prime G) (hg : G=quad (flat a b) (flat c d) (flat e f))
    (hd : G.natDegree=2) (ht : flat a b≠0) (hm : quad b d f ≠0)
    (ha : w a≤h) (hb : w b≤h) (hc : w c≤h) (hd' : w d≤h) (he : w e≤h) (hf : w f≤h)
    (v : Fin 6 → R)
    (hx : C π^n ∣ balance (flat a b) (flat c d) (flat e f)
      (quad (v 2) (v 1) (v 0)) (quad (v 5) (v 4) (v 3))) :
    ∀ i, π^(n/2-64*(4*h))∣v i := by
  let L := quad a c e
  let M := quad b d f
  have hrep : G=liftV L+C «X»*liftV M := hg.trans (quad_flat ..)
  have hL := cap_quad scale ha hc he
  have hM := cap_quad scale hb hd' hf
  have hA := cap_once scale ha hb hL hM
  have hB := cap_once scale hc hd' hL hM
  have hz := lift_power (L:=L) a b c d e f (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
    scale.prime.ne_zero hm hx
  unfold balance at hz
  rw [factor_balance _ _ _ _ _ (mark ..)] at hz
  rcases disjoin (Polynomial.prime_C_iff.mpr scale.prime) n hz with h₁ | h₂
  · refine peel scale (slots_up hp hrep hm hd) v (cap_slots scale hL hM
      ((cap_X scale).mono (by omega)) ((cap_unit scale).mono (by omega))) ?_
    rw [slot_sum,one_mul,add_comm]
    exact h₁
  · have hC := cap_neg scale (cap_add scale ((cap_mul scale (cap_X scale) hA).mono
      (show 0+2*h≤2*h by omega)) hB)
    refine peel scale (slots_down (c:=c) (d:=d) hp hrep hm hd ht) v
      (cap_slots scale hL hM hC hA) ?_
    rw [slot_sum,neg_mul,add_comm,←sub_eq_add_neg]
    exact h₂

end
section
set_option maxHeartbeats 1050000
set_option maxRecDepth 15000
theorem as_quad {P:R[X]} (hp:P.natDegree≤2) : P=quad (P.coeff 2) (P.coeff 1) (P.coeff 0) := by
  have he := P.as_sum_range_C_mul_X_pow' (show P.natDegree<3 by omega)
  simpa [quad,Finset.sum_range_succ,add_comm,add_left_comm,add_assoc] using he

theorem as_flat {P:R[X]} (hp:P.natDegree≤1) : P=flat (P.coeff 0) (P.coeff 1) := by
  have he := P.as_sum_range_C_mul_X_pow' (show P.natDegree<2 by omega)
  simpa [flat,Finset.sum_range_succ] using he

theorem div_quad {P:R[X]} (hp:P.natDegree≤2)
    (h₀:π^n∣P.coeff 0) (h₁:π^n∣P.coeff 1) (h₂:π^n∣P.coeff 2) :
    C π^n∣P := by
  rw [as_quad hp,←map_pow]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (map_dvd C h₂) _)
    (dvd_mul_of_dvd_left (map_dvd C h₁) _)) (map_dvd C h₀)

theorem truncate (scale : Scale π w) {G : R[X][X]} {P Q:R[X]}
    (hp : Prime G) (hd : G.natDegree=2)
    (hx : ∀i,(G.coeff i).natDegree≤1) (hv : ∃i, (G.coeff i).natDegree=1)
    (hc : ∀i,Cap w h (G.coeff i))
    (hP : P.natDegree≤2) (hQ : Q.natDegree≤2)
    (ht : C π^n ∣ balance (G.coeff 2) (G.coeff 1) (G.coeff 0) P Q) :
    C π^(n/2-64*(4*h))∣P ∧ C π^(n/2-64*(4*h))∣Q := by
  have hA := as_flat (hx 2)
  have hB := as_flat (hx 1)
  have hC := as_flat (hx 0)
  have hG := as_quad hd.le
  have hlead : G.coeff 2≠0 := hd ▸ leadingCoeff_ne_zero.mpr hp.ne_zero
  have hm : quad ((G.coeff 2).coeff 1) ((G.coeff 1).coeff 1) ((G.coeff 0).coeff 1) ≠ 0 := by
    obtain ⟨i,hi⟩ := hv
    have hne : G.coeff i≠0 := by intro h;simp [h] at hi
    have hi' : i<3 := by
      by_contra! h
      exact hne (coeff_eq_zero_of_natDegree_lt (by omega))
    have hnn : (G.coeff i).coeff 1≠0 := hi ▸ leadingCoeff_ne_zero.mpr hne
    intro he
    obtain ⟨h₂,h₁,h₀⟩ := quad_zero.mp he
    interval_cases i <;> contradiction
  let v : Fin 6 → R := ![P.coeff 0,P.coeff 1,P.coeff 2,Q.coeff 0,Q.coeff 1,Q.coeff 2]
  rw [hA,hB,hC] at hG
  have hdiv := divided (h:=h) (n:=n) scale hp hG hd (hA ▸ hlead) hm
    (hc 2 0) (hc 2 1) (hc 1 0) (hc 1 1) (hc 0 0) (hc 0 1) v (by
      rw [hA,hB,hC,as_quad hP,as_quad hQ] at ht
      exact ht)
  exact ⟨div_quad hP (hdiv 0) (hdiv 1) (hdiv 2),div_quad hQ (hdiv 3) (hdiv 4) (hdiv 5)⟩

end
end
end
end Aster71.Plane.Cubic.Grid.Arc.Match
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Finset Cramer
open scoped Classical
variable {k : Type} [Field k] [CharP k 2130706433] {F : Poly k}
  {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
private theorem price_up {D B L n t : ℕ} (hb:B≤D) (ht : n≤t) : toll D B L n ≤ toll D B L t := by
  unfold toll
  rw [← price_formula D B L n hb,←price_formula D B L t hb]
  exact Finset.sum_le_sum (fun i _ => Nat.sub_le_sub_right ht _)

private theorem bill {δ : ℕ} (hd : δ≤16) :
    bound δ 350 132 1000<45000000000000000 ∧
    132162*degrees 350 132 1000 + 262144*(toll 350 132 1000 150 -
      toll (350-δ) 130 999 132) <
      3000000*cells (350-δ) 130 999 +
      132162*degrees (350-δ) 130 999 +
      150*178305*(cells 350 132 1000-cells (350-δ) 130 999) := by
  have h : ∀ d : Fin 17,
    bound d.val 350 132 1000<45000000000000000 ∧
    132162*degrees 350 132 1000 + 262144*(toll 350 132 1000 150 -
      toll (350-d.val) 130 999 132) <
      3000000*cells (350-d.val) 130 999 +
      132162*degrees (350-d.val) 130 999 +
      150*178305*(cells 350 132 1000-cells (350-d.val) 130 999) := by decide +kernel
  exact h ⟨δ,by omega⟩

private theorem pay {K «X» «Y» R T M H P «Z» : ℕ}
    (hm:M≤262144) (hp : M*T≤P)
    (hh : H*K+«X»+«Z»+P ≤R+M*«Y»)
    (hw : R+262144*(«Y»-T)<3000000*K+«X»+«Z») :
    H≤3000000 := by
  have hu : M*«Y»≤M*T+262144*(«Y»-T) := by
    calc
      _ ≤ M*(T+(«Y»-T)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [mul_add];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _
  by_contra! he
  have := Nat.mul_le_mul_right K he.le
  omega

theorem Scene.low_height (h : Scene Γ g S T I site value F)
    (hd : weightedTotalDegree total F ≤ 16) : altitude 132162 F ≤ 3000000 := by
  obtain ⟨μ,hμ,hres⟩ := h.costs
  obtain ⟨hu,hb⟩ := bill hd
  have hs := hres 350 132 1000 (150*178305) 150 (fun _ => 150) (fun _ _ => le_rfl)
    (by omega) Dp Dp (by omega) Dp (hu.trans_le h.count)
    (by intro z hz;simp only [sum_const,smul_eq_mul];rw [mul_comm];exact Nat.mul_le_mul_right _ (h.hits z hz))
  simp only [sum_const,smul_eq_mul,show 132-2=130 by decide,show 1000-1=999 by decide] at hs hb
  have hx : I.card*toll (350-weightedTotalDegree total F) 130 999 132 ≤
      ∑i∈I,toll (350-weightedTotalDegree total F) 130 999 (150-μ i) := by
    rw [←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i hi => price_up (by omega) ?_
    have := (circle_resultant h.prime h.velocity h.sites μ (fun i _ => (hμ i).1) 132162).2 i hi
    omega
  exact pay h.size hx hs hb

end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc.Match
open MvPolynomial Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
section
variable {k : Type} [Field k] {P : Four k}
local notation "pc" => Polynomial.C
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
abbrev Three (k : Type) [Field k] := MvPolynomial (Fin 3) k
def axes (k : Type) [Field k] : Four k ≃+* Polynomial (Three k) :=
  ((renameEquiv k (Equiv.swap 0 2)).trans (finSuccEquiv k 3)).toRingEquiv

theorem axes_degree (P : Four k) : (axes k P).natDegree=degreeOf 2 P := by
  change ((renameEquiv k (Equiv.swap 0 2)).trans (finSuccEquiv k 3) P).natDegree=_
  rw [AlgEquiv.trans_apply,natDegree_finSuccEquiv,renameEquiv_apply]
  exact degreeOf_rename_of_injective (Equiv.swap 0 2).injective 2

theorem axes_mark (ξ : k) : axes k («X» 0-C ξ)=pc («X» 1-C ξ) := by
  simp [axes,renameEquiv_apply,finSuccEquiv_apply]
  rfl

theorem axes_cap (P : Four k) : Cap (degreeOf 1) (degreeOf 0 P) (axes k P) := by
  intro i
  change degreeOf 1 (((renameEquiv k (Equiv.swap 0 2)).trans (finSuccEquiv k 3) P).coeff i)≤_
  apply degreeOf_le_iff.mpr
  intro m hm
  rw [AlgEquiv.trans_apply,renameEquiv_apply,mem_support_coeff_finSuccEquiv] at hm
  have h := monomial_le_degreeOf (Equiv.swap 0 2 (0:Fin 4)) hm
  rw [degreeOf_rename_of_injective (Equiv.swap 0 2).injective] at h
  exact h

theorem mark_scale (ξ : k) : Scale ((«X» 1-C ξ) : Three k) (degreeOf 1) := by
  have tp : Prime ((«X» 1-C ξ) : Three k) := by
    let e : Three k ≃ₐ[k] Polynomial (MvPolynomial (Fin 2) k) :=
      (renameEquiv k (Equiv.swap 0 1)).trans (finSuccEquiv k 2)
    apply (MulEquiv.prime_iff e.toMulEquiv).mp
    change Prime (e _)
    simp [e,finSuccEquiv_apply]
    exact Polynomial.prime_X_sub_C _
  refine ⟨tp,?_,fun ha hb => degreeOf_mul_eq ha hb,fun x y => degreeOf_sub_le ..,by simp⟩
  have h := degreeOf_sub_le 1 ((«X» 1) : Three k) (C ξ)
  have hh := degreeOf_add_le 1 ((«X» 1-C ξ) : Three k) (C ξ)
  simp [degreeOf_X] at h hh
  omega

end
section
variable {k : Type} [Field k] {G : Polynomial (Four k)} {P Q : Four k}
local notation "pc" => Polynomial.C
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
private theorem map_prime {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (x : R) (h : Prime x) : Prime (e x) :=
  (MulEquiv.prime_iff (p:=x) e.toMulEquiv).mpr h

private theorem move {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    {G : Polynomial R} {P Q π : R} {w : S → ℕ} {n h : ℕ} (a : R ≃+* Polynomial S)
    {z : S} (he : a π=pc z) (hscale : Scale z w)
    (hp : Prime G) (hd : G.natDegree=2)
    (hx : ∀i,(a (G.coeff i)).natDegree≤1) (hv : ∃i, (a (G.coeff i)).natDegree=1)
    (hc : ∀i,Cap w h (a (G.coeff i)))
    (hP : (a P).natDegree≤2) (hQ : (a Q).natDegree≤2)
    (ht : π^n ∣ G.coeff 2*Q^2-G.coeff 1*P*Q+G.coeff 0*P^2) :
    π^(n/2-64*(4*h))∣P ∧ π^(n/2-64*(4*h))∣Q := by
  let e := Polynomial.mapEquiv a
  have hp' : Prime (e G) := map_prime e G hp
  have hd' : (e G).natDegree=2 :=
    (Polynomial.natDegree_map_eq_of_injective (f:=a.toRingHom) a.injective G).trans hd
  have eq (i : ℕ) : (e G).coeff i = a (G.coeff i) :=
    Polynomial.coeff_map (p:=G) a.toRingHom i
  have ht' := map_dvd a ht
  simp only [map_add,map_sub,map_mul,map_pow,he] at ht'
  rw [← eq 0,← eq 1,← eq 2] at ht'
  have hh := truncate hscale hp' hd' (by simpa only [eq] using hx)
    (by simpa only [eq] using hv) (h:=h) (by simpa only [eq] using hc) hP hQ (n:=n) ht'
  rw [←he,←map_pow] at hh
  exact ⟨by simpa using map_dvd a.symm hh.1,by simpa using map_dvd a.symm hh.2⟩

theorem sharp (ξ : k) {n h : ℕ} (hp : Prime G) (hd : G.natDegree=2)
    (hx : ∀i,degreeOf 2 (G.coeff i)≤1) (hv : ∃i, degreeOf 2 (G.coeff i)=1)
    (hc : ∀i,degreeOf 0 (G.coeff i)≤h)
    (hP : degreeOf 2 P≤2) (hQ : degreeOf 2 Q≤2)
    (ht : («X» 0-C ξ)^n ∣ G.coeff 2*Q^2-G.coeff 1*P*Q+G.coeff 0*P^2) :
    («X» 0-C ξ)^(n/2-64*(4*h))∣P ∧ («X» 0-C ξ)^(n/2-64*(4*h))∣Q := by
  refine move (axes k) (axes_mark ξ) (mark_scale ξ) hp hd ?_ ?_ (h:=h) ?_ ?_ ?_ ht
  · simpa only [axes_degree] using hx
  · simpa only [axes_degree] using hv
  · exact fun i => (axes_cap _).mono (hc i)
  · rwa [axes_degree]
  · rwa [axes_degree]

end
end Aster71.Plane.Cubic.Grid.Arc.Match
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
section
variable {k : Type} [Field k] {F : Poly k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 975000
set_option maxRecDepth 15000
theorem base_x (p:Polynomial k) : degreeOf 0 (Aster71.Plane.Cramer.base k p)≤p.natDegree := by
  have h := p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self p.natDegree)
  conv_lhs => rw [h,map_sum]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun j hj => ?_)
  rw [map_mul,map_pow]
  simp only [Aster71.Plane.Cramer.base,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
  exact (degreeOf_C_mul_le ..).trans ((degreeOf_pow_le ..).trans (by
    have h := mem_range.mp hj
    simp [degreeOf_X]
    omega))
private theorem coeff_formula (G:Poly k) (i:ℕ) :
    (velocity k G).coeff i = ∑ u∈G.support,
      if i=u 1 then Aster71.Plane.Cramer.base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3)) else 0 := by
  conv_lhs => rw [G.as_sum,map_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun u hu => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp),Fin.prod_univ_four]
  have he : velocity k (C (G.coeff u) * («X» 0 ^ u 0 * «X» 1 ^ u 1 * «X» 2 ^ u 2 * «X» 3 ^ u 3)) =
      pc (Aster71.Plane.Cramer.base k (G.coeff u) * («X» 1^u 0 * («X» 2^u 2 * «X» 3^u 3))) * px^(u 1) := by
    simp only [map_mul,map_pow,velocity_C,velocity_X]
    simp
    <;> ring
  rw [he,Polynomial.coeff_C_mul_X_pow]

theorem speed_x (F : Poly k) (i N : ℕ) : degreeOf 0 ((velocity k F).coeff i)≤altitude N F := by
  rw [coeff_formula]
  apply (degreeOf_sum_le ..).trans
  refine Finset.sup_le fun u hu => ?_
  split
  · refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (base_x _)
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
        ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))))).trans ?_)
    simp [degreeOf_X]
    exact (Nat.le_add_right ..).trans (term_alt N hu)
  simp

theorem speed_first (h : Surface F) (hi : degreeOf 2 F=1) :
    ∃ i, degreeOf 2 ((velocity k F).coeff i)=1 := by
  by_contra! he
  have hz (i:ℕ) : degreeOf 2 ((velocity k F).coeff i)=0 := by
    have h₀ := (h.short i).2.1
    have := he i
    omega
  have eq := (velocity k F).as_sum_range_C_mul_X_pow
  have eq' := congrArg (velocity k).symm eq
  rw [RingEquiv.symm_apply_apply,map_sum] at eq'
  have hlow : degreeOf 2 F≤0 := by
    rw [eq']
    refine (degreeOf_sum_le ..).trans (Finset.sup_le fun i _ => ?_)
    rw [map_mul,map_pow,from_C,from_X]
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (degree_embed ..)
      (degreeOf_pow_le ..)).trans ?_)
    simp [degreeOf_X,hz]
  omega

end
section
variable {k : Type} [Field k] [CharP k 2130706433] {F : Poly k}
  {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
set_option maxHeartbeats 995000
set_option maxRecDepth 15000
private theorem carry {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (x : R) (h : Prime x) : Prime (e x) :=
  (MulEquiv.prime_iff (p:=x) e.toMulEquiv).mpr h

theorem Scene.sharp (h : Scene Γ g S T I site value F)
    (hd : weightedTotalDegree total F≤16)
    (ξ : k) {P Q:Four k} (hP : degreeOf 2 P≤2) (hQ : degreeOf 2 Q≤2)
    (ht : («X» 0-C ξ)^2130706433 ∣ (Cramer.velocity k F).coeff 2*Q^2-
      (Cramer.velocity k F).coeff 1*P*Q+(Cramer.velocity k F).coeff 0*P^2) :
    («X» 0-C ξ)^297353216∣P ∧ («X» 0-C ξ)^297353216∣Q := by
  have hp := carry (Cramer.velocity k) _ h.prime
  have he := Match.sharp ξ (n:=2130706433) hp ((veldeg F).trans h.velocity)
    (fun i => (h.bounds.short i).2.1) (speed_first h.bounds h.first)
    (h:=3000000) (fun i => (speed_x F i 132162).trans (h.low_height hd)) hP hQ ht
  rw [show 2130706433/2-64*(4*3000000)=297353216 by decide] at he
  exact he
end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Cramer
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {P Q : K[X][X]} {e i t w : ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
section
def vertical_order (P : K[X][X]) (t : ℕ) := ∀ j<t, «X» ∣ P.coeff j

private def wedge (w t i : ℕ) :=
  (w-1+w-i) + if w-1+w ≤ i ∧ i < w-1+t then 1 else 0

private theorem step_sum (n b : ℕ) (hb : b≤n) :
    (∑ i : Fin n, if i.val < b then 1 else 0 : ℕ) = b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Fin.sum_univ_add]
  simp [Fin.val_natAdd,Fin.val_castAdd]

private theorem wedge_sum (h0 : 0<w ∨ t=0) (h : w<t) (ht : t≤e+1) :
    cone (e+e) (w-1+w) + (t-w) = ∑ i:Fin (e+e), wedge w t i.val := by
  have hh (i : Fin (e+e)) :
      wedge w t i.val + (if i.val < w-1+w then 1 else 0) =
      (w-1+w-i.val) + (if i.val < w-1+t then 1 else 0) := by
    unfold wedge
    split_ifs <;> omega
  have hsum := Finset.sum_congr (s₁:=univ) rfl (fun i _ => hh i)
  rw [sum_add_distrib,sum_add_distrib,step_sum _ _ (by omega),step_sum _ _ (by omega)] at hsum
  unfold cone
  omega

private theorem wedge_entry (h0 : 0<w ∨ t=0) (hR : Koala29.Contact.Syl.ordinary Q (w-1)) (hP : Koala29.Contact.Syl.ordinary P w)
    (uR : vertical_order Q (t-1)) (uP : vertical_order P t)
    (i j : Fin (e+e)) :
    («X» : K[X])^(wedge w t i.val-credit e e (w-1) w j) ∣ sylvester Q P e e i j := by
  unfold wedge
  split
  · rename_i hu
    rw [Nat.sub_eq_zero_of_le hu.1,zero_add]
    by_cases h : credit e e (w-1) w j ≠ 0
    · rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
      exact one_dvd _
    rw [not_not.mp h,Nat.sub_zero,pow_one]
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester,Matrix.of_apply,credit,Fin.addCases_left] at h ⊢
      split
      · rename_i hc
        exact uP _ (by omega)
      · exact dvd_zero _
    | right j =>
      simp only [sylvester,Matrix.of_apply,credit,Fin.addCases_right] at h ⊢
      split
      · rename_i hc
        exact uR _ (by omega)
      · exact dvd_zero _
  · rw [add_zero]
    exact entry hR hP i j

theorem order_wedge (h0 : 0<w ∨ t=0) (hw : w≤t) (ht : t≤e+1) (hR : Koala29.Contact.Syl.ordinary Q (w-1)) (hP : Koala29.Contact.Syl.ordinary P w)
    (uR : vertical_order Q (t-1)) (uP : vertical_order P t) :
    («X» : K[X])^((w-1)*w+(t-w)) ∣ resultant Q P e e := by
  rcases hw.eq_or_lt with rfl | h
  · rw [Nat.sub_self,add_zero]
    exact order_resultant (by omega) hR hP
  rw [resultant,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let a (i : Fin (e+e)) := wedge w t (σ i).val-credit e e (w-1) w i
  have hsum : cone (e+e) (w-1+w) + (t-w) ≤
      (∑ i : Fin (e+e), a i) + (cone e (w-1) + cone e w) := by
    rw [wedge_sum h0 h ht,← credit_sum,← Finset.sum_add_distrib]
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_le_sum fun i _ => by dsimp only [a]; omega
  have hd : (w-1)*w+(t-w) ≤ ∑ i : Fin (e+e), a i := by
    have hl := cone_le (e:=e) (r:=w-1) (q:=e) (d:=w) (by omega)
    omega
  refine dvd_trans (pow_dvd_pow _ hd) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => wedge_entry h0 hR hP uR uP (σ i) i)

end
section
private theorem deep_cones (e s : ℕ) :
    e*(e+1+2*s) + (cone e (e+s) + cone e (e+s+1)) ≤ cone (e+e) (e+s+(e+s+1)) := by
  have h₁ := cone_form e (e+s)
  have h₂ := cone_form e (e+s+1)
  have h₃ := cone_form (e+e) (e+s+(e+s+1))
  rw [show e+s-e=s by omega] at h₁
  rw [show e+s+1-e=s+1 by omega] at h₂
  rw [show e+s+(e+s+1)-(e+e)=2*s+1 by omega] at h₃
  nlinarith

theorem order_deep {s : ℕ} (hR : Koala29.Contact.Syl.ordinary Q (e+s)) (hP : Koala29.Contact.Syl.ordinary P (e+s+1)) :
    («X» : K[X])^(e*(e+1+2*s)) ∣ resultant Q P e e := by
  rw [resultant,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let a (i : Fin (e+e)) := e+s+(e+s+1)-(σ i).val-credit e e (e+s) (e+s+1) i
  have hsum : cone (e+e) (e+s+(e+s+1)) ≤
      (∑ i : Fin (e+e), a i) + (cone e (e+s) + cone e (e+s+1)) := by
    rw [← credit_sum,← Finset.sum_add_distrib]
    unfold cone
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_le_sum fun i _ => by dsimp only [a]; omega
  have hd : e*(e+1+2*s) ≤ ∑ i : Fin (e+e), a i :=
    Nat.le_of_add_le_add_right ((deep_cones e s).trans hsum)
  refine dvd_trans (pow_dvd_pow _ hd) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => entry hR hP (σ i) i)

def polarTail (e : ℕ) (P : K[X][X]) := C (e : K[X])*P - «X»*derivative P

theorem tail_coeff (e i : ℕ) (P : K[X][X]) :
    (polarTail e P).coeff i = P.coeff i * ((e:K[X])-i) := by
  rw [polarTail,coeff_sub,coeff_C_mul]
  cases i with
  | zero => rw [coeff_X_mul_zero,Nat.cast_zero,sub_zero,sub_zero,mul_comm]
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_sub,mul_comm]

theorem tail_degree (hp : P.natDegree=e+1) : (polarTail (e+1) P).natDegree ≤ e := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [tail_coeff]
  by_cases h : i=e+1
  · rw [h,sub_self,mul_zero]
  rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]

theorem diff_degree (hp : P.natDegree=e+1) (he : ((e+1:ℕ):K)≠0) :
    (derivative P).natDegree = e := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (by have := natDegree_derivative_le P; omega)
  rw [coeff_derivative,← Nat.cast_succ]
  apply mul_ne_zero
  · rw [← hp,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h;rw [h,natDegree_zero] at hp;omega)
  · rw [← map_natCast (C : K →+* K[X])]
    exact C_ne_zero.mpr he

theorem diff_order (h : Koala29.Contact.Syl.ordinary P w) : Koala29.Contact.Syl.ordinary (derivative P) (w-1) := by
  intro j
  rw [coeff_derivative,show w-1-j=w-(j+1) by omega]
  exact dvd_mul_of_dvd_left (h _) _

theorem tail_order (h : Koala29.Contact.Syl.ordinary P w) (e : ℕ) : Koala29.Contact.Syl.ordinary (polarTail e P) w := by
  intro j
  rw [tail_coeff]
  exact dvd_mul_of_dvd_left (h _) _

theorem diff_vertical (h : vertical_order P t) : vertical_order (derivative P) (t-1) := by
  intro j hj
  rw [coeff_derivative]
  exact dvd_mul_of_dvd_left (h _ (by omega)) _

theorem tail_vertical (h : vertical_order P t) (e : ℕ) : vertical_order (polarTail e P) t := by
  intro j hj
  rw [tail_coeff]
  exact dvd_mul_of_dvd_left (h _ hj) _

end
end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
section
open MvPolynomial Module Finset Cramer
open scoped Classical
variable {k : Type} [Field k] {F P : Poly k}
  {w : Rect} {s t : k} {y : Polynomial k}
set_option maxHeartbeats 980000
set_option maxRecDepth 10000
private theorem drift_at (y : Polynomial k) (s t : k) (F : Poly k) :
    (track y s t F).derivative=track y s t (drift F) +
      y.derivative.derivative * track y s t (pderiv 1 F) := by
  have hv : track y s t («X» 1)=y.derivative := by simp [track]
  rw [chain,drift,map_add,map_mul,hv]

private theorem along_power (n : ℕ) (p q : Polynomial k) :
    p * (p^n*q).derivative - (n:Polynomial k)*p.derivative*(p^n*q) =
      p^(n+1)*q.derivative := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.derivative_mul,Polynomial.derivative_pow,Nat.succ_sub_one,pow_succ p (n+1),
      pow_succ p n,map_natCast]
    ring

local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable [CharP k 2130706433] {ξ:k}
local notation "τ" => (px-pc ξ)^2130706433

theorem mark_derivative {p : Polynomial k} (h : τ∣p) : τ∣p.derivative := by
  have hz : (2130706433:Polynomial k)=0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (Polynomial k) 2130706433 _).mpr (dvd_refl _)
  obtain ⟨Q,hQ⟩ := h
  rw [hQ,Polynomial.derivative_mul,Polynomial.derivative_pow,map_natCast,show ((2130706433:ℕ):Polynomial k)=0 from hz,zero_mul,zero_mul,zero_mul,zero_add]
  exact dvd_mul_right ..

theorem drive_dvd (h : τ ∣ track y s t F) :
    τ ∣ track y s t (drive F) - track y s t (disc F)*y.derivative.derivative := by
  have hv : track y s t («X» 1)=y.derivative := by simp [track]
  have hd := mark_derivative h
  convert (dvd_sub (dvd_mul_of_dvd_left h
    (2*(track y s t (pderiv 0 F)+track y s t (pderiv 1 (pderiv 1 F))*y.derivative.derivative)))
    (dvd_mul_of_dvd_left hd (track y s t (pderiv 1 F)))) using 1
  simp only [drive,edge,disc,map_neg,map_sub,map_add,map_mul,map_pow,map_ofNat,hv,chain]
  ring

theorem walk_dvd (h : τ ∣ track y s t F) (hv : degreeOf 1 F≤2)
    (n : ℕ) (P : Poly k) :
    τ ∣ track y s t (advance F n P) -
      (track y s t (disc F)*(track y s t P).derivative -
      (n:Polynomial k)*(track y s t (disc F)).derivative*track y s t P) := by
  have hc : track y s t (C (n:Polynomial k))=(n:Polynomial k) := by simp [track]
  convert dvd_mul_of_dvd_left (drive_dvd h) (track y s t (pderiv 1 P)) using 1
  simp only [advance,map_add,map_sub,map_mul,hc,drift_at,disc_static hv,map_zero,
    mul_zero,add_zero]
  ring

theorem jet_dvd (h : τ ∣ track y s t F) (hv : degreeOf 1 F≤2) (j : ℕ) :
    τ ∣ track y s t (jet F j) - track y s t (disc F)^j * (Polynomial.derivative^[j]) y := by
  induction j with
  | zero => simp [jet,track]
  | succ j ih =>
    rw [jet,Function.iterate_succ_apply',←along_power]
    have h₁ := dvd_mul_of_dvd_right (mark_derivative ih) (track y s t (disc F))
    have h₂ := dvd_mul_of_dvd_right ih ((j:Polynomial k)*(track y s t (disc F)).derivative)
    rw [Polynomial.derivative_sub] at h₁
    convert dvd_add (walk_dvd h hv j (jet F j)) (dvd_sub h₁ h₂) using 1
    ring

theorem eval_mark_zero {P : Polynomial k} (h : τ∣P) : P.eval ξ=0 := by
  obtain ⟨Q,hQ⟩ := h
  rw [hQ,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,sub_self,zero_pow (by decide : 2130706433≠0),zero_mul]

theorem jet_mark (h : τ ∣ track y s t F) (hv : degreeOf 1 F≤2) (j : ℕ) :
    (track y s t (jet F j)).eval ξ = (track y s t (disc F)^j * (Polynomial.derivative^[j]) y).eval ξ := by
  simpa [Polynomial.eval_sub,sub_eq_zero] using eval_mark_zero (jet_dvd h hv j)

end
section
open MvPolynomial Module Finset Cramer Generic.Budget
open scoped Classical
variable {k : Type} [Field k] {F : Poly k} {w : Rect} {ι : Type}
variable {α : Type} {I : Finset α} {Γ : Finset ι} {site value : α → k} {g : ι → Polynomial k}
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
theorem marked_chart (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i) = value i).card)
    (hs : Set.InjOn site ↑I) (hi : Set.InjOn g ↑Γ)
    (hd : ∀ z∈Γ,(g z).natDegree ≤ 132162)
    {ξ : k} (hξ : ∀ i∈I,site i≠ξ) :
    Chart Γ (fun z => Polynomial.taylor ξ (g z)) I (fun i => site i-ξ) value := by
  refine ⟨hN,?_,?_,fun i h => sub_ne_zero.mpr (hξ i h),?_,?_⟩
  · intro z hz
    simpa only [Polynomial.taylor_eval_sub] using hA z hz
  · intro i hi j hj e
    exact hs hi hj (sub_left_inj.mp e)
  · intro z hz w hw e
    exact hi hz hw (Polynomial.taylor_injective _ e)
  intro z hz
  rw [Polynomial.natDegree_taylor]
  exact hd z hz

variable [CharP k 2130706433]

theorem Level.covers_mark {Γ : Finset ι} {g : ι → Polynomial k} {S T : ι → k} {ξ : k}
    (h : Level w F) (he : ∀z∈Γ, (Polynomial.X-Polynomial.C ξ)^2130706433 ∣ track (g z) (S z) (T z) F)
    (hn : ∀z∈Γ, (track (g z) (S z) (T z) (disc F)).eval ξ ≠ 0) :
    Covers (Generic.Budget.fast (levels k w h.pos)) Γ
      (fun z => point ξ (g z) (S z) (T z)) (fun z => Polynomial.taylor ξ (g z)) := by
  intro n hn'
  let d := atTime ξ (disc F)
  let P (j : ℕ) := C (j.factorial:k)⁻¹*d^(n-j)*atTime ξ (jet F j)
  refine ⟨d^n,P,?_,?_,?_⟩
  · apply mem_room.mpr
    intro i
    have := h.pos i
    apply (degreeOf_pow_le ..).trans
    have hm : degreeOf i d ≤ 2*w i := (time_bound ..).trans (h.disc_size i)
    apply (Nat.mul_le_mul_left n hm).trans
    change _ ≤ w i*(2*(n+1))
    rw [show n*(2*w i)=w i*(2*n) by ring]
    gcongr <;>omega
  · intro j hj
    apply mem_room.mpr
    intro i
    apply (degreeOf_mul_le ..).trans
    have hm : degreeOf i d ≤ 2*w i := (time_bound ..).trans (h.disc_size i)
    have h₁ := (degreeOf_C_mul_le (d^(n-j)) i (j.factorial:k)⁻¹).trans
      ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hm))
    have h₂ := (time_bound ξ (jet F j) i).trans (h.jet_size j i)
    apply (Nat.add_le_add h₁ h₂).trans
    change _ ≤ w i*(2*(n+1))
    rw [show w i*(2*(n+1))=(n-j)*(2*w i)+w i*(2*j)+2*w i by
      conv_lhs => rw [←Nat.sub_add_cancel hj]
      ring]
    have := h.pos i
    omega
  intro z hz
  refine ⟨?_,?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ (by rw [show d = _ from rfl,time_value]; exact hn z hz)
  intro j hj
  have hp : (j.factorial:k)≠0 := by
    have hprime : Nat.Prime 2130706433 :=
      (CharP.char_is_prime_or_zero k 2130706433).resolve_right Dp
    exact fun he => (show j<2130706433 by omega).not_ge
      (hprime.dvd_factorial.mp ((CharP.cast_eq_zero_iff k 2130706433 _).mp he))
  have hh : ((Polynomial.derivative^[j]) (g z)).eval ξ =
      (j.factorial:k)*(Polynomial.taylor ξ (g z)).coeff j := by
    rw [←Polynomial.factorial_smul_hasseDeriv, Polynomial.taylor_coeff]
    simp [nsmul_eq_mul]
  dsimp only [P,d]
  rw [map_mul,map_mul,map_pow,map_pow,show point ξ (g z) (S z) (T z)
    (C (j.factorial:k)⁻¹)=(j.factorial:k)⁻¹ from (point ..).commutes _,time_value,time_value,
    jet_mark (he z hz) h.vel,Polynomial.eval_mul,Polynomial.eval_pow,hh]
  conv_rhs => rw [←Nat.sub_add_cancel hj,pow_add]
  field_simp
end
section
open MvPolynomial Module Finset Cramer QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {F G : Poly k} {g : k → Polynomial k} {S T : k → k}
  {α : Type} {Γ : Finset k} {I : Finset α} {site value : α → k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
structure Stamp (Γ : Finset k) (g : k → Polynomial k) (S T : k → k)
    (I : Finset α) (site value : α → k) (F : Poly k) (ξ:k) : Prop
    extends Sample Γ g I site value where
  count : 20000000000000000 ≤ Γ.card
  bounds : Surface F
  origin : ∀ i∈I, site i≠ξ
  equation : ∀ z∈Γ, (px-pc ξ)^2130706433 ∣ track (g z) (S z) (T z) F
  smooth : ∀ z∈Γ, (track (g z) (S z) (T z) (disc F)).eval ξ≠0

variable [CharP k 2130706433] {ξ : k} {P Q : Wide k}

private theorem mark_part_static (h : degreeOf 1 P=0) : pderiv 1 P=0 := by
  apply MvPolynomial.ext
  intro m
  have hz : P.coeff (m+Finsupp.single 1 1)=0 := by
    by_contra hn
    have hh := monomial_le_degreeOf 1 (mem_support_iff.mpr hn)
    simp [h] at hh
  simp [coeff_pderiv,hz]

theorem Stamp.basic (h : Stamp Γ g S T I site value F ξ) (z) (hz : z∈Γ) :
    point ξ (g z) (S z) (T z) (atTime ξ F)=0 ∧
    point ξ (g z) (S z) (T z) (pderiv 1 (atTime ξ F))≠0 := by
  have he := eval_mark_zero (h.equation z hz)
  rw [time_value]
  refine ⟨he,?_⟩
  rw [atTime,pderiv_map,←atTime,time_value]
  intro e
  apply h.smooth z hz
  simp [disc,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_mul,he,e]

private theorem factored_le {r : Rect} (h : sizes (P*Q)≤r) (hn : P*Q≠0) :
    sizes Q ≤ r := by
  intro i
  apply le_trans _ (h i)
  obtain ⟨hP,hQ⟩ := mul_ne_zero_iff.mp hn
  change degreeOf i Q ≤ degreeOf i (P*Q)
  rw [degreeOf_mul_eq hP hQ]
  omega

theorem Stamp.independent (h : Stamp Γ g S T I site value F ξ)
    (hp : sizes P≤four 1000 0 6)
    (he : ∀ z∈Γ, point ξ (g z) (S z) (T z) P=0) : P=0 := by
  by_contra hn
  have hF : atTime ξ F≠0 := by
    obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le Dp h.count)
    intro e
    exact (h.basic z hz).2 (by rw [e,map_zero,map_zero])
  letI : GCDMonoid (Wide k) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨A,B,hA,hB,hd⟩ := extract_gcd (atTime ξ F) P
  let D := gcd (atTime ξ F) P
  change atTime ξ F=D*A at hA
  change P=D*B at hB
  have hA' : D*A≠0 := hA ▸ hF
  have hB' : D*B≠0 := hB ▸ hn
  have hs : pderiv 1 D=0 := by
    apply mark_part_static
    have hh : degreeOf 1 P≤0 := hp 1
    rw [hB,degreeOf_mul_eq (left_ne_zero_of_mul hB') (right_ne_zero_of_mul hB')] at hh
    omega
  have hD (z) (hz : z∈Γ) : point ξ (g z) (S z) (T z) D≠0 := by
    intro e
    apply (h.basic z hz).2
    rw [hA,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hs,mul_zero,add_zero,map_mul,e,zero_mul]
  have hchart := marked_chart h.size (fun z hz => (h.hits z hz).trans' Dp)
    h.sites h.inj h.degrees h.origin
  have hbound : sizes (atTime ξ F) ≤ four 171 2 1 := fun i =>
    (time_bound ..).trans (h.bounds i)
  have hL := h.bounds.level
  have hb := project _ hL.pos (four 171 2 1) (four 1000 0 6)
    (right_ne_zero_of_mul hA') (right_ne_zero_of_mul hB') (gcd_isUnit_iff_isRelPrime.mp hd)
    (factored_le (by rw [←hA]; exact hbound) hA')
    (factored_le (by rw [←hB]; exact hp) hB')
    hchart.hN hchart.hA hchart.overlap hchart.hs hchart.hz hchart.hd hchart.hi
    (hL.covers_mark h.equation h.smooth)
    (fun z hz => by
      have e := (h.basic z hz).1
      rw [hA,map_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (hD z hz))
    (fun z hz => by
      have e := he z hz
      rw [hB,map_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (hD z hz))
  exact (show ¬20000000000000000 ≤ 2*(2*194310)^2*
    mix (four 171 1 1) (four 171 2 1) (four 1000 0 6) by decide) (h.count.trans hb)

end
section
variable [CharP k 2130706433] {ξ : k}
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
theorem Stamp.zero (h : Stamp Γ g S T I site value F ξ) (n : ℕ)
    (hp : ∀ i, degreeOf i G ≤ four 1000 0 6 i)
    (he : ∀ z∈Γ, (px-pc ξ)^n ∣ track (g z) (S z) (T z) G) :
    C (px-pc ξ)^n ∣ G := by
  induction n generalizing G with
  | zero => simp
  | succ n ih =>
    by_cases hzero : G=0
    · exact hzero.symm ▸ dvd_zero _
    have hdiv : C (px-pc ξ) ∣ G := by
      rw [C_dvd_iff_map_hom_eq_zero (Polynomial.evalRingHom ξ) _
        (fun p => Polynomial.dvd_iff_isRoot.symm)]
      apply h.independent (P:=atTime ξ G) (fun i => (time_bound ..).trans (hp i))
      intro z hz
      rw [time_value]
      exact Polynomial.dvd_iff_isRoot.mp ((dvd_pow_self _ (by omega : n+1≠0)).trans (he z hz))
    obtain ⟨R,hR⟩ := hdiv
    have hr (i : Fin 4) : degreeOf i R ≤ four 1000 0 6 i :=
      (degree_dvd ⟨_,hR.trans (mul_comm ..)⟩ hzero i).trans (hp i)
    have hh : ∀ z∈Γ, (px-pc ξ)^n ∣ track (g z) (S z) (T z) R := by
      intro z hz
      have ht := he z hz
      rw [hR,map_mul,show track (g z) (S z) (T z) (C (px-pc ξ))=px-pc ξ by simp [track],
        pow_succ'] at ht
      obtain ⟨Q,hQ⟩ := ht
      rw [mul_assoc] at hQ
      exact ⟨Q,mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero ξ) hQ⟩
    rw [hR,pow_succ']
    exact mul_dvd_mul_left _ (ih hr hh)

theorem Stamp.coefficients (h : Stamp Γ g S T I site value F ξ) (n : ℕ)
    {P : Four k} (hy : degreeOf 1 P ≤ 1000) (hs : degreeOf 2 P≤6) (ht : degreeOf 3 P≤6)
    (he : ∀ z∈Γ, (px-pc ξ)^n ∣ applyTo (g z) (S z) (T z) P) :
    («X» 0-C ξ)^n ∣ P := by
  have hh : C (px-pc ξ)^n ∣ embed k P := by
    apply h.zero
    · intro i
      apply (degree_embed P i).trans
      fin_cases i
      · exact hy
      · exact le_rfl
      · exact hs
      · exact ht
    intro z hz
    rw [track,eval_embed]
    exact he z hz
  have hx := map_dvd (velocity k) hh
  rw [map_pow,velocity_C,show velocity k (embed k P)=pc P from forward_embed _,
    ←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at hx
  simpa [Aster71.Plane.Cramer.base] using hx 0

end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
def rate (F : Poly k) (j:ℕ) := (velocity k F).coeff j
def residue (F G : Poly k) (j:ℕ) := rate F 2 * rate G j - rate G 2 * rate F j
def vanish (F G : Poly k) := rate F 2 * residue F G 0 ^ 2 -
    rate F 1 * residue F G 1 * residue F G 0 + rate F 0 * residue F G 1 ^ 2

theorem Surface.rate_eq (h:Surface F) :
    F=embed k (rate F 2) * «X» 1 ^ 2 + embed k (rate F 1)*«X» 1+embed k (rate F 0) := by
  have he := Match.as_quad ((veldeg F).trans_le (show degreeOf 1 F≤2 from h 1))
  apply_fun (velocity k).symm at he
  simp only [RingEquiv.symm_apply_apply,Match.quad,map_add,map_mul,map_pow,from_C,from_X] at he
  exact he

theorem Surface.visit (h:Surface F) (y:Polynomial k) (s t:k) :
    track y s t F = applyTo y s t (rate F 2)*y.derivative^2+
      applyTo y s t (rate F 1)*y.derivative+applyTo y s t (rate F 0) := by
  conv_lhs => rw [h.rate_eq]
  simp only [track,map_add,map_mul,map_pow,eval_embed,eval_X]
  rfl

theorem residue_size (hf:Surface F) (hg:Surface G) {i:Fin 4} {d:ℕ}
    (hs:∀ A:Four k, Short A → degreeOf i A≤d) (j:ℕ) :
    degreeOf i (residue F G j) ≤ d+d :=
  (degreeOf_sub_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans (Nat.add_le_add (hs _ (hf.short _)) (hs _ (hg.short _))))
    ((degreeOf_mul_le ..).trans (Nat.add_le_add (hs _ (hg.short _)) (hs _ (hf.short _)))))

theorem vanish_size (hf:Surface F) (hg:Surface G) {i:Fin 4} {d:ℕ}
    (hs:∀ A:Four k, Short A → degreeOf i A≤d) :
    degreeOf i (vanish F G) ≤ 5*d := by
  have h₁ := residue_size hf hg hs 1
  have h₀ := residue_size hf hg hs 0
  have ht (j:ℕ) : degreeOf i (rate F j)≤d := hs _ (hf.short j)
  apply (degreeOf_add_le ..).trans
  apply max_le
  · apply (degreeOf_sub_le ..).trans
    apply max_le
    · exact (degreeOf_mul_le ..).trans ((Nat.add_le_add (ht _) (degreeOf_pow_le ..)).trans (by omega))
    apply (degreeOf_mul_le ..).trans
    exact (Nat.add_le_add ((degreeOf_mul_le ..).trans (Nat.add_le_add (ht _) h₁)) h₀).trans (by omega)
  exact (degreeOf_mul_le ..).trans ((Nat.add_le_add (ht _) (degreeOf_pow_le ..)).trans (by omega))

theorem vanish_eval (hf : Surface F) (hg : Surface G) (y:Polynomial k) (s t:k)
    {u:Polynomial k} (he : track y s t F=0) (hh : u ∣ track y s t G) :
    u ∣ applyTo y s t (vanish F G) := by
  let φ := applyTo y s t
  have hd : u ∣ φ (residue F G 1)*y.derivative+φ (residue F G 0) := by
    convert (dvd_mul_of_dvd_right hh (φ (rate F 2))) using 1
    rw [hg.visit]
    rw [hf.visit] at he
    simp only [residue,φ,map_sub,map_mul]
    linear_combination -(applyTo y s t (rate G 2))*he
  convert dvd_mul_of_dvd_left hd
    (φ (rate F 2)*(φ (residue F G 0)-φ (residue F G 1)*y.derivative) -
      φ (rate F 1)*φ (residue F G 1)) using 1
  rw [hf.visit] at he
  simp only [vanish,map_add,map_sub,map_mul,map_pow,φ]
  linear_combination (applyTo y s t (residue F G 1))^2 * he

variable [CharP k 2130706433] {ξ:k}
theorem Scene.align (h : Scene Γ g S T I site value F) (hd : weightedTotalDegree total F≤16)
    {Δ : Finset k} (hΔ : Δ⊆Γ) (hs : Stamp Δ g S T I site value G ξ) :
    («X» 0-C ξ)^297353216∣residue F G 1 ∧ («X» 0-C ξ)^297353216∣residue F G 0 := by
  refine h.sharp hd ξ (residue_size h.bounds hs.bounds (d:=1) (fun A ha => ha.2.1) 1)
    (residue_size h.bounds hs.bounds (d:=1) (fun A ha => ha.2.1) 0) ?_
  refine hs.coefficients 2130706433 (P:=vanish F G) ?_ ?_ ?_ ?_
  · exact (vanish_size h.bounds hs.bounds (d:=171) (fun A ha => ha.1)).trans Dp
  · exact (vanish_size h.bounds hs.bounds (d:=1) (fun A ha => ha.2.1)).trans Dp
  · exact (vanish_size h.bounds hs.bounds (d:=1) (fun A ha => ha.2.2)).trans Dp
  intro z hz
  exact vanish_eval h.bounds hs.bounds _ _ _ (h.equation z (hΔ hz)) (hs.equation z hz)

end
section
variable [CharP k 2130706433] {ξ:k}
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
section
theorem mark_scale (ξ:k) : Scale ((«X» 0-C ξ):Four k) (degreeOf 0) := by
  have tp : Prime ((«X» 0-C ξ) : Four k) := by
    apply (MulEquiv.prime_iff (finSuccEquiv k 3).toMulEquiv).mp
    change Prime (finSuccEquiv k 3 _)
    simp [finSuccEquiv_apply]
    exact Polynomial.prime_X_sub_C _
  refine ⟨tp,?_,fun ha hb => degreeOf_mul_eq ha hb,fun x y => degreeOf_sub_le ..,by simp⟩
  have h := degreeOf_sub_le 0 ((«X» 0) : Four k) (C ξ)
  have hh := degreeOf_add_le 0 ((«X» 0-C ξ) : Four k) (C ξ)
  simp [degreeOf_X] at h hh
  omega

theorem Scene.rate_x (h : Scene Γ g S T I site value F)
    (hd : weightedTotalDegree total F≤16) (i:ℕ) : degreeOf 0 (rate F i) ≤ 3000000 :=
  (speed_x F i 132162).trans (h.low_height hd)

theorem Scene.rate_ne (h : Scene Γ g S T I site value F) : rate F 2 ≠ 0 := by
  have hv := (veldeg F).trans h.velocity
  have hl := lead_ne h.prime.ne_zero
  rw [lead,Polynomial.leadingCoeff,hv] at hl
  exact hl

theorem Surface.top_deriv (h:Surface G) : rate (pderiv 1 G) 2=0 := by
  rw [rate,vel_deriv,Polynomial.coeff_derivative]
  have hv := (veldeg G).trans_le (show degreeOf 1 G≤2 from h 1)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]

theorem Surface.deriv_visit (h:Surface G) (y:Polynomial k) (s t:k) :
    track y s t (pderiv 1 G) = 2*applyTo y s t (rate G 2)*y.derivative+
      applyTo y s t (rate G 1) := by
  rw [h.part.visit,h.top_deriv,map_zero,zero_mul,zero_add]
  simp only [rate,vel_deriv,Polynomial.coeff_derivative,map_mul,map_natCast]
  norm_num
  simp only [map_ofNat]
  exact Or.inl (mul_comm ..)

theorem Scene.pivot (h : Scene Γ g S T I site value F)
    (hd : weightedTotalDegree total F≤16)
    {Δ : Finset k} (hΔ : Δ⊆Γ) (hs : Stamp Δ g S T I site value G ξ) :
    ¬ («X» 0-C ξ)^3000001∣rate G 2 := by
  intro hbot
  have h₂ : «X» 0-C ξ∣rate G 2 := (dvd_pow_self _ (by decide : 3000001≠0)).trans hbot
  have h₁ : «X» 0-C ξ∣rate G 1 := by
    have hh := (h.align hd hΔ hs).1
    have ha := (pow_dvd_pow _ (by decide : 3000001 ≤ 297353216)).trans hh
    have hb := dvd_add ha (dvd_mul_of_dvd_left hbot (rate F 1))
    rw [residue,sub_add_cancel] at hb
    exact (dvd_pow_self _ (show 3000001-degreeOf 0 (rate F 2) ≠ 0 by
      have := h.rate_x hd 2
      omega)).trans ((mark_scale ξ).cancel h.rate_ne hb)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le Dp hs.count)
  have hv (P:Four k) (hp:«X» 0-C ξ∣P) :
      (applyTo (g z) (S z) (T z) P).eval ξ=0 := by
    apply Polynomial.dvd_iff_isRoot.mp
    simpa [applyTo] using map_dvd (applyTo (g z) (S z) (T z)) hp
  apply (hs.basic z hz).2
  rw [atTime,pderiv_map,←atTime,time_value,hs.bounds.deriv_visit]
  simp [Polynomial.eval_add,Polynomial.eval_mul,hv _ h₁,hv _ h₂]

end
section
def Witness (ξ:k) (y:Polynomial k) (s t:k) (G:Poly k) :=
  (px-pc ξ)^2130706433 ∣ track y s t G ∧
  ((track y s t (pderiv 1 G)).eval ξ ≠0 ∨
    (px-pc ξ)^2130706433 ∣ track y s t (pderiv 1 G) ∧
    (track y s t (pderiv 1 (pderiv 1 G))).eval ξ ≠0)

theorem good_disc {y:Polynomial k} {s t:k} (he : (px-pc ξ)^2130706433 ∣ track y s t G)
    (hn : (track y s t (pderiv 1 G)).eval ξ ≠0) :
    (track y s t (disc G)).eval ξ ≠0 := by
  simp only [disc,map_sub,map_mul,map_pow,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,eval_mark_zero he,mul_zero,zero_mul,sub_zero]
  exact pow_ne_zero _ hn

theorem Scene.witness (h : Scene Γ g S T I site value F)
    (hd : weightedTotalDegree total F≤16)
    (hg : Surface G) (ho : ∀ i∈I, site i≠ξ)
    (he : ∀ z∈Γ, Witness ξ (g z) (S z) (T z) G) :
    ∃ Δ⊆Γ, Stamp Δ g S T I site value G ξ := by
  let p := fun z => (track (g z) (S z) (T z) (pderiv 1 G)).eval ξ ≠ 0
  let Δ := Γ.filter p
  let Ω := Γ.filter (fun z => ¬p z)
  have hΔ : Δ⊆Γ := filter_subset ..
  have hΩ : Ω⊆Γ := filter_subset ..
  by_cases hc : 20000000000000000 ≤ Δ.card
  · exact ⟨Δ,hΔ,⟨h.toSample.trim hΔ,hc,hg,ho,fun z hz => (he z (hΔ hz)).1,
      fun z hz => good_disc (he z (hΔ hz)).1 (mem_filter.mp hz).2⟩⟩
  have hx : 20000000000000000 ≤ Ω.card := by
    have hcard : Δ.card + Ω.card = Γ.card := card_filter_add_card_filter_not ..
    have := h.count
    omega
  have ht (z) (hz : z∈Ω) := (he z (hΩ hz)).2.resolve_left (mem_filter.mp hz).2
  have hh : Stamp Ω g S T I site value (pderiv 1 G) ξ :=
    ⟨h.toSample.trim hΩ,hx,hg.part,ho,fun z hz => (ht z hz).1,
      fun z hz => good_disc (ht z hz).1 (ht z hz).2⟩
  exact False.elim (h.pivot hd hΩ hh (by rw [hg.top_deriv]; exact dvd_zero _))

theorem Scene.align_all (h : Scene Γ g S T I site value F)
    (hd : weightedTotalDegree total F≤16)
    (hg : Surface G) (ho : ∀ i∈I, site i≠ξ)
    (he : ∀ z∈Γ, Witness ξ (g z) (S z) (T z) G) :
    (¬ («X» 0-C ξ)^3000001∣rate G 2) ∧
    («X» 0-C ξ)^297353216∣residue F G 1 ∧ («X» 0-C ξ)^297353216∣residue F G 0 := by
  obtain ⟨Δ,hΔ,hs⟩ := h.witness hd hg ho he
  exact ⟨h.pivot hd hΔ hs,h.align hd hΔ hs⟩

end
section
def slope_at (P : Fin 3 → Polynomial k) (y : Polynomial k) :=
  2*P 2*y.derivative + P 1

def Admits (ξ:k) (y:Polynomial k) (P : Fin 3 → Polynomial k) : Prop :=
  (∑ j : Fin 3,P j*y.derivative^j.val) = 0 ∧
    ((slope_at P y).eval ξ ≠ 0 ∨ slope_at P y = 0 ∧ (P 2).eval ξ ≠ 0)

theorem good_origin [Infinite k] (I:Finset α) (site : α → k) (Γ:Finset k)
    (g:k → Polynomial k) (P : k → Fin 3 → Polynomial k)
    (he : ∀ z∈Γ,(∃ b,P z b≠0) ∧ ∑ b : Fin 3,P z b*(g z).derivative^b.val=0) :
    ∃ ξ:k, (∀ i∈I,site i≠ξ) ∧ ∀ z∈Γ,
      (∃ b,(P z b).eval ξ≠0) ∧ Admits ξ (g z) (P z) := by
  let f := fun z => univ.image (P z) ∪ {slope_at (P z) (g z)}
  let D := Γ.biUnion f
  let E := D.biUnion (fun p => p.roots.toFinset)
  obtain ⟨ξ,hξ⟩ := (E ∪ I.image site).exists_notMem
  have hv (z:k) (hz:z∈Γ) (p:Polynomial k) (hp:p∈f z) (hn:p≠0): p.eval ξ≠0 := by
    intro e
    apply hξ
    exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_biUnion.mpr ⟨z,hz,hp⟩,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr e)⟩)
  refine ⟨ξ,fun i hi e => hξ (mem_union_right _ (mem_image.mpr ⟨i,hi,e⟩)),?_⟩
  intro z hz
  have hb (b) := hv z hz (P z b) (mem_union_left _ (mem_image.mpr ⟨b,mem_univ _,rfl⟩))
  obtain ⟨⟨i,hi⟩,hs⟩ := he z hz
  refine ⟨⟨i,hb i hi⟩,hs,?_⟩
  by_cases ha : slope_at (P z) (g z)=0
  · refine Or.inr ⟨ha,hb 2 ?_⟩
    intro h
    simp [slope_at,h] at ha
    simp [Fin.sum_univ_three,h,ha] at hs
    fin_cases i <;> contradiction
  exact Or.inl (hv z hz _ (mem_union_right _ (mem_singleton_self _)) ha)

theorem conic_rate (H:Fin 3 → Four k) (j:Fin 3) : rate (conic H) j.val=H j := by
  have hv (A : Four k) : velocity k (embed k A)=pc A := forward_embed _
  fin_cases j <;> simp [rate,conic,Fin.sum_univ_three,velocity_X,hv,Polynomial.coeff_C_mul_X_pow]

theorem conic_deriv (H:Fin 3 → Four k) (hH:∀ j,Short (H j))
    (y:Polynomial k) (s t:k) :
    track y s t (pderiv 1 (conic H))=slope_at (applyTo y s t ∘ H) y ∧
    track y s t (pderiv 1 (pderiv 1 (conic H)))=2*applyTo y s t (H 2) := by
  have h := conic_size hH
  have h₂ : rate (conic H) 2 = H 2 := conic_rate H 2
  have h₁ : rate (conic H) 1 = H 1 := conic_rate H 1
  have hv : rate (pderiv 1 (conic H)) 1=rate (conic H) 2*2 := by
    norm_num [rate,vel_deriv,Polynomial.coeff_derivative]
  rw [h.deriv_visit,h.part.deriv_visit,h.top_deriv,hv,h₂,h₁]
  simp [slope_at,map_ofNat,mul_comm]

theorem Admits.witness {y:Polynomial k} {P:Fin 3 → Polynomial k}
    {H:Fin 3 → Four k} {s t c:k}
    (h : Admits ξ y P) (hH:∀j,Short (H j)) (hc:c≠0)
    (he : ∀j, (px-pc ξ)^2130706433 ∣ P j - pc c * applyTo y s t (H j)) :
    Witness ξ y s t (conic H) := by
  have hc' : IsUnit (pc c) := (isUnit_iff_ne_zero.mpr hc).map pc
  constructor
  · have hu := dvd_sum (s:=univ) (fun i _ => dvd_mul_of_dvd_left (he i) (y.derivative^i.val))
    simp only [sub_mul,sum_sub_distrib,h.1,zero_sub,mul_assoc,←mul_sum,dvd_neg] at hu
    simpa only [track,conic,map_sum,map_mul,eval_embed,map_pow,eval_X,
      Matrix.cons_val_one,Matrix.cons_val_zero] using hc'.dvd_mul_left.mp hu
  have hh : (px-pc ξ)^2130706433 ∣ slope_at P y-
      pc c*slope_at (applyTo y s t ∘ H) y := by
    convert dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (he 2) 2) y.derivative)
      (he 1) using 1
    simp only [slope_at,Function.comp_apply]
    ring
  rw [(conic_deriv H hH ..).1,(conic_deriv H hH ..).2]
  rcases h.2 with hs|⟨hs,hv⟩
  · left
    intro hz
    have hx := eval_mark_zero hh
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,hz,mul_zero,sub_zero] at hx
    exact hs hx
  have ht : (2:k)≠0 := by
    exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  rw [hs,zero_sub,dvd_neg] at hh
  refine Or.inr ⟨hc'.dvd_mul_left.mp hh,?_⟩
  have hx := eval_mark_zero (he 2)
  rw [Polynomial.eval_sub,Polynomial.eval_mul,sub_eq_zero] at hx
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat]
  exact mul_ne_zero ht (right_ne_zero_of_mul (hx ▸ hv))

end
end
end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Cramer
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {P Q : K[X][X]} {e i t w : ℕ}
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
def polarDisc (b : ℕ) (P : K[X][X]) : K[X] :=
  resultant (derivative P) (polarTail b P) (b-1) (b-1)

theorem derivative_moved (a b : K) (P : K[X][X]) :
    derivative (moved a b P) = moved a b (derivative P) := by
  simp only [moved_def,taylor_apply,derivative_comp,derivative_map,derivative_add,
    derivative_X,derivative_C,add_zero,one_mul]

theorem polarDisc_moved (a b : K) (hp : P.natDegree=e+1) (he : ((e+1:ℕ):K)≠0) :
    polarDisc (e+1) (moved a b P) = taylor a (polarDisc (e+1) P) := by
  have hd := diff_degree hp he
  have hx := moved_resultant (R:=derivative P) a b (tail_degree hp)
  rw [hd] at hx
  have hel : polarTail (e+1) (moved a b P) =
      moved a b (polarTail (e+1) P) + moved a b (derivative P) * C (C b) := by
    have hm : moved a b «X» = «X»+C (C b) := by rw [moved_def,map_X,taylor_X]
    rw [polarTail,polarTail,derivative_moved,map_sub,map_mul,map_mul,hm]
    simp only [map_natCast]
    ring
  rw [polarDisc,polarDisc,Nat.add_sub_cancel,hel,derivative_moved,
    resultant_add_mul_right _ _ _ _ _ (by rw [natDegree_C,zero_add])
      (by rw [moved_natDegree,hd])]
  exact hx

theorem polarDisc_order (hw : w≤t) (ht : t≤e+1) (hw₀ : 0<w ∨ t=0)
    (h : Koala29.Contact.Syl.ordinary P w) (hv : vertical_order P t) :
    («X» : K[X])^((w-1)*w+(t-w)) ∣ polarDisc (e+1) P := by
  exact order_wedge hw₀ hw ht (diff_order h) (tail_order h _)
    (diff_vertical hv) (tail_vertical hv _)

def discCost (b m : ℕ) :=
  if m≤1 then 0 else if m≤b then (m-1-1)*(m-1)+1 else (b-1)*(b+2*(m-1-b))

theorem vertical_contact {m : ℕ}
    (hp : 0<m → Koala29.Contact.Syl.ordinary (C «X» * P - «X» * Q) (m-1+2)) : vertical_order Q m := by
  intro j hj
  have he := hp (by omega) (j+1)
  rw [coeff_sub,coeff_C_mul,coeff_X_mul] at he
  have hm : («X» : K[X]) ∣ «X»*(P.coeff (j+1)) - Q.coeff j :=
    (dvd_pow_self _ (by omega : m-1+2-(j+1) ≠ 0)).trans he
  simpa using dvd_sub (dvd_mul_right «X» (P.coeff (j+1))) hm


theorem polarDisc_height {N z : ℕ} (h : weighted P N ((e+1)*N+z)) :
    (polarDisc (e+1) P).natDegree ≤ e*((e+1)*N+2*z) := by
  have h₁ : weighted (derivative P) N (e*N+z) := by
    intro j hj
    rw [coeff_derivative] at hj ⊢
    have hd := h _ (left_ne_zero_of_mul hj)
    have hb := natDegree_mul_le (p:=P.coeff (j+1)) (q:=((j:K[X])+1))
    rw [← Nat.cast_succ,natDegree_natCast] at hb
    rw [← Nat.cast_succ]
    rw [add_mul,add_mul,one_mul] at hd
    omega
  have h₂ : weighted (polarTail (e+1) P) N (e*N+(N+z)) := by
    intro j hj
    rw [tail_coeff] at hj ⊢
    have hd := h _ (left_ne_zero_of_mul hj)
    have hb := natDegree_mul_le (p:=P.coeff j) (q:=(((e+1:ℕ):K[X])-j))
    have hz := natDegree_sub_le (((e+1:ℕ):K[X])) (j:K[X])
    rw [natDegree_natCast,natDegree_natCast] at hz
    rw [add_mul,one_mul] at hd
    omega
  apply (degree_resultant h₁ h₂).trans
  exact le_of_eq (by ring)


end
section
variable {b m s : ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
def radialCost (d b m : ℕ) :=
  if m≤b then (m-1)*(m-1)+(m-1-1) else
  let s := max 1 (m-1-b)
  d*s + m*(m-1-s)

theorem extract_X {s : ℕ} (hs : 1≤s) (hs' : s=max 1 (m-1-b))
    (hq : Q.natDegree≤b) (hm : b<m)
    (hB : Koala29.Contact.Syl.ordinary Q (m-1)) (hv : vertical_order Q m) :
    C («X»^s) ∣ Q := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  by_cases hi : i≤b
  · by_cases h : s=1
    · rw [h,pow_one]
      exact hv i (by omega)
    exact dvd_trans (pow_dvd_pow _ (by omega)) (hB i)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact dvd_zero _

theorem extract_ordinary (hu : Koala29.Contact.Syl.ordinary (C («X»^s)*P) m) :
    Koala29.Contact.Syl.ordinary P (m-s) := by
  intro i
  have h := hu i
  rw [coeff_C_mul] at h
  by_cases hi : s+i ≤ m
  · rw [show m-i=s+(m-s-i) by omega,pow_add,mul_dvd_mul_iff_left
      (pow_ne_zero _ X_ne_zero)] at h
    exact h
  rw [show m-s-i=0 by omega,pow_zero]
  exact one_dvd _

theorem radial_high (hm : m≤e) (hb : b+1≤e) (hq : Q.natDegree≤b)
    (hB : Koala29.Contact.Syl.ordinary (C («X»^(s+1))*Q) (m-1))
    (hC : Koala29.Contact.Syl.ordinary (C «X» * P - «X» * (C («X»^(s+1))*Q)) (m-1+2))
    (hm' : 0<m) :
    («X» : K[X])^(e*(s+1)+m*(m-1-(s+1))) ∣ resultant P (C («X»^(s+1))*Q) e b := by
  let U : K[X][X] := -(C («X»^s)*«X»)
  have hv : U.natDegree+b≤e := by
    unfold U
    rw [natDegree_neg]
    have hx := natDegree_C_mul_le («X»^s : K[X]) «X»
    rw [natDegree_X] at hx
    omega
  have eq : C («X»^1)*(P+Q*U) = C «X» * P - «X» * (C («X»^(s+1))*Q) := by
    unfold U
    rw [pow_one,pow_succ,map_mul]
    ring
  have hR : Koala29.Contact.Syl.ordinary (P+Q*U) m := by
    have ho := extract_ordinary (s:=1) (P:=P+Q*U) (m:=m-1+2) (by rwa [eq])
    rwa [show m-1+2-1=m by omega] at ho
  rw [resultant_C_mul_right,← resultant_add_mul_left _ _ _ _ _ hv hq,
    ← pow_mul,Nat.mul_comm (s+1) e,pow_add]
  exact mul_dvd_mul_left _ (order_resultant hm hR (extract_ordinary hB))

theorem radial_local (hm : m≤e) (hb : b+1≤e)
    (hp : P.natDegree≤e) (hq : Q.natDegree≤b)
    (hA : Koala29.Contact.Syl.ordinary P (m-1)) (hB : Koala29.Contact.Syl.ordinary Q (m-1))
    (hC : 0<m → Koala29.Contact.Syl.ordinary (C «X» * P - «X» * Q) (m-1+2)) :
    («X» : K[X])^(radialCost e b m) ∣ resultant P Q e b := by
  unfold radialCost
  split
  · by_cases h : 0<m
    · exact order_boost_of_le hb (by omega) hp hq hA hB (hC h)
    rw [show m=0 by omega]
    simp
  · let s := max 1 (m-1-b)
    obtain ⟨Q₀,hQ₀⟩ := extract_X (s:=s) (by unfold s; omega) rfl hq (by omega) hB
      (vertical_contact hC)
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by unfold s; omega)
    change («X» : K[X])^(e*s+m*(m-1-s)) ∣ resultant P Q e b
    rw [hu] at hQ₀ ⊢
    rw [hQ₀] at hB hC hq ⊢
    rw [natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at hq
    exact radial_high hm hb hq hB (hC (by omega)) (by omega)

theorem radial_total {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
    (ha : P.natDegree=e) (hq : Q.natDegree=b) (hb : b+1≤e)
    (hr : resultant P Q e b ≠ 0) (hi : Set.InjOn site ↑I)
    (hc : ∀ i∈I, μ i ≤ e ∧ Koala29.Contact.Syl.ordinary (moved (site i) (value i) P) (μ i-1) ∧
       Koala29.Contact.Syl.ordinary (moved (site i) (value i) Q) (μ i-1) ∧
       (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) P -
         «X»*moved (site i) (value i) Q) (μ i-1+2))) :
    (∑ i∈I,radialCost e b (μ i)) ≤ (resultant P Q e b).natDegree := by
  refine charge_length hr hi ?_
  intro i hm
  obtain ⟨hd,hA,hB,hC⟩ := hc i hm
  have he := moved_resultant (R:=P) (P:=Q) (site i) (value i) hq.le
  rw [ha] at he
  rw [← xd_taylor,← he]
  exact radial_local hd hb (by rw [moved_natDegree,ha]) (by rw [moved_natDegree,hq]) hA hB hC

end
section
variable {m b d : ℕ} {α r : K}
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
private theorem restore_dvd (h : C «X» ∣ moved α r P) : C («X»-C α) ∣ P := by
  have he : (moved (-α) (-r)).comp (moved α r) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro u
      simp only [RingHom.comp_apply,moved_cast,taylor_taylor,neg_add_cancel,taylor_zero,
        RingHom.id_apply]
    simp only [RingHom.comp_apply,moved_def,map_X,taylor_X,RingHom.id_apply]
    simp [map_C,taylor_C]
  have hd := map_dvd (moved (-α) (-r)) h
  rwa [← RingHom.comp_apply (moved (-α) (-r)) (moved α r) P,he,RingHom.id_apply,moved_cast,taylor_X,map_neg,
    ← sub_eq_add_neg] at hd

theorem radial_cut (hp : IsRelPrime P Q) (he : P.natDegree=d)
    (hb : Q.natDegree+2≤d)
    (hA : Koala29.Contact.Syl.ordinary (moved α r P) (m-1)) (hB : Koala29.Contact.Syl.ordinary (moved α r Q) (m-1))
    (hC : 0<m → Koala29.Contact.Syl.ordinary (C «X»*moved α r P-«X»*moved α r Q) (m-1+2)) : m≤d := by
  by_contra! hm
  have hu : C «X» ∣ moved α r Q := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    by_cases hj : j ≤ Q.natDegree
    · exact (dvd_pow_self _ (by omega : m-1-j≠0)).trans (hB j)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [moved_natDegree];omega)]
    exact dvd_zero _
  have hv : C «X» ∣ moved α r P := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    rcases lt_trichotomy j d with hj|rfl|hj
    · exact (dvd_pow_self _ (by omega : m-1-j≠0)).trans (hA j)
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      have hz := hC (by omega) (n+1)
      rw [coeff_sub,coeff_C_mul,coeff_X_mul,coeff_eq_zero_of_natDegree_lt
        (show (moved α r Q).natDegree<n by rw [moved_natDegree];omega),sub_zero] at hz
      have hr := dvd_trans (pow_dvd_pow («X»:K[X]) (show 2≤m-1+2-(n+1) by omega)) hz
      rwa [pow_two,mul_dvd_mul_iff_left X_ne_zero] at hr
    rw [coeff_eq_zero_of_natDegree_lt (by rw [moved_natDegree];omega)]
    exact dvd_zero _
  exact (prime_X_sub_C α).not_unit (isUnit_C.mp (hp (restore_dvd hv) (restore_dvd hu)))

theorem exact_height {H N : ℕ} (hb : b+1≤d) (hh : d*N≤H)
    (hP : weighted P N H) (hQ : weighted Q N (H-N)) :
    (resultant P Q d b).natDegree+d*(b+1)*N ≤ (d+b)*H := by
  have hl := (Nat.mul_le_mul_right N hb).trans hh
  rw [add_mul,one_mul] at hl
  have hz : weighted P N (d*N+(H-d*N)) := by rwa [Nat.add_sub_of_le hh]
  have hx : weighted Q N (b*N+(H-N-b*N)) := by rwa [Nat.add_sub_of_le (by omega)]
  apply (Nat.add_le_add_right (degree_resultant hz hx) _).trans
  rw [Nat.add_sub_of_le (show b*N≤H-N by omega),Nat.mul_sub,Nat.mul_sub]
  have h₁ := Nat.mul_le_mul_left d (show N≤H by omega)
  have h₂ := Nat.mul_le_mul_left b hh
  rw [add_mul,mul_assoc,add_mul,one_mul,mul_add,← mul_assoc d b N,
    mul_comm d b,mul_assoc b d]
  omega


open QuadTaylor.Euler.Simple
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] {A B : Four k}

theorem polar_weights (A B : Four k) (N : ℕ) :
    weighted (polar k A) N (altitude N (law A B)) ∧
    weighted (polar k B) N (altitude N (law A B)-N) := by
  constructor
  · intro j hj
    have he : (velocity k (law A B)).coeff 0 = -A := by simp [law]
    simpa only [he,map_neg,coeff_neg,natDegree_neg,Nat.add_zero] using
      polar_height (law A B) N 0 j (by simpa [he] using hj)
  · intro j hj
    have he : (velocity k (law A B)).coeff 1 = B := by simp [law]
    apply Nat.le_sub_of_add_le
    simpa only [he,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
      polar_height (law A B) N 1 j (by rwa [he])

end
section
open QuadTaylor.Euler.Simple
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] {A B : Four k} {ι : Type*} {I : Finset ι} {site value : ι → k}
    {μ : ι→ℕ} {δ b : ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
theorem radial_budget (hp : IsRelPrime A B) (hB : B≠0)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hb : (polar k B).natDegree=b) (hd : b+2≤δ)
    (hi : Set.InjOn site ↑I)
    (ht : ∀ i∈I, MvPolynomial.C («X» - C (site i))^(μ i) ∣
      tube (site i) (value i) (law A B)) (N : ℕ) :
    (∀ i∈I, μ i ≤ δ) ∧
    (∑ i∈I,radialCost δ b (μ i)) + δ*(b+1)*N ≤ (δ+b)*altitude N (law A B) := by
  have hw := polar_weights A B N
  have hh : δ*N ≤ altitude N (law A B) := hδ ▸ law_altitude A hB N
  have hp' := polar_prime hp
  have he : (polar k A).natDegree=δ := by
    rw [← polar_natDegree,← polar_natDegree B,hb] at hδ
    omega
  have hn : resultant (polar k A) (polar k B) δ b ≠ 0 := by
    rw [← he]
    exact Koala29.Contact.resultant_ne_of_isRelPrime (by omega) hb.le hp'
  have hg (i) (h : i∈I) : μ i ≤ δ := by
    obtain ⟨hA,hB,hC⟩ := center_contact_pow (ht i h)
    exact radial_cut hp' he (by omega) hA hB hC
  have hs : Set.InjOn (fun i => incl k (site i)) ↑I :=
      fun _ hu _ hv e => hi hu hv ((incl k).injective e)
  have hc := radial_total (value:=fun i => incl k (value i)) (μ:=μ) he hb (by omega)
      hn hs (fun i h => ⟨hg i h,center_contact_pow (ht i h)⟩)
  exact ⟨hg,(Nat.add_le_add_right hc _).trans (exact_height (by omega) hh hw.1 hw.2)⟩


end
end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.Cramer.Directions
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K κ ι : Type} [Field K] {A B P Q G D : K[X][X]}
  {a b : K} {r q z v : K[X]} {H m w s : ℕ}
  {I : Finset κ} {site val : κ → K} {μ : κ → ℕ} {Γ : Finset ι}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
theorem prod₁ (f g : K[X]) : (f*g).coeff 1=f.coeff 0*g.coeff 1+f.coeff 1*g.coeff 0 := by
  rw [coeff_mul,show antidiagonal 1=({(0,1),(1,0)}:Finset (ℕ×ℕ)) by decide]
  simp

theorem prod₂ (f g : K[X]) :
    (f*g).coeff 2=f.coeff 0*g.coeff 2+f.coeff 1*g.coeff 1+f.coeff 2*g.coeff 0 := by
  rw [coeff_mul,show antidiagonal 2=({(0,2),(1,1),(2,0)}:Finset (ℕ×ℕ)) by decide]
  simp [add_assoc]

theorem moved_top (a b : K) (hd : P.natDegree≤3) :
    (moved a b P).coeff 3 = taylor a (P.coeff 3) := by
  rw [moved_def,shift_top ((natDegree_map_le ..).trans hd),coeff_map]
  rfl

theorem moved_mid (a b : K) (hd : P.natDegree≤3) :
    (moved a b P).coeff 2 = taylor a (P.coeff 2) + 3*taylor a (P.coeff 3)*C b := by
  rw [moved_def,shift_mid ((natDegree_map_le ..).trans hd),coeff_map,coeff_map]
  rfl

theorem row_ratio (σ : K →+* K) (ha : σ a=a) (hb : σ b=b) (hd : P.natDegree≤3)
    (he : C (P.coeff 3)*(P.map (mapRingHom σ)) = C ((P.map (mapRingHom σ)).coeff 3)*P)
    (hz : ((moved a b P).coeff 3).coeff 0=0) (ht : ((moved a b P).coeff 2).coeff 0=0) :
    let s := ((moved a b P).coeff 3).coeff 1
    let u := ((moved a b P).coeff 2).coeff 1
    s * σ u = σ s * u := by
  have hh := congrArg (fun f => (moved a b f).coeff 2) he
  rw [map_mul,map_mul,moved_cast,moved_cast,coeff_C_mul,coeff_C_mul,←moved_top a b hd,
    ←moved_top a b ((natDegree_map_le ..).trans hd),moved_map σ ha hb,
    coeff_map,coeff_map] at hh
  have hv (f : K[X]) (j : ℕ) : (mapRingHom σ f).coeff j = σ (f.coeff j) := coeff_map ..
  have hh' := congrArg (fun f : K[X] => f.coeff 2) hh
  simpa only [prod₂,hv,hz,ht,map_zero,mul_zero,zero_mul,zero_add,add_zero] using hh'

end Aster71.Plane.Cramer.Directions
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
set_option backward.isDefEq.respectTransparency false
section
open Cramer Cramer.Directions Euler.Simple MvPolynomial Koala29.Contact.Syl
open scoped Classical
variable {k : Type} [Field k] {A B : Form k} {ξ r : k}
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
def Rows (B : Form k) : Prop :=
  ∀σ : Frozen k →+* Frozen k, (∀x,σ (incl k x)=incl k x) →
    let P := polar k B
    let Q := P.map (Polynomial.mapRingHom σ)
    Polynomial.C (P.coeff 3)*Q=Polynomial.C (Q.coeff 3)*P

theorem polar_cap {P : Form k} {d : ℕ} (h : degreeOf 1 P ≤ d) :
    (polar k P).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  rw [polar_pick,pick_above i j (lt_of_le_of_lt h hj),map_zero,Polynomial.coeff_zero]

def saltMap (k : Type) [Field k] := algebraMap (Salt k) (Frozen k)

theorem ratio_scalar [Infinite k] {a b : PairPoly k} (hb : b≠0)
    (he : ∀σ : Frozen k →+* Frozen k, (∀x,σ (incl k x)=incl k x) →
      saltMap k b * σ (saltMap k a) = σ (saltMap k b) * saltMap k a) :
    ∃u:k, a + C u*b=0 := by
  obtain ⟨x,hx⟩ : ∃x:Fin 2 → k,eval x b≠0 := by
    by_contra! hn
    exact hb (MvPolynomial.funext fun x => by simp [hn])
  refine ⟨-eval x a/eval x b, MvPolynomial.funext fun y => ?_⟩
  let f : Salt k →+* Salt k := eval₂Hom C (fun i => «X» i + C (y i-x i))
  let g : Salt k →+* Salt k := eval₂Hom C (fun i => «X» i - C (y i-x i))
  have hh : g.comp f = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [g,f]
    · simp [g,f]
  have hi : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse g f from fun F => DFunLike.congr_fun hh F)
  have hi' : Function.Injective ((saltMap k).comp f) :=
    (IsFractionRing.injective (Salt k) (Frozen k)).comp hi
  let σ : Frozen k →+* Frozen k := IsFractionRing.lift hi'
  have hm (F : Salt k) : σ (saltMap k F)=saltMap k (f F) := IsFractionRing.lift_algebraMap hi' F
  have hu (z : k) : σ (incl k z)=incl k z := by
    change σ (saltMap k (C z)) = saltMap k (C z)
    rw [hm]; simp [f]
  have he' := he σ hu
  rw [hm,hm,←map_mul,←map_mul] at he'
  have he'' := (IsFractionRing.injective (Salt k) (Frozen k)) he'
  have hy : (eval x).comp f = eval y := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [f]
    · simp [f]
  have hg (p : Salt k) : eval x (f p) = eval y p := DFunLike.congr_fun hy p
  have he''' := congrArg (eval x) he''
  rw [map_mul,map_mul,hg,hg] at he'''
  rw [map_add,map_mul,eval_C,map_zero]
  field_simp [hx]
  linear_combination he'''

end
section
open Polynomial Cramer Cramer.Directions Euler.Simple Koala29.Contact.Syl
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {A B : Form k} {ξ r ρ : k} {J : ℕ}
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
structure Resonant (A B : Form k) (ξ r : k) (J : ℕ) (ρ : k) : Prop where
  pos : 1≤J
  le : J≤132162
  live : Euler.Simple.pick (drift ξ r A) 0 3 ≠ 0
  high : Euler.Simple.pick (drift ξ r A) 0 4 ≠ 0
  axis : Euler.Simple.pick (drift ξ r B) 1 3 ≠ 0
  resonance : mc ((J:k)+1)*Euler.Simple.pick (drift ξ r A) 0 4 =
    mc (J:k)*Euler.Simple.pick (drift ξ r B) 1 3
  root : Euler.Simple.pick (drift ξ r A) 0 3 + mc ρ * Euler.Simple.pick (drift ξ r A) 0 4 = 0

theorem Resonant.ne (h : Resonant A B ξ r J ρ) : ρ≠0 := by
  intro he
  have hh := h.root
  rw [he,map_zero,zero_mul,add_zero] at hh
  exact h.live hh

theorem Resonant.miss_value (h : Resonant A B ξ r J ρ) {s t y : k}
    (hh : ev ![s,t] (Euler.Simple.pick (drift ξ r A) 0 3) + ev ![s,t] (Euler.Simple.pick (drift ξ r A) 0 4)*y=0)
    (hn : ev ![s,t] (Euler.Simple.pick (drift ξ r A) 0 4)≠0) : y=ρ := by
  have he := congrArg (ev ![s,t]) h.root
  rw [map_add,map_mul,MvPolynomial.eval_C,map_zero] at he
  apply mul_left_cancel₀ hn
  linear_combination hh-he

theorem small_cast [CharP k 2130706433] {i : ℕ} (hp : 0 < i) (hi : i≤1000000) :
    (i:k)≠0 := by
  intro he
  have hz := Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff k 2130706433 i).mp he)
  omega

theorem row_relation (h : Rows B) (hd : degreeOf 1 B≤3)
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) (σ : Frozen k →+* Frozen k)
    (hσ : ∀x, σ (incl k x)=incl k x) :
    let c := saltMap k (Euler.Simple.pick (drift ξ r B) 1 3)
    let a := saltMap k (Euler.Simple.pick (drift ξ r A) 0 3)
    c * σ a = σ c * a := by
  obtain ⟨_,hb,he⟩ := origin_coeffs ht
  have hz (j : ℕ) (hj : j<4) :
      ((moved (incl k ξ) (incl k r) (polar k B)).coeff j).coeff 0=0 := by
    rw [drift_pick,hb j hj,map_zero]
  have hr := row_ratio σ (hσ ξ) (hσ r) (polar_cap hd) (h σ hσ)
    (hz 3 Dp) (hz 2 Dp)
  have hm : Euler.Simple.pick (drift ξ r B) 1 2 = Euler.Simple.pick (drift ξ r A) 0 3 := he 2 Dp
  simp only [drift_pick,hm] at hr
  exact hr

theorem make_resonance [Infinite k] [CharP k 2130706433] (h : Rows B) (hd : degreeOf 1 B≤3)
    (ht : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) (hp : 1≤J) (hl : J≤132162)
    (ha : Euler.Simple.pick (drift ξ r A) 0 3 ≠ 0) (hb : Euler.Simple.pick (drift ξ r A) 0 4 ≠ 0)
    (he : mc ((J:k)+1)*Euler.Simple.pick (drift ξ r A) 0 4 = mc (J:k)*Euler.Simple.pick (drift ξ r B) 1 3) :
    ∃ρ:k,Resonant A B ξ r J ρ := by
  have hJ : (J:k)≠0 := small_cast hp (by omega)
  have hJ' : (J:k)+1≠0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (small_cast (k:=k) (show 0<J+1 by omega) (by omega))
  have hc : Euler.Simple.pick (drift ξ r B) 1 3 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact mul_ne_zero ((map_ne_zero_iff _ (MvPolynomial.C_injective (Fin 2) k)).mpr hJ') hb he
  obtain ⟨u,hu⟩ := ratio_scalar hc (row_relation h hd ht)
  refine ⟨u*((J:k)+1)/(J:k),hp,hl,ha,hb,hc,he,?_⟩
  have hC : (mc (J:k) : PairPoly k)≠0 :=
    (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin 2) k)).mpr hJ
  have hm : (mc (J:k) : PairPoly k) * mc (u*((J:k)+1)/(J:k)) = mc u * mc ((J:k)+1) := by
    rw [←map_mul,←map_mul,mul_div_cancel₀ _ hJ]
  apply mul_left_cancel₀ hC
  rw [mul_zero,mul_add,←mul_assoc,hm,mul_assoc,he]
  linear_combination mc (J:k)*hu

end
section
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
def lane (N : Form k) (ρ : k) : PairPoly k := ∑j∈range 5,mc (ρ^j)*Euler.Simple.pick N 1 j

theorem lane_degree (ρ : k) (h : Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (i : Fin 2) : degreeOf i (lane A ρ)≤1 := by
  exact (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun j _ =>
    (MvPolynomial.degreeOf_C_mul_le ..).trans (pick_bound h 1 j i))

structure Strong (A B : Form k) (ξ r : k) (J : ℕ) (ρ : k) : Prop extends Resonant A B ξ r J ρ where
  tangent : J=1 → lane (drift ξ r A) ρ=0

private def line (A : Form k) (s t : k) (f : k[X]) (i : ℕ) :=
  ∑j∈range 5,C (ev ![s,t] (Euler.Simple.pick A i j))*f^j

private theorem two_lines (hd : degreeOf 1 A≤4) (s t : k) (f : k[X]) :
    (applyTo f s t A).coeff 0 = (line A s t f 0).coeff 0 ∧
    (applyTo f s t A).coeff 1 = (line A s t f 1).coeff 0 + (line A s t f 0).coeff 1 := by
  let d := degreeOf 0 A
  have hs : bounds A ⊆ (range (d+1+1)) ×ˢ range 5 := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_lt (Nat.lt_succ_of_le (MvPolynomial.monomial_le_degreeOf 0 hx))),
      mem_range.mpr (Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 1 hx).trans hd))⟩
  have hx : applyTo f s t A = ∑i∈range (d+1+1),«X»^i * line A s t f i := by
    rw [collect _ _ _ _ hs,sum_product]
    refine sum_congr rfl fun i _ => ?_
    unfold line
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by dsimp;ring
  rw [hx,sum_range_succ',sum_range_succ' (n:=d),pow_zero,one_mul,pow_one]
  have ht (n : ℕ) (hn : n≤1) :
      (∑i∈range d,«X»^(i+1+1)*line A s t f (i+1+1)).coeff n=0 := by
    rw [finsetSum_coeff]
    refine sum_eq_zero fun i _ => ?_
    rw [coeff_X_pow_mul',if_neg (by omega)]
  simp only [coeff_add,ht 0 Dp,ht 1 le_rfl,coeff_X_mul_zero,zero_add]
  rw [show (1:ℕ)=0+1 from rfl,coeff_X_mul]
  simp

private theorem line_value (N : Form k) (s t : k) {f : k[X]} (h : f.coeff 0=ρ) :
    (line N s t f 1).coeff 0=ev ![s,t] (lane N ρ) := by
  rw [line,finsetSum_coeff,lane,map_sum]
  refine sum_congr rfl fun j _ => ?_
  have hp : (f^j).coeff 0=ρ^j := (map_pow constantCoeff f j).trans (by rw [←h];rfl)
  rw [coeff_C_mul,hp,map_mul,MvPolynomial.eval_C,mul_comm]

theorem tangent_zero {D : Form k} {s t : k} {f : k[X]}
    (h : Resonant A B ξ r 1 ρ) (ha : degreeOf 1 (drift ξ r A) ≤ 4)
    (hd : degreeOf 1 D ≤ 4)
    (hN : ∀j,Euler.Simple.pick (drift ξ r A) 0 j=
      (if j=3 then Euler.Simple.pick (drift ξ r A) 0 3 else 0)+(if j=4 then Euler.Simple.pick (drift ξ r A) 0 4 else 0))
    (hD : ∀j,Euler.Simple.pick D 0 j=
      (if j=2 then Euler.Simple.pick (drift ξ r A) 0 3 else 0)+(if j=3 then Euler.Simple.pick (drift ξ r B) 1 3 else 0))
    (he : applyTo f s t (drift ξ r A)=applyTo f s t D * Euler.theta f)
    (hf : f.coeff 0=ρ) : ev ![s,t] (lane (drift ξ r A) ρ)=0 := by
  let a := ev ![s,t] (Euler.Simple.pick (drift ξ r A) 0 3)
  let b := ev ![s,t] (Euler.Simple.pick (drift ξ r A) 0 4)
  let c := ev ![s,t] (Euler.Simple.pick (drift ξ r B) 1 3)
  have hA : line (drift ξ r A) s t f 0=C a*f^3+C b*f^4 := by
    have low (j) (hj : j≤2) : Euler.Simple.pick (drift ξ r A) 0 j=0 := by
      rw [hN j,if_neg (by omega),if_neg (by omega),zero_add]
    simp [line,Finset.sum_range_succ,low 0 Dp,low 1 Dp,low 2 le_rfl,a,b]
  have hB : line D s t f 0=C a*f^2+C c*f^3 := by
    simp [line,Finset.sum_range_succ,hD,a,c]
  have hn : 2*b=c := by
    have hh := congrArg (ev ![s,t]) h.resonance
    simpa [b,c,one_add_one_eq_two] using hh
  have hr : a+ρ*b=0 := by simpa [a,b] using congrArg (ev ![s,t]) h.root
  have hp (m : ℕ) : (f^m).coeff 0=ρ^m := (map_pow constantCoeff f m).trans (by rw [←hf];rfl)
  have hq (m : ℕ) : (f^m).coeff 1=(m:k)*ρ^(m-1)*f.coeff 1 := by
    have h' := coeff_derivative (f^m) 0
    simp only [Nat.cast_zero,zero_add,mul_one] at h'
    rw [←h',derivative_pow,coeff_zero_eq_eval_zero,eval_mul,eval_mul,eval_C,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,hp,coeff_derivative]
    simp
  have hz := congrArg (fun p : k[X] => p.coeff 1) he
  rw [(two_lines ha s t f).2,line_value _ s t hf,hA,coeff_add,coeff_C_mul,coeff_C_mul,hq,hq,
    prod₁,(two_lines hd s t f).1,hB,coeff_add,coeff_C_mul,coeff_C_mul,hp,hp,Euler.theta_coeff,Euler.theta_coeff,
    hf,←hn] at hz
  norm_num at hz
  linear_combination hz - 2*ρ^2*f.coeff 1*hr

end
end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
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
theorem Firm.tensor_case (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) (hr : Rows B) (ξ r : k)
    (hμ : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) :
    (Γ.filter fun z => (g z).eval ξ ≠ r).card ≤ 2*(2*194310)^2*568 ∨
    ∃J ρ, Strong A B ξ r J ρ := by
  let a := Euler.Simple.pick (drift ξ r A) 0 3
  let b := Euler.Simple.pick (drift ξ r A) 0 4
  let c := Euler.Simple.pick (drift ξ r B) 1 3
  by_cases ht : a=0 ∨ b=0 ∨
      ∀j:ℕ,1≤j → j≤132162 → mc ((j:k)+1)*b - mc (j:k)*c ≠ 0
  · exact Or.inl (h.tensor_miss hδ ξ r hμ ht)
  push Not at ht
  obtain ⟨ha,hb,J,hJ,hJ',he⟩ := ht
  obtain ⟨ρ,hρ⟩ := make_resonance hr (by omega) hμ hJ hJ' ha hb (sub_eq_zero.mp he)
  by_cases hT : J=1 → lane (drift ξ r A) ρ=0
  · exact Or.inr ⟨J,ρ,hρ,hT⟩
  push Not at hT
  obtain ⟨rfl,hnz⟩ := hT
  obtain ⟨_,hN,D,hD,_,hd,hD₀⟩ := Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin.face h hδ hμ
  let M := Γ.filter fun z => (g z).eval ξ ≠ r
  let pos (z : k) := ev ![S z,T z] b ≠ 0
  let Δ := M.filter pos
  let E := M.filter fun z => ¬pos z
  have hm : M⊆Γ := filter_subset ..
  have hΔ : Δ⊆M := filter_subset ..
  have hE : E⊆M := filter_subset ..
  have hn := narrow_drift ξ r h.num.2
  have hex : E.card ≤ 2*(2*194310)^2*8 := by
    refine label_bound h hδ (Subset.trans hE hm) hb (pick_bound hn 0 4) (fun z hz => ?_)
    exact not_not.mp (mem_filter.mp hz).2
  have hrest : Δ.card ≤ 2*(2*194310)^2*8 := by
    refine label_bound h hδ (Subset.trans hΔ hm) hnz (lane_degree ρ hn) (fun z hz => ?_)
    obtain ⟨hz',hm'⟩ := mem_filter.mp (hΔ hz)
    have hf := hρ.miss_value (on_face h hD hN z hz' hm') (mem_filter.mp hz).2
    refine tangent_zero hρ ((drift_degree ..).trans (by omega)) hd.le hN hD₀
      (drift_flow h hD z hz') ?_
    rwa [coeff_sub,taylor_coeff_zero,coeff_C_zero]
  have hh : Δ.card + E.card = M.card := card_filter_add_card_filter_not pos
  left
  change M.card ≤ _
  omega

theorem Firm.tensor_exception (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1)) {ξ r ρ : k} {J : ℕ}
    (hμ : mc («X»-C ξ)^4 ∣ tube ξ r (law A B)) (hs : Strong A B ξ r J ρ) :
    (Γ.filter fun z => (g z).eval ξ ≠ r ∧ (g z).eval ξ-r ≠ ρ).card ≤ 2*(2*194310)^2*8 := by
  obtain ⟨_,hN,D,hD,_⟩ := Aster71.Plane.QuadTaylor.Singular.Fine.Arrow.Origin.face h hδ hμ
  refine label_bound h hδ (filter_subset ..) hs.high
    (pick_bound (narrow_drift ξ r h.num.2) 0 4) ?_
  intro z hz
  obtain ⟨hz',hm,hm'⟩ := mem_filter.mp hz
  by_contra hn
  exact hm' (hs.toResonant.miss_value (on_face h hD hN z hz' hm) hn)

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {P Q : K[X][X]} {e i t w : ℕ}
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
private theorem prime_diff_not_dvd (h : P.natDegree=e+1) (hc : ((e+1:ℕ):K)≠0) :
    ¬ P ∣ derivative P := by
  have hn : derivative P ≠ 0 := by
    intro hz
    have hc' : (derivative P).coeff e ≠ 0 := by
      rw [coeff_derivative,← Nat.cast_succ,← h,coeff_natDegree]
      apply mul_ne_zero
      · exact leadingCoeff_ne_zero.mpr (by intro he;rw [he,natDegree_zero] at h;omega)
      · rw [← map_natCast (C : K →+* K[X])]
        exact C_ne_zero.mpr hc
    simp [hz] at hc'
  intro hd
  have hu := natDegree_le_of_dvd hd hn
  rw [diff_degree h hc] at hu
  omega

private theorem prime_diff_free (hn : P≠0) (hprim : P.IsPrimitive)
    (hc : ∀ j:ℕ, 0<j → j≤P.natDegree → (j:K)≠0)
    (hs : ∀ U:K[X][X], U^2 ∣ P → U.natDegree=0) :
    IsRelPrime (derivative P) P := by
  intro W hW hP
  by_contra hne
  obtain ⟨T,hT,hTW⟩ := WfDvdMonoid.exists_irreducible_factor hne (ne_zero_of_dvd_ne_zero hn hP)
  have hTP := hTW.trans hP
  have he : 0<T.natDegree := by
    by_contra! hh
    have hx := eq_C_of_natDegree_eq_zero (show T.natDegree=0 by omega)
    rw [hx] at hTP
    exact hT.not_isUnit (hx.symm ▸ isUnit_C.mpr (hprim _ hTP))
  obtain ⟨e,he'⟩ := Nat.exists_eq_succ_of_ne_zero (show T.natDegree≠0 by omega)
  have ht := hc T.natDegree he (natDegree_le_of_dvd hTP hn)
  rw [he'] at ht
  have ht' := prime_diff_not_dvd he' ht
  have hD := hTW.trans hW
  obtain ⟨V,hV⟩ := hTP
  rw [hV,derivative_mul] at hD
  have h1 := (dvd_add_left (dvd_mul_right T (derivative V))).mp hD
  have h2 := (hT.prime.dvd_or_dvd h1).resolve_left ht'
  exact (ne_of_gt he) (hs T (by rw [pow_two,hV];exact mul_dvd_mul_left _ h2))

theorem polarDisc_free (hp : P.natDegree=e+1) (he : 1≤e)
    (hc : ∀ j:ℕ, 0<j → j≤P.natDegree → (j:K)≠0)
    (hs : ∀ U:K[X][X], U^2 ∣ P → U.natDegree=0) :
    polarDisc (e+1) P ≠ 0 := by
  classical
  have hp' : P.primPart.natDegree=e+1 := by rwa [natDegree_primPart]
  have hn : P≠0 := by intro h;rw [h,natDegree_zero] at hp;omega
  have hd := prime_diff_free (ne_zero_of_dvd_ne_zero hn (primPart_dvd P)) (isPrimitive_primPart P)
    (by rwa [natDegree_primPart]) (fun _ h => hs _ (h.trans (primPart_dvd P)))
  have hc' := hc (e+1) (by omega) hp.ge
  have hu : IsUnit (C ((e+1:ℕ):K[X]) : K[X][X]) := by
    rw [isUnit_C,← map_natCast (C : K →+* K[X]),isUnit_C]
    exact isUnit_iff_ne_zero.mpr hc'
  have htail : IsRelPrime (derivative P.primPart) (polarTail (e+1) P.primPart) := by
    intro T hT hP
    apply (hu.isRelPrime_right.mul_right hd) hT
    exact (dvd_sub_left (dvd_mul_of_dvd_right hT «X»)).mp hP
  have hx := Koala29.Contact.resultant_ne_of_isRelPrime
    (by rw [diff_degree hp' hc']; omega) (tail_degree hp') htail
  rw [diff_degree hp' hc'] at hx
  have htail' : polarTail (e+1) (C P.content*P.primPart)=C P.content*polarTail (e+1) P.primPart := by
    rw [polarTail,polarTail,derivative_C_mul]
    ring
  have hh : P.content ≠ 0 := mt content_eq_zero_iff.mp hn
  conv => lhs;arg 2;rw [eq_C_content_mul_primPart P]
  rw [polarDisc,htail',derivative_C_mul,resultant_C_mul_left,resultant_C_mul_right,Nat.add_sub_cancel]
  exact mul_ne_zero (pow_ne_zero _ hh) (mul_ne_zero (pow_ne_zero _ hh) hx)

theorem peel_square (hn : P≠0) :
    ∃ U V : K[X][X], P=U^2*V ∧ U.IsPrimitive ∧
      ∀ T:K[X][X], T^2 ∣ V → T.natDegree=0 := by
  classical
  let f (i:ℕ) := ∃ W:K[X][X], W^2 ∣ P ∧ W.natDegree=i
  have hf : f 0 := ⟨1,by simp,by simp⟩
  obtain ⟨U,hU,hu⟩ := Nat.findGreatest_spec (Nat.zero_le P.natDegree) hf
  have h₀ := (pow_dvd_pow_of_dvd (primPart_dvd U) 2).trans hU
  obtain ⟨V,hV⟩ := h₀
  refine ⟨U.primPart,V,hV,isPrimitive_primPart _,?_⟩
  intro T hT
  have hw : (U.primPart*T)^2 ∣ P := by rw [hV,mul_pow]; exact mul_dvd_mul_left _ hT
  have hdeg := natDegree_le_of_dvd hw hn
  rw [natDegree_pow] at hdeg
  have ha := Nat.le_findGreatest (P:=f) (n:=P.natDegree) (m:=(U.primPart*T).natDegree)
    (by omega) ⟨_,hw,rfl⟩
  have hh : U.primPart*T ≠ 0 := by
    intro h
    rw [h,zero_pow Dp,zero_dvd_iff] at hw
    contradiction
  rw [natDegree_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh),natDegree_primPart] at ha
  omega


end
section
variable {m p q : ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
def floorOrd (m w : ℕ) := m-1-2*w
def floorVert (m p w : ℕ) := if w=0 then m else m-2*p
def floorShare (q v t : ℕ) := max (v-q) (if q<t then 1 else 0)

def floorDisc (q v t : ℕ) :=
  if q≤1 ∨ v=0 then 0 else
  if v≤q then (v-1)*v + (min q t-v) else (q-1)*(q+2*(v-q))

def floorPole (p m w s : ℕ) :=
  if s=0 then max ((m-1)*w) ((m+1)*w-p) else m*w

private theorem drop_pow {G : Type*} [CommRing G] [IsDomain G] {a b c : G}
    (hc : Prime c) (h : ¬c^(w+1) ∣ a) (h' : c^m ∣ a*b) :
    c^(m-w) ∣ b := by
  classical
  let f (n:ℕ) := c^n ∣ a
  let u := Nat.findGreatest f w
  have hu : u≤w := Nat.findGreatest_le _
  have he : c^u ∣ a := Nat.findGreatest_spec (Nat.zero_le w) (P:=f) (by simp [f])
  have hh : ¬ c^(u+1) ∣ a := by
    intro hu'
    by_cases hh : u=w
    · rw [hh] at hu';contradiction
    exact Nat.findGreatest_is_greatest (P:=f) (n:=w) (Nat.lt_succ_self u) (by omega) hu'
  obtain ⟨r,hr⟩ := he
  rw [hr,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hc.ne_zero)] at hh
  rw [hr,mul_assoc] at h'
  by_cases hl : m<w
  · simp [Nat.sub_eq_zero_of_le hl.le]
  have hu' : c^(u+(m-w)) ∣ c^u*(r*b) := dvd_trans (pow_dvd_pow _ (by omega)) h'
  rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ hc.ne_zero)] at hu'
  exact hc.pow_dvd_of_dvd_mul_left _ hh hu'

private theorem vert_iff : vertical_order P t ↔ «X»^t ∣ fiber P := by
  rw [X_pow_dvd_iff,vertical_order]
  simp only [fiber_coeff,X_dvd_iff]

private theorem ord_bounded (hf : fiber P ≠ 0) (h : Koala29.Contact.Syl.ordinary P w) :
    w≤P.natDegree := by
  have hh := natDegree_le_of_dvd (ordinary_fiber h) hf
  rw [natDegree_X_pow] at hh
  exact hh.trans (natDegree_map_le)

theorem pick_exact (hf : fiber P ≠ 0) : ∃ w, ExactAt P w ∧ w≤P.natDegree := by
  classical
  let w := Nat.findGreatest (Koala29.Contact.Syl.ordinary P) P.natDegree
  have hw : Koala29.Contact.Syl.ordinary P w := Nat.findGreatest_spec (Nat.zero_le _) (ordinary_zero P)
  refine ⟨w,⟨hw,fun h => ?_⟩,ord_bounded hf hw⟩
  exact Nat.findGreatest_is_greatest (P:=Koala29.Contact.Syl.ordinary P) (n:=P.natDegree)
    (Nat.lt_succ_self w) (ord_bounded hf h) h

theorem floor_orders (hp : P.natDegree=p) (hf : fiber P≠0) (h : ExactAt P w)
    (hu : Koala29.Contact.Syl.ordinary (P^2*Q) (m-1)) (hv : vertical_order (P^2*Q) m) :
    Koala29.Contact.Syl.ordinary Q (floorOrd m w) ∧ vertical_order Q (floorVert m p w) := by
  constructor
  · rw [ordinary_iff,zoom_mul] at hu
    rw [ordinary_iff,floorOrd]
    exact drop_pow (prime_C_iff.mpr prime_X) (mt ordinary_iff.mpr (h.pow 2).high) hu
  rw [vert_iff,fiber_mul,pow_two,fiber_mul] at hv
  rw [vert_iff,floorVert]
  split
  · rename_i hw
    have hx : ¬ «X» ∣ fiber P := by
      intro ht
      apply h.high
      rw [hw]
      have hx : vertical_order P 1 := vert_iff.mpr (by simpa)
      intro j
      by_cases hj : j=0
      · simpa [hj] using hx 0 Dp
      simp [show 1-j=0 by omega]
    exact prime_X.pow_dvd_of_dvd_mul_left _ (fun hh =>
      (prime_X.dvd_or_dvd hh).elim hx hx) hv
  apply drop_pow prime_X _ hv
  intro hu'
  have hh := natDegree_le_of_dvd hu' (mul_ne_zero hf hf)
  rw [natDegree_X_pow,natDegree_mul hf hf] at hh
  have h₁ : (fiber P).natDegree≤P.natDegree := natDegree_map_le
  omega

theorem floor_share (hq : Q.natDegree=q)
    (hu : Koala29.Contact.Syl.ordinary Q w) (hv : vertical_order Q t) :
    C («X»^(floorShare q w t)) ∣ Q := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  by_cases hi : i≤q
  · unfold floorShare
    by_cases hh : q<t ∧ w-q=0
    · rw [if_pos hh.1,hh.2,show max 0 1=1 by decide,pow_one]
      exact hv i (by omega)
    exact dvd_trans (pow_dvd_pow _ (by split <;> omega)) (hu i)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact dvd_zero _

theorem floor_disc (hu : Koala29.Contact.Syl.ordinary Q w) (hv : vertical_order Q t) :
    («X» : K[X])^(floorDisc (e+1) w t) ∣ polarDisc (e+1) Q := by
  unfold floorDisc
  split
  · simp
  split
  · have hh : vertical_order Q (max w (min (e+1) t)) := by
      intro i hi
      by_cases hi' : i < w
      · exact (dvd_pow_self _ (by omega : w-i ≠ 0)).trans (hu i)
      exact hv i (by omega)
    have hx := polarDisc_order (e:=e) (w:=w) (t:=max w (min (e+1) t))
      (by omega) (by omega) (.inl (by omega)) hu hh
    rwa [show max w (min (e+1) t)-w=min (e+1) t-w by omega] at hx
  · let s := w-(e+1)
    have ho : Koala29.Contact.Syl.ordinary Q (e+s+1) := by rwa [show e+s+1=w by unfold s;omega]
    have hh := diff_order ho
    rw [Nat.add_sub_cancel] at hh
    rw [Nat.add_sub_cancel]
    exact order_deep (e:=e) (s:=s) hh (tail_order ho (e+1))


end
section
variable {U V : K[X][X]} {m p q d s : ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
private theorem order_flip (hw : w≤p) (h : Koala29.Contact.Syl.ordinary U w) (hP : Koala29.Contact.Syl.ordinary P m) :
    («X»:K[X])^(m*w) ∣ resultant P U d p := by
  rw [resultant_comm,Nat.mul_comm m w]
  exact dvd_mul_of_dvd_right (order_resultant hw h hP) _

private theorem factor_result (hp : U.natDegree≤p) (hq : V.natDegree≤q) (hd : 2*p+q+1≤d) :
    resultant (P-«X»*(U^2*V)) U d p = resultant P U d p := by
  have he : P-«X»*(U^2*V) = P + U * (-(«X»*(U*V))) := by ring
  rw [he]
  apply resultant_add_mul_left _ _ _ _ _ _ hp
  rw [natDegree_neg]
  have hx := natDegree_mul_le (p:=(«X»:K[X][X])) (q:=U*V)
  have hu := natDegree_mul_le (p:=U) (q:=V)
  rw [natDegree_X] at hx
  omega

theorem floor_pole (hp : U.natDegree≤p) (hq : V.natDegree≤q)
    (hd : 2*p+q+1≤d) (hw : w≤p)
    (hA : Koala29.Contact.Syl.ordinary P (m-1)) (hU : Koala29.Contact.Syl.ordinary U w)
    (hC : 0<m → Koala29.Contact.Syl.ordinary (C «X»*P-«X»*(U^2*V)) (m-1+2))
    (hs : C («X»^s) ∣ V) :
    («X»:K[X])^(floorPole p m w s) ∣ resultant P U d p := by
  by_cases hm : 0<m
  · unfold floorPole
    split
    · have h₁ := order_flip (d:=d) hw hU hA
      have h₂ := order_flip (d:=d) hw hU (hC hm)
      rw [factor_result hp hq hd,resultant_C_mul_left,show m-1+2=m+1 by omega] at h₂
      rcases le_total ((m+1)*w-p) ((m-1)*w) with h|h
      · rwa [max_eq_left h]
      rw [max_eq_right h]
      by_cases ht : (m+1)*w≤p
      · simp [Nat.sub_eq_zero_of_le ht]
      rw [show (m+1)*w = p + ((m+1)*w-p) by omega,pow_add,
        mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h₂
      exact h₂
    · rename_i hs'
      obtain ⟨W,hW⟩ : C («X»:K[X]) ∣ V :=
        (_root_.map_dvd C (dvd_pow_self _ hs')).trans hs
      rw [hW,natDegree_C_mul X_ne_zero] at hq
      have ho := hC hm
      rw [hW,show C «X» * P - «X»*(U^2*(C «X»*W)) = C («X»^1)*(P-«X»*(U^2*W)) by rw [pow_one];ring] at ho
      have hz := extract_ordinary ho
      rw [show m-1+2-1=m by omega] at hz
      rw [←factor_result (P:=P) hp hq hd]
      exact order_flip hw hU hz
  · rw [show m=0 by omega]
    simp [floorPole,Nat.sub_eq_zero_of_le hw]


end
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
private theorem switch_coeff (P : K[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [_root_.map_add,coeff_add,hP,hQ]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [_root_.map_add,coeff_add,ha,hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m=i <;> by_cases hj : n=j <;> simp [coeff_monomial,hi,hj]

def crest (N : ℕ) (P : K[X][X]) : ℕ :=
  (Bivariate.swap (P.comp (C («X»^N)*«X»))).natDegree

theorem crest_weighted_iff {N H : ℕ} : crest N P ≤ H ↔ weighted P N H := by
  unfold crest
  have hm (j : ℕ) (h : P.coeff j ≠ 0) :
      ((P.comp (C («X»^N)*«X»)).coeff j).natDegree = (P.coeff j).natDegree+j*N := by
    rw [comp_C_mul_X_coeff,natDegree_mul h (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)),
        natDegree_pow,natDegree_X_pow]
  constructor
  · intro h j hj
    rw [← hm j hj,natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [← switch_coeff,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),coeff_zero]
  · intro h
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    ext j
    rw [switch_coeff,coeff_zero]
    by_cases hj : P.coeff j = 0
    · rw [comp_C_mul_X_coeff,hj,zero_mul,coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by rw [hm j hj];exact (h j hj).trans_lt hi)

theorem crest_mul {N : ℕ} (hp : P≠0) (hq : Q≠0) :
    crest N (P*Q) = crest N P + crest N Q := by
  have hx (R : K[X][X]) (hr : R≠0) : Bivariate.swap (R.comp (C («X»^N)*«X»)) ≠ 0 := by
    apply (map_ne_zero_iff _ Bivariate.swap.injective).mpr
    intro hz
    have hf := congrArg (fun W : K[X][X] => W.coeff R.natDegree) hz
    simp only [comp_C_mul_X_coeff, coeff_natDegree,coeff_zero] at hf
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hr)
      (pow_ne_zero _ (pow_ne_zero _ X_ne_zero))) hf
  rw [crest,crest,crest,mul_comp,_root_.map_mul,natDegree_mul (hx _ hp) (hx _ hq)]

theorem crest_floor {N : ℕ} (hp : P≠0) : P.natDegree*N ≤ crest N P := by
  have h := (crest_weighted_iff (N:=N) (P:=P)).mp le_rfl P.natDegree
    (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp)
  omega

theorem crest_split {N H : ℕ} (hp : P≠0) (hq : Q≠0) (h : weighted (P^2*Q) N H) :
    ∃ z v : ℕ, weighted P N (P.natDegree*N+z) ∧ weighted Q N (Q.natDegree*N+v) ∧
      (2*P.natDegree+Q.natDegree)*N + 2*z + v ≤ H := by
  have h₁ := crest_floor (N:=N) hp
  have h₂ := crest_floor (N:=N) hq
  have hu := crest_weighted_iff.mpr h
  rw [pow_two,crest_mul (mul_ne_zero hp hp) hq,crest_mul hp hp] at hu
  refine ⟨crest N P - P.natDegree*N,crest N Q - Q.natDegree*N,?_,?_,?_⟩
  · rw [Nat.add_sub_of_le h₁]
    exact crest_weighted_iff.mp le_rfl
  · rw [Nat.add_sub_of_le h₂]
    exact crest_weighted_iff.mp le_rfl
  rw [add_mul,mul_assoc]
  omega


end
section
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ w₀ : ι→ℕ}
    {U V : K[X][X]} {p q d s N H z v : ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
def shareFee (p q m w : ℕ) := floorShare q (floorOrd m w) (floorVert m p w)
def discFee (p q m w : ℕ) := floorDisc q (floorOrd m w) (floorVert m p w)
def poleFee (p q m w : ℕ) := floorPole p m w (shareFee p q m w)

private theorem moved_share {a r : K} (h : C («X»^s) ∣ moved a r V) :
    («X»-C a)^s ∣ V.leadingCoeff := by
  rw [C_dvd_iff_dvd_coeff] at h
  have he := h V.natDegree
  have hd : (moved a r V).coeff V.natDegree = taylor a V.leadingCoeff := by
    have hh : (V.map (taylorAlgHom a).toRingHom).natDegree = V.natDegree :=
      natDegree_map_eq_of_injective (f:=(taylorAlgHom a).toRingHom) (taylor_injective a) V
    rw [moved_def,← hh,coeff_taylor_natDegree,leadingCoeff,hh,coeff_map]
    rfl
  rwa [hd,xd_taylor] at he

private theorem floor_disc_sum (hv : V.natDegree=q)
    (hV : weighted V N (q*N+v))
    (hcast : ∀ j:ℕ, 0<j → j≤q → (j:K)≠0)
    (hfree : ∀ T:K[X][X], T^2 ∣ V → T.natDegree=0) (hi : Set.InjOn site ↑I)
    (h : ∀ i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) V) (floorOrd (μ i) (w₀ i)) ∧
      vertical_order (moved (site i) (value i) V) (floorVert (μ i) p (w₀ i))) :
    (∑ i∈I, discFee p q (μ i) (w₀ i)) ≤ (q-1)*(q*N+2*v) := by
  by_cases he : q≤1
  · simp [discFee,floorDisc,he]
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
  have hn := polarDisc_free hv (by omega) (hv ▸ hcast) hfree
  rw [show e.succ-1=e by omega]
  refine (charge_length hn hi ?_).trans (polarDisc_height hV)
  intro i hi'
  rw [← xd_taylor,← polarDisc_moved (site i) (value i) hv (hcast _ (by omega) le_rfl)]
  exact floor_disc (h i hi').1 (h i hi').2

private theorem pole_height (hh : d*N≤H)
    (hP : weighted P N H) (hu : weighted U N (p*N+z)) :
    (resultant P U d p).natDegree ≤ p*H+d*z := by
  have hz : weighted P N (d*N+(H-d*N)) := by rwa [Nat.add_sub_of_le hh]
  apply (degree_resultant hz hu).trans
  have hf := congrArg (fun r=>p*r) (Nat.add_sub_of_le hh)
  simp only [mul_add] at hf
  simp only [mul_add,← mul_assoc,mul_comm d p] at hf ⊢
  omega

theorem floor_sums (hp : U.natDegree=p) (hq : V.natDegree=q)
    (hd : 2*p+q+1≤d) (hdeg : P.natDegree=d)
    (hnd : V≠0) (hprim : U.IsPrimitive) (hfree : ∀ T:K[X][X], T^2 ∣ V → T.natDegree=0)
    (hrel : IsRelPrime P (U^2*V))
    (hcast : ∀ j:ℕ, 0<j → j≤q → (j:K)≠0)
    (hh : d*N≤H) (hP : weighted P N H) (hU : weighted U N (p*N+z))
    (hV : weighted V N (q*N+v)) (hi : Set.InjOn site ↑I)
    (hc : ∀ i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) P) (μ i-1) ∧
       Koala29.Contact.Syl.ordinary (moved (site i) (value i) (U^2*V)) (μ i-1) ∧
       (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) P -
         «X»*moved (site i) (value i) (U^2*V)) (μ i-1+2))) :
    ∃ w : ι→ℕ, (∀ i∈I, w i ≤ p) ∧
      (∑ i∈I, shareFee p q (μ i) (w i)) ≤ v ∧
      (∑ i∈I, discFee p q (μ i) (w i)) ≤ (q-1)*(q*N+2*v) ∧
      (∑ i∈I, poleFee p q (μ i) (w i)) ≤ p*H+d*z := by
  choose w hw hw' using fun i : ι => pick_exact (moved_full (site i) (value i) hprim)
  simp only [moved_natDegree,hp] at hw'
  simp only [_root_.map_mul,_root_.map_pow] at hc
  have hu (i) (hi' : i∈I) := floor_orders (by rw [moved_natDegree,hp])
    (moved_full (site i) (value i) hprim) (hw i) (hc i hi').2.1
    (vertical_contact (hc i hi').2.2)
  have hs (i) (hi' : i∈I) : C («X»^(shareFee p q (μ i) (w i))) ∣ moved (site i) (value i) V :=
    floor_share (by rw [moved_natDegree,hq]) (hu i hi').1 (hu i hi').2
  refine ⟨w,fun i _ => hw' i,?_,floor_disc_sum hq hV hcast hfree hi hu,?_⟩
  · have hc' := hV V.natDegree (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hnd)
    rw [coeff_natDegree,hq] at hc'
    refine (charge_length (leadingCoeff_ne_zero.mpr hnd) hi ?_).trans (by omega)
    intro i hi'
    exact moved_share (hs i hi')
  · have hn : resultant P U d p ≠ 0 := by
      rw [← hdeg]
      exact Koala29.Contact.resultant_ne_of_isRelPrime (by omega) hp.le
        (hrel.of_dvd_right ((dvd_pow_self U (by decide : 2≠0)).trans (dvd_mul_right _ _)))
    refine (charge_length hn hi ?_).trans (pole_height hh hP hU)
    intro i hi'
    have h₁ := moved_resultant (R:=P) (site i) (value i) hp.le
    rw [hdeg] at h₁
    rw [← xd_taylor,← h₁]
    exact floor_pole (by rw [moved_natDegree,hp]) (by rw [moved_natDegree,hq]) hd
      (hw' i) (hc i hi').1 (hw i).low (hc i hi').2.2 (hs i hi')


end
section
open QuadTaylor.Euler.Simple
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] {A B : Four k} {ι : Type*} {I : Finset ι} {site value : ι → k}
    {μ : ι→ℕ} {δ b : ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
structure FloorBounds (I : Finset ι) (μ w : ι→ℕ) (N δ b H p q z v : ℕ) : Prop where
  lower : δ*N≤H
  split : b=2*p+q
  high : (b+1)*N+2*z+v≤H
  degree : ∀ i∈I,μ i ≤ δ
  root : ∀ i∈I,w i ≤ p
  radial : (∑ i∈I,radialCost δ b (μ i)) + δ*(b+1)*N ≤ (δ+b)*H
  share : (∑ i∈I,shareFee p q (μ i) (w i)) ≤ v
  disc : (∑ i∈I,discFee p q (μ i) (w i)) ≤ (q-1)*(q*N+2*v)
  pole : (∑ i∈I,poleFee p q (μ i) (w i)) ≤ p*H+δ*z

theorem floor_budget (hp : IsRelPrime A B) (hB : B≠0)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hb : (polar k B).natDegree=b) (hd : b+2≤δ)
    (hcast : ∀ j:ℕ, 0<j → j≤b → (j:Frozen k)≠0)
    (hi : Set.InjOn site ↑I)
    (ht : ∀ i∈I, MvPolynomial.C («X» - C (site i))^(μ i) ∣
      tube (site i) (value i) (law A B)) (N : ℕ) :
    ∃ p q z v : ℕ, ∃ w : ι → ℕ, FloorBounds I μ w N δ b (altitude N (law A B)) p q z v := by
  have hw := polar_weights A B N
  have hh : δ*N ≤ altitude N (law A B) := hδ ▸ law_altitude A hB N
  have he : (polar k A).natDegree=δ := by
    rw [← polar_natDegree,← polar_natDegree B,hb] at hδ
    omega
  have hp' := polar_prime hp
  have hn : polar k B ≠ 0 := (map_ne_zero_iff _ (polar_injective k)).mpr hB
  obtain ⟨U,V,hUV,hu,hv⟩ := peel_square hn
  have hf := hw.2
  have hb' := hb
  rw [hUV] at hn hf hb' hp'
  have hu' := left_ne_zero_of_mul hn
  have hv' := right_ne_zero_of_mul hn
  rw [natDegree_mul hu' hv',natDegree_pow] at hb'
  obtain ⟨z,v,hU,hV,hz⟩ := crest_split (by intro h;rw [h,zero_pow Dp] at hu';contradiction) hv' hf
  have hs : Set.InjOn (fun i => incl k (site i)) ↑I :=
      fun _ h₁ _ h₂ e => hi h₁ h₂ ((incl k).injective e)
  have hc (i) (h : i∈I) := center_contact_pow (ht i h)
  simp only [hUV] at hc
  obtain ⟨w,hw',hs',hd',hp''⟩ := floor_sums (value:=fun i => incl k (value i)) (μ:=μ)
    (U:=U) (V:=V) rfl rfl (by omega) he hv' hu hv hp'
    (fun j hj hj' => hcast j hj (by omega)) hh hw.1 hU hV hs hc
  obtain ⟨ha,hr⟩ := radial_budget hp hB hδ hb hd hi ht N
  refine ⟨_,_,z,v,w,hh,hb'.symm,?_,ha,hw',hr,hs',hd',hp''⟩
  rw [hb'] at hz
  have hn' := Nat.mul_le_mul_right N (by omega : 1≤δ)
  rw [one_mul] at hn'
  rw [Nat.succ_mul]
  omega


end
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
section
namespace Slab
variable {ι : Type*} {I : Finset ι} {μ w : ι→ℕ} {d b p q z v H : ℕ}

def gap (d D B L : ℕ) := cells D B L - cells (D-d) (B-1) (L-1)

def Upper (I : Finset ι) (μ : ι → ℕ) (H d : ℕ) : Prop :=
  ∀ D B L n k : ℕ, d≤D → 1≤B → 1≤L → B-1≤D-d → B≤D →
    d*(L+B)≤49500 → D+k+B*d≤d*(L+B) →
    H*cells (D-d) (B-1) (L-1) + 132162*degrees (D-d) (B-1) (L-1) +
    (k*I.card+n*178305)*gap d D B L +
    I.card*toll (D+k) B L (n+k+k) +
    (∑ i∈I,(toll (D-d) (B-1) (L-1) (n+k-μ i) +
      toll (D+k-d) (B-1) (L-1) (n+k-μ i))) ≤
    132162*degrees D B L + I.card*toll D B L (n+k) +
    k*I.card*gap d (D+k) B L +
    I.card*toll (D+k) B L (n+k) +
    (∑ i∈I,toll (D+k-d) (B-1) (L-1) (n+k+k-μ i))

structure Test where
  D : ℕ
  B : ℕ
  L : ℕ
  n : ℕ
  a : ℕ
  l : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  u : ℕ
  E : ℕ

namespace Test
variable (c : Test)

def k (d : ℕ) := c.D+c.B+d
def count (d : ℕ) := cells (c.D-d) (c.B-1) (c.L-1)
def fixed (d : ℕ) :=
  132162*degrees (c.D-d) (c.B-1) (c.L-1) + c.n*178305*gap d c.D c.B c.L
def full := 132162*degrees c.D c.B c.L
def left (d m : ℕ) :=
  c.k d*gap d c.D c.B c.L + toll (c.D+c.k d) c.B c.L (c.n+c.k d+c.k d) +
    (toll (c.D-d) (c.B-1) (c.L-1) (c.n+c.k d-m) +
     toll (c.D+c.k d-d) (c.B-1) (c.L-1) (c.n+c.k d-m))
def right (d m : ℕ) :=
  toll c.D c.B c.L (c.n+c.k d) + c.k d*gap d (c.D+c.k d) c.B c.L +
    toll (c.D+c.k d) c.B c.L (c.n+c.k d) +
    toll (c.D+c.k d-d) (c.B-1) (c.L-1) (c.n+c.k d+c.k d-m)

def windows (d : ℕ) : Prop :=
  d≤c.D ∧ 1≤c.B ∧ 1≤c.L ∧ c.B-1≤c.D-d ∧ c.B≤c.D ∧
    d*(c.L+c.B)≤49500 ∧ c.D+c.k d+c.B*d≤d*(c.L+c.B)

def cost (d b p q m w : ℕ) :=
  c.r * radialCost d b m + c.s * shareFee p q m w +
  c.t * discFee p q m w + c.u * poleFee p q m w

def OK (d b p q : ℕ) : Prop :=
  c.windows d ∧
  c.a+c.l+c.r*(d+b)+c.u*p ≤ c.count d ∧
  c.u*d ≤ 2*c.l ∧ c.s+2*c.t*(q-1) ≤ c.l ∧
  c.full + 262144*c.E + c.t*(q-1)*q*132162 <
    c.fixed d + (c.a*d + c.l*(b+1) + c.r*d*(b+1))*132162 ∧
  ∀ m:Fin (d+1), ∀ w:Fin (p+1),
    c.right d m ≤ c.left d m + c.E + c.cost d b p q m w

instance (d b p q : ℕ) : Decidable (c.OK d b p q) := by
  unfold OK windows
  infer_instance

theorem upper (hu : Upper I μ H d) (hw : c.windows d) :
    H*c.count d + c.fixed d + (∑ i∈I,c.left d (μ i)) ≤
      c.full + (∑ i∈I,c.right d (μ i)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hw
  have he := hu c.D c.B c.L c.n (c.k d) h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [Nat.add_mul,show c.k d*I.card*gap d c.D c.B c.L=I.card*(c.k d*gap d c.D c.B c.L) by ring,
      show c.k d*I.card*gap d (c.D+c.k d) c.B c.L=I.card*(c.k d*gap d (c.D+c.k d) c.B c.L) by ring] at he
  simp only [left,right,fixed,full,count,sum_add_distrib,sum_const,smul_eq_mul] at he ⊢
  omega

private theorem lower_sum_aux {N C a l r s t u R S T U w' : ℕ}
    (h₁ : d*N ≤ H) (h₂ : (b+1)*N+2*z+v ≤ H)
    (h₃ : R + d*(b+1)*N ≤ (d+b)*H) (h₄ : S ≤ v)
    (h₅ : T ≤ q*(p*N+2*v)) (h₆ : U ≤ w'*H+d*z)
    (hx : a+l+r*(d+b)+u*w' ≤ C) (hy : u*d ≤ 2*l) (hz : s+2*t*q ≤ l) :
    r*R+s*S+t*T+u*U+(a*d + l*(b+1) + r*d*(b+1))*N ≤
      H*C+t*q*p*N := by
  linarith only [Nat.mul_le_mul_left a h₁, Nat.mul_le_mul_left l h₂, Nat.mul_le_mul_left r h₃,
    Nat.mul_le_mul_left s h₄, Nat.mul_le_mul_left t h₅, Nat.mul_le_mul_left u h₆,
    Nat.mul_le_mul_right H hx, Nat.mul_le_mul_right z hy, Nat.mul_le_mul_right v hz]

theorem exclude (hc : c.OK d b p q) (hI : I.card≤262144) (hu : Upper I μ H d)
    (h : FloorBounds I μ w 132162 d b H p q z v) : False := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hc
  have hA := c.upper hu h₁
  have hB : (∑ i∈I,c.right d (μ i)) ≤
      ∑ i∈I,(c.left d (μ i) + c.E + c.cost d b p q (μ i) (w i)) := by
    apply sum_le_sum
    intro i hi
    exact h₆ ⟨μ i,Nat.lt_succ_of_le (h.degree i hi)⟩ ⟨w i,Nat.lt_succ_of_le (h.root i hi)⟩
  have hC := lower_sum_aux h.lower h.high h.radial h.share h.disc h.pole h₂ h₃ h₄
  have hD := Nat.mul_le_mul_right c.E hI
  simp only [cost,sum_add_distrib,sum_const,smul_eq_mul,← Finset.mul_sum] at hB
  omega
end Test
end Slab

end
section
namespace Slab

private def scan : ℕ → ℕ → ℕ → Test
  | 4, 0, 0 => ⟨922,225,12150,742,6023588490000,0,5195241736875,0,0,0,45783426592110⟩
  | 4, 1, 0 => ⟨922,225,12150,675,161330303575,0,5328645026785,0,0,0,38362214334755⟩
  | 4, 2, 0 => ⟨912,250,12125,638,652381835939,28181057617186,0,9418188476562,9381434570312,0,44917777819781⟩
  | 4, 2, 1 => ⟨912,250,12125,638,658507486980,18787371744791,0,18787371744791,0,9387560221354,35524091947384⟩
  | 5, 0, 0 => ⟨821,225,9675,675,3203652515630,0,2328907949999,0,0,0,24987365883155⟩
  | 5, 1, 0 => ⟨912,250,9650,700,4947598425002,0,2215461877083,0,0,0,35672923543563⟩
  | 5, 2, 0 => ⟨821,225,9675,630,1617692411257,4786430028750,1206295689374,0,2393215014375,0,28966782652636⟩
  | 5, 2, 1 => ⟨825,250,9650,575,3,11562865620833,3849063333,11562865620833,0,4625146248333,20108582482106⟩
  | 5, 3, 1 => ⟨825,250,9650,575,1,11508194953125,108836921875,11508194953125,0,3836064984374,27751611669605⟩
  | 6, 0, 0 => ⟨675,185,8065,555,1492895052202,0,910380654508,0,0,0,11823470206533⟩
  | 6, 1, 0 => ⟨825,250,8000,638,3027584000002,0,1157202285714,0,0,0,21738002001714⟩
  | 6, 2, 0 => ⟨924,280,7970,714,3797279402000,10066792232000,0,0,5033396116000,0,30019029823685⟩
  | 6, 2, 1 => ⟨840,280,7970,644,3582959885402,6590325135449,0,6590325135449,0,2196775045149,27883969532020⟩
  | 6, 3, 0 => ⟨750,250,8000,525,2742301866674,3349384533332,426257066666,0,837346133333,0,19366734841881⟩
  | 6, 3, 1 => ⟨675,225,8025,472,3,5770218041348,43541601513,5770218041348,0,1923406013782,13519225400801⟩
  | 6, 4, 1 => ⟨840,280,7970,588,1846764299336,7892471824998,0,2630823941666,2630823941666,2630823941666,24706118845593⟩
  | 7, 0, 0 => ⟨675,185,6886,555,1088314892197,0,567601763689,0,0,0,8741578837958⟩
  | 7, 1, 0 => ⟨821,225,6846,675,1595377052644,0,727240490707,0,0,0,17216440088388⟩
  | 7, 2, 0 => ⟨825,250,6821,638,2200960895547,5877122973078,0,0,2938561486539,0,17630879535340⟩
  | 7, 2, 1 => ⟨840,280,6791,644,2590384024095,0,708628913685,0,0,0,20945683162985⟩
  | 7, 3, 0 => ⟨840,280,6791,644,2590384024092,6377660223168,0,0,1594415055792,0,22008626533505⟩
  | 7, 3, 1 => ⟨728,280,6791,526,1791264986140,0,573052878496,0,0,0,15852620444892⟩
  | 7, 4, 0 => ⟨585,225,6846,387,1810658326596,1596301016184,137969628720,0,266050169364,0,10135825469033⟩
  | 7, 4, 1 => ⟨728,280,6791,526,958463764226,5104812227569,0,1708982904817,1697914661376,1458517779305,16062382647713⟩
  | 7, 4, 2 => ⟨585,225,6846,423,966284173638,1452918094272,152289461798,1452918094272,0,415119455506,10661153209548⟩
  | 8, 0, 0 => ⟨610,185,6002,518,676134531084,0,341174335882,0,0,0,6212893798190⟩
  | 8, 1, 0 => ⟨821,225,5962,675,1203426552069,0,490108480859,0,0,0,13301657632499⟩
  | 8, 2, 0 => ⟨742,225,5962,574,1358546869680,3624035743020,0,0,1812017871510,0,10974268186799⟩
  | 8, 2, 1 => ⟨840,280,5907,644,1959885201690,0,481556938113,0,0,0,16321151748441⟩
  | 8, 3, 0 => ⟨840,280,5907,644,1959885201684,4815569381136,0,0,1203892345284,0,16802708686533⟩
  | 8, 3, 1 => ⟨728,280,5907,526,2009816582411,0,333764047979,0,0,0,13951264347578⟩
  | 8, 4, 0 => ⟨728,280,5907,526,2009816582406,3671404527774,0,0,611900754629,0,14285028395542⟩
  | 8, 4, 1 => ⟨493,225,5962,315,1141655033211,560325453598,95757271866,0,280162726799,140081363399,5749767368572⟩
  | 8, 4, 2 => ⟨405,185,6002,259,639996912921,502218952995,53832793669,502218952995,0,125554738248,3627615607921⟩
  | 8, 5, 0 => ⟨309,185,6002,181,834620135355,291522251032,21030013001,0,36440281379,0,2732130551429⟩
  | 8, 5, 1 => ⟨309,185,6002,181,824208626383,187407161380,26235767484,0,46851790345,46851790345,2732130551407⟩
  | 8, 5, 2 => ⟨259,155,6032,152,537596309819,173758703502,14516108533,173758703502,0,43439675875,1891016061111⟩
  | _,_,_ => ⟨0,0,0,0,0,0,0,0,0,0,0⟩

def Covered (d b p : ℕ) : Prop :=
  b+3≤d ∨ (d=4 ∧ b=2) ∨ ((d=5 ∨ d=6) ∧ b+2=d ∧ p=1)

private instance (d b p : ℕ) : Decidable (Covered d b p) := by
  unfold Covered;infer_instance

private def verify (d : ℕ) : Prop :=
  ∀ p : Fin 3, ∀ q : Fin 6, Covered d (2*p.val+q.val) p.val →
    (scan d (2*p.val+q.val) p.val).OK d (2*p.val+q.val) p.val q.val

private instance (d : ℕ) : Decidable (verify d) := by
  unfold verify;infer_instance

private theorem four : verify 4 := by decide +kernel
private theorem five : verify 5 := by decide +kernel
private theorem six : verify 6 := by decide +kernel
private theorem seven : verify 7 := by decide +kernel
private theorem eight : verify 8 := by decide +kernel

theorem limit {ι : Type*} {I : Finset ι} {μ w : ι→ℕ} {d b p q z v H : ℕ}
    (hd : 4≤d) (hd' : d≤8) (hI : I.card ≤ 262144)
    (hu : Upper I μ H d) (h : FloorBounds I μ w 132162 d b H p q z v) :
    ¬ Covered d b p := by
  intro ha
  have he : verify d := by
    interval_cases d
    · exact four
    · exact five
    · exact six
    · exact seven
    · exact eight
  have hb := h.split
  subst b
  have hx := ha
  unfold Covered at hx
  have hr := he ⟨p,by omega⟩ ⟨q,by omega⟩ ha
  exact Test.exclude _ hr hI hu h

end Slab

end
end
section
open QuadTaylor.Euler.Simple
open MvPolynomial (degreeOf)
variable {k : Type} [Field k] {A B : Four k} {ι : Type*} {I : Finset ι} {site value : ι → k}
    {μ : ι→ℕ} {δ b : ℕ}
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
theorem floor_limits [CharP k 2130706433]
    (hp : IsRelPrime A B) (hB : B≠0)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hb : (polar k B).natDegree=b) (hd : b+2≤δ)
    (h₀ : 4≤δ) (h₁ : δ≤8)
    (hi : Set.InjOn site ↑I)
    (ht : ∀ i∈I, MvPolynomial.C («X» - C (site i))^(μ i) ∣
      tube (site i) (value i) (law A B))
    (hI : I.card≤262144) (hu : Slab.Upper I μ (altitude 132162 (law A B)) δ) :
    δ=b+2 ∧ 5≤δ ∧
    ∃ p q z v : ℕ, ∃ w : ι→ℕ,
      FloorBounds I μ w 132162 δ b (altitude 132162 (law A B)) p q z v ∧
      (δ≤6 → p≠1) := by
  have hcast (j:ℕ) (hj : 0<j) (hj' : j≤b) : (j:Frozen k)≠0 := by
    intro h
    have h₀ : (j:k)=0 := (incl k).injective (by rw [map_natCast,map_zero];exact h)
    have hx := Nat.le_of_dvd hj ((CharP.cast_eq_zero_iff k 2130706433 j).mp h₀)
    omega
  obtain ⟨p,q,z,v,w,hw⟩ := floor_budget hp hB hδ hb hd hcast hi ht 132162
  have hl := Slab.limit h₀ h₁ hI hu hw
  unfold Slab.Covered at hl
  exact ⟨by omega,by omega,p,q,z,v,w,hw,by omega⟩


end
end Aster71.Plane.Cramer
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
section
variable {k : Type} [Field k] {A B : Form k}
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ b : ℕ} {μ : α → ℕ}
open Cramer.Sieve
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem Firm.slab_upper [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hμ : ∀ i, MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B) ∧
      ¬ MvPolynomial.C («X»-C (site i))^(μ i+1) ∣ tube (site i) (value i) (law A B)) :
    Slab.Upper I μ (altitude 132162 (law A B)) δ := by
  obtain ⟨hh,hc⟩ := h.sieve_data (μ:=μ) hδ hμ
  intro D b L n k₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have w : Room δ 1 D b L := ⟨h₁,h₂,h₃,h₄,h₅⟩
  exact hh.sieve (p:=k₀) w (hc (D+k₀) b L (L+b) (by omega) h₆ h₇ le_rfl)
    h.hits n k₀

theorem Firm.floor_limits [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1))
    (hb : (polar k B).natDegree=b) (hd : b+2≤δ) :
    δ=b+2 ∧ 5≤δ ∧ ∃ μ : α→ℕ, ∃ p q z v : ℕ, ∃ w : α→ℕ,
      FloorBounds I μ w 132162 δ b (altitude 132162 (law A B)) p q z v ∧
      (δ≤6 → p≠1) ∧ Slab.Upper I μ (altitude 132162 (law A B)) δ := by
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  obtain ⟨hl,hu⟩ := h.range_eight hδ
  have hs := h.slab_upper (μ:=μ) hδ hμ
  obtain ⟨h₁,h₂,p,q,z,v,w,hw,hp⟩ := Cramer.floor_limits (μ:=μ) h.reduced h.live
    hδ hb hd hl hu h.sites (fun i _ => (hμ i).1) h.size hs
  exact ⟨h₁,h₂,μ,p,q,z,v,w,hw,hp,hs⟩

theorem Firm.den_range [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : δ=max (degreeOf 1 A) (degreeOf 1 B+1)) :
    δ=degreeOf 1 B+1 ∨ (δ=degreeOf 1 B+2 ∧ 5≤δ) := by
  by_cases he : δ=degreeOf 1 B+1
  · exact .inl he
  obtain ⟨ha,hb,_⟩ := h.floor_limits hδ (polar_natDegree B) (by omega)
  exact .inr ⟨ha,hb⟩

end
section
variable {k K : Type} [Field k] [Field K]
variable {A B A₀ B₀ : Form k} {ξ : k} {U V R W : k[X]}
open Euler.Simple (applyTo)
open Cramer
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ : ℕ} {μ : α → ℕ}
open Cramer.Directions
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem Firm.quartic_row [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hδ : 4=max (degreeOf 1 A) (degreeOf 1 B+1))
    (σ : Frozen k →+* Frozen k) (hσ : ∀ x, σ (incl k x)=incl k x) :
    let P := polar k B
    let Q := P.map (mapRingHom σ)
    C (P.coeff 3)*Q = C (Q.coeff 3)*P := by
  have hb : (polar k B).natDegree=3 := by
    rw [polar_natDegree]
    have := h.den_range hδ
    omega
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have h₀ := fun i (_ : i∈I) => (hμ i).1
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hδ h.sites h₀).2
  have hsites : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hu _ hv e => h.sites hu hv ((incl k).injective e)
  have he : Beam I (fun i => incl k (site i)) (fun i => incl k (value i))
      μ (altitude 132162 (law A B)) (polar k B) := by
    refine ⟨le_of_eq hb,?_,?_⟩
    · intro j hj
      by_cases hh : (polar k B).coeff j=0
      · have hm := leading_altitude A h.live 132162
        rw [hh,natDegree_zero]
        omega
      have h₁ : (velocity k (law A B)).coeff 1=B := by simp [law]
      have hx := polar_height (law A B) 132162 1 j (by rwa [h₁])
      rwa [h₁] at hx
    · intro i hi
      obtain ⟨_,hh,he⟩ := center_contact_pow (h₀ i hi)
      exact beam_moved _ _ _ hh he
  have h3 : (3 : k) ≠ 0 := by
    have : (↑(3 : ℕ) : k) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff k 2130706433];decide
    simpa using this
  have h3' : (3 : (Frozen k)[X]) ≠ 0 := by
    have ht := (map_ne_zero_iff (C.comp (incl k)) (C_injective.comp (incl k).injective)).mpr h3
    rw [map_ofNat] at ht
    exact ht
  let G := fun z => (g z).map (incl k)
  have hi : Set.InjOn G ↑Γ := fun _ hx _ hy e =>
    h.inj hx hy (Polynomial.map_injective _ (incl k).injective e)
  refine he.exterior (he.transfer σ (fun i => hσ _) (fun i => hσ _)) hb h3' hsites G hi
    (by have := h.large; omega)
    (fun z hz => le_trans (natDegree_map_le ..) (h.degrees z hz)) ?_
  intro Δ hd hc
  simp only [G,eval_map_apply,(incl k).injective.eq_iff]
  exact ⟨h.size,fun z hz => h.hits z (hd hz),hu,
    h.mixed_variable hδ (fun i _ => (hμ i).2) Δ hd (by omega)⟩

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Jet
section
open MvPolynomial Finset
open scoped Classical
section
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
abbrev Poly (k : Type) [Field k] := MvPolynomial (Fin 4) (Polynomial k)
abbrev Index := (ℕ×ℕ)×ℕ×ℕ
def box (D B L : ℕ) : Finset Index :=
  ((((range (D+1)) ×ˢ (range (B+1))) ×ˢ
    (range (B+1) ×ˢ range (L+1))).filter fun p =>
      p.1.1+p.1.2+p.2.1≤D ∧ p.1.2+2*p.2.1≤B)
abbrev Col (D B L : ℕ) := ↥(box D B L)
def rise (B : ℕ) (u : Index) :=
  let s := B-u.1.2-2*u.2.1
  min (2*u.1.1) (s+min s u.1.2)
def pairs (B : ℕ) (u : Index) := min u.1.1 (min u.1.2 (B-u.1.2-2*u.2.1))
def wt (B : ℕ) (u : Index) := u.1.1 + rise B u
def mon (u : Index) : Poly k := «X» 0^u.1.1 * «X» 1^u.1.2 * «X» 2^u.2.1 * «X» 3^u.2.2
def pack {D B L : ℕ} (f : Col D B L→Polynomial k) :=
  ∑ e, C (f e) * mon e.val
def tube (α r : k) : Poly k →+* Poly k :=
  eval₂Hom C ![C (Polynomial.C r) + C (Polynomial.X-Polynomial.C α) * «X» 1 -
    C (Polynomial.X-Polynomial.C α)^2 * C (Polynomial.C ((2:k)⁻¹)) * «X» 2 +
    C (Polynomial.X-Polynomial.C α)^3 * «X» 0,«X» 1,«X» 2,«X» 3]
theorem mem_box {D B L : ℕ} {u : Index} :
    u ∈ box D B L ↔ u.1.1 + u.1.2 + u.2.1 ≤ D ∧ u.1.2 + 2*u.2.1 ≤ B ∧ u.2.2 ≤ L := by
  simp only [box,mem_product,mem_filter,mem_range]
  omega

def main (u:Index) := u.1.1+u.1.2+u.2.1
def load (B:ℕ) (u:Index) := main u+u.2.1+rise B u

theorem jet_injective (D B L:ℕ) :
    Function.Injective (fun u:Col D B L =>
      ((main u.val,load B u.val),(pairs B u.val,u.val.2.2))) := by
  rintro ⟨⟨⟨i,j⟩,k,a⟩,hi⟩ ⟨⟨⟨p,q⟩,r,b⟩,hp⟩ hh
  have hu:=mem_box.mp hi
  have hv:=mem_box.mp hp
  simp only [mem_box,load,main,rise,pairs,Prod.mk.injEq,Subtype.mk.injEq] at *
  omega

end
section
variable {k ι : Type} [Field k] [Fintype ι]
local notation "M" => MvPolynomial (Fin 4) (Polynomial k)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 450000
def idx (i j a b : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 a + Finsupp.single 3 b

theorem idx_eq {i j a b i' j' a' b' : ℕ} (h : idx i j a b = idx i' j' a' b') :
    i=i' ∧ j=j' ∧ a=a' ∧ b=b' := by
  have h₀ := DFunLike.congr_fun h 0
  have h₁ := DFunLike.congr_fun h 1
  have h₂ := DFunLike.congr_fun h 2
  have h₃ := DFunLike.congr_fun h 3
  simp [idx,Finsupp.single_apply] at h₀ h₁ h₂ h₃
  exact ⟨h₀,h₁,h₂,h₃⟩

theorem idx_mon {R : Type} [CommRing R] (i j a b : ℕ) :
    («X» 0 ^ i * «X» 1 ^ j * «X» 2 ^ a * «X» 3 ^ b : MvPolynomial (Fin 4) R) =
    monomial (idx i j a b) 1 := by
  simp only [idx,X_pow_eq_monomial,monomial_mul_monomial,one_mul]

theorem idx_coeff {R : Type} [CommRing R] (m : ι → Fin 4 →₀ ℕ) (hi : Function.Injective m)
    (f : ι → R) (e : ι) :
    (∑ a, C (f a) * monomial (m a) (1:R)).coeff (m e) = f e := by
  rw [coeff_sum,Finset.sum_eq_single e]
  · simp [coeff_C_mul,coeff_monomial]
  · intro a _ h
    simp [coeff_C_mul,coeff_monomial,hi.ne h,hi.ne (Ne.symm h)]
  simp

theorem lift_dvd (α : k) (m : ι → Fin 4 →₀ ℕ) (hi : Function.Injective m)
    (P : ι → M) (hp : ∀ a, MvPolynomial.map (Polynomial.evalRingHom α) (P a) =
      monomial (m a) 1) (n : ℕ) (f : ι → Polynomial k) :
    C (px - pc α)^n ∣ (∑ a, C (f a) * P a) ↔ ∀ a, (px - pc α)^n ∣ f a := by
  let t : Polynomial k := px - pc α
  have ht : t ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hc : (C t : M) ≠ 0 := by simpa using ht
  constructor
  · induction n generalizing f with
    | zero => simp
    | succ n ih =>
      intro h
      rw [pow_succ'] at h
      have hz : (C t : M) ∣ ∑ a, C (f a) * P a := (dvd_mul_right ..).trans h
      have e := map_dvd (MvPolynomial.map (Polynomial.evalRingHom α)) hz
      simp only [t,map_C,Polynomial.coe_evalRingHom,Polynomial.eval_sub,Polynomial.eval_X,
        Polynomial.eval_C,sub_self,map_zero,zero_dvd_iff,map_sum,map_mul,hp] at e
      have hs (a : ι) : t ∣ f a := by
        apply Polynomial.dvd_iff_isRoot.mpr
        rw [Polynomial.IsRoot.def,←idx_coeff m hi (fun b => (f b).eval α) a,e] <;> simp
      choose g hg using hs
      have he : (∑ a, C (f a) * P a) = C t * ∑ a, C (g a) * P a := by
        simp only [hg,map_mul,mul_assoc,Finset.mul_sum]
      rw [he] at h
      have h' := ih g ((mul_dvd_mul_iff_left hc).mp h)
      intro a
      rw [hg,pow_succ']
      exact mul_dvd_mul_left t (h' a)
  intro h
  exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (by simpa using map_dvd C (h a)) _

end
section
variable {k:Type} [Field k] {P Q:Poly k} {D B L d b l:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
def Low (P:Poly k) (D B L:ℕ) :=
  ∀u∈P.support, u 0+u 1≤D ∧ u 1≤B ∧ u 2=0 ∧ u 3≤L

theorem Low.more (h:Low P D B L) (hd:D≤d) (hb:B≤b) (hl:L≤l) :
    Low P d b l := by
  intro u hu
  specialize h u hu
  omega

theorem Low.free (h:Low P D B L) : degreeOf 2 P=0 :=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun u hu => (h u hu).2.2.1.le)

theorem Low.mul (h:Low P D B L) (q:Low Q d b l) : Low (P*Q) (D+d) (B+b) (L+l) := by
  intro u hu
  obtain ⟨i,hi,j,hj,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hu)
  specialize h i hi
  specialize q j hj
  simp only [Finsupp.add_apply]
  omega

theorem Low.pow (h:Low P D B L) (n:ℕ) : Low (P^n) (D*n) (B*n) (L*n) := by
  induction n with
  | zero =>
    intro u hu
    simp at hu
    subst u
    simp
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ]
    exact ih.mul h

theorem Low.add (h:Low P D B L) (q:Low Q D B L) : Low (P+Q) D B L := by
  intro u hu
  exact (mem_union.mp (support_add hu)).elim (h u) (q u)

theorem Low.neg (h:Low P D B L) : Low (-P) D B L := by
  intro u hu
  apply h
  simpa only [mem_support_iff,coeff_neg,neg_ne_zero] using hu

theorem low_zero : Low (0:Poly k) D B L := by
  intro u hu
  simp at hu

theorem low_sum {ι:Type} {I:Finset ι} {f:ι→Poly k} (h:∀i∈I,Low (f i) D B L) :
    Low (∑ i∈I,f i) D B L := by
  induction I using Finset.induction_on with
  | empty => simpa using (low_zero (k:=k) (D:=D) (B:=B) (L:=L))
  | @insert i s hi ih =>
    simp only [Finset.mem_insert,forall_eq_or_imp] at h
    rw [sum_insert hi]
    exact h.1.add (ih h.2)

def baseTerm (c:Polynomial k) (u:Fin 4→₀ℕ) : Poly k :=
  C c*(«X» 0^u 0*«X» 1^u 1*«X» 3^u 3)

theorem baseTerm_eq (c:Polynomial k) (u:Fin 4→₀ℕ) :
    monomial u c=baseTerm c u*«X» 2^u 2 := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_four,baseTerm]
  ring

theorem baseTerm_low (c:Polynomial k) (u:Fin 4→₀ℕ) :
    Low (baseTerm c u) (u 0+u 1) (u 1) (u 3) := by
  have hh:baseTerm c u=monomial (idx (u 0) (u 1) 0 (u 3)) c := by
    rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_four]
    simp [baseTerm,idx,Finsupp.single_apply]
  rw [hh]
  intro i hi
  have e:i=idx (u 0) (u 1) 0 (u 3) := by
    by_contra hn
    rw [mem_support_iff] at hi
    simp [coeff_monomial,hn,Ne.symm hn] at hi
  simp [e,idx,Finsupp.single_apply]

end
end
section
open Finset
open scoped Classical
def cells (D B L : ℕ) := Fintype.card (Col D B L)
def degrees (D B L : ℕ) := ∑ e:Col D B L, main e.val
def toll (D B L n : ℕ) := ∑ e:Col D B L, (n-wt B e.val)

end
section
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}
set_option maxHeartbeats 1000000
def indexOf (u : Fin 4 →₀ ℕ) : Index := ((u 0,u 1),u 2,u 3)
def key (e : Col D B L) := idx e.val.1.1 e.val.1.2 e.val.2.1 e.val.2.2

theorem indexOf_key (e : Col D B L) : indexOf (key e) = e.val := by
  simp [key,idx,indexOf,Finsupp.single_apply]

theorem key_indexOf (u : Fin 4 →₀ ℕ) (hu : indexOf u ∈ box D B L) :
    key (⟨indexOf u,hu⟩ : Col D B L) = u := by
  ext i
  fin_cases i <;> simp [key,idx,indexOf,Finsupp.single_apply]

theorem pack_coeff (f : Col D B L→Polynomial k) (e : Col D B L) :
    (pack f).coeff (key e) = f e := by
  simp only [pack,mon,idx_mon]
  apply idx_coeff (key (D:=D) (B:=B) (L:=L))
  intro a b h
  apply Subtype.ext
  simpa only [indexOf_key] using congrArg indexOf h

theorem pack_inj : Function.Injective (pack (k:=k) (D:=D) (B:=B) (L:=L)) := by
  intro f g h
  funext e
  rw [← pack_coeff f e,← pack_coeff g e,h]

theorem pack_add (f g : Col D B L→Polynomial k) : pack (f+g) = pack f + pack g := by
  simp [pack,add_mul,Finset.sum_add_distrib]

theorem pack_smul (a : Polynomial k) (f : Col D B L→Polynomial k) :
    pack (a • f) = C a * pack f := by
  simp [pack,mul_assoc,Finset.mul_sum]

theorem pack_support (f : Col D B L→Polynomial k) :
    ∀ u∈(pack f).support, u 0+u 1+u 2≤D ∧ u 1+2*u 2≤B ∧ u 3≤L := by
  intro u hu
  change (indexOf u).1.1 + (indexOf u).1.2 + (indexOf u).2.1 ≤ D ∧
    (indexOf u).1.2 + 2*(indexOf u).2.1 ≤ B ∧ (indexOf u).2.2 ≤ L
  rw [← mem_box]
  by_contra h
  apply mem_support_iff.mp hu
  rw [pack,coeff_sum]
  apply Finset.sum_eq_zero
  intro e _
  have he : key e ≠ u := by
    rintro rfl
    apply h
    rw [indexOf_key]
    exact e.property
  unfold key at he
  simp only [mon,idx_mon,coeff_C_mul,coeff_monomial,if_neg he,mul_zero]

theorem unpack_eq (G : Poly k)
    (hw : ∀ u∈G.support, u 0+u 1+u 2≤D ∧ u 1+2*u 2≤B ∧ u 3≤L) :
    pack (fun e : Col D B L => G.coeff (key e)) = G := by
  apply MvPolynomial.ext
  intro u
  by_cases hu : indexOf u ∈ box D B L
  · simpa only [key_indexOf] using pack_coeff (fun e : Col D B L => G.coeff (key e))
      (⟨indexOf u,hu⟩ : Col D B L)
  · have h (P : Poly k) (hp : ∀ w∈P.support, w 0+w 1+w 2≤D ∧ w 1+2*w 2≤B ∧ w 3≤L) :
        P.coeff u = 0 := by
      by_contra hn
      exact hu (mem_box.mpr (hp u (mem_support_iff.mpr hn)))
    exact (h _ (pack_support _)).trans (h _ hw).symm

end
end Aster71.Plane.Jet
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset
open scoped Classical Pointwise
section
variable {σ R : Type} [CommRing R] [IsDomain R] {wt : σ → ℕ} {P Q : MvPolynomial σ R}
private abbrev crest (wt : σ → ℕ) (P : MvPolynomial σ R) :=
  weightedHomogeneousComponent wt (weightedTotalDegree wt P) P
private theorem crest_ne (wt : σ → ℕ) (h : P≠0) : crest wt P ≠ 0 := by
  obtain ⟨e,he,hg⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr h) (Finsupp.weight wt)
  have hh : Finsupp.weight wt e=weightedTotalDegree wt P := hg.symm
  have hx : e ∈ (crest wt P).support := by
    rwa [mem_support_iff,crest,coeff_weightedHomogeneousComponent,ite_eq_left hh,←mem_support_iff]
  exact support_nonempty.mp ⟨e,hx⟩
private theorem crest_coeff {e : σ →₀ ℕ}
    (h : Finsupp.weight wt e = weightedTotalDegree wt P + weightedTotalDegree wt Q) :
    (P*Q).coeff e=(crest wt P*crest wt Q).coeff e := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨x,y⟩ hxy
  simp only [crest,coeff_weightedHomogeneousComponent]
  replace hxy : x+y=e := mem_antidiagonal.mp hxy
  rw [← hxy,map_add] at h
  by_cases hp : P.coeff x=0
  · simp [hp]
  by_cases hq : Q.coeff y=0
  · simp [hq]
  have h₁ := le_weightedTotalDegree wt (mem_support_iff.mpr hp)
  have h₂ := le_weightedTotalDegree wt (mem_support_iff.mpr hq)
  rw [ite_eq_left (by omega : Finsupp.weight wt x=weightedTotalDegree wt P),
      ite_eq_left (by omega : Finsupp.weight wt y=weightedTotalDegree wt Q)]
theorem weight_mul (wt : σ → ℕ) (hp : P≠0) (hq : Q≠0) :
    weightedTotalDegree wt (P*Q)=weightedTotalDegree wt P+weightedTotalDegree wt Q := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul P Q hm)
    rw [map_add]
    exact Nat.add_le_add (le_weightedTotalDegree _ hx) (le_weightedTotalDegree _ hy)
  obtain ⟨e,he⟩ := support_nonempty.mpr (mul_ne_zero (crest_ne wt hp) (crest_ne wt hq))
  have h₁ : IsWeightedHomogeneous wt (crest wt P) (weightedTotalDegree wt P) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have h₂ : IsWeightedHomogeneous wt (crest wt Q) (weightedTotalDegree wt Q) :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have hh := h₁.mul h₂ (mem_support_iff.mp he)
  have hd : e ∈ (P*Q).support := by rwa [mem_support_iff,crest_coeff hh,←mem_support_iff]
  exact hh ▸ le_weightedTotalDegree wt hd
end
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {F G : Poly k}

def altitude (N : ℕ) (f : Poly k) :=
  f.support.sup (fun u => (f.coeff u).natDegree+N*(u 0+u 1+u 2))

private def flip : MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k) :=
  eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))

private theorem flip_C (p : Polynomial k) :
    flip (MvPolynomial.C p) = Polynomial.map MvPolynomial.C p :=
  eval₂Hom_C ..

private theorem flip_X (i : Coord) :
    flip (MvPolynomial.X i : MvPolynomial Coord (Polynomial k)) =
      Polynomial.C (MvPolynomial.X i) :=
  by rw [flip,MvPolynomial.eval₂Hom_X']

private theorem flip_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    ((flip F).coeff n).coeff a = (F.coeff a).coeff n := by
  induction F using MvPolynomial.induction_on generalizing a with
  | C p =>
    rw [flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add F G ih ih' =>
    rw [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
  | mul_X F i ih =>
    rw [map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
    split <;> simp [ih]

private def wide : MvPolynomial Coord (Polynomial k) →+* MvPolynomial (Option Coord) k :=
  (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip

private theorem wide_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    (wide F).coeff (a.optionElim n) = (F.coeff a).coeff n := by
  rw [←optionEquivLeft_coeff_coeff,←flip_coeff]
  change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a = _
  rw [AlgEquiv.apply_symm_apply]

private theorem wide_ne (h : F ≠ 0) : wide F ≠ 0 := by
  intro he
  apply h
  ext a n
  rw [←wide_coeff,he]
  simp


private def weight (N : ℕ) (i : Option Coord) := i.elim 1 ![N,N,N,0]

private theorem weight_eq (N n : ℕ) (a : Coord →₀ ℕ) :
    Finsupp.weight (weight N) (a.optionElim n) = n + N*(a 0+a 1+a 2) := by
  rw [Finsupp.weight_eq_sum,Fintype.sum_option]
  simp [weight,Fin.sum_univ_succ,smul_eq_mul]
  ring

private theorem altitude_eq (N : ℕ) (F : Poly k) :
    altitude N F = weightedTotalDegree (weight N) (wide F) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    have hp : F.coeff a ≠ 0 := mem_support_iff.mp ha
    have hi : a.optionElim (F.coeff a).natDegree ∈ (wide F).support := by
      rw [mem_support_iff,wide_coeff,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
    rw [←weight_eq]
    exact le_weightedTotalDegree _ hi
  apply Finset.sup_le
  intro a ha
  have hx := mem_support_iff.mp ha
  conv at hx => lhs;rw [←Finsupp.optionElim_some a,wide_coeff]
  have hn : F.coeff a.some ≠ 0 := by
    intro hz
    exact hx (by rw [hz,Polynomial.coeff_zero])
  rw [←Finsupp.optionElim_some a,weight_eq]
  exact (Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero hx) _).trans
    (Finset.le_sup (f:=fun u => (F.coeff u).natDegree+N*(u 0+u 1+u 2)) (mem_support_iff.mpr hn))

theorem altitude_mul {f g : Poly k} (hf : f≠0) (hg : g≠0) (N : ℕ) :
    altitude N (f*g)=altitude N f+altitude N g := by
  rw [altitude_eq,altitude_eq,altitude_eq,map_mul,weight_mul _ (wide_ne hf) (wide_ne hg)]

end Aster71.Plane.Jet
end
