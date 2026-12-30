import ProximityPrize.SubmissionLower.AffineMotion
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import ProximityPrize.SubmissionLower.BevelQuartic

set_option linter.all false
set_option Elab.async false

section UnitAffineRadical
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁ : MvPolynomial Coord E}

theorem radical_velocity (hp : P ≠ 0) (hq : Q ≠ 0)
    (hu : IsRelPrime P W₁) (hw : W₁*Q = D (P*Q)) :
    Squarefree P := by
  apply (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hp).mpr
  intro F hF hd
  obtain ⟨G,hG⟩ := hd
  obtain ⟨V,hV,hv⟩ := (FiniteMultiplicity.of_prime_left hF.prime hq).exists_eq_pow_mul_and_not_dvd
  let n := multiplicity F Q
  have he : P*Q = F^(n+2)*(G*V) := by rw [hG,hV,pow_add]; unfold n; ring
  have hi : F^(n+1) ∣ D (P*Q) := by
    rw [he,D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,
      show n + 2 - 1 = n+1 by omega,smul_eq_mul,nsmul_eq_mul]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow F (by omega)) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left dvd_rfl _) _) _)
  rw [←hw,hV,pow_succ,mul_left_comm W₁] at hi
  have hh : F ∣ W₁ * V := (mul_dvd_mul_iff_left (pow_ne_zero n hF.ne_zero)).mp hi
  exact hF.not_isUnit (hu ⟨F*G,by rw [hG,mul_assoc]⟩ ((hF.prime.dvd_or_dvd hh).resolve_right hv))

theorem iterated_pole (hp : Squarefree P) (h : P ∣ Q * D P) (j : ℕ) :
    P ∣ Q * (D^[j] P) := by
  have hi : P ∣ Q^j * (D^[j] P) := by
    induction j with
    | zero => simp
    | succ n ih =>
      obtain ⟨V,hV⟩ := ih
      have he := congrArg D hV
      rw [D.leibniz,D.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
      have hy : P ∣ Q * D (Q^n) * (D^[n] P) := by
        have h₀ : Q * D (Q^n) = n * Q^n * D Q := by
          cases n with
          | zero => simp
          | succ t =>
            rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,pow_succ]
            ring
        rw [h₀,show (n: MvPolynomial Coord E)*Q^n*D Q*(D^[n] P) =
          n * D Q * (Q^n*D^[n] P) by ring,hV]
        exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
      rw [Function.iterate_succ_apply',pow_succ]
      have h₀ : P ∣ Q*(Q^n*D (D^[n] P) + (D^[n] P)*D (Q^n)) := by
        rw [he,mul_add,mul_left_comm Q P,mul_left_comm Q V]
        exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right h _)
      rw [mul_add,mul_left_comm Q (D^[n] P),mul_comm (D^[n] P)] at h₀
      rw [mul_comm (Q^n),mul_assoc]
      exact (dvd_add_left hy).mp h₀
  apply (hp.dvd_pow_iff_dvd (by omega : j+1 ≠ 0)).mp
  rw [mul_pow]
  exact dvd_trans hi (mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_pow dvd_rfl (by omega)))

theorem partial_drop [CharP E 2130706433] (hc : P.degreeOf ι < 2130706433)
    (hi : P.degreeOf ι ≠ 0) : pderiv ι P ≠ 0 := by
  obtain ⟨m,hm,hi⟩ := (mem_vars_iff_mem_support ι).mp (mem_vars_iff_degreeOf_ne_zero.mpr hi)
  have he : Finsupp.single ι 1 ≤ m := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  obtain ⟨ν,rfl⟩ := exists_add_of_le he
  rw [add_comm] at hm
  have hn := degreeOf_le_iff.mp (le_refl (P.degreeOf ι)) _ hm
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hn
  have hn' : (ν ι : E) + 1 ≠ 0 := by
    rw [← Nat.cast_add_one,Ne,CharP.cast_eq_zero_iff E 2130706433]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  intro h
  have hh := congrArg (fun F : MvPolynomial Coord E => F.coeff ν) h
  change (pderiv ι P).coeff ν = _ at hh
  rw [coeff_pderiv] at hh
  exact mul_ne_zero (mem_support_iff.mp hm) hn' (by simpa using hh)

theorem final_term [CharP E 2130706433] {P : MvPolynomial Coord E} (hp : P ≠ 0) (hn : P.degreeOf ι < 2130706433) :
    ∃ j : ℕ, (pderiv ι)^[j] P ≠ 0 ∧ ((pderiv ι)^[j] P).degreeOf ι = 0 := by
  by_cases h : P.degreeOf ι = 0
  · exact ⟨0,hp,h⟩
  have ht := degreeOf_pderiv_le_sub_one ι P
  obtain ⟨j,hj,he⟩ := final_term (partial_drop hn h) (by omega)
  exact ⟨j+1,by rw [Function.iterate_succ_apply];exact hj,by rw [Function.iterate_succ_apply];exact he⟩
termination_by P.degreeOf ι
decreasing_by omega

theorem short_factor [CharP E 2130706433] (hP : Squarefree P)
    (hn : P*Q ≠ 0) (hu : (P*Q).degreeOf 1 ≤ 4)
    (hd : P*Q ∣ (pderiv 1 (P*Q))^10) : P.degreeOf 1 ≤ 2 := by
  have hp := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  have hh : P ∣ pderiv 1 (P*Q) :=
    (hP.dvd_pow_iff_dvd (by decide : 10 ≠ 0)).mp ((dvd_mul_right ..).trans hd)
  rw [pderiv_mul] at hh
  have h : P ∣ Q * pderiv 1 P := by
    simpa [mul_comm] using ((dvd_add_left (dvd_mul_right P (pderiv 1 Q))).mp
      (show P ∣ Q * pderiv 1 P + P * pderiv 1 Q by simpa [add_comm,mul_comm] using hh))
  rw [degreeOf_mul_eq hp hq] at hu
  obtain ⟨j,hj,hj'⟩ := final_term hp (ι:=1) (by omega)
  let d := (pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ
  have he : P ∣ Q * (pderiv 1)^[j] P := iterated_pole (D:=d) hP h j
  obtain ⟨U,hU⟩ := he
  have hv : P*U ≠ 0 := hU ▸ mul_ne_zero hq hj
  have hm := congrArg (degreeOf (1:Coord)) hU
  rw [degreeOf_mul_eq hq hj,hj',degreeOf_mul_eq hp (right_ne_zero_of_mul hv)] at hm
  omega

end Aster71.Plane
end
end
end UnitAffineRadical

section UnitAffineCore
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁ : MvPolynomial Coord E}

variable {D₁ L L' : Derivation ℤ Φ Φ}

variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀ : Φ}

set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv

def pathD (d : Derivation ℤ E E) := dr d 1 (after (E:=E) 2)

theorem Flow.chain (hf : Flow φ d₀ D₀) (P : MvPolynomial Coord E) :
    D₀ (φ P) = φ (pathD d₀ P) + φ TT*φ (pd 2 P) + D₀ (φ TT)*φ (pd 3 P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show φ (C c) = algebraMap E Φ c from φ.commutes c]
    simp only [pathD,dr_C,hf.start,pderiv_C,one_mul,map_zero,mul_zero,add_zero]
    exact (φ.commutes _).symm
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X p i hp =>
    have hv : D₀ (φ (MvPolynomial.X i)) = φ (pathD d₀ (MvPolynomial.X i)) +
        φ TT*φ (pd 2 (MvPolynomial.X i)) + D₀ (φ TT)*φ (pd 3 (MvPolynomial.X i)) := by
      fin_cases i <;> simp [pathD,dr_X,pderiv_X,after]
      · exact hf.next 0 (by decide)
      · exact hf.next 1 (by decide)
      · exact hf.next 2 (by decide)
    rw [map_mul,D₀.leibniz,smul_eq_mul,smul_eq_mul,hp,hv,(pathD d₀).leibniz,
      smul_eq_mul,smul_eq_mul,pderiv_mul,pderiv_mul]
    simp only [map_add,map_mul]
    ring

theorem Flow.short_chain (hf : Flow φ d₀ D₀) (hp : active P 2) :
    D₀ (φ P) = φ (pathD d₀ P) + φ TT * φ (pd 2 P) := by
  rw [hf.chain,hp.silent (show (2:Coord)<3 by decide),map_zero,mul_zero,add_zero]

def middle (H : MvPolynomial Coord E) := pd 3 H-pd 3 (pd 3 H)*TT
def rootPart (H : MvPolynomial Coord E) :=
  (H+H) - pd 3 (pd 3 H)*TT*TT - (middle H*TT+middle H*TT)

theorem quad_ranges (hh : WeightCap w₁ n H) (hw : 2*w₁ 3 ≤ n) :
    WeightCap w₁ (n-2*w₁ 3) (pd 3 (pd 3 H)) ∧ WeightCap w₁ (n-w₁ 3) (middle H) ∧
    WeightCap w₁ n (rootPart H) := by
  have ha := ((hh.pd 3).pd 3).mono (show n-w₁ 3-w₁ 3≤n-2*w₁ 3 by omega)
  have ht : WeightCap w₁ (w₁ 3) TT := WeightCap.var 3
  have hb : WeightCap w₁ (n-w₁ 3) (middle H) := (hh.pd 3).sub ((ha.mul ht).mono (by omega))
  have hl := (hb.mul ht).mono (show n-w₁ 3+w₁ 3 ≤ n by omega)
  exact ⟨ha,hb,((hh.add hh).sub (((ha.mul ht).mul ht).mono (by omega))).sub (hl.add hl)⟩

theorem derivative_axis [CharP E 2130706433] (hc : H.degreeOf 3 < 2130706433)
    (hd : pd 3 H=0) : active H 2 := by
  intro i hi
  by_contra ht
  have he : i=3 := by omega
  subst i
  exact partial_drop hc (mem_vars_iff_degreeOf_ne_zero.mp hi) hd

theorem quad_active [CharP E 2130706433] (hw : WeightCap Fin.val 6 H) (hb : H.totalDegree ≤ 17) :
    active (pd 3 (pd 3 H)) 0 ∧ active (middle H) 2 ∧ active (rootPart H) 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := quad_ranges hw (by decide)
  obtain ⟨h₄,h₅,h₆⟩ := quad_ranges (WeightCap.of_total hb) (by decide)
  have ha : active (pd 3 (pd 3 H)) 0 := active_of_cap h₁
  have hb' : active (middle H) 2 := by
    apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₅)) (by decide))
    rw [middle,map_sub,pderiv_mul,ha.silent (show (0:Coord)<3 by decide)]
    simp
  refine ⟨ha,hb',derivative_axis (lt_of_le_of_lt
    ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₆)) (by decide)) ?_⟩
  simp only [rootPart,map_sub,map_add,pderiv_mul,hb'.silent (show (2:Coord)<3 by decide),
    ha.silent (show (0:Coord)<3 by decide),pderiv_X_self]
  unfold middle
  ring

theorem val_axis (P : MvPolynomial Coord E) (i : Coord) :
    i.val * P.degreeOf i ≤ P.weightedTotalDegree Fin.val := by
  by_cases hn : P=0
  · simp [hn]
  obtain ⟨ν,hν,hv⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun u => u i)
  have he := congrArg (Finsupp.weight (@Fin.val 4)) (Finsupp.single_add_erase i ν)
  rw [map_add,Finsupp.weight_single,smul_eq_mul] at he
  rw [degreeOf_eq_sup,hv,mul_comm]
  exact le_trans (Nat.le_add_right ..) <| he.le.trans <| Finset.le_sup (f:=Finsupp.weight Fin.val) hν

theorem affine_weight (hp : active P 1) :
    P.weightedTotalDegree Fin.val ≤ P.degreeOf 1 := by
  refine Finset.sup_le fun ν hν => ?_
  have he : ν 2 = 0 := by
    by_contra hn
    have := hp 2 ((mem_vars_iff_mem_support _).mpr ⟨ν,hν,Finsupp.mem_support_iff.mpr hn⟩)
    contradiction
  have he' : ν 3 = 0 := by
    by_contra hn
    have := hp 3 ((mem_vars_iff_mem_support _).mpr ⟨ν,hν,Finsupp.mem_support_iff.mpr hn⟩)
    contradiction
  have hh : Finsupp.weight Fin.val ν = ν 1 := by
    rw [Finsupp.weight_eq_sum]
    simp [Fin.sum_univ_succ,he,he']
  rw [hh]
  exact degreeOf_le_iff.mp le_rfl _ hν

theorem univariate_degree (h : active P 0) : P.weightedTotalDegree Fin.val = 0 := by
  have hw := affine_weight (h.weaken (by decide))
  by_contra hn
  have := h 1 (mem_vars_iff_degreeOf_ne_zero.mpr (by omega))
  contradiction

theorem short_decompose [CharP E 2130706433]
    (hp : active P 2) (hd : P.degreeOf 2 ≤ 1) :
    active (pd 2 P) 1 ∧ active (P-SS*pd 2 P) 1 ∧ P = P-SS*pd 2 P+SS*pd 2 P := by
  have he : (pd 2 P).degreeOf 2=0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one ..).trans (by omega))
  have hs : active (pd 2 P) 1 := low_shorten (active_pd hp) he
  have hx : active SS 2 := by intro i hi; exact le_of_eq (by simpa using hi)
  refine ⟨hs,low_shorten (kept_iff.mp ((kept_iff.mpr hp).sub ((kept_iff.mpr hx).mul
    (kept_iff.mpr (active_pd hp))))) ?_,by ring⟩
  have hc := degreeOf_sub_le 2 P (SS*pd 2 P)
  have hr := degreeOf_mul_le 2 SS (pd 2 P)
  rw [degreeOf_X_self,he] at hr
  by_contra hn
  apply partial_drop (by omega : (P-SS*pd 2 P).degreeOf 2<2130706433) hn
  rw [map_sub,pderiv_mul,hs.silent (show (1:Coord)<2 by decide),pderiv_X_self]
  ring

theorem full_field (hφ : Fractions φ.toRingHom)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {x})
    (ht : axis φ 3 ∈ IntermediateField.adjoin (base φ 2) {x}) (y : Φ) :
    y ∈ IntermediateField.adjoin (base φ 2) {x} := by
  let L := IntermediateField.adjoin (base φ 2) ({x} : Set Φ)
  have hc : floorRing φ ≤ L.toSubalgebra := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs)
  have hu (i : Coord) : axis φ i ∈ L := by
    by_cases h : i=3
    · subst i;exact ht
    exact hc (floor_axis φ (by omega))
  have hv (P : MvPolynomial Coord E) : φ P ∈ L := by
    induction P using MvPolynomial.induction_on with
    | C e => exact hc (floor_active φ (kept_iff.mp (WeightCap.const _)))
    | add P Q hP hQ => rw [map_add];exact add_mem hP hQ
    | mul_X P i hP => rw [map_mul];exact mul_mem hP (hu i)
  obtain ⟨P,Q,hq,he⟩ := hφ y
  exact ((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)

end Aster71.Plane
end
end
end UnitAffineCore

section UnitAffineAxes
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁ : MvPolynomial Coord E}

variable {D₁ L L' : Derivation ℤ Φ Φ}

def bracketD (δ L : Derivation ℤ Φ Φ) : Derivation ℤ Φ Φ where
  toLinearMap := δ.toLinearMap.comp L.toLinearMap - L.toLinearMap.comp δ.toLinearMap
  map_one_eq_zero' := by change δ (L 1) - L (δ 1)=0;simp
  leibniz' x y := by
    change δ (L (x*y))-L (δ (x*y))=x*(δ (L y)-L (δ y))+y*(δ (L x)-L (δ x))
    simp only [Derivation.leibniz,smul_eq_mul,map_add]
    ring

theorem bracketD_apply (δ L : Derivation ℤ Φ Φ) (x : Φ) :
    bracketD δ L x=δ (L x)-L (δ x) := rfl

def Drops (δ : Derivation ℤ Φ Φ) (n : ℕ) (x : Φ) := δ^[n+1] x=0

theorem Drops.zero (δ : Derivation ℤ Φ Φ) (n : ℕ) : Drops δ n 0 := by
  induction n with
  | zero => exact map_zero δ
  | succ n ih => unfold Drops at *; rw [Function.iterate_succ_apply',ih,map_zero]

theorem Drops.up (h : Drops δ n x) (h' : n ≤ m) : Drops δ m x := by
  induction m,h' using Nat.le_induction with
  | base => exact h
  | succ m h ih => unfold Drops at *;rw [Function.iterate_succ_apply',ih,map_zero]

theorem Drops.step : Drops δ (n+1) x ↔ Drops δ n (δ x) :=
  by unfold Drops; rw [Function.iterate_succ_apply]

theorem Drops.add (h : Drops δ n x) (h' : Drops δ n y) : Drops δ n (x+y) := by
  induction n generalizing x y with
  | zero => exact (map_add δ x y).trans (by rw [show δ x=0 from h,show δ y=0 from h',zero_add])
  | succ n ih =>
    rw [step,map_add]
    exact ih (step.mp h) (step.mp h')

theorem Drops.sub (h : Drops δ n x) (h' : Drops δ n y) : Drops δ n (x-y) := by
  induction n generalizing x y with
  | zero => exact (map_sub δ x y).trans (by rw [show δ x=0 from h,show δ y=0 from h',sub_zero])
  | succ n ih =>
    rw [step,map_sub]
    exact ih (step.mp h) (step.mp h')

namespace Drops
theorem mul {n m : ℕ} {x y : Φ} (h : Drops δ n x) (h' : Drops δ m y) : Drops δ (n+m) (x*y) := by
  cases n with
  | zero =>
    rw [zero_add]
    have hx : δ x=0 := h
    induction m generalizing y with
    | zero =>
      change δ (x*y)=0
      rw [δ.leibniz,hx,show δ y=0 from h',smul_zero,smul_zero,add_zero]
    | succ m ih =>
      rw [step,δ.leibniz,hx,smul_zero,add_zero,smul_eq_mul]
      exact ih (step.mp h')
  | succ n =>
    rw [Nat.succ_add,step,δ.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
    refine Drops.add ?_ (mul (step.mp h) h')
    cases m with
    | zero => rw [show δ y=0 from h',mul_zero];exact Drops.zero ..
    | succ m =>
      rw [show n+(m+1)=n+1+m by omega]
      exact mul h (step.mp h')
termination_by n+m
decreasing_by all_goals omega

end Drops

theorem Drops.left (h : Drops δ 0 y) (h' : Drops δ n x) : Drops δ n (y*x) := by
  simpa only [zero_add] using h.mul h'

namespace Drops
theorem bracket {n : ℕ} {x : Φ} (h : Drops δ n x)
    (hc : ∀ i : ℕ, bracketD δ (bracketD δ L) (δ^[i] x)=0) :
    Drops δ (n+1) (L x) := by
  have hh : Drops δ n (bracketD δ L x) := by
    have hu (j : ℕ) : δ^[j] (bracketD δ L x) = bracketD δ L (δ^[j] x) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
        exact sub_eq_zero.mp (hc j)
    unfold Drops at *
    rw [hu,h,map_zero]
  rw [step,show δ (L x) = bracketD δ L x + L (δ x) by rw [bracketD_apply,sub_add_cancel]]
  apply hh.add
  cases n with
  | zero => rw [show δ x=0 from h,map_zero];exact Drops.zero ..
  | succ n =>
    apply bracket (step.mp h)
    intro i
    rw [←Function.iterate_succ_apply]
    exact hc _
termination_by n
decreasing_by omega

end Drops
set_option backward.isDefEq.respectTransparency false
def firstNormal (H : MvPolynomial Coord E) :
    Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E) :=
  pderiv 3 H • (pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ - pderiv 1 H • (pderiv (R:=E) (σ:=Coord) 3).restrictScalars ℤ

theorem firstNormal_apply (H P : MvPolynomial Coord E) :
    firstNormal H P=pderiv 3 H*pderiv 1 P-pderiv 1 H*pderiv 3 P := rfl

theorem first_partial (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) : ∃ δ,Partial φ 1 δ ∧
      ∀ P, active P 2 → δ (φ P) = φ (pderiv 1 P) := by
  have ht : Tangent (firstNormal H) (RingHom.ker φ.toRingHom) := by
    rw [ker_span hp]
    apply Tangent.principal
    rw [firstNormal_apply,mul_comm,sub_self]
    exact Ideal.zero_mem _
  obtain ⟨D,hD⟩ := hφ.extend ht
  let z := φ (pderiv 3 H)
  have he (P : MvPolynomial Coord E) :
      (z⁻¹ • D) (φ P)=z⁻¹ * φ (firstNormal H P) := congrArg (z⁻¹ * ·) (hD P)
  refine ⟨z⁻¹ • D,⟨?_,?_,?_⟩,?_⟩
  · intro c
    rw [←φ.commutes,he,firstNormal_apply]
    change z⁻¹*φ (pderiv 3 H*pderiv 1 (C c)-pderiv 1 H*pderiv 3 (C c))=0
    simp
  · rw [axis,he,firstNormal_apply]
    simpa [pderiv_X,z] using inv_mul_cancel₀ hn
  · intro i hi
    obtain ⟨hi,hj⟩ := hi
    rw [axis,he,firstNormal_apply]
    simp [pderiv_X,hi,hj]
  intro P hu
  rw [he,firstNormal_apply,hu.silent (show (2:Coord)<3 by decide),mul_zero,sub_zero,map_mul,←mul_assoc,
    inv_mul_cancel₀ hn,one_mul]


def removeAxis (φ : MvPolynomial Coord E →ₐ[E] Φ) (D₀ δ : Derivation ℤ Φ Φ) :=
  D₀ - axis φ 2 • δ

theorem remove_apply (φ : MvPolynomial Coord E →ₐ[E] Φ) (D₀ δ : Derivation ℤ Φ Φ) (x : Φ) :
    removeAxis φ D₀ δ x = D₀ x - axis φ 2 * δ x := rfl

theorem stablePlanar (D₁ : Derivation ℤ Φ Φ)
    (h₀ : ∀ a : E,D₁ (algebraMap E Φ a) ∈ Plane.base φ 2)
    (h₁ : D₁ (axis φ 0) ∈ Plane.base φ 2) (h₂ : D₁ (axis φ 1) ∈ Plane.base φ 2)
    (hx : x ∈ Plane.base φ 2) : D₁ x ∈ Plane.base φ 2 := by
  refine IntermediateField.adjoin_induction (F:=E) (motive:=fun x _ => D₁ x ∈ Plane.base φ 2)
    ?_ h₀ ?_ ?_ ?_ hx
  · rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> assumption
  · intro a b _ _ ha hb;rw [map_add]; exact add_mem ha hb
  · intro a ha hu;rw [D₁.leibniz_inv,smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem ha) _)) hu
  intro a b ha hb hu hv
  rw [D₁.leibniz,smul_eq_mul,smul_eq_mul]
  exact add_mem (mul_mem ha hv) (mul_mem hb hu)

theorem Partial.keeps (h : Partial φ 1 δ) (hx : x ∈ Plane.base φ 2) : δ x ∈ Plane.base φ 2 :=
  stablePlanar δ (fun a => by rw [h.quiet a];exact zero_mem _)
    (by rw [h.rest 0 ⟨by decide,by decide⟩];exact zero_mem _) (by rw [h.own];exact one_mem _) hx

theorem Flow.removed (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ) (hx : x ∈ Plane.base φ 2) :
    removeAxis φ D₀ δ x ∈ Plane.base φ 2 :=
  stablePlanar _ (fun a => by rw [remove_apply,hf.start,h.quiet a,mul_zero,sub_zero]
                              exact (Plane.base φ 2).algebraMap_mem _)
    (by rw [remove_apply,h.rest 0 ⟨by decide,by decide⟩,hf.next 0 (by decide),mul_zero,sub_zero]
        exact base_axis φ (j:=1) ⟨by decide,by decide⟩)
    (by rw [remove_apply,h.own,hf.next 1 (by decide),mul_one];change axis φ 2 - axis φ 2 ∈ Plane.base φ 2; rw [sub_self];exact zero_mem _) hx

theorem Flow.planar (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ) :
    Quiet (Plane.base φ 2) (bracketD δ (bracketD δ (removeAxis φ D₀ δ))) := by
  have hh : Quiet E (bracketD δ (bracketD δ (removeAxis φ D₀ δ))) := by
    intro a
    have hv : ∀ a : E, δ (algebraMap E Φ a) = 0 := h.quiet
    simp only [bracketD_apply,remove_apply,hv,hf.start,map_zero,mul_zero,sub_zero]
  apply hh.adjoin
  rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
  have h₀ : D₀ (axis φ 0)=axis φ 1 := hf.next _ (by decide)
  have h₁ : D₀ (axis φ 1)=axis φ 2 := hf.next _ (by decide)
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    simp only [bracketD_apply,remove_apply,h.rest 0 ⟨by decide,by decide⟩,h.own,h₀,h₁,Derivation.map_one_eq_zero,map_zero,mul_one,mul_zero,sub_zero,sub_self]

theorem Flow.bound_remove (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ) (hx : x ∈ Plane.base φ 2)
    (hd : Drops δ n x) : Drops δ (n+1) (removeAxis φ D₀ δ x) := by
  apply Drops.bracket hd
  intro i
  have hi : δ^[i] x ∈ Plane.base φ 2 := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply'];exact h.keeps ih
  exact hf.planar h ⟨_,hi⟩

end Aster71.Plane
end
end
end UnitAffineAxes

section UnitAffineCompare
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁ : MvPolynomial Coord E}

variable {D₁ L L' : Derivation ℤ Φ Φ}

variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀ : Φ}

theorem normal_chart (ht : Transcendental (base φ 2) z)
    (hx : x ∉ floorRing φ) (hz : D₀ z=0)
    (hs : x ∈ IntermediateField.adjoin (base φ 2) {z})
    (hg : z ∈ IntermediateField.adjoin (base φ 2) {x}) :
    ∃ Z₁ u v : Φ, Z₁ ∈ base φ 2 ∧ u ∈ base φ 2 ∧ v ∈ base φ 2 ∧ u ≠ 0 ∧
      D₀ Z₁ * (x+u*v)^2 + D₀ u * x - u * D₀ x - u^2 * D₀ v = 0 := by
  let K := base φ 2
  obtain ⟨a,b,c,d,he,hn⟩ := mobius ht hs hg
  have hnz : z ≠ 0 := by
    intro h
    exact ht (by rw [h];exact isAlgebraic_zero)
  have gen : ∃ w A B C' D' : Φ, D₀ w = 0 ∧ w ∉ K ∧ A ∈ K ∧ B ∈ K ∧ C' ∈ K ∧ D' ∈ K ∧ C' ≠ 0 ∧
      x*(C'*w+D') = A*w+B := by
    have hz' : z ∉ K := fun h =>
      ht (show IsAlgebraic K (algebraMap K Φ ⟨z,h⟩) from isIntegral_algebraMap.isAlgebraic)
    change x*((c:Φ)*z+(d:Φ))=(a:Φ)*z+(b:Φ) at he
    change (c:Φ)*z+(d:Φ) ≠ 0 at hn
    by_cases hc : (c:Φ) = 0
    · have hd : (d:Φ) ≠ 0 := by simpa [hc] using hn
      refine ⟨z⁻¹,b,a,d,c,by rw [D₀.leibniz_inv,hz,smul_zero],?_,
        b.property,a.property,d.property,c.property,hd,?_⟩
      · intro hv; exact hz' (by simpa only [inv_inv] using inv_mem hv)
      apply mul_right_cancel₀ hnz
      simp only [mul_assoc,add_mul,inv_mul_cancel₀ hnz,mul_one]
      linear_combination he
    exact ⟨z,a,b,c,d,hz,hz',a.property,b.property,c.property,d.property,hc,he⟩
  obtain ⟨w,A,B,C',D',h₁,h₂,ha,hb,hc,hd,hn,h⟩ := gen
  let Z₁ := -D'/C'
  let Y₁ := -A/C'
  let u := B/C'+Y₁*D'/C'
  have hs : Z₁ ∈ K := div_mem (neg_mem hd) hc
  have ht : Y₁ ∈ K := div_mem (neg_mem ha) hc
  have hi : u ∈ K := by
    unfold u
    exact add_mem (div_mem hb hc) (div_mem (mul_mem ht hd) hc)
  have hm : (w-Z₁)*(x+Y₁) = u := by
    unfold Z₁ u Y₁
    field_simp
    linear_combination C' * h
  have hj : u ≠ 0 := by
    rw [←hm];refine mul_ne_zero (sub_ne_zero.mpr (fun he => h₂ (he.symm ▸ hs))) ?_
    intro h
    exact hx (floor_base (show x ∈ K by rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem ht))
  refine ⟨Z₁,u,Y₁/u,hs,hi,div_mem ht hi,hj,?_⟩
  have hs' : u*(Y₁/u)=Y₁ := by field_simp
  have hv := congrArg D₀ hm
  rw [←hs'] at hm hv
  rw [D₀.leibniz,map_sub,h₁,zero_sub,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul] at hv
  linear_combination -(x+u*(Y₁/u)) * hv + (D₀ x + D₀ u*(Y₁/u)+u*D₀ (Y₁/u)) * hm

theorem disjoint_pair (hp : Banner.principal φ H) (hd : H.degreeOf 3 = 2)
    (hg : G.degreeOf 3 = 1) (hx : x ∈ floorRing φ) (hy : y ∈ floorRing φ)
    (he : x*φ G + y=0) : x=0 ∧ y=0 := by
  suffices hh : x=0 by rw [hh,zero_mul,zero_add] at he;exact ⟨hh,he⟩
  by_contra hn
  obtain ⟨P,Q,hp₀,hq₀,hq,hv⟩ := chart_floor hx
  obtain ⟨U,V,hu₀,hv₀,hv',hy'⟩ := chart_floor hy
  have hp' : P ≠ 0 := fun h => (mul_ne_zero hn hq) (by rw [←hv,h,map_zero])
  have hvn : V ≠ 0 := fun h => hv' (by rw [h,map_zero])
  have hh : H ∣ (P*V)*G+U*Q := by
    refine (hp _).mp ?_
    simp only [map_add,map_mul,hv,hy']
    linear_combination φ V * φ Q * he
  have h₁ := Graph.last_free (mult_active hp₀ (hv₀.weaken (by decide)))
  have h₂ := Graph.last_free (mult_active hu₀ (hq₀.weaken (by decide)))
  have hg' : G≠0 := by intro h;simp [h] at hg
  have h₃ : (P*V*G).degreeOf 3 = 1 := by rw [degreeOf_mul_eq (mul_ne_zero hp' hvn) hg',h₁,hg]
  obtain ⟨R,hR⟩ := hh
  have hr : H*R ≠ 0 := by
    intro hz
    rw [hz] at hR
    have hu := eq_neg_of_add_eq_zero_left hR
    rw [hu,degreeOf_neg,h₂] at h₃
    contradiction
  have h₄ := degreeOf_add_le 3 (P*V*G) (U*Q)
  rw [hR,degreeOf_mul_eq (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr),h₃,h₂,hd] at h₄
  omega

theorem poly_three (ht : Transcendental (base φ 2) (axis φ 2))
    (hx : x ∈ base φ 2) (hy : y ∈ base φ 2) (hz : z ∈ base φ 2)
    (he : x*axis φ 2^2+y*axis φ 2+z=0) : x=0 ∧ y=0 ∧ z=0 := by
  let a : base φ 2 := ⟨x,hx⟩
  let b : base φ 2 := ⟨y,hy⟩
  let c : base φ 2 := ⟨z,hz⟩
  let f := Polynomial.C a * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have h : f=0 := by
    apply transcendental_iff_injective.mp ht
    simp only [f,map_zero,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    exact he
  have h₂ : a=0 := by simpa [f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p : Polynomial (base φ 2) => p.coeff 2) h
  have h₁ : b=0 := by simpa [f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p : Polynomial (base φ 2) => p.coeff 1) h
  have h₀ : c=0 := by simpa [f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using congrArg (fun p : Polynomial (base φ 2) => p.coeff 0) h
  exact ⟨congrArg Subtype.val h₂,congrArg Subtype.val h₁,congrArg Subtype.val h₀⟩

theorem compare_axes [CharP Φ 2130706433]
    (hp : Banner.principal φ H) (hd : H.degreeOf 3 = 2)
    (hg : G.degreeOf 3 = 1) (ht : Transcendental (base φ 2) (axis φ 2))
    (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ)
    (ha : α₀ ∈ base φ 2) (hb : β₀ ∈ base φ 2) (hc : γ₀ ∈ base φ 2)
    (hh : G₁ ∈ base φ 2) (hh' : G₂ ∈ base φ 2)
    (hZ : Z₀ ∈ base φ 2) (hu : u₀ ∈ base φ 2) (hv : v₀ ∈ base φ 2)
    (hn : u₀ ≠ 0) (ha' : α₀ ≠ 0) (hd' : G₁ ≠ 0)
    (h₁ : (φ G)^2 = G₂ + axis φ 2 * G₁)
    (h₂ : φ G = α₀ * D₀ (axis φ 2) + (β₀ + axis φ 2 * γ₀))
    (h₃ : D₀ Z₀ * (φ G+u₀*v₀)^2 + D₀ u₀ * φ G - u₀ * D₀ (φ G) - u₀^2 * D₀ v₀ = 0) :
    let M := removeAxis φ D₀ δ
    δ Z₀ = 0 ∧ 2*G₁*δ u₀=u₀*δ G₁ ∧ u₀^2*δ v₀=M Z₀*G₁ ∧
    2*α₀*(M Z₀*(G₂+u₀^2*v₀^2)-u₀^2*M v₀)=u₀*G₁ := by
  let M := removeAxis φ D₀ δ
  let s := axis φ 2
  let x := φ G
  let p₂ := 2*α₀*(δ Z₀*G₁)
  let p₁ := 2*α₀*(M Z₀*G₁ + δ Z₀*(G₂+u₀^2*v₀^2) - u₀^2*δ v₀)
  let p₀ := 2*α₀*(M Z₀*(G₂+u₀^2*v₀^2) - u₀^2*M v₀)-u₀*G₁
  let t₁ := 2*u₀*v₀*δ Z₀+δ u₀
  let t₀ := 2*u₀*v₀*M Z₀+M u₀
  let q₂ := 2*α₀*G₁*t₁ - u₀*α₀*δ G₁
  let q₁ := 2*α₀*(G₁*t₀+G₂*t₁) - u₀*α₀*(M G₁+δ G₂)+u₀*G₁*γ₀
  let q₀ := 2*α₀*G₂*t₀ - u₀*α₀*M G₂+u₀*G₁*β₀
  have hP : (p₂* s^2+p₁*s+p₀)*x + (q₂*s^2+q₁*s+q₀) = 0 := by
    have hh₁ := congrArg D₀ h₁
    rw [sq,D₀.leibniz,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh₁
    dsimp only [p₂,p₁,p₀,q₂,q₁,q₀,t₁,t₀,x,M,remove_apply,s]
    linear_combination 2*α₀*(φ G)*h₃ + u₀*α₀*hh₁ - u₀*G₁*h₂ -
      2*α₀*(D₀ Z₀*(φ G+2*u₀*v₀)+D₀ u₀)*h₁
  have hs : s ∈ floorRing φ := floor_axis φ (by decide)
  have he : (2:Φ) ∈ base φ 2 := by simpa using (base φ 2).natCast_mem 2
  have hu' : ∀ a ∈ base φ 2, M a ∈ base φ 2 := fun _ h' => hf.removed h h'
  have hv' : ∀ a ∈ base φ 2, δ a ∈ base φ 2 := fun _ h' => h.keeps h'
  have h₀ : p₂ ∈ base φ 2 ∧ p₁ ∈ base φ 2 ∧ p₀ ∈ base φ 2 ∧ q₂ ∈ base φ 2 ∧
      q₁ ∈ base φ 2 ∧ q₀ ∈ base φ 2 := by
    dsimp only [p₂,p₁,p₀,q₂,q₁,q₀,t₀,t₁]
    repeat' first | assumption | apply hu' | apply hv' | apply And.intro | apply add_mem | apply sub_mem | apply mul_mem |
      apply pow_mem
  obtain ⟨hp₂,hp₁,hp₀,hq₂,hq₁,hq₀⟩ := h₀
  have hi {a b c : Φ} (a' : a ∈ base φ 2) (b' : b ∈ base φ 2) (c' : c ∈ base φ 2) :
      a*s^2+b*s+c ∈ floorRing φ :=
    add_mem (add_mem (mul_mem (floor_base a') (pow_mem hs 2)) (mul_mem (floor_base b') hs))
      (floor_base c')
  obtain ⟨hP,hQ⟩ := disjoint_pair hp hd hg (hi hp₂ hp₁ hp₀) (hi hq₂ hq₁ hq₀) hP
  obtain ⟨hA,hB,hC⟩ := poly_three ht hp₂ hp₁ hp₀ hP
  have hD := (poly_three ht hq₂ hq₁ hq₀ hQ).1
  have htwo : (2:Φ)≠0 := by
    simpa only [Nat.cast_ofNat] using (show (↑(2:ℕ):Φ)≠0 by
      rw [Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide)
  have hZ' := (mul_eq_zero.mp ((mul_eq_zero.mp hA).resolve_left (mul_ne_zero htwo ha'))).resolve_right hd'
  refine ⟨hZ',?_,?_,sub_eq_zero.mp hC⟩
  · apply mul_left_cancel₀ ha'
    dsimp only [q₂,t₁] at hD
    rw [hZ'] at hD
    linear_combination hD
  dsimp only [p₁] at hB
  rw [hZ',zero_mul,add_zero] at hB
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left (mul_ne_zero htwo ha'))).symm

end Aster71.Plane
end
end
end UnitAffineCompare

section UnitAffineLinear
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁ : MvPolynomial Coord E}

variable {D₁ L L' : Derivation ℤ Φ Φ}

variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀ : Φ}

theorem short_root (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ)
    (hZ : Z₀ ∈ base φ 2) (hv : v₀ ∈ base φ 2)
    (hn : u₀ ≠ 0) (hd' : G₁ ≠ 0)
    (ha : δ α₀=0) (hg₁ : Drops δ 4 G₁) (hg₂ : Drops δ 6 G₂)
    (h₁ : δ Z₀ = 0) (h₂ : 2*G₁*δ u₀=u₀*δ G₁)
    (h₃ : u₀^2*δ v₀=removeAxis φ D₀ δ Z₀*G₁)
    (h₄ : 2*α₀*(removeAxis φ D₀ δ Z₀*(G₂+u₀^2*v₀^2)-u₀^2*removeAxis φ D₀ δ v₀)=u₀*G₁) :
    Drops δ 9 (u₀ * G₁) := by
  let M := removeAxis φ D₀ δ
  have he : δ (u₀^2/G₁)=0 := by
    rw [δ.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,sq u₀,δ.leibniz,smul_eq_mul]
    suffices h : G₁ * (u₀ * δ u₀ + u₀ * δ u₀) - u₀ * u₀ * δ G₁=0 by rw [h,mul_zero]
    linear_combination u₀ * h₂
  have hi : Drops δ 4 (u₀^2) := by
    have hh := Drops.left (show Drops δ 0 (u₀^2/G₁) from he) hg₁
    rwa [div_mul_cancel₀ _ hd'] at hh
  have hz : Drops δ 1 (M Z₀) := hf.bound_remove h hZ (n:=0) h₁
  have ht : Drops δ 2 v₀ := by
    rw [Drops.step]
    have hb : Drops δ 0 (u₀^2/G₁)⁻¹ := by
      change δ ((u₀^2/G₁)⁻¹)=0
      rw [δ.leibniz_inv,he,smul_zero]
    have he' : (u₀^2/G₁)⁻¹ * M Z₀ = δ v₀ := by
      rw [inv_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 hn),mul_comm G₁,←h₃,mul_comm]
    rw [←he']; exact hb.left hz
  have hu : Drops δ 3 (M v₀) := hf.bound_remove h hv ht
  have hr : Drops δ 0 (2*α₀) := by
    change δ (2*α₀)=0
    rw [δ.leibniz,ha,smul_zero,show (2:Φ)=1+1 by norm_num,map_add];simp
  rw [←h₄]
  have hx : Drops δ 8 (G₂+u₀^2*v₀^2) := (hg₂.up (by decide)).add (hi.mul (show Drops δ 4 (v₀^2) by rw [sq];exact ht.mul ht))
  exact hr.left ((hz.mul hx).sub ((hi.mul hu).up (by decide)))

def Evaluates (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ) :=
  ∀ R, active R 2 → δ (φ R) = φ (pderiv 1 R)

theorem low_partial (hp : active P 2) (ι : Coord) : active (pderiv ι P) 2 := by
  intro i hi
  apply hp i
  exact mem_vars_iff_degreeOf_ne_zero.mpr fun he =>
    (mem_vars_iff_degreeOf_ne_zero.mp hi)
      (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ι i P).trans_eq he))

theorem vanish_rate (h : Evaluates φ δ) (hp : active P 2) (hd : P.degreeOf 1 ≤ n) :
    Drops δ n (φ P) := by
  induction n generalizing P with
  | zero =>
    change δ (φ P)=0
    rw [h _ hp,pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero hd),map_zero]
  | succ n ih =>
    rw [Drops.step,h _ hp]
    exact ih (low_partial hp 1) ((degreeOf_pderiv_le_sub_one ..).trans (by omega))

def oddSteps : ℕ → ℤ
  | 0 => 1
  | n+1 => (3-2*n)*oddSteps n

theorem square_rate (h : Evaluates φ δ) (hp : active P 2)
    (hy : 2*φ P *δ y=3*δ (φ P)*y) (n : ℕ) :
    ∃ R : MvPolynomial Coord E, active R 2 ∧
      (2*φ P)^n * δ^[n] y = φ R * y ∧
      P ∣ R - C (oddSteps n : E)*(pderiv 1 P)^n := by
  induction n with
  | zero => exact ⟨1,kept_iff.mp WeightCap.one,by simp,by simp [oddSteps]⟩
  | succ n ih =>
    obtain ⟨R,hr,he,hdiv⟩ := ih
    let B := C (3-2*(n:E)) * pderiv 1 P
    refine ⟨B*R+C 2*P*pderiv 1 R,?_,?_,?_⟩
    · have hB : active B 2 := mult_active (kept_iff.mp (WeightCap.const _)) (low_partial hp 1)
      exact kept_iff.mp ((kept_iff.mpr (mult_active hB hr)).add (kept_iff.mpr
        (mult_active (mult_active (kept_iff.mp (WeightCap.const _)) hp) (low_partial hr 1))))
    · have h₀ : (2*φ P)*δ ((2*φ P)^n) = n*(2*φ P)^n*(2*δ (φ P)) := by
        cases n with
        | zero => simp
        | succ k =>
          rw [δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,δ.leibniz,smul_eq_mul,smul_eq_mul]
          simp only [show δ 2=0 by rw [show (2:Φ)=1+1 by norm_num,map_add];simp, mul_zero,add_zero]
          rw [pow_succ];ring
      have hh := congrArg δ he
      rw [δ.leibniz,δ.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,h _ hr] at hh
      rw [Function.iterate_succ_apply',pow_succ,map_add,map_mul φ B R,
        show φ B=(3-2*(n:Φ))*δ (φ P) by
          unfold B
          rw [map_mul,h _ hp,← algebraMap_eq,φ.commutes];simp [map_ofNat]]
      rw [map_mul φ (C 2*P),map_mul φ (C 2),show φ (C 2)=2 by rw [← algebraMap_eq,φ.commutes];simp [map_ofNat]]
      linear_combination 2*φ P * hh - δ^[n] y * h₀ - n*(2*δ (φ P)) * he + φ R * hy
    · have he' : B * R + C 2 * P * pderiv 1 R - C (oddSteps (n+1) : E) * (pderiv 1 P)^(n+1) =
          B*(R-C (oddSteps n : E) * (pderiv 1 P)^n)+C 2 * P * pderiv 1 R := by
        unfold B
        rw [oddSteps,Int.cast_mul,map_mul,pow_succ]
        push_cast
        ring
      rw [he']
      exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)

theorem power_constraint [CharP E 2130706433]
    (hp : Banner.principal φ H) (hH : φ (pderiv 3 H) ≠ 0) (h : Evaluates φ δ)
    (hu : active P 2) (hy : 2*φ P *δ y=3*δ (φ P)*y) (hn : y ≠ 0) (hd : Drops δ 9 y) :
    P ∣ (pderiv 1 P)^10 := by
  obtain ⟨R,hr,he,hdiv⟩ := square_rate h hu hy 10
  have hh : φ R=0 := by
    have hz : δ^[10] y=0 := hd
    rw [hz,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hn
  have hc : (oddSteps 10 : E) ≠ 0 := by
    rw [show oddSteps 10 = (6081075:ℕ) by decide,Int.cast_natCast,Ne,CharP.cast_eq_zero_iff E 2130706433]
    decide
  have hi : IsUnit (C (oddSteps 10 : E) : MvPolynomial Coord E) := (isUnit_iff_ne_zero.mpr hc).map C
  have he' : R=0 := by by_contra hf;exact low_ne hp hH hr hf hh
  rw [he',zero_sub,dvd_neg] at hdiv
  exact hi.dvd_mul_left.mp hdiv

theorem Flow.linear_restriction [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pderiv 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hall : z ∈ IntermediateField.adjoin (base φ 2) {φ G})
    (ha : active A₀ 0) (hb : β₀ ∈ base φ 2) (hc : γ₀ ∈ base φ 2)
    (hh : active P 1) (hh' : active Q 1)
    (ha' : φ A₀ ≠ 0) (hd' : φ P ≠ 0)
    (hl : P.degreeOf 1 ≤ 4) (hq : Q.degreeOf 1 ≤ 6)
    (h₁ : (φ G)^2 = φ Q + axis φ 2 * φ P)
    (h₂ : φ G = φ A₀ * D₀ (axis φ 2) + (β₀ + axis φ 2 * γ₀)) :
    P ∣ (pderiv 1 P)^10 := by
  obtain ⟨δ,h,hδ⟩ := first_partial hp hφ hH
  obtain ⟨Z₀,u₀,v₀,hZ,hu,hv,hn,he⟩ := normal_chart ht (quadratic_out hp hd hg) hz
    (hf.generated hφ hz hs (φ G)) hall
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hH) 2
  obtain ⟨h₀,h₁',h₂',h₃'⟩ := compare_axes hp hd hg hx hf h (short_base φ (ha.weaken (by decide)))
    hb hc (short_base φ hh) (short_base φ hh') hZ hu hv hn ha' hd' h₁ h₂ he
  have hA : δ (φ A₀)=0 := by
    rw [hδ _ (ha.weaken (by decide)),ha.silent (by decide),map_zero]
  have h₄ := short_root hf h hZ hv hn hd' hA
    (vanish_rate hδ (hh.weaken (by decide)) hl) (vanish_rate hδ (hh'.weaken (by decide)) hq)
    h₀ h₁' h₂' h₃'
  apply power_constraint hp hH hδ (hh.weaken (by decide)) _ (mul_ne_zero hn hd') h₄
  rw [δ.leibniz,smul_eq_mul,smul_eq_mul]
  linear_combination φ P * h₁'

end Aster71.Plane
end
end
end UnitAffineLinear

section UnitAffineQuotients
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁ : MvPolynomial Coord E}

variable {D₁ L L' : Derivation ℤ Φ Φ}

variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀ : Φ}

set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv

variable {R : MvPolynomial Coord E}

theorem Flow.linear_case [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 0) (ha' : φ A₀ ≠ 0)
    (hb : active B₁ 2) (hb' : B₁.weightedTotalDegree Fin.val ≤ 3)
    (hΔ : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 6)
    (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁)
    (hdeg : Δ.degreeOf 2 = 1) :
    pd 2 Δ ∣ (pd 1 (pd 2 Δ))^10 := by
  obtain ⟨hl,hm,he⟩ := short_decompose hΔ hdeg.le
  let F := pd 2 Δ
  let U := Δ-SS*F
  have hn : φ F ≠ 0 := low_ne hp hH (hl.weaken (by decide)) (partial_drop (by omega) (by omega))
  have hs₀ : (φ G)^2 = φ U + axis φ 2 * φ F := by
    rw [h₁];exact (congrArg φ he).trans (by rw [map_add,map_mul];rfl)
  let L := IntermediateField.adjoin (base φ 2) ({φ G} : Set Φ)
  have hg₀ : φ G ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hs' : axis φ 2 ∈ L := by
    have hh : axis φ 2 = ((φ G)^2-φ U)/φ F := (eq_div_iff hn).mpr (by rw [hs₀];ring)
    have hh₁ : φ U ∈ L := L.algebraMap_mem ⟨_,short_base φ hm⟩
    have hh₂ : φ F ∈ L := L.algebraMap_mem ⟨_,short_base φ hl⟩
    rw [hh]
    exact div_mem (sub_mem (pow_mem hg₀ 2) hh₁) hh₂
  have hv : floorRing φ ≤ L.toSubalgebra := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs')
  have ht' : axis φ 3 ∈ L := by
    have he : axis φ 3 = (φ G-φ B₁)/φ A₀ := by
      rw [eq_div_iff ha',h₂,map_add,map_mul,add_sub_cancel_right,mul_comm];rfl
    rw [he];exact div_mem (sub_mem hg₀ (hv (floor_active φ hb)))
      (hv (floor_active φ (ha.weaken (by decide))))
  have hB := val_bound B₁
  obtain ⟨h₃,h₄,h₅⟩ := short_decompose hb (by omega)
  have hv' : φ G = φ A₀*D₀ (axis φ 2) + (φ (B₁-SS*pd 2 B₁)+axis φ 2 * φ (pd 2 B₁)) := by
    rw [show D₀ (axis φ 2) = φ TT from hf.next 2 (by decide),h₂,map_add,map_mul,map_sub,map_mul];unfold axis;ring
  have hx : WeightCap Fin.val 6 Δ := Finset.sup_le_iff.mp hw
  have hx₀ : WeightCap Fin.val 4 F := hx.pd 2
  have hx₁ : WeightCap Fin.val 6 U := hx.sub ((WeightCap.var 2).mul hx₀)
  have ht₀ : F.degreeOf 1 ≤ 4 := by simpa using (val_axis F 1).trans (show F.weightedTotalDegree Fin.val ≤ 4 from Finset.sup_le_iff.mpr hx₀)
  have ht₁ : U.degreeOf 1 ≤ 6 := by simpa using (val_axis U 1).trans (show U.weightedTotalDegree Fin.val ≤ 6 from Finset.sup_le_iff.mpr hx₁)
  exact hf.linear_restriction hp hφ hH hd hg hz ht hs (full_field hφ hs' ht' z) ha
    (short_base φ h₄) (short_base φ h₃) hl hm ha' hn ht₀ ht₁ hs₀ hv'

theorem low_two (h : active P 1) : P.degreeOf 2 = 0 := by
  by_contra hn
  have hh := h 2 (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  contradiction

theorem Flow.slope_price [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 0) (ha' : φ A₀ ≠ 0)
    (hb : active B₁ 2) (hb' : B₁.weightedTotalDegree Fin.val ≤ 3)
    (hΔ : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 6)
    (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁)
    (hΔ' : Δ=P*Q) (hn : Δ ≠ 0)
    (hh : P.degreeOf 2 < Q.degreeOf 2) (hsq : Squarefree P) :
    P.weightedTotalDegree Fin.val ≤ 2 := by
  have hdg : Δ.degreeOf 2 = P.degreeOf 2 + Q.degreeOf 2 := by
    rw [hΔ'] at hn ⊢
    exact degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  by_cases hu : 2 ≤ Δ.degreeOf 2
  · rw [hΔ'] at hn hu hw
    exact (affine_small hn hh hu hw).1
  have he : Δ.degreeOf 2=1 := by omega
  have hD := hf.linear_case hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he
  have h₀ : active P 1 := low_shorten
    (low_factor (by rwa [←hΔ']) (by rwa [←hΔ'] : P*Q ≠ 0)).1 (by omega)
  have he' : pd 2 Δ = P * pd 2 Q := by
    rw [hΔ',pderiv_mul,h₀.silent (show (1:Coord)<2 by decide),zero_mul,zero_add]
  have hx : pd 2 Δ ≠ 0 := partial_drop (by omega) (by omega)
  have hy : (pd 2 Δ).degreeOf 1 ≤ 4 := by
    have hh₀ : WeightCap Fin.val 6 Δ := Finset.sup_le_iff.mp hw
    have hh₁ : WeightCap Fin.val 4 (pd 2 Δ) := hh₀.pd 2
    simpa using (val_axis (pd 2 Δ) 1).trans
      (show (pd 2 Δ).weightedTotalDegree Fin.val ≤ 4 from Finset.sup_le_iff.mpr hh₁)
  rw [he'] at hD hx hy
  exact (affine_weight h₀).trans (short_factor hsq hx hy hD)

def transportD (d : Derivation ℤ E E) (A B : MvPolynomial Coord E) :
    Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E) :=
  A • pathD d - B • (pd 2).restrictScalars ℤ

theorem transportD_apply (d : Derivation ℤ E E) (A B F : MvPolynomial Coord E) :
    transportD d A B F = A*pathD d F - B*pd 2 F := rfl

theorem Flow.clear_transport (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hH : φ (pd 3 H) ≠ 0) (hf : Flow φ d₀ D₀) (hz : D₀ z=0)
    (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 0) (hb : active B₁ 2) (hΔ : active Δ 2)
    (hg : φ G ≠ 0) (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁) :
    ∃ Q : MvPolynomial Coord E, active Q 1 ∧ Q ≠ 0 ∧ Δ ∣ (A₀*pathD d₀ Δ-B₁*pd 2 Δ)^2 * Q := by
  have hw : active (A₀*pathD d₀ Δ - B₁*pd 2 Δ) 2 := kept_iff.mp
    ((kept_iff.mpr (mult_active (ha.weaken (by decide)) hΔ.shifted)).sub
      (kept_iff.mpr (mult_active hb (active_pd hΔ))))
  have hb' : active (A₀+A₀) 2 :=
    kept_iff.mp ((kept_iff.mpr (ha.weaken (by decide))).add (kept_iff.mpr (ha.weaken (by decide))))
  have hc' : active (-(pd 2 Δ)) 2 :=
    kept_iff.mp ((kept_iff.mpr (active_pd hΔ)).neg)
  apply hf.clear_square hp hφ hH hz ht hs hg hΔ hw (floor_active φ hb') (floor_active φ hc') h₁
  have hv := congrArg D₀ h₁
  rw [sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at hv
  rw [map_sub,map_mul,map_mul,map_add,map_neg]
  have hg' := congrArg φ h₂
  rw [map_add,map_mul] at hg'
  linear_combination -φ A₀ * hv + φ (pd 2 Δ) * hg'

theorem Flow.quotients [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1) (hg' : φ G ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 0) (ha' : φ A₀ ≠ 0)
    (hb : active B₁ 2) (hb' : B₁.weightedTotalDegree Fin.val ≤ 3)
    (hΔ : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 6)
    (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁)
    (h₃ : Δ=B₁^2-A₀*C₁) :
    ∃ R P Q U V : MvPolynomial Coord E, R ∣ A₀ ∧ Δ=P*(R*Q) ∧
      0<Q.degreeOf 2 ∧ P.weightedTotalDegree Fin.val ≤ 2 ∧
      U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ ∧ Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁ := by
  obtain ⟨W,hW,hnW,hsq⟩ := hf.clear_transport hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
  have h₀ : A₀ ≠ 0 := fun h => ha' (by rw [h,map_zero])
  have hn : Δ ≠ 0 := fun h => pow_ne_zero 2 hg' (h₁.trans (by rw [h,map_zero]))
  obtain ⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩ :=
    common_sheet (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=pathD d₀ Δ) h₀
      (by rwa [←h₃]) (by rwa [←h₃])
  rw [←h₃] at he
  have htop : P.degreeOf 2 < (R*Q).degreeOf 2 := hf.half hp hφ hH hz ht hs hg'
    (by rwa [he]) hW hnW (h₁.trans (congrArg φ he.symm)) (quadratic_out hp hd hg) hdiv
  have hn' : P*(R*Q) ≠ 0 := he.symm ▸ hn
  have hrq := right_ne_zero_of_mul hn'
  have hu' : U*(R*Q) = transportD d₀ A₀ B₁ (P*(R*Q)) := by rw [he,transportD_apply,hu]
  have hs' := radical_velocity (left_ne_zero_of_mul hn') hrq hrel hu'
  have hw' := hf.slope_price hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he.symm hn htop hs'
  refine ⟨R,P,Q,U,V,hr,he.symm,?_,hw',hu,hv⟩
  have hz' : R.degreeOf 2=0 := by
    obtain ⟨T,hT⟩ := hr
    have hh := low_two (ha.weaken (by decide))
    rw [hT] at hh h₀
    rw [degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
    omega
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop
  omega

end Aster71.Plane
end
end
end UnitAffineQuotients

section UnitAffineRapid
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁ : MvPolynomial Coord E}

variable {D₁ L L' : Derivation ℤ Φ Φ}

variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀ : Φ}

set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv

variable {R : MvPolynomial Coord E}

variable {U₂ V₂ J₂ : MvPolynomial Coord E}

def headRise (d : Derivation ℤ E E) (A B : MvPolynomial Coord E) :=
  pathD d A * TT + (pathD d B + TT * pd 2 B)

def numerator (d : Derivation ℤ E E) (A B R P U V : MvPolynomial Coord E) :=
  R*U*TT + V - 2*(P*R)*headRise d A B

theorem numerator_formula (he : Δ=P*(R*Q))
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁) :
    Q*numerator d₀ A₀ B₁ R P U₂ V₂ =
      pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁) - 2*Δ*headRise d₀ A₀ B₁ := by
  unfold numerator
  linear_combination TT*hu + hv + 2*headRise d₀ A₀ B₁*he

theorem Flow.velocity (hf : Flow φ d₀ D₀)
    (ha : active A₀ 0) (hA : φ A₀ ≠ 0) (hb : active B₁ 2) (hΔ : active Δ 2)
    (h₁ : φ G ^ 2 = φ Δ) (h₂ : G=A₀*TT+B₁)
    (hg : φ G ≠ 0) (h₃ : Δ=B₁^2-A₀*C₁)
    (he : Δ=P*(R*Q))
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁) :
    φ (numerator d₀ A₀ B₁ R P U₂ V₂) = φ (2*A₀*(P*R))*D₀ (φ TT) := by
  have hn : φ Δ ≠ 0 := h₁ ▸ pow_ne_zero 2 hg
  have hnQ : φ Q ≠ 0 := fun h => hn (by rw [he,map_mul,map_mul,h,mul_zero,mul_zero])
  have hr : φ (headRise d₀ A₀ B₁) = D₀ (φ G) - φ A₀*D₀ (φ TT) := by
    rw [h₂,map_add,map_mul,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
      hf.short_chain (ha.weaken (by decide)),hf.short_chain hb,ha.silent (show (0:Coord)<2 by decide)]
    simp only [headRise,map_add,map_mul,map_zero]
    ring
  have h₅ := congrArg D₀ h₁
  rw [sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at h₅
  apply mul_left_cancel₀ hnQ
  rw [←map_mul,numerator_formula he hu hv,←h₂,map_sub,map_sub,map_mul,map_mul,
    map_mul,map_mul,hr]
  have h₆ : Q*(2*A₀*(P*R))=2*A₀*Δ := by rw [he];ring
  rw [←mul_assoc (φ Q),←map_mul φ Q,h₆,map_mul,map_mul]
  have h₂' := congrArg φ h₂
  rw [map_add,map_mul] at h₂'
  have h₃' := congrArg φ h₃
  rw [map_sub,map_pow,map_mul] at h₃'
  have h₇ : φ (B₁*TT+C₁) = -φ G*φ TT := by
    apply mul_left_cancel₀ hA
    rw [map_add,map_mul]
    linear_combination h₁ + h₃' - (φ G+φ B₁)*h₂'
  rw [h₇,show φ 2 = 2 by rw [map_ofNat]]
  linear_combination -φ G * h₅ + 2*D₀ (φ G)*h₁

def swift (d : Derivation ℤ E E) (R S : MvPolynomial Coord E) : Motion E Coord where
  D := R
  R := dr d 1 (after 3) R
  v := fun i => if i=3 then S else R * after 3 i
  value := 0

theorem swift_small (d : Derivation ℤ E E) (hD : WeightCap w₁ a R)
    (hV : WeightCap w₁ (w₁ 3 + s) V₂) (h : a+t ≤ s)
    (hc : w₁ 0 ≤ s)
    (hw : ∀ i, WeightCap w₁ (w₁ i+t) (after 3 i : MvPolynomial Coord E)) :
    (swift d R V₂).Small w₁ s := by
  refine ⟨hD.mono (by omega),(dr_cap d 1 (after 3)
    (WeightCap.one.mono (Nat.zero_le _)) hw hD).mono h,?_,hc⟩
  intro i
  simp only [swift]
  split
  · subst i;exact hV
  exact (hD.mul (hw i)).mono (by omega)

theorem weight_cancel (hq : Q ≠ 0) (hh : WeightCap w₁ (Q.weightedTotalDegree w₁+n) (Q*P)) :
    WeightCap w₁ n P := by
  by_cases hp : P=0
  · rw [hp]; exact WeightCap.zero
  have he : (Q*P).weightedTotalDegree w₁ ≤ Q.weightedTotalDegree w₁+n :=
    Finset.sup_le_iff.mpr hh
  rw [weightedTotalDegree_mul _ _ _ hq hp] at he
  exact Finset.sup_le_iff.mp (Nat.le_of_add_le_add_left he : P.weightedTotalDegree w₁ ≤ n)

theorem fast_size
    (he : Δ=P*(R*Q)) (hn : Δ ≠ 0)
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
    (ha : WeightCap w₁ (b-2*w₁ 3) A₀) (hb : WeightCap w₁ (b-w₁ 3) B₁)
    (hc : WeightCap w₁ b C₁)
    (hpr : WeightCap w₁ a (P*R)) (h₀ : 2*w₁ 3≤b) (h₁ : w₁ 2 + t = w₁ 3)
    (h₂ : a+(b-2*w₁ 3)+t ≤ s) (h₃ : w₁ 0 ≤ s)
    (h₄ : w₁ 2 ≤ Δ.weightedTotalDegree w₁)
    (hw : ∀ i,WeightCap w₁ (w₁ i+t) (after 3 i : MvPolynomial Coord E)) :
    (swift d₀ (2*A₀*(P*R)) (numerator d₀ A₀ B₁ R P U₂ V₂)).Small w₁ s := by
  let k := Δ.weightedTotalDegree w₁
  have hD : WeightCap w₁ k Δ := Finset.sup_le_iff.mp le_rfl
  have next (i : Coord) : WeightCap w₁ (w₁ i+t) (after 2 i : MvPolynomial Coord E) := by
    by_cases h : i<2
    · simpa only [after,dite_eq_left h,dite_eq_left (show i<3 by omega)] using hw i
    simp only [after,dite_eq_right h]; exact WeightCap.zero
  have hS {n} {F : MvPolynomial Coord E} (h : WeightCap w₁ n F) :
      WeightCap w₁ (n+t) (pathD d₀ F) := dr_cap d₀ _ _ (WeightCap.one.mono (Nat.zero_le _)) next h
  have htwo : WeightCap w₁ 0 (2 : MvPolynomial Coord E) := by
    simpa only [map_ofNat] using WeightCap.const (w:=w₁) (2:E)
  have he' : Δ=P*R*Q := by rw [he,mul_assoc]
  have hm : P*R*Q ≠ 0 := he' ▸ hn
  have hq := right_ne_zero_of_mul hm
  have hk : k ≤ Q.weightedTotalDegree w₁+a := by
    unfold k
    rw [he',weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hm) hq,add_comm]
    exact Nat.add_le_add_left (show (P*R).weightedTotalDegree w₁ ≤ a from Finset.sup_le_iff.mpr hpr) _
  have hx : WeightCap w₁ (w₁ 3) TT := WeightCap.var 3
  have hkg : w₁ 2 ≤ k := h₄
  have hr : WeightCap w₁ (b-w₁ 2) (headRise d₀ A₀ B₁) :=
    (((hS ha).mul hx).mono (by omega)).add (((hS hb).mono (by omega)).add
      ((hx.mul (hb.pd 2)).mono (by omega)))
  refine swift_small d₀ (((htwo.mul ha).mul hpr).mono (show 0+(b-2*w₁ 3)+a≤a+(b-2*w₁ 3) by omega))
    (weight_cancel hq ?_) h₂ h₃ hw
  rw [numerator_formula he hu hv]
  exact ((((hS hD).mul (((ha.mul hx).mono (by omega)).add hb)).mono (by omega)).sub
    (((hD.pd 2).mul (((hb.mul hx).mono (by omega)).add hc)).mono (by omega))).sub
      (((htwo.mul hD).mul hr).mono (by omega))

structure Rapid (d : Derivation ℤ E E) (H : MvPolynomial Coord E) (b : ℕ)
    (R V : MvPolynomial Coord E) : Prop where
  lower : active R 2
  first : (swift d R V).Small (fun _ => 1) (3*b-5)
  second : (swift d R V).Small Fin.val 3
  regular : ∀ x : Coord → E, eval x H=0 → eval x (pd 3 H)≠0 → eval x (pd 3 (pd 3 H))≠0 → eval x R≠0
  contact : H ∣ pd 3 H * V + R * dr d 1 (after 3) H

theorem end_formula (d : Derivation ℤ E E) (P : MvPolynomial Coord E) :
    dr d 1 (after 3) P = pathD d P + TT*pd 2 P := by
  simp only [pathD,dr_apply,next_after (i:=2) (a:=3) (by decide)]
  simp [add_mul,Finset.sum_add_distrib,ite_mul]
  <;> ring

theorem rapid_contact (hp : Banner.principal φ H) (hH : φ (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hv : φ V₂ = φ R * D₀ (φ TT)) :
    H ∣ pd 3 H * V₂ + R * dr d₀ 1 (after 3) H := by
  apply (hp _).mp
  have he : φ H=0 := (hp _).mpr dvd_rfl
  have hh := hf.chain H
  rw [he,map_zero] at hh
  rw [map_add,map_mul,map_mul,hv,end_formula,map_add,map_mul]
  linear_combination -φ R * hh

theorem rapid_nonzero [CharP E 2130706433]
    (he : Δ=P*(R*Q)) (h : Δ=(pd 3 H)^2 - pd 3 (pd 3 H)*(H+H))
    (x : Coord → E) (h₁ : eval x H=0) (h₂ : eval x (pd 3 H)≠0)
    (h₃ : eval x (pd 3 (pd 3 H))≠0) :
    eval x (2*pd 3 (pd 3 H)*(P*R))≠0 := by
  have hv := congrArg (eval x) (h.symm.trans he)
  rw [map_sub,map_pow,map_mul,map_add,h₁,add_zero,mul_zero,sub_zero,
    ←mul_assoc P,map_mul] at hv
  have hn := left_ne_zero_of_mul (show eval x (P*R)*eval x Q ≠ 0 from hv ▸ pow_ne_zero 2 h₂)
  have htwo : (2:E)≠0 := by
    simpa only [Nat.cast_ofNat] using (show (↑(2:ℕ):E)≠0 by
      rw [Ne,CharP.cast_eq_zero_iff E 2130706433];decide)
  rw [map_mul,map_mul,map_ofNat];exact mul_ne_zero (mul_ne_zero htwo h₃) hn

theorem weighed_singleton (P : MvPolynomial Coord E) :
    P.weightedTotalDegree (fun _ => 1) = P.totalDegree := by
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr (WeightCap.of_total le_rfl)
  exact total_of_cap (Finset.sup_le_iff.mp le_rfl)

theorem Flow.rapid [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hw : WeightCap Fin.val 6 H) (hb : H.totalDegree ≤ b) (hbl : 8 ≤ b) (hbh : b ≤ 17) :
    ∃ R V, Rapid d₀ H b R V := by
  let G := pd 3 H
  let A := pd 3 G
  let B := middle H
  let C₀ := rootPart H
  let Δ := B^2-A*C₀
  have he : Δ=G^2-A*(H+H) := by
    unfold Δ B A G C₀ rootPart middle
    ring
  have hh : φ H=0 := (hp _).mpr dvd_rfl
  have he' : φ G^2=φ Δ := by rw [he,map_sub,map_pow,map_mul,map_add,hh];ring
  have hg : G.degreeOf 3 = 1 := by
    have hl := degree_if_partial ha₀
    have hu := degreeOf_pderiv_le_sub_one 3 H
    unfold G;omega
  have hh' : G=A*TT+B := by unfold B A G middle;ring
  obtain ⟨hA,hB,hC⟩ := quad_active hw (hb.trans (by omega))
  have hAn : φ A≠0 := low_ne hp hH (hA.weaken (by decide)) ha₀
  have hΔ : active Δ 2 := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
      (kept_iff.mpr (mult_active (hA.weaken (by decide)) hC)))
  have hn : Δ≠0 := fun h => pow_ne_zero 2 hH (he'.trans (by rw [h,map_zero]))
  obtain ⟨ha,hb',hc⟩ := quad_ranges hw (by decide)
  have hc' : WeightCap Fin.val 6 Δ := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact (hb'.mul hb').sub (ha.mul hc)
  obtain ⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hu,hv⟩ := hf.quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
    (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
  let L := 2*A*(P*R)
  let F := numerator d₀ A B R P U V
  have hΔ₀ : Δ=P*R*Q := by rw [hf₁,mul_assoc]
  have hn' : P*R*Q≠0 := hΔ₀ ▸ hn
  have hn₁ := left_ne_zero_of_mul hn'
  have hn₂ := right_ne_zero_of_mul hn'
  have hl : active (P*R) 2 := (low_factor (by rwa [←hΔ₀]) hn').1
  have hL : active L 2 := mult_active (mult_active
    (kept_iff.mp (by simpa only [map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
    (hA.weaken (by decide))) hl
  have hdeg : 1 ≤ Δ.degreeOf 2 := by rw [hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
  have hV : φ F=φ L*D₀ (φ TT) := hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
  refine ⟨L,F,hL,?_,?_,rapid_nonzero hf₁ he,rapid_contact hp hH hf hV⟩
  · obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
    have h₀ : Δ.totalDegree ≤ 2*b-2 := by
      apply total_of_cap
      rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
      exact ((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
        ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
    have hpr : (P*R).totalDegree ≤ 2*b-3 := by
      rw [hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
      have hh := degreeOf_le_totalDegree Q 2
      omega
    exact fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total hpr)
      (by change 2*1≤b;omega) (by decide : 1+0=1)
      (by change 2*b-3+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
      (by rw [weighed_singleton]; exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
  have hwr : R.weightedTotalDegree Fin.val=0 := by
    obtain ⟨D,hD⟩ := hr
    have hh := univariate_degree hA
    change A.weightedTotalDegree _ = 0 at hh
    have hnA : A≠0 := ha₀
    change A=R*D at hD
    rw [hD] at hh hnA
    rw [weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
    omega
  have hpr : WeightCap Fin.val 2 (P*R) :=
    (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
      (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
  exact fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
    (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)

end Aster71.Plane
end
end
end UnitAffineRapid

section UnitSevenRapid
set_option autoImplicit false
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁ : MvPolynomial Coord E}

variable {D₁ L L' : Derivation ℤ Φ Φ}

variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀ : Φ}

set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv

variable {R : MvPolynomial Coord E}

variable {U₂ V₂ J₂ : MvPolynomial Coord E}

theorem quad_active7 [CharP E 2130706433] (hw : WeightCap Fin.val 7 H) (hb : H.totalDegree ≤ 17) :
    active (pd 3 (pd 3 H)) 1 ∧ active (middle H) 2 ∧ active (rootPart H) 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := quad_ranges hw (by decide)
  obtain ⟨h₄,h₅,h₆⟩ := quad_ranges (WeightCap.of_total hb) (by decide)
  have ha : active (pd 3 (pd 3 H)) 1 := active_of_cap h₁
  have hb' : active (middle H) 2 := by
    apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₅)) (by decide))
    rw [middle,map_sub,pderiv_mul,ha.silent (show (1:Coord)<3 by decide)]
    simp
  refine ⟨ha,hb',derivative_axis (lt_of_le_of_lt
    ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₆)) (by decide)) ?_⟩
  simp only [rootPart,map_sub,map_add,pderiv_mul,hb'.silent (show (2:Coord)<3 by decide),
    ha.silent (show (1:Coord)<3 by decide),pderiv_X_self]
  unfold middle
  ring


theorem four_disc [CharP E 2130706433] (hw : WeightCap Fin.val 7 H) (hw₀ : Banner.width H=7)
    (hn : H ≠ 0) : 4 ≤ ((middle H)^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2 := by
  obtain ⟨m,hm,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun z => Finsupp.weight Banner.scale z)
  have he' : Banner.tail m=7 := he.symm.trans hw₀
  rw [Banner.tail_eq] at he'
  have h₂ : m 2=2 := by omega
  have h₃ : m 3=1 := by omega
  have hj : Finsupp.single 3 1 ≤ m := Finsupp.single_le_iff.mpr h₃.ge
  obtain ⟨ν,rfl⟩ := exists_add_of_le hj
  rw [add_comm] at hm
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
    (by decide : (3:Coord)≠2),Finsupp.single_eq_of_ne (by decide : (2:Coord)≠3),zero_add,add_zero] at h₂ h₃
  have hν : ν ∈ (pd 3 H).support := by
    rw [MvPolynomial.mem_support_iff,coeff_pderiv]
    refine mul_ne_zero (mem_support_iff.mp hm) ?_
    rw [←Nat.cast_add_one,Ne,CharP.cast_eq_zero_iff E 2130706433]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hh := le_degreeOf_of_mem_support 2 hν
  obtain ⟨hA,hB,hC⟩ := quad_ranges hw (by decide)
  have ha : 2*(pd 3 (pd 3 H)).degreeOf 2≤1 := (val_bound _).trans (Finset.sup_le_iff.mpr hA)
  have hc : 2*(rootPart H).degreeOf 2≤7 := (val_bound _).trans (Finset.sup_le_iff.mpr hC)
  have ha' := degreeOf_mul_le 2 (pd 3 (pd 3 H)) TT
  have ht : (TT).degreeOf 2=0 := degreeOf_X_of_ne (by decide)
  have hG := degreeOf_add_le 2 (middle H) (pd 3 (pd 3 H)*TT)
  rw [show middle H + pd 3 (pd 3 H)*TT = pd 3 H by unfold middle;ring] at hG
  have hb : 2≤(middle H).degreeOf 2 := by omega
  have hbn : middle H ≠ 0 := by intro h;rw [h,degreeOf_zero] at hb;omega
  have hb' : 4≤((middle H)^2).degreeOf 2 := by
    rw [sq,degreeOf_mul_eq hbn hbn];omega
  have hp := degreeOf_mul_le 2 (pd 3 (pd 3 H)) (rootPart H)
  have hu := degreeOf_add_le 2 ((middle H)^2-pd 3 (pd 3 H)*rootPart H)
    (pd 3 (pd 3 H)*rootPart H)
  rw [sub_add_cancel] at hu
  omega

theorem Flow.clear_transport7 (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hH : φ (pd 3 H) ≠ 0) (hf : Flow φ d₀ D₀) (hz : D₀ z=0)
    (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 1) (hb : active B₁ 2) (hΔ : active Δ 2)
    (hg : φ G ≠ 0) (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁) :
    ∃ Q : MvPolynomial Coord E, active Q 1 ∧ Q ≠ 0 ∧ Δ ∣ (A₀*pathD d₀ Δ-B₁*pd 2 Δ)^2 * Q := by
  have hw : active (A₀*pathD d₀ Δ - B₁*pd 2 Δ) 2 := kept_iff.mp
    ((kept_iff.mpr (mult_active (ha.weaken (by decide)) hΔ.shifted)).sub
      (kept_iff.mpr (mult_active hb (active_pd hΔ))))
  have hb' : active (A₀+A₀) 2 :=
    kept_iff.mp ((kept_iff.mpr (ha.weaken (by decide))).add (kept_iff.mpr (ha.weaken (by decide))))
  have hc' : active (-(pd 2 Δ)) 2 :=
    kept_iff.mp ((kept_iff.mpr (active_pd hΔ)).neg)
  apply hf.clear_square hp hφ hH hz ht hs hg hΔ hw (floor_active φ hb') (floor_active φ hc') h₁
  have hv := congrArg D₀ h₁
  rw [sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at hv
  rw [map_sub,map_mul,map_mul,map_add,map_neg]
  have hg' := congrArg φ h₂
  rw [map_add,map_mul] at hg'
  linear_combination -φ A₀ * hv + φ (pd 2 Δ) * hg'

theorem Flow.quotients7 [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1) (hg' : φ G ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (ha : active A₀ 1) (ha' : φ A₀ ≠ 0)
    (hb : active B₁ 2) (hb' : B₁.weightedTotalDegree Fin.val ≤ 4)
    (hΔ : active Δ 2) (hw : Δ.weightedTotalDegree Fin.val ≤ 8) (hfour : 4≤Δ.degreeOf 2)
    (h₁ : (φ G)^2 = φ Δ) (h₂ : G = A₀*TT + B₁)
    (h₃ : Δ=B₁^2-A₀*C₁) :
    ∃ R P Q U V : MvPolynomial Coord E, R ∣ A₀ ∧ Δ=P*(R*Q) ∧
      3≤Q.degreeOf 2 ∧
      U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ ∧ Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁ := by
  obtain ⟨W,hW,hnW,hsq⟩ := hf.clear_transport7 hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
  have h₀ : A₀ ≠ 0 := fun h => ha' (by rw [h,map_zero])
  have hn : Δ ≠ 0 := fun h => pow_ne_zero 2 hg' (h₁.trans (by rw [h,map_zero]))
  obtain ⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩ :=
    common_sheet (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=pathD d₀ Δ) h₀
      (by rwa [←h₃]) (by rwa [←h₃])
  rw [←h₃] at he
  have htop : P.degreeOf 2 < (R*Q).degreeOf 2 := hf.half hp hφ hH hz ht hs hg'
    (by rwa [he]) hW hnW (h₁.trans (congrArg φ he.symm)) (quadratic_out hp hd hg) hdiv
  have hn' : P*(R*Q) ≠ 0 := he.symm ▸ hn
  have hrq := right_ne_zero_of_mul hn'
  refine ⟨R,P,Q,U,V,hr,he.symm,?_,hu,hv⟩
  have hz' : R.degreeOf 2=0 := by
    obtain ⟨T,hT⟩ := hr
    have hh := low_two ha
    rw [hT] at hh h₀
    rw [degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
    omega
  have h₄ : 4 ≤ (P*(R*Q)).degreeOf 2 := he.symm ▸ hfour
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn') hrq] at h₄
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop h₄
  omega

theorem Flow.velocity7 (hf : Flow φ d₀ D₀)
    (ha : active A₀ 1) (hA : φ A₀ ≠ 0) (hb : active B₁ 2) (hΔ : active Δ 2)
    (h₁ : φ G ^ 2 = φ Δ) (h₂ : G=A₀*TT+B₁)
    (hg : φ G ≠ 0) (h₃ : Δ=B₁^2-A₀*C₁)
    (he : Δ=P*(R*Q))
    (hu : U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
    (hv : Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁) :
    φ (numerator d₀ A₀ B₁ R P U₂ V₂) = φ (2*A₀*(P*R))*D₀ (φ TT) := by
  have hn : φ Δ ≠ 0 := h₁ ▸ pow_ne_zero 2 hg
  have hnQ : φ Q ≠ 0 := fun h => hn (by rw [he,map_mul,map_mul,h,mul_zero,mul_zero])
  have hr : φ (headRise d₀ A₀ B₁) = D₀ (φ G) - φ A₀*D₀ (φ TT) := by
    rw [h₂,map_add,map_mul,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
      hf.short_chain (ha.weaken (by decide)),hf.short_chain hb,ha.silent (show (1:Coord)<2 by decide)]
    simp only [headRise,map_add,map_mul,map_zero]
    ring
  have h₅ := congrArg D₀ h₁
  rw [sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at h₅
  apply mul_left_cancel₀ hnQ
  rw [←map_mul,numerator_formula he hu hv,←h₂,map_sub,map_sub,map_mul,map_mul,
    map_mul,map_mul,hr]
  have h₆ : Q*(2*A₀*(P*R))=2*A₀*Δ := by rw [he];ring
  rw [←mul_assoc (φ Q),←map_mul φ Q,h₆,map_mul,map_mul]
  have h₂' := congrArg φ h₂
  rw [map_add,map_mul] at h₂'
  have h₃' := congrArg φ h₃
  rw [map_sub,map_pow,map_mul] at h₃'
  have h₇ : φ (B₁*TT+C₁) = -φ G*φ TT := by
    apply mul_left_cancel₀ hA
    rw [map_add,map_mul]
    linear_combination h₁ + h₃' - (φ G+φ B₁)*h₂'
  rw [h₇,show φ 2 = 2 by rw [map_ofNat]]
  linear_combination -φ G * h₅ + 2*D₀ (φ G)*h₁

structure Rapid7 (d : Derivation ℤ E E) (H : MvPolynomial Coord E) (b : ℕ)
    (R V : MvPolynomial Coord E) : Prop where
  lower : active R 2
  first : (swift d R V).Small (fun _ => 1) (3*b-7)
  second : (swift d R V).Small Fin.val 4
  regular : ∀ x : Coord → E, eval x H=0 → eval x (pd 3 H)≠0 → eval x (pd 3 (pd 3 H))≠0 → eval x R≠0
  contact : H ∣ pd 3 H * V + R * dr d 1 (after 3) H

theorem Flow.rapid7 [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pd 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (ha₀ : pd 3 (pd 3 H) ≠ 0)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hw : WeightCap Fin.val 7 H) (h7 : Banner.width H=7) (hb : H.totalDegree ≤ b) (hbl : 8 ≤ b) (hbh : b ≤ 17) :
    ∃ R V, Rapid7 d₀ H b R V := by
  let G := pd 3 H
  let A := pd 3 G
  let B := middle H
  let C₀ := rootPart H
  let Δ := B^2-A*C₀
  have he : Δ=G^2-A*(H+H) := by
    unfold Δ B A G C₀ rootPart middle
    ring
  have hh : φ H=0 := (hp _).mpr dvd_rfl
  have he' : φ G^2=φ Δ := by rw [he,map_sub,map_pow,map_mul,map_add,hh];ring
  have hg : G.degreeOf 3 = 1 := by
    have hl := degree_if_partial ha₀
    have hu := degreeOf_pderiv_le_sub_one 3 H
    unfold G;omega
  have hh' : G=A*TT+B := by unfold B A G middle;ring
  obtain ⟨hA,hB,hC⟩ := quad_active7 hw (hb.trans (by omega))
  have hAn : φ A≠0 := low_ne hp hH (hA.weaken (by decide)) ha₀
  have hΔ : active Δ 2 := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
      (kept_iff.mpr (mult_active (hA.weaken (by decide)) hC)))
  have hn : Δ≠0 := fun h => pow_ne_zero 2 hH (he'.trans (by rw [h,map_zero]))
  obtain ⟨ha,hb',hc⟩ := quad_ranges hw (by decide)
  have hc' : WeightCap Fin.val 8 Δ := by
    rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact (hb'.mul hb').sub (ha.mul hc)
  obtain ⟨R,P,Q,U,V,hr,hf₁,hdq,hu,hv⟩ := hf.quotients7 hp hφ hH hd hg hH hz ht hs hA hAn hB
    (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc')
    (four_disc hw h7 (by intro h;rw [h,map_zero,map_zero] at ha₀;contradiction)) he' hh' rfl
  let L := 2*A*(P*R)
  let F := numerator d₀ A B R P U V
  have hΔ₀ : Δ=P*R*Q := by rw [hf₁,mul_assoc]
  have hn' : P*R*Q≠0 := hΔ₀ ▸ hn
  have hn₁ := left_ne_zero_of_mul hn'
  have hn₂ := right_ne_zero_of_mul hn'
  have hl : active (P*R) 2 := (low_factor (by rwa [←hΔ₀]) hn').1
  have hL : active L 2 := mult_active (mult_active
    (kept_iff.mp (by simpa only [map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
    (hA.weaken (by decide))) hl
  have hdeg : 1 ≤ Δ.degreeOf 2 := by rw [hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
  have hV : φ F=φ L*D₀ (φ TT) := hf.velocity7 hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
  refine ⟨L,F,hL,?_,?_,rapid_nonzero hf₁ he,rapid_contact hp hH hf hV⟩
  · obtain ⟨ha₁,hb₁,hc₁⟩ := quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
    have h₀ : Δ.totalDegree ≤ 2*b-2 := by
      apply total_of_cap
      rw [show Δ=B*B-A*C₀ by unfold Δ;ring]
      exact ((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
        ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
    have hpr : (P*R).totalDegree ≤ 2*b-5 := by
      rw [hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
      have hh := degreeOf_le_totalDegree Q 2
      omega
    exact fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total hpr)
      (by change 2*1≤b;omega) (by decide : 1+0=1)
      (by change 2*b-5+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
      (by rw [weighed_singleton]; exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
  have hpr : WeightCap Fin.val 2 (P*R) := by
    have h₈ : Δ.weightedTotalDegree Fin.val ≤ 8 := Finset.sup_le_iff.mpr hc'
    rw [hΔ₀,weightedTotalDegree_mul _ _ _ hn₁ hn₂] at h₈
    have := val_bound Q
    exact Finset.sup_le_iff.mp (show (P*R).weightedTotalDegree Fin.val≤2 by omega)
  exact fast_size hf₁ hn hu hv ha hb' hc hpr (by decide) (by decide : (2:Coord).val+1=(3:Coord).val)
    (by decide) (by decide) (by have := val_bound Δ;change 2≤_;omega) (after_index 3)

end Aster71.Plane
end
end
end UnitSevenRapid

section UnitWillowMotion
set_option autoImplicit false
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

/-- A constant parameter forces the velocity of the second jet to be integral
over the polynomial ring in that jet. -/
theorem Flow.integralVelocity (hf : Flow φ d₀ D₀) (hz : D₀ z=0)
    (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z}) :
    IsIntegral (floorRing φ) (axis φ 3) := by
  have int {c : Φ} (hc : c ∈ floorRing φ) : IsIntegral (floorRing φ) c :=
    isIntegral_algebraMap (R:=floorRing φ) (A:=Φ) (x:=⟨c,hc⟩)
  rw [←(show D₀ (axis φ 2) = axis φ 3 from hf.next 2 (by decide))]
  exact RegularMotion.derivative_integral ht hz (fun a => int ((floorRing φ).algebraMap_mem a))
    (fun a => int (hf.polynomial a)) hs (int (floor_axis φ (by decide)))

theorem low_terms {m : ℕ} (hm : 0 < m) (p : Polynomial (floorRing φ)) (n : ℕ) (hn : n≤m) :
    ∃ P Q : MvPolynomial Coord E, P.degreeOf 3 < m ∧ active Q 1 ∧ φ Q ≠ 0 ∧
      φ P = (∑ i ∈ range n, (p.coeff i : Φ) * axis φ 3 ^ i)*φ Q := by
  induction n with
  | zero =>
    refine ⟨0,1,by simpa using hm,?_,by simp,by simp⟩
    exact kept_iff.mp (by simpa using (WeightCap.const (w:=mask (1:Coord)) (1:E)))
  | succ n ih =>
    obtain ⟨P,Q,hp,hq,hq₁,he⟩ := ih (by omega)
    obtain ⟨U,V,hu,hv,hv₁,hf⟩ := chart_floor (φ:=φ) (p.coeff n).property
    refine ⟨P*V+U*Q*MvPolynomial.X 3^n,Q*V,?_,mult_active hq hv,by rw [map_mul];exact mul_ne_zero hq₁ hv₁,?_⟩
    · have h₁ := Graph.last_free (hv.weaken (by decide))
      have h₂ := Graph.last_free (mult_active hu (hq.weaken (by decide)))
      have h₃ := degreeOf_mul_le 3 P V
      have h₄ := degreeOf_mul_le 3 (U*Q) (MvPolynomial.X 3^n)
      rw [degreeOf_X_self_pow] at h₄
      exact lt_of_le_of_lt (degreeOf_add_le ..) (by omega)
    rw [map_add,map_mul,map_mul,map_mul,map_pow,map_mul,he,hf,sum_range_succ]
    unfold axis
    ring

theorem integral_term (h : IsIntegral (floorRing φ) (axis φ 3)) :
    ∃ (m : ℕ) (P Q : MvPolynomial Coord E), P.degreeOf 3 < m ∧ active Q 1 ∧
      Q ≠ 0 ∧ φ (P+Q*MvPolynomial.X 3^m)=0 := by
  obtain ⟨p,hp,he⟩ := h
  change Polynomial.aeval (axis φ 3) p = 0 at he
  rw [Polynomial.aeval_eq_sum_range,sum_range_succ,hp.coeff_natDegree,one_smul] at he
  have hn : 0 < p.natDegree := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at he
    simp at he
  obtain ⟨P,Q,hP,hQ,hQ₁,heq⟩ := low_terms hn p _ le_rfl
  refine ⟨_,P,Q,hP,hQ,fun h => hQ₁ (by rw [h,map_zero]),?_⟩
  simp only [Algebra.smul_def] at he
  rw [map_add,map_mul,map_pow,heq]
  change (∑ i ∈ range p.natDegree, (p.coeff i : Φ) * axis φ 3 ^ i) + axis φ 3 ^ p.natDegree = 0 at he
  change _+φ Q * (axis φ 3)^p.natDegree = 0
  rw [eq_neg_of_add_eq_zero_left he];ring

end Aster71.Plane
end
end
end UnitWillowMotion

section UnitWillowCap
set_option autoImplicit false
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

def willow (v : ℕ) : Coord → ℕ := ![0,0,1,v]

theorem willow_weight (m : Coord →₀ ℕ) (v : ℕ) :
    Finsupp.weight (willow v) m = m 2 + m 3 * v := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_succ,willow]

theorem willow_rank (H : MvPolynomial Coord E) (v : ℕ) :
    H.degreeOf 3 * v ≤ H.weightedTotalDegree (willow v) := by
  by_cases hn : H=0
  · simp [hn]
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun x => x 3)
  have hc : Finsupp.weight (willow v) x ≤ H.weightedTotalDegree (willow v) :=
    Finset.le_sup (f:=fun y => Finsupp.weight (willow v) y) hx
  rw [degreeOf_eq_sup,he]
  rw [willow_weight] at hc
  exact le_trans (Nat.le_add_left _ _) hc

theorem no_willow (hP : P.degreeOf 3 < m) (hQ : active Q 1) (hne : Q≠0)
    (hdiv : H ∣ P+Q*MvPolynomial.X 3^m)
    (x : Coord →₀ ℕ) (hx : x∈H.support) (ht : x 3 = H.degreeOf 3) : x 2 = 0 := by
  let W := P+Q*MvPolynomial.X 3^m
  let v := P.degreeOf 2+1
  have hw : m ≤ W.degreeOf 3 := by
    have h := degreeOf_sub_le 3 W P
    rw [show W-P=Q*MvPolynomial.X 3^m by unfold W;ring,
      degreeOf_mul_eq hne (pow_ne_zero _ (MvPolynomial.X_ne_zero _)),degreeOf_X_self_pow] at h
    omega
  have hn : W≠0 := by intro he;rw [he,degreeOf_zero] at hw;omega
  have htP : WeightCap (willow v) (m*v) P := by
    intro y hy
    rw [willow_weight]
    have h₂ := le_degreeOf_of_mem_support 2 hy
    have h₃ := le_degreeOf_of_mem_support 3 hy
    apply le_trans _ (Nat.mul_le_mul_right v (show y 3+1≤m by omega))
    rw [Nat.add_mul,one_mul]
    have hv : y 2 ≤ v := by unfold v;omega
    omega
  have htQ : WeightCap (willow v) 0 Q := by
    intro y hy
    have h₂ := le_degreeOf_of_mem_support 2 hy
    have h₃ := le_degreeOf_of_mem_support 3 hy
    rw [low_two hQ] at h₂
    rw [Graph.last_free (hQ.weaken (by decide))] at h₃
    rw [willow_weight,Nat.eq_zero_of_le_zero h₂,Nat.eq_zero_of_le_zero h₃,zero_mul,zero_add]
  have hc : W.weightedTotalDegree (willow v) ≤ m*v := by
    refine Finset.sup_le_iff.mpr (htP.add ?_)
    exact (htQ.mul ((WeightCap.var (w:=willow v) 3).pow m)).mono
      (show 0 + m*v ≤ m*v by omega)
  obtain ⟨G,hG⟩ : H ∣ W := hdiv
  rw [hG] at hn hw hc
  have hh := left_ne_zero_of_mul hn
  have hg := right_ne_zero_of_mul hn
  rw [weightedTotalDegree_mul _ _ _ hh hg] at hc
  rw [degreeOf_mul_eq hh hg] at hw
  have hx' : Finsupp.weight (willow v) x ≤ H.weightedTotalDegree (willow v) :=
    Finset.le_sup (f:=fun y => Finsupp.weight (willow v) y) hx
  rw [willow_weight,ht] at hx'
  have hl := willow_rank G v
  have hm := Nat.mul_le_mul_right v hw
  rw [Nat.add_mul] at hm
  omega

theorem poleMultiplicity (hp : Banner.principal φ H) (hn : φ (pderiv 3 H) ≠ 0)
    (hd : Follows φ H d₀ δ)
    (x : Coord →₀ ℕ) (hx : x∈H.support) (ht : x 3=H.degreeOf 3) (hu : 0<x 2) :
    Multiplicity φ δ 2 := by
  obtain ⟨D,hD,hf⟩ := has_flow hd hn
  apply double
  intro z hz htr hs
  obtain ⟨m,P,Q,hP,hQ,hne,he⟩ := integral_term (hD.integralVelocity (hf z hz) htr hs)
  exact hu.ne' (no_willow hP hQ hne ((hp _).mp he) x hx ht)

end Aster71.Plane
end
end
end UnitWillowCap

section UnitWillowSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem selectWillow (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : ∃ ν ∈ H.support, ν 3=H.degreeOf 3 ∧ 0<ν 2) (h₅ : u₁≠5)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : ((Banner.width H+1)/2)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+4) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  obtain ⟨ν,hν,h₃,h₂⟩ := hm
  have hv := Plane.poleMultiplicity hφ hsep hd ν hν h₃ h₂
  rw [radius,if_neg h₅] at hu
  have hw : Banner.width H*n<6*2*(k+1) := by
    have := Nat.mul_le_mul_right n (show Banner.width H ≤ 2*((Banner.width H+1)/2) by omega)
    rw [Nat.mul_assoc] at this
    omega
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hw h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum


theorem selectWillowF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : ∃ ν ∈ H.support, ν 3=H.degreeOf 3 ∧ 0<ν 2) (h₅ : u₁≠5)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : ((Banner.width H+1)/2)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+4) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  obtain ⟨ν,hν,h₃,h₂⟩ := hm
  have hv := Plane.poleMultiplicity hφ hsep hd ν hν h₃ h₂
  rw [radius,if_neg h₅] at hu
  have hw : Banner.width H*n<6*2*(k+1) := by
    have := Nat.mul_le_mul_right n (show Banner.width H ≤ 2*((Banner.width H+1)/2) by omega)
    rw [Nat.mul_assoc] at this
    omega
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hw h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectWillow (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : ∃ ν ∈ H.support, ν 3=H.degreeOf 3 ∧ 0<ν 2) (h₅ : u₁≠5)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e ((Banner.width H+1)/2) n r)
    (hd : d≤1032) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectWillow hh g hn page.floor hp hr hm h₅ hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectWillowF hh g hn page.floor hp hr hm h₅ hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
end UnitWillowSelect
