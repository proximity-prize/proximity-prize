import ProximityPrize.SubmissionLower.AffineRadical
set_option Elab.async false
set_option linter.all false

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

theorem quad_active [CharP E 2130706433] (hw : WeightCap Fin.val 6 H) (hb : H.totalDegree ≤ 16) :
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

