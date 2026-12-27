import ProximityPrize.SubmissionLower.AffineSheet
set_option linter.all false
set_option Elab.async false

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

theorem descended (ht : Transcendental K z) (hr : y ∈ IntermediateField.adjoin K {z})
    (a : K) (h : y^2 = algebraMap K Φ a) : ∃ c : K, y = algebraMap K Φ c := by
  obtain ⟨R,hR⟩ := transfer_rat ht
  obtain ⟨r,s,he⟩ := (IntermediateField.mem_adjoin_simple_iff K y).mp hr
  let f := Polynomial.aeval (RatFunc.X : RatFunc K) r / Polynomial.aeval (RatFunc.X : RatFunc K) s
  have hf : R f = y := by
    rw [he,←hR,Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply,←map_div₀]
  have hsq : f ^ 2 = algebraMap K (RatFunc K) a := by
    apply R.injective
    change R (f^2) = R _
    rw [map_pow,hf,h,R.commutes]
  have hc : ∃ c : K, f = RatFunc.C c := by
    by_contra ht'
    apply RatFunc.transcendental_of_ne_C f ht'
    exact (IsIntegral.of_pow (n:=2) (by decide)
      (by rw [hsq];exact isIntegral_algebraMap)).isAlgebraic
  obtain ⟨c,hc⟩ := hc
  exact ⟨c,by rw [←hf,hc,← RatFunc.algebraMap_eq_C,R.commutes]⟩

theorem short_base (φ : MvPolynomial Coord E →ₐ[E] Φ) (hp : active P 1) : φ P ∈ base φ 2 := by
  rw [as_sum P,map_sum]
  refine (base φ 2).sum_mem fun ν hν => ?_
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod]
  refine (base φ 2).mul_mem ((φ.commutes _).symm ▸ (base φ 2).algebraMap_mem _) ?_
  refine (base φ 2).prod_mem fun i hi => ?_
  rw [map_pow]
  have hh : i ≤ 1 := hp i ((mem_vars_iff_mem_support i).mpr ⟨ν,hν,hi⟩)
  exact pow_mem (base_axis (j:=i) φ ⟨by omega,by omega⟩) _

theorem low_shorten (hp : active P 2) (hd : P.degreeOf 2 = 0) : active P 1 := by
  intro i hi
  have h := hp i hi
  have hn := mem_vars_iff_degreeOf_ne_zero.mp hi
  by_contra he
  have hh : i=2 := by omega
  exact hn (hh.symm ▸ hd)

theorem low_ne (hp : Banner.principal φ H) (hH : φ (pderiv 3 H) ≠ 0)
    (hu : active P 2) (hn : P ≠ 0) : φ P ≠ 0 :=
  fun h => hn (low_injective hp hH hu (kept_iff.mp WeightCap.zero) (by rw [h,map_zero]))

theorem quadratic_out (hp : Banner.principal φ H) (hd : H.degreeOf 3 = 2)
    (hg : G.degreeOf 3 = 1) : φ G ∉ floorRing φ := by
  intro hu
  obtain ⟨P,Q,hp₀,hq₀,hn,hv⟩ := chart_floor hu
  have hq : Q ≠ 0 := fun h => hn (by rw [h,map_zero])
  have hg' : G ≠ 0 := by intro h; simp [h] at hg
  have hdg : (G*Q).degreeOf 3 = 1 := by
    rw [degreeOf_mul_eq hg' hq,hg,Graph.last_free (hq₀.weaken (by decide))]
  have hgq : G*Q ≠ P := by intro h; rw [h,Graph.last_free hp₀] at hdg; contradiction
  obtain ⟨F,hF⟩ := (hp (G*Q-P)).mp (by rw [map_sub,map_mul,hv,sub_self])
  have hn' : H*F ≠ 0 := by rw [←hF]; exact sub_ne_zero.mpr hgq
  have h := degreeOf_sub_le 3 (G*Q) P
  rw [hdg,Graph.last_free hp₀,hF,degreeOf_mul_eq (left_ne_zero_of_mul hn')
    (right_ne_zero_of_mul hn'),hd] at h
  omega

theorem low_factor (hp : active (P*Q) 2) (hn : P*Q ≠ 0) : active P 2 ∧ active Q 2 := by
  have hd := Graph.last_free hp
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hd
  constructor <;> intro i hi <;>
    have h := mem_vars_iff_degreeOf_ne_zero.mp hi <;>
    by_contra hb <;> have he : i=3 := by omega
  · rw [he] at h;omega
  · rw [he] at h;omega

theorem Flow.half (hf : Flow φ d₀ D₀)
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pderiv 3 H) ≠ 0)
    (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hg : φ G ≠ 0) (hΔ : active (P*Q) 2) (hr : active W 1) (hw : W ≠ 0)
    (he : φ G ^ 2 = φ (P*Q)) (hc : φ G ∉ floorRing φ)
    (hd : P ∣ Q * W) : P.degreeOf 2 < Q.degreeOf 2 := by
  have hn : φ (P*Q) ≠ 0 := he ▸ pow_ne_zero 2 hg
  have hn' : P*Q ≠ 0 := fun h => hn (by rw [h,map_zero])
  obtain ⟨hl,hr'⟩ := low_factor hΔ hn'
  have hnq := right_ne_zero_of_mul hn'
  have hnp := left_ne_zero_of_mul hn'
  have ha := low_ne hp hH hl hnp
  have hb := low_ne hp hH (hr.weaken (by decide)) hw
  obtain ⟨F,hF⟩ := hd
  have hnf : P*F ≠ 0 := by rw [←hF];exact mul_ne_zero hnq hw
  have hv := mult_active hr' (hr.weaken (by decide : (1:Coord)≤2))
  rw [hF] at hv
  have hew : W.degreeOf 2 = 0 := by
    by_contra hn
    have := hr 2 (mem_vars_iff_degreeOf_ne_zero.mpr hn)
    contradiction
  have hu := congrArg (degreeOf (2:Coord)) hF
  rw [degreeOf_mul_eq hnq hw,hew,degreeOf_mul_eq hnp (right_ne_zero_of_mul hnf)] at hu
  by_contra hle
  have hj := low_shorten (low_factor hv hnf).2 (by omega)
  have hy : φ F / φ W ∈ base φ 2 := div_mem (short_base φ hj) (short_base φ hr)
  have h₀ : (φ G / φ P)^2 = φ F / φ W := by
    rw [div_pow,he,map_mul,div_eq_div_iff (pow_ne_zero 2 ha) hb]
    have h₂ := congrArg φ hF
    rw [map_mul,map_mul] at h₂
    rw [mul_assoc,h₂];ring
  obtain ⟨c,hc'⟩ := descended ht (hf.generated hφ hz hs (φ G/φ P)) ⟨_,hy⟩ h₀
  apply hc
  rw [(div_eq_iff ha).mp hc']
  exact mul_mem (floor_base c.property) (floor_active φ hl)

end Aster71.Plane
end
end

