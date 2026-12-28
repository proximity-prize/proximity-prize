import ProximityPrize.SubmissionLower.DoubleGuard
import ProximityPrize.SubmissionLower.BendStrip
set_option Elab.async false

set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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


abbrev SevenEdges (r s : ℕ) := (Fin 2 × Fin (s/2+1)) ⊕ (Fin (r+1) × Fin 1)

def sevenValue (x y : Φ) (r s : ℕ) : SevenEdges r s → Φ :=
  Sum.elim (fun ij => x^ij.1.val*y^ij.2.val) (fun ij => x^ij.1.val*y^ij.2.val)

def sevenSpan (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (r s : ℕ) :=
  Submodule.span K (Set.range (sevenValue x y r s))

instance : Module.Finite K (sevenSpan K x y r s) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem sevenCount (K : Type) [Field K] [Algebra K Φ] (x y : Φ) (r s : ℕ) :
    finrank K (sevenSpan K x y r s) ≤ r+s+3 := by
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  refine (Fintype.card_range_le _).trans ?_
  simp only [SevenEdges,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

/-- The unique exponent of weight seven is (2,1). All exponents preceding
it satisfy both i+j ≤ 3 and i+2j ≤ 4. Thus reduction preserves both
inequalities on the larger region as well. -/
theorem Lead.seven_rows (h : Lead K x y 2 3 7 2 1)
    (h₁ : i+j ≤ r) (h₂ : i+2*j ≤ s) :
    x^i*y^j ∈ sevenSpan K x y r s := by
  suffices hh : ∀ n i j, i+j ≤ r → i+2*j ≤ s → 2*i+3*j=n →
      x^i*y^j ∈ sevenSpan K x y r s from hh _ _ _ h₁ h₂ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hi hj he
    rcases lt_or_ge i 2 with hc|hc
    · exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl
        (⟨i,hc⟩,⟨j,by omega⟩),rfl⟩)
    rcases lt_or_ge j 1 with hd|hd
    · exact Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr
        (⟨i,by omega⟩,⟨j,hd⟩),rfl⟩)
    let V := sevenSpan K x y r s
    let L := LinearMap.mul K Φ (x^(i-2)*y^(j-1))
    have hb : Lower K x y 2 3 2 1 ≤ V.comap L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u,v,hp,rfl⟩
      change x^(i-2)*y^(j-1)*(x^u*y^v)∈V
      rw [mul_mul_mul_comm,←pow_add,←pow_add]
      unfold Prior at hp
      exact ih _ (by omega : 2*(i-2+u)+3*(j-1+v)<n) _ _ (by omega) (by omega) rfl
    have hx : x^(i-2)*y^(j-1)*(x^2*y^1)∈V := hb h.lower
    rwa [mul_mul_mul_comm,←pow_add,←pow_add,Nat.sub_add_cancel hc,Nat.sub_add_cancel hd] at hx

theorem Lead.seven_capacity {J : Type} [Fintype J] {u : J → Φ}
    (h : Lead (base φ 2) (axis φ 2) (axis φ 3) 2 3 7 2 1)
    (hl : LinearIndependent (base φ 2) u)
    (hu : ∀ j,u j∈sheet φ DoubleCut.tag Banner.scaleLin r s) :
    Fintype.card J ≤ r+s+3 := by
  have hs : Submodule.span (base φ 2) (Set.range u) ≤
      Plane.sevenSpan (base φ 2) (axis φ 2) (axis φ 3) r s := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    obtain ⟨P,hP,hQ,he⟩ := hu j
    rw [←he,as_sum P,map_sum]
    refine Submodule.sum_mem _ fun ν hν => ?_
    obtain ⟨c,hc⟩ := split_axis φ (by decide : (2:Coord)≠3) ν (P.coeff ν)
    have ha := hP ν hν
    have hb := hQ ν hν
    rw [DoubleCut.tag_eq] at ha
    change Banner.tailLin ν ≤ s at hb
    rw [Banner.tail_eqLin] at hb
    rw [show φ (monomial ν (P.coeff ν)) = c • (axis φ 2 ^ (ν 2)*axis φ 3 ^ (ν 3)) from
      congrArg Prod.fst hc]
    exact Submodule.smul_mem _ c (h.seven_rows ha hb)
  have ht := (Submodule.finrank_mono hs).trans (sevenCount ..)
  rw [finrank_span_eq_card hl] at ht
  omega

theorem Lead.seven_bound {h₀ : Polynomial Φ} (h : Lead (base φ 2) (axis φ 2) (axis φ 3) 2 3 7 2 1)
    (hφ : Fractions φ.toRingHom) (hh : h₀≠0) (hf : f∈parts h₀)
    (hp : cloud E h₀≤sheet φ DoubleCut.tag Banner.scaleLin r s)
    (hi : Transcendental (base φ 2) (f.coeff i)) :
    copies h₀ f ≤ r+s := by
  obtain ⟨y,c,hy,hs⟩ := asymptotic_spread hφ hh hp
  apply natural_coeff (c:=2*c+3)
  intro n
  have hw := trans_block hi (l:=1) (u:=fun _ => (1:Φ))
    (linearIndependent_unique_iff.mpr one_ne_zero) (n*copies h₀ f)
  let z := y*h₀.leadingCoeff^n
  have hz : z≠0 := mul_ne_zero hy (pow_ne_zero n (Polynomial.leadingCoeff_ne_zero.mpr hh))
  have he := h.seven_capacity (r:=n*r+c) (s:=n*s+c) (independent_times hw hz) (fun p => by
    change z*(1*f.coeff i^p.2.val)∈_
    rw [one_mul]
    unfold z
    rw [mul_assoc]
    exact hs n _ (factor_member E hh hf i n p.2.val p.2.isLt.le))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,one_mul] at he
  exact he.trans_eq (by ring)

theorem seven_guarded [CharP Φ p] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hv : H.totalDegree<p) (ht : H.totalDegree*a<p)
    (hW : Banner.width H=7) (hu : t<k+1)
    (hh : h≠0) (hr : h∈Banner.roof φ r a b (t+1))
    (hc : cloud E h≤sheet φ DoubleCut.tag Banner.scaleLin (3*t/7) (t-3*t/7)) :
    Guarded E δ h k := by
  intro f hf he hk i
  have hz : δ (f.coeff i)=0 := by rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
  refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr i) (copies_pos hf) ht ?_ hz
  by_contra hx
  obtain ⟨c,d,hl⟩ := exists_lead (by decide : (2:Coord)≠3)
    (by decide : 0<Banner.scale 3) (Koala73.Loom.cap_equiv.mp hW.le)
    ((hp H).mpr (dvd_refl _)) hn
  change Lead (base φ 2) (axis φ 2) (axis φ 3) 2 3 7 c d at hl
  have hw := hl.fits
  by_cases hlo : c*2+d*3≤6
  · have hc' : Cut φ 2 Banner.scale 6 :=
      ⟨by decide,by decide,by decide,c,d,hlo,hl.lower⟩
    obtain ⟨u,hi⟩ := single φ δ _ hz hx
    have h₁ := hc'.width_bound hφ (ribbon_factor hφ hh hf (last_cap hr) i) (trans_block hx hi)
    change 1*copies h f*(2*3)≤6*t at h₁
    omega
  have hc' : c=2 := by omega
  have hd' : d=1 := by omega
  subst c d
  have := hl.seven_bound hφ hh hf hc hx
  omega

end Aster71.Plane
end
