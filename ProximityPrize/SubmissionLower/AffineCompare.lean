import ProximityPrize.SubmissionLower.AffineAxes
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

