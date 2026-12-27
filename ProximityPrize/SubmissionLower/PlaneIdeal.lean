import ProximityPrize.SubmissionLower.Arc018
import ProximityPrize.SubmissionLower.PlaneGuard
import ProximityPrize.SubmissionLower.SurfaceOrbit
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F Q : MvPolynomial Coord E} {i : Coord} {d : Derivation ℤ E E}

theorem divisible [Infinite E] (hp : P.IsPrime) (hd : dim P = 2)
    (hx : MvPolynomial.X 3 ∈ P) (hq : Prime Q) (hQ : Q ∈ P) (ha : active Q 2)
    (hf : F ∈ P) (h : active F 2) : F ∈ Ideal.span {Q} := by
  have hdim := Projection.base_dim hp hd hx (by rw [pderiv_X_self];exact hp.one_notMem)
  have hp' : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g,_,hg⟩ := Projection.prime_surface hp' hdim
  have hmem : Projection.lower E g ∈ P := by
    change g ∈ Projection.base P
    rw [hg]
    exact Ideal.mem_span_singleton_self _
  have hdvd (R : MvPolynomial Coord E) (hR : R ∈ P) (hr : active R 2) :
      Projection.lower E g ∣ R := by
    have h' : Projection.sectionAt 0 R ∈ Projection.base P := by
      change Projection.lower E (Projection.sectionAt 0 R) ∈ P
      rwa [Projection.back hr]
    rw [hg,Ideal.mem_span_singleton] at h'
    simpa only [Projection.back hr] using map_dvd (Projection.lower E) h'
  obtain ⟨r,he⟩ := hdvd Q hQ ha
  have hr := (hq.irreducible.isUnit_or_isUnit he).resolve_left
    (fun hu => hp.ne_top (P.eq_top_of_isUnit_mem hmem hu))
  apply Ideal.mem_span_singleton.mpr
  refine dvd_trans ?_ (hdvd F hf h)
  rw [he]
  obtain ⟨v,hv⟩ := (show r ∣ 1 from hr.dvd)
  exact ⟨v,by rw [mul_assoc,←hv,mul_one]⟩

theorem tangent [Infinite E] (hp : P.IsPrime) (hd : dim P = 2)
    (hx : MvPolynomial.X 3 ∈ P) (hq : Prime Q) (hQ : Q ∈ P) (ha : active Q 2) :
    Tangent ((planeMotion d Q).differential d) P := by
  intro G hG
  obtain ⟨n,q,hq₂,he⟩ := Trace.clear_top (A:=1) (Z₀:=0) (by simp [active]) (by simp [active]) G
  have ht (I : Ideal (MvPolynomial Coord E)) (hI : MvPolynomial.X 3 ∈ I) : q-G ∈ I := by
    apply Ideal.Quotient.eq.mp
    simpa using he I (by simpa using hI)
  have hm := divisible hp hd hx hq hQ ha (show q ∈ P from by
    simpa using P.add_mem (ht P hx) hG) hq₂
  let D := (planeMotion d Q).differential d
  have hf : D Q ∈ Ideal.span {Q} := by unfold D;rw [plane_fixed];exact Ideal.zero_mem _
  have hx' : D (MvPolynomial.X 3) ∈ Ideal.span {MvPolynomial.X 3} := by
    simp [D,planeMotion,Motion.differential,dr_X,Implicit.motion,Implicit.W,after]
  have h₁ : D q ∈ P :=
    (Ideal.span_singleton_le_iff_mem _).mpr hQ (Tangent.principal hf _ hm)
  have h₂ : D (q-G) ∈ P := (Ideal.span_singleton_le_iff_mem _).mpr hx
    (Tangent.principal hx' _ (ht _ (Ideal.mem_span_singleton_self _)))
  rw [map_sub] at h₂
  simpa using P.sub_mem h₁ h₂

theorem short_top (k : Type) [Field k] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : ShortEq k (MvPolynomial.X 3 : MvPolynomial Coord E) := by
  have h : PolyBox k 0 (1 : MvPolynomial Coord E) := by
    intro i
    rw [coeff_one]
    split
    · exact ⟨1,by simp,by simp⟩
    · exact ⟨0,by simp,by simp⟩
  have hx := h.var 3
  rw [mul_one] at hx
  exact hx.short (by decide) (by simp)

end Aster71.Plane
end
