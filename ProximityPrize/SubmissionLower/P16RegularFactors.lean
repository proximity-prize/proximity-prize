import ProximityPrize.SubmissionLower.P16Arc024

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k J : Type} [Field k] {F G H : Form k}
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable {y : J → Coord → E} {T : Finset J}

/- The box is closed under partial differentiation in the last coordinate. -/
include E in
theorem smaller_box
    (H : Form k) :
    (pderiv 3 H).totalDegree ≤ H.totalDegree ∧ Raw.index (pderiv 3 H) ≤ Raw.index H := by
  have hh : toE H ∈ flat.frame E H.totalDegree (Raw.index H) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hd := flat.mem_frame.mp hh
  have hp : pderiv 3 (toE H) ∈ flat.frame E H.totalDegree (Raw.index H) :=
    flat.mem_frame.mpr ⟨(hd.1.pd 3).mono (Nat.sub_le ..),(hd.2.pd 3).mono (Nat.sub_le ..)⟩
  rwa [pderiv_map,flat_mem,base_degree,base_index] at hp

theorem regular_at (hp : Prime (toE H)) {x : Coord → E}
    (hx : eval x (toE H) = 0) (hd : eval x (pderiv 3 (toE H)) ≠ 0) :
    Accessible (Ideal.span {toE H}) := by
  refine ⟨Ideal.isPrime_span_singleton_of_prime hp,⟨toE H,hp.ne_zero,rfl⟩,E,
    inferInstance,inferInstance,x,?_⟩
  rw [Ideal.map_span,Set.image_singleton]
  have he : MvPolynomial.map (algebraMap E E) (toE H) = toE H := by
    ext a
    rw [coeff_map]
    rfl
  rw [he]
  exact marked hp hx hd

/-- Minimize physical height among equations for the given samples.
If a factor has no simple sampled zero we can replace just that factor
by its last partial. We only need a nonzero partial for the factors
to which the moving-space argument will be applied. -/
theorem regularize [CharP E 2130706433] [Infinite E] (hf : F ≠ 0) (hv : ∀ z ∈ T,eval (y z) (toE F) = 0) :
    ∃ G : Form k,G ≠ 0 ∧ G.totalDegree ≤ F.totalDegree ∧
      Raw.index G ≤ Raw.index F ∧ altitude 132140 G ≤ altitude 132140 F ∧
      (∀ z ∈ T,eval (y z) (toE G) = 0) ∧ RegularFactors G E := by
  let Ok (G : Form k) := G ≠ 0 ∧ G.totalDegree ≤ F.totalDegree ∧
    Raw.index G ≤ Raw.index F ∧ (∀ z ∈ T,eval (y z) (toE G) = 0)
  have ex : ∃ n : ℕ, ∃ G, Ok G ∧ altitude 132140 G = n :=
    ⟨_,F,⟨hf,le_rfl,le_rfl,hv⟩,rfl⟩
  obtain ⟨G,⟨hg,hb,hu,hz⟩,hmin⟩ := Nat.find_spec ex
  have hleast (R : Form k) (hr : Ok R) : altitude 132140 G ≤ altitude 132140 R :=
    hmin.le.trans (Nat.find_min' ex ⟨R,hr,rfl⟩)
  refine ⟨G,hg,hb,hu,hleast F ⟨hf,le_rfl,le_rfl,hv⟩,hz,?_⟩
  intro H hh hd
  by_contra hn
  obtain ⟨R,he⟩ := hh.divides
  have hr : R ≠ 0 := right_ne_zero_of_mul (he ▸ hg)
  have ha := hh.prime.ne_zero
  have hp : pderiv 3 H ≠ 0 := by
    intro he'
    exact hd (by rw [pderiv_map,he',map_zero])
  obtain ⟨h₁,h₂⟩ := smaller_box (E:=E) H
  have ok : Ok (pderiv 3 H * R) := by
    refine ⟨mul_ne_zero hp hr,le_trans ?_ hb,le_trans ?_ hu,?_⟩
    · rw [he,totalDegree_mul_of_isDomain hp hr,totalDegree_mul_of_isDomain ha hr]
      exact Nat.add_le_add_right h₁ _
    · rw [he,index_mul hp hr,index_mul ha hr]
      exact Nat.add_le_add_right h₂ _
    intro z ht
    have hx := hz z ht
    rw [he,map_mul,map_mul,mul_eq_zero] at hx
    rw [map_mul,map_mul,mul_eq_zero]
    rcases hx with hx|hx
    · left
      rw [←pderiv_map]
      exact not_ne_iff.mp (fun h => hn (regular_at hh.typeCap.prime hx h))
    exact Or.inr hx
  have hlt := hleast _ ok
  rw [he,altitude_mul hp hr,altitude_mul ha hr] at hlt
  have := partial_height 3 hp 132140
  omega


open Koala73.Protocol
variable [CharP E 2130706433] [Infinite E]
variable {fam : Family} {R : Form k} {a w : ℕ} {u : K → Coord → E}

/-- Keep a chosen divisor and minimize the remaining equation on the
labels where that divisor does not already vanish. -/
theorem regular_tail (hr : Seed fam u R) (h : Atom R H)
    (hf : F ≠ 0) (ht : F.totalDegree ≤ a) (hu : Raw.index F ≤ w)
    (hb : H.totalDegree+a ≤ 295) (hw : Raw.index H+w ≤ 128)
    (hh : altitude 132140 (H*F) < 219*178305)
    (hv : ∀ z ∈ fam.labels,eval (u z) (toE (H*F)) = 0) :
    ∃ G, Seed fam u (H*G) ∧ G.totalDegree ≤ a ∧ Raw.index G ≤ w := by
  let T := fam.labels.filter fun z => eval (u z) (toE H) ≠ 0
  have hv' (z) (hz : z ∈ T) : eval (u z) (toE F) = 0 := by
    obtain ⟨hl,hm⟩ := mem_filter.mp hz
    have := hv z hl
    rw [map_mul,map_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hm
  obtain ⟨G,hg,hb',hw',hh',hzero,hreg⟩ := regularize hf hv'
  have hn := h.prime.ne_zero
  refine ⟨G,⟨mul_ne_zero hn hg,?_,?_,?_,?_,hr.count,?_⟩,hb'.trans ht,hw'.trans hu⟩
  · rw [totalDegree_mul_of_isDomain hn hg]
    exact (Nat.add_le_add_left (hb'.trans ht) _).trans hb
  · rw [index_mul hn hg]
    exact (Nat.add_le_add_left (hw'.trans hu) _).trans hw
  · rw [altitude_mul hn hg]
    rw [altitude_mul hn hf] at hh
    exact lt_of_le_of_lt (Nat.add_le_add_left hh' _) hh
  · intro z hz
    rw [map_mul,map_mul,mul_eq_zero]
    exact or_iff_not_imp_left.mpr fun hn => hzero _ (mem_filter.mpr ⟨hz,hn⟩)
  intro Q hQ
  rcases hQ.prime.dvd_or_dvd hQ.divides with h₁|h₂
  · exact hr.regular Q ⟨hQ.prime,h₁.trans h.divides,hQ.positive⟩
  exact hreg Q ⟨hQ.prime,h₂,hQ.positive⟩

end Pine71.Contact
end

