import ProximityPrize.SubmissionLower.LinearRates
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast

theorem JetData.simple_surface [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 60000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ 6 s 4)
    (hdeg : Law R 3 b₀ 6) (htop : Clipped.endWeight R ≤ 1) (hmax : b₀ ≤ 28)
    (hb₀ : b₀-1 ≤ s) (hs' : 4 ≤ s) (hmax' : s ≤ 54) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((freshRate b₀ s:ℚ)^2/(6:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hW : (scalarMotion d R).Small Fin.val 7 := hdeg.second (by decide)
  have hf := h.ambientFresh hb hr ⟨ht,Or.inl (by decide)⟩ hq (hdeg.ordinary.trans hmax)
    hR hv ha hW (by decide) (Or.inl (by decide))
  have h₁ : (simple R d).Small B₀.S s := by
    rw [hs.first]
    exact simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
  have h₂ : (simple R d).Small B₀.T 4 := by
    rw [hs.second]
    exact simple_small hdeg.index (after_index 3) (by decide) (by decide)
  have h₃ : pderiv 3 (pderiv 3 R) = 0 := (split_linear htop).1.silent (by decide)
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := linearSixCurve h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
  obtain ⟨extra,steps,spec,hcost⟩ := reserveSimple hr hmax hmax'
  refine RateCap.mono ?_ (spec.money (l:=6))
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s 4 6 ((r.c+1:ℚ)/6) (r.surface+extra) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hb' : b.d ≤ r.x := by have := hr.bounds; omega
  have hcomp (P : Ideal (MvPolynomial Coord E)) (hp : P.IsPrime) (hu : pderiv 3 R ∉ P)
      (htan : Tangent ((simple R d).differential d) P) :
      (simple R d).check d b ι (ν Polynomial.X) n r.x ∈ P ↔
      (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ P :=
    (simple_parallel d R P).check hp le_rfl hu (hp.mul_notMem hu hu) htan
      (simple_global h₃ d) (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
  have hzero : Tangent ((simple R d).differential d) (Ideal.span {R}) :=
    Tangent.principal (by
      change Implicit.delta d (after 3) R 3 R ∈ Ideal.span {R}
      rw [Implicit.delta_Q]; exact Ideal.zero_mem _)
  have haux := mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
    (fun hx => hsep (hD hx)) hzero).mp hf
  have hr' := fun z hz => simple_regular (h.aligned z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
  obtain ⟨htan,hsing⟩ := hH.simpleFresh spec hr (by omega) (h.sub hu (le_refl 3))
    hr' hcost hs h₁ h₂ (by decide) hs' hmax' hD' hq hdeg.ordinary hmax hsep haux
  have hI : Sleek D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 4 R :=
    ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
      by rw [hs.second]; exact hW,(simple_parallel d R D).tangent hp le_rfl hsep htan,
      (hcomp _ hp hsep htan).mp hsing⟩
  exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper (by decide) (by decide)
    (by decide) hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))

end Aster71
end
