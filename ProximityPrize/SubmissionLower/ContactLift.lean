import ProximityPrize.SubmissionLower.ContactPrimitive
import ProximityPrize.SubmissionLower.QuinticCurve
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Interp
open Atlas71 Atlas71.Multi Finset Koala29.Contact
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial (aeval eval degreeOf)
open scoped Classical
variable {P : Ideal R} {F : R} {d : ℕ} {g : Decoders} {w : K} {Δ : Finset K}

def includePoly : Polynomial L →+* Ω :=
  (algebraMap BaseField Ω).comp (algebraMap (Polynomial L) BaseField)

theorem includePoly_injective : Function.Injective includePoly :=
  (algebraMap BaseField Ω).injective.comp (IsFractionRing.injective (Polynomial L) BaseField)

def centered (w z : K) := algebraMap K L (z-w)

theorem pair_eq (g : Decoders) (w z : K) :
    pair g w z = ![includePoly (Polynomial.C (centered w z)), includePoly (liftPoly (g z))] := rfl

theorem cap_weight {j : ℕ} (hi : j ≤ 1165) : weight72 j * 256 ≤ 1/50 := by
  have hq : quoteHeight71 j ≤ 1128 := by
    unfold quoteHeight71
    split_ifs <;> omega
  have hq' : (quoteHeight71 j : ℚ) ≤ 1128 := by exact_mod_cast hq
  have hj' : (j : ℚ) ≤ 1165 := by exact_mod_cast hi
  norm_num [weight72,p7000]
  linarith

def parametrized (n : ℕ) (g : Decoders) (w z : K) : Fin 5 → Ω :=
  let ι := algebraMap (Polynomial L) BaseField
  let U := liftPoly (g z)
  let s := ι (Polynomial.C (algebraMap K L (z-w)))
  fun i => algebraMap BaseField Ω
    (![ι U,ι U.derivative,ι (Polynomial.hasseDeriv 2 U),s,s^n] i)

theorem eval_transfer_aux (n : ℕ) (g : Decoders) (w z : K) (f : Global L) :
    aeval (parametrized n g w z) (transfer includePoly f) =
      includePoly (sample (liftPoly (g z)) (centered w z) (centered w z ^ n) f) := by
  rw [MvPolynomial.aeval_eq_eval,← transfer_eval _ _ _ _ (parametrized n g w z 2)]
  have h : parametrized n g w z =
      ![includePoly (liftPoly (g z)),includePoly (liftPoly (g z)).derivative,
      parametrized n g w z 2,includePoly (Polynomial.C (centered w z)),
      includePoly (Polynomial.C (centered w z ^ n))] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    let c := Polynomial.C (centered w z)
    have hc := map_pow (algebraMap BaseField Ω) (algebraMap (Polynomial L) BaseField c) n
    have hd := map_pow includePoly c n
    have he := congrArg includePoly (map_pow (Polynomial.C (R:=L)) (centered w z) n)
    exact hc.trans (hd.symm.trans he.symm)
  exact congrArg (fun x => eval x (transfer includePoly f)) h

theorem eval_transfer (g : Decoders) (w z : K) (f : Global L) :
    aeval (point g w z) (transfer includePoly f) =
      includePoly (sample (liftPoly (g z)) (centered w z) (centered w z ^ p7000) f) :=
  eval_transfer_aux p7000 g w z f

theorem descend (law : PlaneLaw P F d) (hy : planeY F = 1)
    (on₀ : On g w P Δ) {H : MvPolynomial (Fin 5) BaseField} {u : Ω}
    (hu : u ≠ 0) (he : MvPolynomial.map (algebraMap BaseField Ω) H = MvPolynomial.C u * F) :
    ∃ f : Global L, Prime f ∧ (∃ c : Ω, c ≠ 0 ∧ transfer includePoly f = MvPolynomial.C c*F) ∧
      degreeOf 2 f = 1 ∧ degreeOf 3 f = planeA F ∧
      degreeOf 4 f = planeB F ∧ f.support.sup Koala29.Contact.jet = planeX F ∧
      ∀ z ∈ Δ, sample (liftPoly (g z)) (centered w z) (centered w z ^ p7000) f = 0 := by
  obtain ⟨f,hf,hdiv,hprop,hz,ha,hb,hq⟩ :=
    primitive (K:=L) (algebraMap BaseField Ω) hu he law.prime law.free
  refine ⟨f,hf,hprop,hz.trans hy,ha,hb,hq.trans ?_,?_⟩
  · refine Finset.sup_congr rfl ?_
    intro i hi
    have h₂ := Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 2 hi).trans law.free.le)
    change i 0 + i 1 = i 0 + i 1 + i 2
    rw [h₂,add_zero]
  intro z hz
  apply includePoly_injective
  rw [map_zero,←eval_transfer]
  obtain ⟨D,hD⟩ := hdiv
  change transfer includePoly f = F*D at hD
  rw [hD,map_mul,on₀ z hz F law.mem,zero_mul]


theorem quote_from_chord {r : I → K} {Γ : Finset K}
    {B V : Polynomial K} {G₀ : Decoders} {a j : ℕ}
    (h : Chord r g Γ B V G₀ a w)
    (hits : ∀ z ∈ Γ, 178315 ≤ (marks r (g z)).card)
    (hsize : a+j=B.natDegree) (lo : 1004 ≤ j) (hi : j ≤ 1165) (hs : Δ ⊆ Γ) :
    Quote Δ (fun z => ![includePoly (Polynomial.C (centered w z)),
      includePoly (liftPoly (g z))]) (weight72 j) := by
  intro f hf hw hv
  refine simple_bound72 (h:=j) h hits (by omega) (by omega) (by omega) hs hf hw ?_
  intro z hz
  rw [MvPolynomial.aeval_eq_eval,pair_eq]
  exact hv z hz

end Iris71.Geo.Radial.Interp
end
