import ProximityPrize.SubmissionLower.RibbonTiny
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.PDeriv
import ProximityPrize.SubmissionLower.RevisedQuartzCuts0
import ProximityPrize.SubmissionLower.RevisedNorth053
import ProximityPrize.SubmissionLower.QuinticKinetics
import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.Cross

set_option linter.all false
set_option Elab.async false

section UnitRevisedQuartzFinish
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/- QuartzQuartic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck Deck.Adjust
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
theorem pick (hs : 1000000000 ≤ degreeOf 3 C₀.P) :
    Round.Covered (C₀.facts R) false ∨
      C₀.Exceptional R ∧ Round.Covered (C₀.facts R) true := by
  have hc := C₀.condition R
  by_cases h₀ : Ordinary C₀ R
  · exact Or.inl (Round.cover_ordinary hc (C₀.ordinary_profile R h₀))
  by_cases h₁ : Balanced C₀
  · left
    apply Round.cover_balanced hc
    simpa only [facts,profile,Profile.balanced,Balanced] using h₁
  by_cases h₂ : CubicBound C₀ R
  · exact Or.inl (Round.cover_cubic hc (C₀.cubic_profile R h₂))
  by_cases h₃ : SecondBound C₀
  · left
    apply Round.cover_second hc
    simpa only [facts,profile,Profile.second,SecondBound] using h₃
  have ht := ((((C₀.limits R hs).resolve_left h₀).resolve_left h₁).resolve_left h₂).resolve_left h₃
  right
  refine ⟨⟨h₀,h₁,h₂,h₃⟩, Round.cover_thirdBound hc ?_⟩
  simpa only [facts,profile,Profile.thirdBound,ThirdBound] using ht
theorem approved : Adjust.Approved h E := by
  intro C hs R
  rcases C.pick R hs with ⟨p,hp,hb,hr⟩ | ⟨he,p,hp,hb,hr⟩
  · exact ⟨_,_,_,_,_,_,_,C.valid R hs (by simp [hb]) hp hr⟩
  · exact ⟨_,_,_,_,_,_,_,C.valid R hs (fun _ => he) hp hr⟩
end Fixed
end Shared
end Axis
end Pressure
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {b : ℕ}
theorem Input.wide_quartic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 450000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 392000*(p*b+(degreeOf 2 H+100)) :=
  h.quartic_of_adjusted hΓ hn hx hv ha hw hb hc Pressure.Axis.Shared.Fixed.approved
theorem Input.quartic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 30000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 392000*(p*b+30100) :=
  (h.wide_quartic hΓ hn hx hv (ha.trans (by decide)) hw hb hc).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
end Quartz72
end
end
end UnitRevisedQuartzFinish

section UnitRevisedMoves
-- Adapted from Harry0597 65f503b22 RevisedMoves.lean (Koala29.LinearJet + no_second_quad)
section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Sheet
variable {P Q : Panel} {H : Law} {J : Switch}
variable {r : I → K} {g F f : Decoders} {t Γ Δ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E z d y n b e : ℕ}
theorem convert_no_second (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hi : H ≠ 0) (hx : jetDegree H ≤ 3) (hy : degreeOf 1 H ≤ 2)
    (ha : degreeOf 2 H ≤ 11000) (hc : Counts g Γ H) :
    ∃ Q : Panel, Q ≠ 0 ∧ Solves (raw f) Γ Q ∧ degreeOf 1 Q = degreeOf 1 H ∧
      jdeg Q ≤ jetDegree H ∧ degreeOf 3 Q ≤ seedDegree H+10 := by
  have hm : degreeOf 2 H < p := ha.trans_lt (by decide)
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hi) h₀.symm
  have hv := Line.lifted_slope hb h₀ hm hi h₂
  have hu := h₁.trans (pack_jdeg H)
  have hx : jdeg P+degreeOf 1 P ≤ 10 := by omega
  have hr := ht.toBase.revBase
  let Q := J.rev.map2.lift 10 P
  have he : degreeOf 3 Q ≤ degreeOf 3 P+10 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,hr.lift_ne hp hx,?_,(exact_slope hr hp hx).trans hv,
    (hr.base_linear.jet _ _).trans hu,
    he.trans (Nat.add_le_add_right (h₃.trans (pack_degree3 H)) _)⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  apply (hr.fit_spec hh).zero hx
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem price_no_second (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hi : H ≠ 0) (hx : jetDegree H ≤ 3) (hy : degreeOf 1 H = 2)
    (ha : degreeOf 2 H ≤ 11000) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) :
    Γ.card ≤ 14356*(2130706433*b+4011010)+1024 := by
  obtain ⟨f,ho⟩ := output_exists h
  obtain ⟨Q,hq,hf,hv,hu,hd⟩ := convert_no_second (bank_transfer h ho) hΓ hi hx hy.le ha hc
  have hg := (field_data ho h).mono hΓ
  have hw : Γ.card ≤ 14356*weight Q+1024 := by
    exact near_count _ hg hq hf rfl (by omega) (by omega) le_rfl (by omega)
  unfold seedDegree Soft.Twist.p at hd
  unfold weight at hw
  omega
end Tiny
end Pressure
end Quartz72
end
end
/- AtlasDivOffset71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable {Δ : Finset K} {z₀ : K}
open Slope Flow
open Quartz72 (Law jetDegree Counts)
theorem extract_no_second (hn : F ≠ 0) (hwF : degreeOf 2 F = 0)
    (hz : ∀ z ∈ Δ, aeval (point g w₀ z) F = 0) :
    ∃ G : Law, G ≠ 0 ∧ jetDegree G ≤ wt (jetF slots) F ∧
      degreeOf 1 G ≤ degreeOf 1 F ∧ degreeOf 2 G ≤ wt (seedF slots 0) F ∧
      degreeOf 3 G ≤ wt (seedF slots 1) F ∧ Counts g Δ G := by
  obtain ⟨H,l⟩ := choose_lift hn
  have hd (i : Fin 5) : degreeOf i (includeRaw H) ≤ degreeOf i F :=
    degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp le_rfl m (l.small hm)
  have hw : degreeOf 2 H = 0 := by
    rw [← raw_var]
    apply Nat.eq_zero_of_le_zero
    exact (hd 2).trans hwF.le
  obtain ⟨G,hG⟩ := physical_pre hw
  have hg : G ≠ 0 := by
    intro hh
    exact l.ne (by rw [← hG,hh,map_zero])
  refine ⟨offset (moveSeeds w₀) G,(map_ne_zero_iff _ (translate (moveSeeds w₀)).injective).mpr hg,
    ?_,?_,?_,?_,?_⟩
  · change Quartz71.jetDegree (offset (moveSeeds w₀) G) ≤ _
    rw [offset_width,← embed_width,hG]
    exact Finset.sup_mono l.small
  · rw [offset_degree,← embed_degree,hG]
    exact hd 1
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 3
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 4
  intro z hz'
  change eval (Quartz71.point g z) (offset (moveSeeds w₀) G) = 0
  apply coeffIn.injective
  rw [← embed_eval,hG,raw_eval,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
theorem no_second_cubic {g J : Decoders} {w : K} {Γ Δ : Finset K} {r : I → K}
    {B V : Polynomial K} {a : ℕ} {F : R}
    (u : Quartz72.Input r g Γ B V J a w) (hs : Δ ⊆ Γ)
    (hn : F ≠ 0) (hw : degreeOf 2 F = 0)
    (hx : wt (jetF slots) F ≤ 3) (hy : degreeOf 1 F ≤ 2)
    (ha : wt (seedF slots 0) F ≤ 11000) (hb : wt (seedF slots 1) F ≤ 20)
    (hz : ∀ z ∈ Δ, aeval (point g w z) F = 0) :
    Δ.card ≤ 617000000000000 := by
  obtain ⟨G,hG,hx',hy',ha',hb',hc⟩ := extract_no_second hn hw hz
  by_cases h₁ : degreeOf 1 G ≤ 1
  · exact (u.general_cubic20 hs hG (hx'.trans hx) h₁
      (ha'.trans (ha.trans (by decide))) (hb'.trans hb) hc).trans (by decide)
  exact (Quartz72.Pressure.Tiny.price_no_second u hs hG (hx'.trans hx) (by omega)
    (ha'.trans ha) (hb'.trans hb) hc).trans (by decide)
end DivisorBox
end Iris71.Geo
end
end

section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Koala29.Quad
open Polynomial
open scoped Classical

variable {k : Type} [Field k]
abbrev ambient (k : Type) [Field k] := AlgebraicClosure (FractionRing k[X])
def coeffTurn (σ : k ≃+* k) : ambient k ≃+* ambient k :=
  IsAlgClosure.equivOfEquiv _ _ (IsFractionRing.ringEquivOfRingEquiv
    (K := FractionRing k[X]) (L := FractionRing k[X]) (Polynomial.mapEquiv σ))

def embed (Q : k[X]) : ambient k :=
  algebraMap (FractionRing k[X]) (ambient k) (algebraMap k[X] (FractionRing k[X]) Q)

theorem coeffTurn_embed (σ : k ≃+* k) (Q : k[X]) :
    coeffTurn σ (embed Q) = embed (Q.map σ.toRingHom) := by
  unfold coeffTurn embed
  rw [IsAlgClosure.equivOfEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl


end Koala29.Quad
end
end

section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Koala29.Quad
open MvPolynomial

private theorem var_zero_of_dvd {L : Type} [Field L]
    {P G : MvPolynomial (Fin 5) L} {i : Fin 5} (hG : G ≠ 0) (hP : P ∣ G)
    (h : G.degreeOf i = 0) : P.degreeOf i = 0 := by
  obtain ⟨Q,rfl⟩ := hP
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hG) (right_ne_zero_of_mul hG)] at h
  exact (Nat.add_eq_zero_iff.mp h).1

theorem static {L : Type} [Field L] {F V G D : MvPolynomial (Fin 5) L}
    (hm : ∀ P, P ∣ F → P.degreeOf 3 = 0 → P.degreeOf 4 = 0 → IsUnit P)
    (hG : G ≠ 0) (hV : V ≠ 0) (hD : D ≠ 0)
    (hDW : D.degreeOf 2 = 0) (hFW : 0 < F.degreeOf 2)
    (hGS : G.degreeOf 3 = 0) (hFT : F.degreeOf 4 = 0) (heq : F*V=G*D) : False := by
  have hF : F ≠ 0 := left_ne_zero_of_mul (heq.symm ▸ mul_ne_zero hG hD : F*V ≠ 0)
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := exists_dvd_and_dvd_of_dvd_mul (show F ∣ G*D from ⟨V,heq.symm⟩)
  have hPF : P ∣ F := ⟨Q,hPQ⟩
  have hu : IsUnit P :=
    hm P hPF (var_zero_of_dvd hG hP hGS) (var_zero_of_dvd hF hPF hFT)
  have hP0 : P.degreeOf 2 = 0 := var_zero_of_dvd one_ne_zero (hu.dvd) (degreeOf_one _)
  have hQ0 := var_zero_of_dvd hD hQ hDW
  rw [hPQ] at hFW
  exact (not_lt.mpr ((degreeOf_mul_le 2 P Q).trans (by rw [hP0,hQ0]))) hFW

end Koala29.Quad

end

section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1200000
noncomputable section
namespace Koala29.Quad
open MvPolynomial
open scoped Classical Pointwise

variable {L : Type} [Field L]

/-- Jet degree, derivative weight, and the two independent seed degrees. -/
private def bounded (F : MvPolynomial (Fin 5) L) (x a b : ℕ) :=
  ∀ m : Fin 5 →₀ ℕ, m ∈ F.support → m 0 + m 1 + m 2 ≤ x ∧ m 1 + 2*m 2 ≤ 2 ∧ m 3 ≤ a ∧ m 4 ≤ b

variable {F G : MvPolynomial (Fin 5) L} {x a b c d : ℕ}

private theorem bounded.w (hf : bounded F x a b) : degreeOf 2 F ≤ 1 :=
  degreeOf_le_iff.mpr fun m hm => by have h := (hf m hm).2.1; omega

private theorem lower {m : Fin 5 →₀ ℕ} (hm : m ∈ (pderiv 2 F).support) :
    m + Finsupp.single 2 1 ∈ F.support := by
  rw [mem_support_iff, coeff_pderiv] at hm
  exact mem_support_iff.mpr (left_ne_zero_of_mul hm)

private theorem lower_free (hf : degreeOf 2 F ≤ 1) : degreeOf 2 (pderiv 2 F) = 0 := by
  refine Nat.eq_zero_of_le_zero <| degreeOf_le_iff.mpr fun m hm => ?_
  have h := degreeOf_le_iff.mp hf _ (lower hm)
  simpa using h

private theorem lower_ne (hf : degreeOf 2 F ≤ 1) (hn : 0 < degreeOf 2 F) :
    pderiv 2 F ≠ 0 := by
  intro he
  refine hn.not_ge <| degreeOf_le_iff.mpr fun m hm => ?_
  have hw := degreeOf_le_iff.mp hf m hm
  by_contra! h
  let t := m - Finsupp.single 2 1
  have ht : t + Finsupp.single 2 1 = m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)
  have ht' : t 2 = 0 := by
    have e := DFunLike.congr_fun ht 2
    simp at e
    omega
  have hc := coeff_pderiv (i:=2) F t
  rw [he, ht, ht'] at hc
  exact mem_support_iff.mp hm (by simpa using hc.symm)

private theorem bounded.product (hf : bounded F 2 a b) (hg : bounded G 2 c d) :
    bounded (F * pderiv 2 G) 3 (a+c) (b+d) := by
  intro m hm
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  have h₁ := hf u hu
  have h₂ := hg _ (lower hv)
  simp [Finsupp.single_apply] at h₂
  simp only [Finsupp.add_apply]
  omega

private theorem bounded.swap (hf : bounded F x a b) (σ : L ≃+* L) :
    bounded (rename (Equiv.swap 3 4) (MvPolynomial.map σ.toRingHom F)) x b a := by
  intro m hm
  rw [support_rename_of_injective (Equiv.swap (3 : Fin 5) 4).injective,
    support_map_of_injective F σ.injective] at hm
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hm
  have he (i : Fin 5) := Finsupp.mapDomain_apply_of_injective
    (Equiv.swap (3 : Fin 5) 4).injective u i
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  have h₃ := he 3
  have h₄ := he 4
  rw [show Equiv.swap (3 : Fin 5) 4 0 = 0 by decide] at h₀
  rw [show Equiv.swap (3 : Fin 5) 4 1 = 1 by decide] at h₁
  rw [show Equiv.swap (3 : Fin 5) 4 2 = 2 by decide] at h₂
  rw [show Equiv.swap (3 : Fin 5) 4 3 = 4 by decide] at h₃
  rw [show Equiv.swap (3 : Fin 5) 4 4 = 3 by decide] at h₄
  rw [h₀,h₁,h₂,h₃,h₄]
  exact ⟨(hf u hu).1,(hf u hu).2.1,(hf u hu).2.2.2,(hf u hu).2.2.1⟩

private theorem eval_swap (σ : L ≃+* L) (p : Fin 5 → L)
    (ht : ∀ i : Fin 5, i ≠ 4 → σ (p i) = p (Equiv.swap 3 4 i))
    (hft : degreeOf 4 F = 0) (hf : eval p F = 0) :
    eval p (rename (Equiv.swap 3 4) (MvPolynomial.map σ.toRingHom F)) = 0 := by
  rw [eval_rename, eval_map]
  have he : eval₂ σ.toRingHom (p ∘ Equiv.swap 3 4) F = eval₂ σ.toRingHom (σ.toRingHom ∘ p) F := by
    apply eval₂_congr
    intro i m hi hm
    exact (ht i (by
      intro h
      subst i
      exact (Finsupp.mem_support_iff.mp hi)
        (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hft.le m (mem_support_iff.mpr hm))))).symm
  rw [he, ← eval₂_comp, hf, map_zero]

/-- When the second seed is absent, one conjugate eliminates the second jet.
Any common factor obstructing elimination would have both seed degrees zero. -/
theorem eliminate (σ : L ≃+* L) (hn : F ≠ 0)
    (hf : ∀ m : Fin 5 →₀ ℕ, m ∈ F.support → m 0 + m 1 + m 2 ≤ 2 ∧ m 1 + 2*m 2 ≤ 2 ∧ m 3 ≤ a ∧ m 4 ≤ 0)
    (hm : ∀ P, P ∣ F → degreeOf 3 P = 0 → degreeOf 4 P = 0 → IsUnit P) :
    ∃ H : MvPolynomial (Fin 5) L, H ≠ 0 ∧ degreeOf 2 H = 0 ∧
      (∀ m : Fin 5 →₀ ℕ, m ∈ H.support → m 0 + m 1 + m 2 ≤ 3 ∧ m 1 ≤ 2 ∧ m 3 ≤ a ∧ m 4 ≤ a) ∧
      ∀ p : Fin 5 → L, (∀ i : Fin 5, i ≠ 4 → σ (p i) = p (Equiv.swap 3 4 i)) →
        eval p F = 0 → eval p H = 0 := by
  have hF : bounded F 2 a 0 := hf
  by_cases hw : degreeOf 2 F = 0
  · refine ⟨F, hn, hw, ?_, fun _ _ h => h⟩
    intro m h
    have := hf m h
    omega
  let G := rename (Equiv.swap (3 : Fin 5) 4) (MvPolynomial.map σ.toRingHom F)
  have hG : bounded G 2 0 a := hF.swap σ
  have hG₀ : G ≠ 0 := by
    intro he
    apply hn
    have h := rename_injective (Equiv.swap (3 : Fin 5) 4) (Equiv.swap (3 : Fin 5) 4).injective (he.trans (map_zero _).symm)
    exact (MvPolynomial.mapEquiv _ σ).injective (h.trans (map_zero _).symm)
  have hft : degreeOf 4 F = 0 := Nat.eq_zero_of_le_zero
    (degreeOf_le_iff.mpr fun m hm => (hF m hm).2.2.2)
  have hgs : degreeOf 3 G = 0 := Nat.eq_zero_of_le_zero
    (degreeOf_le_iff.mpr fun m hm => (hG m hm).2.2.1)
  let H := F * pderiv 2 G - G * pderiv 2 F
  have h₀ : H ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have hD := lower_ne hF.w (Nat.pos_of_ne_zero hw)
    have hV : pderiv 2 G ≠ 0 := by
      intro hz
      exact mul_ne_zero hG₀ hD (he.symm.trans (by rw [hz,mul_zero]))
    exact Koala29.Quad.static hm hG₀ hV hD (lower_free hF.w) (Nat.pos_of_ne_zero hw) hgs hft he
  have hH : bounded H 3 a a := by
    have h₁ : bounded (F * pderiv 2 G) 3 a a := by simpa using hF.product hG
    have h₂ : bounded (G * pderiv 2 F) 3 a a := by simpa using hG.product hF
    intro m h
    exact (Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ h)).elim (h₁ m) (h₂ m)
  have hW : degreeOf 2 H = 0 := by
    by_contra hne
    have hz {U : MvPolynomial (Fin 5) L} (hU : degreeOf 2 U ≤ 1) : pderiv 2 (pderiv 2 U) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun h => mem_vars_iff_degreeOf_ne_zero.mp h (lower_free hU)
    apply lower_ne hH.w (Nat.pos_of_ne_zero hne)
    rw [show H = F * pderiv 2 G - G * pderiv 2 F from rfl, map_sub,
      pderiv_mul, pderiv_mul, hz hG.w, hz hF.w]
    ring
  refine ⟨H,h₀,hW,?_,?_⟩
  · intro m h
    have := hH m h
    omega
  · intro p hp he
    have hg : eval p G = 0 := eval_swap σ p hp hft he
    simp [H,he,hg]

end Koala29.Quad
end
end

section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 120000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.DivisorBox
open Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open MvPolynomial (degreeOf aeval)
open K1_14 (L liftPoly)
open Koala29.Quad (coeffTurn coeffTurn_embed)
open scoped Classical

private theorem quad_point {k : Type} [Field k] (σ : k ≃+* k) (Q : Polynomial k)
    (v : k) (n : ℕ) (h : Q.map σ.toRingHom = Q) (hv : σ v = v^n)
    (p : Fin 5 → Koala29.Quad.ambient k)
    (h₀ : p 0 = Koala29.Quad.embed Q) (h₁ : p 1 = Koala29.Quad.embed Q.derivative)
    (h₂ : p 2 = Koala29.Quad.embed (Polynomial.hasseDeriv 2 Q))
    (h₃ : p 3 = Koala29.Quad.embed (Polynomial.C v))
    (h₄ : p 4 = algebraMap (FractionRing (Polynomial k)) (Koala29.Quad.ambient k)
      ((algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.C v))^n)) :
    ∀ i : Fin 5, i ≠ 4 → coeffTurn σ (p i) = p (Equiv.swap 3 4 i) := by
  intro i hi
  fin_cases i
  · change coeffTurn σ (p 0) = p 0
    rw [h₀,coeffTurn_embed,h]
  · change coeffTurn σ (p 1) = p 1
    rw [h₁,coeffTurn_embed, ← Polynomial.derivative_map,h]
  · change coeffTurn σ (p 2) = p 2
    rw [h₂,coeffTurn_embed, ← Polynomial.hasseDeriv_map,h]
  · change coeffTurn σ (p 3) = p 4
    rw [h₃,h₄,coeffTurn_embed,Polynomial.map_C]
    change Koala29.Quad.embed (Polynomial.C (σ v)) = _
    rw [hv, Koala29.Quad.embed, map_pow (Polynomial.C : k →+* Polynomial k),
      map_pow (algebraMap (Polynomial k) (FractionRing (Polynomial k)))]
  · exact (hi rfl).elim

private def quadRaw {k : Type} [Field k] (Q : Polynomial k) (v : k) (n : ℕ) :
    Fin 5 → Koala29.Quad.ambient k :=
  let ι := algebraMap (Polynomial k) (FractionRing (Polynomial k))
  let s := ι (Polynomial.C v)
  fun i => algebraMap (FractionRing (Polynomial k)) (Koala29.Quad.ambient k)
    (![ι Q,ι Q.derivative,ι (Polynomial.hasseDeriv 2 Q),s,s^n] i)

private theorem quad_frob {k : Type} [Field k] (n : ℕ) [ExpChar k n] [PerfectRing k n]
    (Q : Polynomial k) (v : k) (h : Q.map (frobenius k n) = Q) :
    ∀ i : Fin 5, i ≠ 4 →
      coeffTurn (frobeniusEquiv k n) (quadRaw Q v n i) = quadRaw Q v n (Equiv.swap 3 4 i) :=
  quad_point (frobeniusEquiv k n) Q v n h (frobeniusEquiv_def k n v)
    (quadRaw Q v n) rfl rfl rfl rfl rfl

private theorem quad_conjugate {g J : Decoders} {w : K} {Γ : Finset K} {r : I → K}
    {B V : Polynomial K} {a : ℕ} (u : Quartz72.Input r g Γ B V J a w) {z : K} (hz : z ∈ Γ) :
    ∀ i : Fin 5, i ≠ 4 →
      coeffTurn (frobeniusEquiv L K1.p) (point g w z i) = point g w z (Equiv.swap 3 4 i) := by
  let Q := liftPoly (g z)
  let v := algebraMap K L (z-w)
  have he : point g w z = quadRaw Q v p7000 := rfl
  rw [he, show p7000 = K1.p from rfl]
  exact quad_frob K1.p Q v (u.fixedL hz)

theorem no_second_quad {g J : Decoders} {w : K} {Γ Δ : Finset K} {r : I → K}
    {B V : Polynomial K} {a : ℕ} {F : R}
    (u : Quartz72.Input r g Γ B V J a w) (hs : Δ ⊆ Γ)
    (hn : F ≠ 0) (hx : wt (jetF slots) F ≤ 2) (hy : wt (idxF slots) F ≤ 2)
    (ha : wt (seedF slots 0) F ≤ 20) (hb : wt (seedF slots 1) F = 0)
    (hm : ∀ D : R, D ∣ F → Iris71.Geo.Fixed D → IsUnit D)
    (hz : ∀ z ∈ Δ, aeval (point g w z) F = 0) :
    Δ.card ≤ 617000000000000 := by
  obtain ⟨H,hH,hW,hbnd,hvan⟩ := Koala29.Quad.eliminate (a:=20)
    (coeffTurn (frobeniusEquiv L K1.p)) hn
    (fun m h => ⟨(Finset.le_sup (f:=jetF slots) h).trans hx,
      (Finset.le_sup (f:=idxF slots) h).trans hy,
      (Finset.le_sup (f:=seedF slots 0) h).trans ha,
      (Finset.le_sup (f:=seedF slots 1) h).trans hb.le⟩)
    (fun D hd h₃ h₄ => hm D hd ⟨h₃,h₄⟩)
  refine no_second_cubic u hs hH hW
    (Finset.sup_le fun m h => (hbnd m h).1)
    (MvPolynomial.degreeOf_le_iff.mpr fun m h => (hbnd m h).2.1)
    (Finset.sup_le fun m h => (hbnd m h).2.2.1.trans (by decide : 20 ≤ 11000))
    (Finset.sup_le fun m h => (hbnd m h).2.2.2) ?_
  intro z h
  have he := hz z h
  rw [MvPolynomial.aeval_eq_eval] at he ⊢
  exact hvan _ (quad_conjugate u (hs h)) he

end Iris71.Geo.DivisorBox
end
end

section

/-!
Three polynomials of different degrees below the characteristic have independent
jets of orders 0, 1 and 2 at a transcendental point.  The factor of two in the
leading coefficient calculation is only used as a multiplier.
-/
namespace KoalaJetKernel

open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {k E : Type*} [Field k] [Field E]

private def det3 {R : Type*} [CommRing R] (a b c d e f g h i : R) : R :=
  a*e*i + b*f*g + c*d*h - a*f*h - b*d*i - c*e*g

private theorem det3_zero {a b c d e f g h i u v w : E}
    (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (h₁ : u*a + v*b + w*c = 0) (h₂ : u*d + v*e + w*f = 0)
    (h₃ : u*g + v*h + w*i = 0) :
    det3 a b c d e f g h i = 0 := by
  unfold det3
  rcases hn with hu | hv | hw
  · apply (mul_eq_zero.mp (show u * _ = 0 from ?_)).resolve_left hu
    linear_combination (e*i-f*h)*h₁ + (c*h-b*i)*h₂ + (b*f-c*e)*h₃
  · apply (mul_eq_zero.mp (show v * _ = 0 from ?_)).resolve_left hv
    linear_combination (f*g-d*i)*h₁ + (a*i-c*g)*h₂ + (c*d-a*f)*h₃
  · apply (mul_eq_zero.mp (show w * _ = 0 from ?_)).resolve_left hw
    linear_combination (d*h-e*g)*h₁ + (b*g-a*h)*h₂ + (a*e-b*d)*h₃

private noncomputable def weighted (n : ℕ) (f : k[X]) : k[X] := Polynomial.X^n * hasseDeriv n f

private theorem weighted_coeff (n : ℕ) (f : k[X]) (m : ℕ) :
    (weighted n f).coeff m = (m.choose n : k) * f.coeff m := by
  rw [weighted, coeff_X_pow_mul']
  split_ifs with h
  · rw [hasseDeriv_coeff, Nat.sub_add_cancel h]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

private theorem weighted_degree (n : ℕ) (f : k[X]) :
    (weighted n f).natDegree ≤ f.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [weighted_coeff, coeff_eq_zero_of_natDegree_lt hm, mul_zero]

private theorem triple_coeff (f g h : k[X]) (a b c : ℕ) :
    (weighted a f * weighted b g * weighted c h).coeff
      (f.natDegree + g.natDegree + h.natDegree) =
    ((f.natDegree.choose a : k) * f.leadingCoeff) *
      ((g.natDegree.choose b : k) * g.leadingCoeff) *
      ((h.natDegree.choose c : k) * h.leadingCoeff) := by
  have hab := natDegree_mul_le.trans
    (Nat.add_le_add (weighted_degree a f) (weighted_degree b g))
  rw [coeff_mul_add_eq_of_natDegree_le hab (weighted_degree c h),
      coeff_mul_add_eq_of_natDegree_le (weighted_degree a f) (weighted_degree b g)]
  simp only [weighted_coeff, coeff_natDegree]

private theorem twice_choose (n : ℕ) : 2 * (n.choose 2 : k) = (n : k)^2 - (n : k) := by
  cases n with
  | zero => simp
  | succ n =>
    have h : 2 * (n+1).choose 2 = (n+1)*n := by
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n 1).symm
    have h' : 2 * ((n+1).choose 2 : k) = ((n : k)+1)*n := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → k) h
    rw [h', Nat.cast_succ]
    ring

private noncomputable def wr (f g h : k[X]) : k[X] :=
  det3 (weighted 0 f) (weighted 1 f) (weighted 2 f)
       (weighted 0 g) (weighted 1 g) (weighted 2 g)
       (weighted 0 h) (weighted 1 h) (weighted 2 h)

private theorem wr_coeff (f g h : k[X]) :
    2 * (wr f g h).coeff (f.natDegree + g.natDegree + h.natDegree) =
    f.leadingCoeff * g.leadingCoeff * h.leadingCoeff *
      ((g.natDegree : k) - f.natDegree) *
      ((h.natDegree : k) - f.natDegree) *
      ((h.natDegree : k) - g.natDegree) := by
  simp only [wr, det3, coeff_sub, coeff_add, triple_coeff,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul]
  let t := f.leadingCoeff * g.leadingCoeff * h.leadingCoeff
  linear_combination
    t * ((h.natDegree : k) - g.natDegree) * (twice_choose (k := k) f.natDegree) +
    t * ((f.natDegree : k) - h.natDegree) * (twice_choose (k := k) g.natDegree) +
    t * ((g.natDegree : k) - f.natDegree) * (twice_choose (k := k) h.natDegree)

private theorem wr_zero (j : k[X] →+* E) (hj : Function.Injective j)
    {u v w : E} (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) {f g h : k[X]}
    (hf : u * j f + v * j (derivative f) + w * j (hasseDeriv 2 f) = 0)
    (hg : u * j g + v * j (derivative g) + w * j (hasseDeriv 2 g) = 0)
    (hh : u * j h + v * j (derivative h) + w * j (hasseDeriv 2 h) = 0) :
    wr f g h = 0 := by
  have H := det3_zero hn hf hg hh
  apply hj
  rw [map_zero]
  simp only [wr, det3, weighted, hasseDeriv_zero, hasseDeriv_one,
    LinearMap.id_apply, map_mul, map_add, map_sub, map_pow, pow_zero, pow_one, one_mul]
  unfold det3 at H
  linear_combination (j Polynomial.X)^3 * H

private theorem pick (S : Submodule k k[X]) (hs : 2 < Module.finrank k S) (a b : ℕ) :
    ∃ f ∈ S, f ≠ 0 ∧ f.natDegree ≠ a ∧ f.natDegree ≠ b := by
  let L : S →ₗ[k] k × k := ((lcoeff k a).prod (lcoeff k b)).comp S.subtype
  have hL : LinearMap.ker L ≠ ⊥ := by
    intro he
    have hr := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    exact hs.not_ge (by simpa [Module.finrank_prod] using hr)
  obtain ⟨f, hf, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hfn : (f : k[X]) ≠ 0 := fun e => hn (Subtype.ext e)
  have hc : ((f : k[X]).coeff a, (f : k[X]).coeff b) = (0, 0) := hf
  have ha := congrArg Prod.fst hc
  have hb := congrArg Prod.snd hc
  refine ⟨f, f.property, hfn, ?_, ?_⟩
  · intro e
    exact (leadingCoeff_ne_zero.mpr hfn) (by rw [leadingCoeff, e]; exact ha)
  · intro e
    exact (leadingCoeff_ne_zero.mpr hfn) (by rw [leadingCoeff, e]; exact hb)

/-- A nonzero linear relation on the first three jets at a transcendental point
cuts the space of polynomials of degree less than the characteristic down to
dimension at most two. -/
theorem finrank_le_two {p d : ℕ} [CharP k p] (j : k[X] →+* E)
    (hj : Function.Injective j) (hd : d < p)
    {u v w : E} (huvw : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (S : Submodule k k[X]) (hdeg : ∀ f ∈ S, f.natDegree ≤ d)
    (hvan : ∀ f ∈ S, u * j f + v * j (derivative f) + w * j (hasseDeriv 2 f) = 0) :
    Module.finrank k S ≤ 2 := by
  by_contra! hs
  obtain ⟨f, hf, hf₀, -, -⟩ := pick S hs 0 0
  obtain ⟨g, hg, hg₀, hgf, -⟩ := pick S hs f.natDegree f.natDegree
  obtain ⟨h, hh, hh₀, hhf, hhg⟩ := pick S hs f.natDegree g.natDegree
  have hcast (a b : k[X]) (ha : a ∈ S) (hb : b ∈ S) (hne : a.natDegree ≠ b.natDegree) :
      (a.natDegree : k) - b.natDegree ≠ 0 := by
    exact sub_ne_zero.mpr fun e => hne (CharP.natCast_injOn_Iio k p
      ((hdeg a ha).trans_lt hd) ((hdeg b hb).trans_lt hd) e)
  have hdet := wr_coeff f g h
  rw [wr_zero j hj huvw (hvan f hf) (hvan g hg) (hvan h hh), coeff_zero, mul_zero] at hdet
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (leadingCoeff_ne_zero.mpr hf₀) (leadingCoeff_ne_zero.mpr hg₀))
    (leadingCoeff_ne_zero.mpr hh₀)) (hcast g f hg hf hgf)) (hcast h f hh hf hhf))
    (hcast h g hh hg hhg)) hdet.symm

end KoalaJetKernel

end
section

/-! Common denominators for parameter-dependent linear systems at finitely many points. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace KoalaCramer

open Matrix MvPolynomial

variable {k V W ι : Type*} [Field k] [Fintype V]

/-- If a family of rows has trivial common kernel, a square submatrix is invertible.
The original row index need not be finite. -/
private theorem square [DecidableEq V] (A : W → V → k)
    (h : ∀ y : V → k, (∀ w, A w ⬝ᵥ y = 0) → y = 0) :
    ∃ f : V → W, (Matrix.of (fun i j => A (f i) j)).det ≠ 0 := by
  classical
  obtain ⟨κ, f, _, hspan, hli⟩ := exists_linearIndependent' k A
  letI : Finite κ := hli.finite
  letI : Fintype κ := Fintype.ofFinite κ
  let B : Matrix κ V k := Matrix.of (A ∘ f)
  have hker : LinearMap.ker B.mulVecLin = ⊥ := by
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro y hy
    apply h y
    intro w
    have hw : A w ∈ Submodule.span k (Set.range (A ∘ f)) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self w)
    generalize A w = t at hw ⊢
    induction hw using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact congrFun hy i
    | zero => simp
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
  have hc : LinearIndependent k B.col :=
    Matrix.mulVec_injective_iff.mp (LinearMap.ker_eq_bot.mp hker)
  have hn : Fintype.card V = Fintype.card κ := by
    apply Nat.le_antisymm
    · simpa only [Module.finrank_pi] using hc.fintype_card_le_finrank
    · simpa only [Module.finrank_pi] using hli.fintype_card_le_finrank
  let e : V ≃ κ := Fintype.equivOfCardEq hn
  refine ⟨f ∘ e, Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp ?_)⟩
  exact hli.comp e e.injective

private theorem degree_det [DecidableEq V] (A : Matrix V V (MvPolynomial (Fin 2) k))
    (i : Fin 2) (d : ℕ) (ha : ∀ v w, (A v w).degreeOf i ≤ d) :
    A.det.degreeOf i ≤ Fintype.card V * d := by
  classical
  rw [Matrix.det_apply]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro σ _
  have hp : degreeOf i (∏ v, A (σ v) v) ≤ Fintype.card V * d := by
    apply (degreeOf_prod_le _ _ _).trans
    calc
      _ ≤ ∑ _v : V, d := Finset.sum_le_sum (fun v _ => ha (σ v) v)
      _ = _ := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
    simpa [h, Units.smul_def, degreeOf_neg] using hp

/-- Cramer's identity holds at every evaluation, even at points where the chosen
minor vanishes. -/
private theorem cramer_eval [DecidableEq V]
    (A : Matrix V V (MvPolynomial (Fin 2) k)) (b : V → MvPolynomial (Fin 2) k)
    (t : Fin 2 → k) (x : V → k) (v : V)
    (h : ∀ i, ∑ j, eval t (A i j) * x j = eval t (b i)) :
    eval t (A.updateCol v b).det = x v * eval t A.det := by
  have he : A.map (eval t) *ᵥ x = eval t ∘ b := funext h
  rw [RingHom.map_det, RingHom.map_det]
  change ((A.updateCol v b).map (eval t)).det = x v * (A.map (eval t)).det
  rw [Matrix.map_updateCol, ← Matrix.cramer_apply, ← he, Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Combine the candidate solutions by constant linear combinations. At each step,
there is at most one forbidden coefficient for each point with nonzero second
denominator. -/
private theorem glue [Infinite k] (s : Finset ι) (u : ι → Fin 2 → k)
    (good : MvPolynomial (Fin 2) k → (V → MvPolynomial (Fin 2) k) → Prop)
    (hzero : good 0 0)
    (hadd : ∀ R P T Q c, good R P → good T Q →
      good (R + C c * T) (fun v => P v + C c * Q v))
    (hloc : ∀ z ∈ s, ∃ R P, good R P ∧ eval (u z) R ≠ 0) :
    ∃ R P, good R P ∧ ∀ z ∈ s, eval (u z) R ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, hzero, by simp⟩
  | @insert z t _ ih =>
    obtain ⟨R, P, hR, hr⟩ := ih (fun w hw => hloc w (Finset.mem_insert_of_mem hw))
    obtain ⟨T, Q, hT, ht⟩ := hloc z (Finset.mem_insert_self ..)
    let bad (w : ι) : k := -eval (u w) R / eval (u w) T
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert z t).image bad)
    refine ⟨_, _, hadd R P T Q c hR hT, ?_⟩
    intro w hw hf
    rw [map_add, map_mul, eval_C] at hf
    by_cases hw' : eval (u w) T = 0
    · rw [hw', mul_zero, add_zero] at hf
      rcases Finset.mem_insert.mp hw with rfl|h
      · exact ht hw'
      · exact hr w h hf
    · apply hc
      refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
      exact ((eq_div_iff hw').mpr (eq_neg_of_add_eq_zero_right hf)).symm

/-- A single common denominator for a family of uniquely solvable parameterized
linear systems. The coefficient and right-hand side bounds hold separately in
each variable. -/
theorem common [Infinite k] (s : Finset ι) (u : ι → Fin 2 → k)
    (M : V → W → MvPolynomial (Fin 2) k) (h : W → MvPolynomial (Fin 2) k)
    (x : ι → V → k) (d : Fin 2 → ℕ)
    (hM : ∀ v w i, (M v w).degreeOf i ≤ d i)
    (hh : ∀ w i, (h w).degreeOf i ≤ d i)
    (hx : ∀ z ∈ s, ∀ w, ∑ v, eval (u z) (M v w) * x z v = eval (u z) (h w))
    (hu : ∀ z ∈ s, ∀ y : V → k,
      (∀ w, ∑ v, eval (u z) (M v w) * y v = eval (u z) (h w)) → y = x z) :
    ∃ R : MvPolynomial (Fin 2) k, ∃ P : V → MvPolynomial (Fin 2) k,
      (∀ i, R.degreeOf i ≤ Fintype.card V * d i) ∧
      (∀ v i, (P v).degreeOf i ≤ Fintype.card V * d i) ∧
      (∀ z ∈ s, eval (u z) R ≠ 0) ∧
      ∀ z ∈ s, ∀ v, eval (u z) (P v) = x z v * eval (u z) R
    := by
  classical
  let good (R : MvPolynomial (Fin 2) k) (P : V → MvPolynomial (Fin 2) k) :=
    (∀ i, R.degreeOf i ≤ Fintype.card V * d i) ∧
    (∀ v i, (P v).degreeOf i ≤ Fintype.card V * d i) ∧
    ∀ z ∈ s, ∀ v, eval (u z) (P v) = x z v * eval (u z) R
  have hz : good 0 0 := by simp [good]
  have hmix : ∀ R P T Q c, good R P → good T Q →
      good (R + C c * T) (fun v => P v + C c * Q v) := by
    rintro R P T Q c ⟨hr, hp, ha⟩ ⟨ht, hq, hb⟩
    refine ⟨fun i => (degreeOf_add_le ..).trans
      (max_le (hr i) ((degreeOf_C_mul_le ..).trans (ht i))),
      fun v i => (degreeOf_add_le ..).trans
      (max_le (hp v i) ((degreeOf_C_mul_le ..).trans (hq v i))), ?_⟩
    intro z hzs v
    simp only [map_add, map_mul, ha z hzs v, hb z hzs v]
    ring
  have hloc : ∀ z ∈ s, ∃ R P, good R P ∧ eval (u z) R ≠ 0 := by
    intro z hzs
    let A (w : W) (v : V) := eval (u z) (M v w)
    have hk : ∀ y, (∀ w, A w ⬝ᵥ y = 0) → y = 0 := by
      intro y hy
      have hxy : x z + y = x z := by
        apply hu z hzs
        intro w
        change A w ⬝ᵥ (x z + y) = _
        rw [dotProduct_add, hy, add_zero]
        exact hx z hzs w
      exact add_left_cancel (hxy.trans (add_zero (x z)).symm)
    obtain ⟨f, hf⟩ := square A hk
    let B : Matrix V V (MvPolynomial (Fin 2) k) := Matrix.of (fun i j => M j (f i))
    let b (i : V) := h (f i)
    refine ⟨B.det, fun v => (B.updateCol v b).det, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun i => degree_det B i (d i) (fun v w => hM w (f v) i)
    · intro v i
      apply degree_det
      intro a c
      rw [Matrix.updateCol_apply]
      split
      · exact hh (f a) i
      · exact hM c (f a) i
    · exact fun w hw v => cramer_eval B b (u w) (x w) v (fun i => hx w hw (f i))
    · rw [RingHom.map_det]
      exact hf
  obtain ⟨R, P, ⟨hr, hp, ha⟩, he⟩ := glue s u good hz hmix hloc
  exact ⟨R, P, hr, hp, he, ha⟩

end KoalaCramer
end

end
section

namespace KoalaCramer

open MvPolynomial

variable {k E V W ι σ : Type*} [Field k] [Field E] [Algebra k E] [Fintype V]

/-- Apply a linear functional to the coefficients. -/
private noncomputable def project (φ : E →ₗ[k] k) (p : MvPolynomial σ E) :
    MvPolynomial σ k :=
  ∑ m ∈ p.support, monomial m (φ (p.coeff m))

private theorem project_degree (φ : E →ₗ[k] k) (p : MvPolynomial σ E) (i : σ) :
    (project φ p).degreeOf i ≤ p.degreeOf i := by
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le ?_)
  intro m hm
  by_cases h : φ (p.coeff m) = 0
  · simp [h]
  · rw [degreeOf_monomial_eq _ _ h]
    exact monomial_le_degreeOf i hm

private theorem project_mul (φ : E →ₗ[k] k) (a : E) (b : k) :
    φ (a * algebraMap k E b) = φ a * b := by
  rw [mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem project_eval (φ : E →ₗ[k] k) (p : MvPolynomial σ E) (u : σ → k) :
    eval u (project φ p) = φ (eval (algebraMap k E ∘ u) p) := by
  rw [project, map_sum, eval_eq _ p, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval_monomial, Finsupp.prod, ← project_mul]
  simp only [map_prod, map_pow, Function.comp_apply]

/-- The full algebraic dual separates vectors in any vector space over a field. -/
private theorem project_eq_iff (u : σ → k) (m : V → MvPolynomial σ E)
    (b : MvPolynomial σ E) (y : V → k) :
    (∀ φ : E →ₗ[k] k, ∑ v, eval u (project φ (m v)) * y v = eval u (project φ b)) ↔
      ∑ v, eval (algebraMap k E ∘ u) (m v) * algebraMap k E (y v) =
        eval (algebraMap k E ∘ u) b := by
  simp_rw [project_eval, ← project_mul, ← map_sum]
  constructor
  · intro h
    apply Module.eval_apply_injective k
    exact LinearMap.ext h
  · exact fun h φ ↦ congrArg φ h

/-- Common Cramer denominators over the base field for equations with extension
coefficients and base-field unknowns. No finiteness is required of the extension. -/
theorem «over» [Infinite k] (s : Finset ι) (u : ι → Fin 2 → k)
    (M : V → W → MvPolynomial (Fin 2) E) (h : W → MvPolynomial (Fin 2) E)
    (x : ι → V → k) (d : Fin 2 → ℕ)
    (hM : ∀ v w i, (M v w).degreeOf i ≤ d i)
    (hh : ∀ w i, (h w).degreeOf i ≤ d i)
    (hx : ∀ z ∈ s, ∀ w, ∑ v, eval (algebraMap k E ∘ u z) (M v w) * algebraMap k E (x z v) =
      eval (algebraMap k E ∘ u z) (h w))
    (hu : ∀ z ∈ s, ∀ y : V → k,
      (∀ w, ∑ v, eval (algebraMap k E ∘ u z) (M v w) * algebraMap k E (y v) =
        eval (algebraMap k E ∘ u z) (h w)) → y = x z) :
    ∃ R : MvPolynomial (Fin 2) k, ∃ P : V → MvPolynomial (Fin 2) k,
      (∀ i, R.degreeOf i ≤ Fintype.card V * d i) ∧
      (∀ v i, (P v).degreeOf i ≤ Fintype.card V * d i) ∧
      (∀ z ∈ s, eval (u z) R ≠ 0) ∧
      ∀ z ∈ s, ∀ v, eval (u z) (P v) = x z v * eval (u z) R := by
  refine common (W := W × (E →ₗ[k] k)) s u
    (fun v w ↦ project w.2 (M v w.1)) (fun w ↦ project w.2 (h w.1)) x d
    (fun v w i ↦ (project_degree _ _ i).trans (hM v w.1 i))
    (fun w i ↦ (project_degree _ _ i).trans (hh w.1 i)) ?_ ?_
  · rintro z hz ⟨w, φ⟩
    exact (project_eq_iff (u z) (fun v ↦ M v w) (h w) (x z)).mpr (hx z hz w) φ
  · intro z hz y hy
    refine hu z hz y fun w ↦ ?_
    exact (project_eq_iff (u z) (fun v ↦ M v w) (h w) y).mp fun φ ↦ hy (w, φ)

end KoalaCramer

end
section

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Koala29.Decode

open MvPolynomial
open scoped Classical

variable {E : Type} [Field E] {a b : ℕ}

private def seedPart (m : Fin 5 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![m 3, m 4]

private def piece (F : MvPolynomial (Fin 5) E) (p : (Fin 5 →₀ ℕ) → Prop) :
    MvPolynomial (Fin 2) E :=
  ∑ m ∈ F.support, if p m then monomial (seedPart m) (F.coeff m) else 0

private theorem piece_bound (F : MvPolynomial (Fin 5) E) (p : (Fin 5 →₀ ℕ) → Prop)
    (ha : degreeOf 3 F ≤ a) (hb : degreeOf 4 F ≤ b) :
    degreeOf 0 (piece F p) ≤ a ∧ degreeOf 1 (piece F p) ≤ b := by
  have bound (i : Fin 2) (d : ℕ) (h : ∀ m ∈ F.support, seedPart m i ≤ d) :
      degreeOf i (piece F p) ≤ d := by
    unfold piece
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)
    intro m hm
    by_cases hp : p m
    · rw [ite_eq_left hp, degreeOf_monomial_eq _ _ (mem_support_iff.mp hm)]
      exact h m hm
    · simp [hp]
  exact ⟨bound 0 a (degreeOf_le_iff.mp ha), bound 1 b (degreeOf_le_iff.mp hb)⟩

private theorem piece_ne_zero (F : MvPolynomial (Fin 5) E)
    (hx : ∀ m ∈ F.support, m 0 + m 1 + m 2 ≤ 1)
    (hw : ∃ m ∈ F.support, 1 < m 1 + 2 * m 2) :
    piece F (fun m => m 2 = 1) ≠ 0 := by
  obtain ⟨m, hm, hw⟩ := hw
  have hm' := hx m hm
  have hm2 : m 2 = 1 := by omega
  have hc : (piece F (fun m => m 2 = 1)).coeff (seedPart m) = F.coeff m := by
    unfold piece
    rw [coeff_sum, Finset.sum_eq_single_of_mem m hm]
    · simp [hm2]
    intro n hn hnm
    by_cases hn2 : n 2 = 1
    · have hn' := hx n hn
      have hd : seedPart n ≠ seedPart m := by
        intro he
        have h3 : n 3 = m 3 := congrArg (fun t : Fin 2 →₀ ℕ => t 0) he
        have h4 : n 4 = m 4 := congrArg (fun t : Fin 2 →₀ ℕ => t 1) he
        apply hnm
        ext i
        fin_cases i <;> simp <;> omega
      simp [hn2, hd]
    · simp [hn2]
  intro h
  exact mem_support_iff.mp hm (by simpa [h] using hc.symm)

/-- Split an affine polynomial into its three linear coefficients and its constant
part. The weighted support witness forces the third coefficient to be nonzero. -/
theorem linearize (F : MvPolynomial (Fin 5) E)
    (hx : ∀ m ∈ F.support, m 0 + m 1 + m 2 ≤ 1)
    (ha : degreeOf 3 F ≤ a) (hb : degreeOf 4 F ≤ b)
    (hw : ∃ m ∈ F.support, 1 < m 1 + 2 * m 2) :
    ∃ P Q R S : MvPolynomial (Fin 2) E,
      (degreeOf 0 P ≤ a ∧ degreeOf 1 P ≤ b) ∧
      (degreeOf 0 Q ≤ a ∧ degreeOf 1 Q ≤ b) ∧
      (degreeOf 0 R ≤ a ∧ degreeOf 1 R ≤ b) ∧
      (degreeOf 0 S ≤ a ∧ degreeOf 1 S ≤ b) ∧ R ≠ 0 ∧
      ∀ x : Fin 5 → E, eval x F = eval ![x 3,x 4] P * x 0 +
        eval ![x 3,x 4] Q * x 1 + eval ![x 3,x 4] R * x 2 + eval ![x 3,x 4] S := by
  refine ⟨piece F (fun m => m 0 = 1), piece F (fun m => m 1 = 1),
    piece F (fun m => m 2 = 1), piece F (fun m => m 0 + m 1 + m 2 = 0),
    piece_bound F _ ha hb, piece_bound F _ ha hb, piece_bound F _ ha hb,
    piece_bound F _ ha hb, piece_ne_zero F hx hw, ?_⟩
  intro x
  rw [eval_eq' x F]
  simp only [piece, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hm' := hx m hm
  have hcases :
      (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨
      (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) ∨ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0) := by omega
  rw [Fin.prod_univ_five]
  rcases hcases with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ <;>
    simp [h0, h1, h2, eval_monomial, Finsupp.prod_pow, Fin.prod_univ_two, seedPart] <;>
    ring

private def weight (q : ℕ) (m : Fin 2 →₀ ℕ) : ℕ := m 0 + q * m 1

private def along (q : ℕ) (R : MvPolynomial (Fin 2) E) : Polynomial E :=
  ∑ m ∈ R.support, Polynomial.monomial (weight q m) (R.coeff m)

private theorem weight_injective {q : ℕ} {m n : Fin 2 →₀ ℕ} (hm : m 0 < q)
    (hn : n 0 < q) (h : weight q n = weight q m) : n = m := by
  unfold weight at h
  have he : n 0 = m 0 := by
    have t := congrArg (fun v => v % q) h
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] using t
  have hf : n 1 = m 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
    (Nat.add_left_cancel (he ▸ h : m 0 + q * n 1 = m 0 + q * m 1))
  ext i
  fin_cases i <;> assumption

private theorem along_ne_zero {q : ℕ} (R : MvPolynomial (Fin 2) E) (hR : R ≠ 0)
    (ha : degreeOf 0 R < q) : along q R ≠ 0 := by
  obtain ⟨m, hm⟩ := support_nonempty.mpr hR
  have hc : (along q R).coeff (weight q m) = R.coeff m := by
    unfold along
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem m hm]
    · simp
    intro n hn hnm
    have hd : weight q n ≠ weight q m := fun he => hnm
      (weight_injective ((monomial_le_degreeOf 0 hm).trans_lt ha)
        ((monomial_le_degreeOf 0 hn).trans_lt ha) he)
    simp [Polynomial.coeff_monomial, Ne.symm hd]
  intro h
  exact mem_support_iff.mp hm (by rw [← hc, h, Polynomial.coeff_zero])

private theorem along_eval (q : ℕ) (R : MvPolynomial (Fin 2) E)
    (x : Fin 2 → E) (hx : x 1 = x 0 ^ q) : (along q R).eval (x 0) = eval x R := by
  rw [along, Polynomial.eval_finsetSum, eval_eq']
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [Polynomial.eval_monomial, weight, pow_add, pow_mul, Fin.prod_univ_two, hx]

private theorem along_degree (q : ℕ) (R : MvPolynomial (Fin 2) E)
    (ha : degreeOf 0 R ≤ a) (hb : degreeOf 1 R ≤ b) :
    (along q R).natDegree ≤ a + q * b := by
  unfold along
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  exact (Polynomial.natDegree_monomial_le _).trans
    (Nat.add_le_add (degreeOf_le_iff.mp ha m hm) (Nat.mul_le_mul_left q (degreeOf_le_iff.mp hb m hm)))

/-- Root bound on the graph of the power map for distinct first coordinates. -/
theorem seed_zeros_general {ι : Type} {q : ℕ} (T : Finset ι) (u : ι → Fin 2 → E)
    (hu : Set.InjOn (fun z => u z 0) (↑T : Set ι))
    (hp : ∀ z ∈ T, u z 1 = (u z 0)^q)
    (R : MvPolynomial (Fin 2) E) (hR : R ≠ 0)
    (ha : degreeOf 0 R ≤ a) (hb : degreeOf 1 R ≤ b) (haq : a < q) :
    (T.filter fun z => eval (u z) R = 0).card ≤ a + q * b := by
  have hn := along_ne_zero R hR (ha.trans_lt haq)
  refine le_trans ?_ (along_degree q R ha hb)
  refine le_trans ?_ (Polynomial.card_roots' (along q R))
  refine le_trans ?_ (Multiset.toFinset_card_le _)
  refine Finset.card_le_card_of_injOn (fun z => u z 0) ?_ ?_
  · intro z hz
    obtain ⟨hz, hzero⟩ := Finset.mem_filter.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr
      ((along_eval q R (u z) (hp z hz)).trans hzero))
  · exact hu.mono fun _ hz => (Finset.mem_filter.mp hz).1

theorem seed_zeros {ι : Type} (T : Finset ι) (u : ι → Fin 2 → E)
    (hu : Set.InjOn (fun z => u z 0) (↑T : Set ι))
    (hp : ∀ z ∈ T, u z 1 = (u z 0)^2130706433)
    (R : MvPolynomial (Fin 2) E) (hR : R ≠ 0)
    (ha : degreeOf 0 R ≤ a) (hb : degreeOf 1 R ≤ b) (hab : a + 11*b ≤ 42) :
    (T.filter fun z => eval (u z) R = 0).card ≤ 7000000000 := by
  exact (seed_zeros_general T u hu hp R hR ha hb (by omega)).trans (by omega)

end Koala29.Decode

end
end
section

namespace Koala29

open Finset Polynomial

variable {k I ι : Type} [Field k] [Fintype I]

private noncomputable def cutAt (V : Submodule k (Polynomial k)) (x : k) : Submodule k (Polynomial k) :=
  V ⊓ LinearMap.ker (Polynomial.aeval x).toLinearMap

private theorem finiteOfDegree {V : Submodule k (Polynomial k)} {D : ℕ}
    (hd : ∀ f ∈ V, f.natDegree ≤ D) : Module.Finite k V := by
  have hle : V ≤ Polynomial.degreeLT k (D + 1) := by
    intro f hf
    exact Polynomial.mem_degreeLT.mpr
      (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le (hd f hf))))
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private theorem oneHit (grid : I → k) (hinj : Function.Injective grid)
    (hc : Fintype.card I = 262144) (T : Finset ι) (hits : ι → Finset I)
    (hh : ∀ z ∈ T, 178180 ≤ (hits z).card) (U : ι → Submodule k (Polynomial k))
    {d : ℕ} (hr : ∀ z ∈ T, Module.finrank k (U z) ≤ d + 1)
    (hd : ∀ z ∈ T, ∀ f ∈ U z, f.natDegree ≤ 136864) :
    ∃ i : I, ∃ s : Finset ι, s ⊆ T ∧ 20*T.card ≤ 127*s.card ∧
      (∀ z ∈ s, i ∈ hits z) ∧
      (∀ z ∈ s, Module.finrank k (cutAt (U z) (grid i)) ≤ d) := by
  classical
  let G (z : ι) (i : I) := i ∈ hits z ∧ Module.finrank k (cutAt (U z) (grid i)) ≤ d
  have many : ∀ z ∈ T, 41316 ≤ ((univ : Finset I).bipartiteAbove G z).card := by
    intro z hz
    have mass := hh z hz
    by_cases h0 : U z = ⊥
    · have sub : hits z ⊆ (univ : Finset I).bipartiteAbove G z := by
        intro i hi
        refine mem_filter.mpr ⟨mem_univ _, hi, ?_⟩
        rw [h0, cutAt, bot_inf_eq, finrank_bot]
        exact Nat.zero_le d
      exact le_trans (by omega : 41316 ≤ (hits z).card) (card_le_card sub)
    obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have : Module.Finite k (U z) := finiteOfDegree (hd z hz)
    let bad := (hits z).filter fun i => f.eval (grid i) = 0
    have hb : bad.card ≤ 136864 := by
      rw [← card_image_of_injective bad hinj]
      refine le_trans (Polynomial.card_le_degree_of_subset_roots (p := f) ?_) (hd z hz f hf)
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (Polynomial.mem_roots hne).mpr (mem_filter.mp hi).2
    have sub : ((hits z).filter fun i => ¬ f.eval (grid i) = 0) ⊆
        (univ : Finset I).bipartiteAbove G z := by
      intro i hi
      obtain ⟨hmem,hnot⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_univ _, hmem, ?_⟩
      have strict : cutAt (U z) (grid i) < U z := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro he
        exact hnot (LinearMap.mem_ker.mp (he hf).2)
      exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt strict).trans_le (hr z hz))
    apply le_trans _ (card_le_card sub)
    have he := Finset.card_filter_add_card_filter_not (s := hits z) (fun i => f.eval (grid i) = 0)
    unfold bad at hb
    omega
  have hn : (univ : Finset I).Nonempty := by
    rw [← card_pos,card_univ,hc]
    decide
  obtain ⟨i,_,hmax⟩ := exists_max_image univ (fun i => (T.bipartiteBelow G i).card) hn
  have hcount := Finset.card_mul_le_card_mul G many hmax
  rw [card_univ,hc] at hcount
  refine ⟨i, T.bipartiteBelow G i, filter_subset _ _, ?_, ?_, ?_⟩
  · omega
  · exact fun z hz => (mem_filter.mp hz).2.1
  · exact fun z hz => (mem_filter.mp hz).2.2

theorem twoHits (grid : I → k) (hinj : Function.Injective grid)
    (hc : Fintype.card I = 262144) (T : Finset ι) (hits : ι → Finset I)
    (hh : ∀ z ∈ T, 178180 ≤ (hits z).card) (U : ι → Submodule k (Polynomial k))
    (hr : ∀ z ∈ T, Module.finrank k (U z) ≤ 2)
    (hd : ∀ z ∈ T, ∀ f ∈ U z, f.natDegree ≤ 136864) :
    ∃ i j : I, ∃ s : Finset ι, s ⊆ T ∧ 400*T.card ≤ 16129*s.card ∧
      (∀ z ∈ s, i ∈ hits z ∧ j ∈ hits z) ∧
      (∀ z ∈ s, ∀ f ∈ U z, f.eval (grid i) = 0 → f.eval (grid j) = 0 → f = 0) := by
  obtain ⟨i,t,ht,ct,hi,hr'⟩ := oneHit (d := 1) grid hinj hc T hits hh U hr hd
  let V := fun z => cutAt (U z) (grid i)
  have hd' : ∀ z ∈ t, ∀ f ∈ V z, f.natDegree ≤ 136864 :=
    fun z hz f hf => hd z (ht hz) f hf.1
  obtain ⟨j,s,hs,cs,hj,hr''⟩ := oneHit (d := 0) grid hinj hc t hits
    (fun z hz => hh z (ht hz)) V hr' hd'
  refine ⟨i,j,s,hs.trans ht,by omega,fun z hz => ⟨hi z (hs hz),hj z hz⟩,?_⟩
  intro z hz f hf hfi hfj
  have : Module.Finite k (cutAt (V z) (grid j)) :=
    finiteOfDegree (D := 136864) (fun g hg => hd' z (hs hz) g hg.1)
  have hzero : cutAt (V z) (grid j) = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hr'' z hz))
  have hmem : f ∈ cutAt (V z) (grid j) :=
    ⟨⟨hf, LinearMap.mem_ker.mpr hfi⟩, LinearMap.mem_ker.mpr hfj⟩
  rwa [hzero,Submodule.mem_bot] at hmem

end Koala29

end
section

/-!
A bidegree Bézout bound for evaluations at points with distinct first coordinates.
We compare the rank of evaluation on a rectangle of monomials with the rank
of the multiples of the two equations inside that rectangle.
-/

noncomputable section
namespace Aster71
open MvPolynomial Module
namespace BiBezout

abbrev Poly (k : Type*) [Field k] := MvPolynomial (Fin 2) k

def indices (a b : ℕ) : Set (Fin 2 →₀ ℕ) := {m | m 0 ≤ a ∧ m 1 ≤ b}

def indicesEquiv (a b : ℕ) : indices a b ≃ Fin (a+1) × Fin (b+1) where
  toFun m := (⟨m.val 0, Nat.lt_succ_of_le m.property.1⟩, ⟨m.val 1, Nat.lt_succ_of_le m.property.2⟩)
  invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.1.val, ij.2.val], by
    simpa [indices] using And.intro (Nat.le_of_lt_succ ij.1.isLt) (Nat.le_of_lt_succ ij.2.isLt)⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv ij := by
    ext <;> simp

instance indicesFinite (a b : ℕ) : Fintype (indices a b) :=
  Fintype.ofEquiv _ (indicesEquiv a b).symm

variable {k ι : Type*} [Field k]

def rect (k : Type*) [Field k] (a b : ℕ) : Submodule k (Poly k) :=
  restrictSupport k (indices a b)

instance rectFinite (a b : ℕ) : Module.Finite k (rect k a b) :=
  Module.Finite.of_basis (basisRestrictSupport k (indices a b))

theorem dim_rect (a b : ℕ) : finrank k (rect k a b) = (a+1)*(b+1) := by
  rw [rect, Module.finrank_eq_card_basis (basisRestrictSupport k (indices a b)),
    Fintype.card_congr (indicesEquiv a b)]
  simp

theorem mem_rect {a b : ℕ} {F : Poly k} :
    F ∈ rect k a b ↔ F.degreeOf 0 ≤ a ∧ F.degreeOf 1 ≤ b := by
  rw [rect, mem_restrictSupport_iff, degreeOf_le_iff, degreeOf_le_iff]
  exact ⟨fun h => ⟨fun _ hm => (h hm).1, fun _ hm => (h hm).2⟩,
    fun h _ hm => ⟨h.1 _ hm, h.2 _ hm⟩⟩

def times (F : Poly k) {a b : ℕ} (ha : F.degreeOf 0 ≤ a) (hb : F.degreeOf 1 ≤ b)
    (c d : ℕ) : rect k c d →ₗ[k] rect k (a+c) (b+d) :=
  ((LinearMap.mulLeft k F).comp (rect k c d).subtype).codRestrict _ (fun P =>
    mem_rect.mpr ⟨(degreeOf_mul_le 0 F P.val).trans (Nat.add_le_add ha (mem_rect.mp P.property).1),
      (degreeOf_mul_le 1 F P.val).trans (Nat.add_le_add hb (mem_rect.mp P.property).2)⟩)

def evalMap (T : Finset ι) (J : ι → Fin 2 → k) (a b : ℕ) :
    rect k a b →ₗ[k] (T → k) :=
  LinearMap.pi fun i => (aeval (J i.val)).toLinearMap.comp (rect k a b).subtype

theorem evalMap_apply {T : Finset ι} {J : ι → Fin 2 → k} {a b : ℕ}
    (P : rect k a b) (i : T) :
    evalMap T J a b P i = eval (J i.val) P.val := by
  change aeval (J i.val) P.val = _
  rw [aeval_eq_eval]

theorem eval_surjective {T : Finset ι} {J : ι → Fin 2 → k}
    (hinj : Set.InjOn (fun i => J i 0) (↑T : Set ι))
    {a b : ℕ} (ha : T.card ≤ a) (hb : T.card ≤ b) :
    Function.Surjective (evalMap T J a b) := by
  classical
  let ξ : T → k := fun i => J i.val 0
  have hξ : Function.Injective ξ := by
    intro i j hij
    exact Subtype.ext (hinj i.property j.property hij)
  let L : T → T → Poly k := fun i j => C ((ξ i - ξ j)⁻¹) * (MvPolynomial.X 0 - C (ξ j))
  let P : T → Poly k := fun i => ∏ j ∈ Finset.univ.erase i, L i j
  have deg (i : T) (r : Fin 2) : (P i).degreeOf r ≤ T.card := by
    refine (degreeOf_prod_le r (Finset.univ.erase i) (L i)).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
        apply Finset.sum_le_sum
        intro j _
        refine (degreeOf_mul_le r _ _).trans ?_
        rw [degreeOf_C, zero_add]
        refine (degreeOf_sub_le r _ _).trans ?_
        simp [degreeOf_C, degreeOf_X]
        split <;> decide
      _ ≤ T.card := by simp [Finset.card_erase_of_mem]
  have at_self (i : T) : eval (J i.val) (P i) = 1 := by
    unfold P
    rw [map_prod]
    refine Finset.prod_eq_one ?_
    intro j hj
    have ne := sub_ne_zero.mpr (hξ.ne (Finset.ne_of_mem_erase hj).symm)
    simp only [L, map_mul, map_sub, eval_C, eval_X]
    exact inv_mul_cancel₀ ne
  have at_other (i j : T) (h : i ≠ j) : eval (J j.val) (P i) = 0 := by
    unfold P
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ j⟩) ?_
    simp [L, ξ]
  intro w
  refine ⟨⟨∑ i, C (w i) * P i, ?_⟩, ?_⟩
  · apply Submodule.sum_mem
    intro i _
    exact mem_rect.mpr ⟨(degreeOf_C_mul_le _ _ _).trans ((deg i 0).trans ha),
      (degreeOf_C_mul_le _ _ _).trans ((deg i 1).trans hb)⟩
  · funext j
    rw [evalMap_apply]
    simp only [map_sum, map_mul, eval_C]
    rw [Finset.sum_eq_single j]
    · rw [at_self, mul_one]
    · intro i _ hij
      rw [at_other i j hij, mul_zero]
    · simp

def within (F : Poly k) {c d A B : ℕ}
    (ha : F.degreeOf 0 + c ≤ A) (hb : F.degreeOf 1 + d ≤ B) :
    rect k c d →ₗ[k] rect k A B :=
  ((LinearMap.mulLeft k F).comp (rect k c d).subtype).codRestrict _ (fun P =>
    mem_rect.mpr ⟨(degreeOf_mul_le 0 F P.val).trans
      ((Nat.add_le_add_left (mem_rect.mp P.property).1 _).trans ha),
      (degreeOf_mul_le 1 F P.val).trans
      ((Nat.add_le_add_left (mem_rect.mp P.property).2 _).trans hb)⟩)

theorem cancel_mem {F W : Poly k} (hF : F ≠ 0) {t : ℕ}
    (h : F * W ∈ rect k (F.degreeOf 0 + t) (F.degreeOf 1 + t)) :
    W ∈ rect k t t := by
  by_cases hw : W = 0
  · rw [hw]
    exact Submodule.zero_mem _
  rw [mem_rect, degreeOf_mul_eq hF hw, degreeOf_mul_eq hF hw] at h
  exact mem_rect.mpr ⟨Nat.le_of_add_le_add_left h.1, Nat.le_of_add_le_add_left h.2⟩

theorem count {U V W D : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup D]
    [Module k U] [Module k V] [Module k W] [Module k D]
    [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    (ψ : U →ₗ[k] V) (φ : V →ₗ[k] W) (ε : W →ₗ[k] D)
    (hψ : LinearMap.ker φ ≤ LinearMap.range ψ)
    (hφ : LinearMap.range φ ≤ LinearMap.ker ε)
    (hε : Function.Surjective ε) :
    finrank k D + finrank k V ≤ finrank k W + finrank k U := by
  have h₁ := (Submodule.finrank_mono hψ).trans ψ.finrank_range_le
  have h₂ := Submodule.finrank_mono hφ
  have h₃ := φ.finrank_range_add_finrank_ker
  have h₄ := ε.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hε, finrank_top] at h₄
  omega

theorem arith (a b c d t : ℕ)
    (h : t + ((c+t+1)*(d+t+1) + (a+t+1)*(b+t+1)) ≤
      (a+c+t+1)*(b+d+t+1) + (t+1)*(t+1)) :
    t ≤ a*d + b*c := by
  rw [show (a+c+t+1)*(b+d+t+1) + (t+1)*(t+1) =
    a*d+b*c + ((c+t+1)*(d+t+1) + (a+t+1)*(b+t+1)) by ring] at h
  exact Nat.le_of_add_le_add_right h

theorem sharp {F G : Poly k} {T : Finset ι} {J : ι → Fin 2 → k}
    (hF : F ≠ 0) (hcop : IsRelPrime F G)
    (hinj : Set.InjOn (fun i => J i 0) (↑T : Set ι))
    (hf : ∀ i ∈ T, eval (J i) F = 0) (hg : ∀ i ∈ T, eval (J i) G = 0) :
    T.card ≤ F.degreeOf 0 * G.degreeOf 1 + F.degreeOf 1 * G.degreeOf 0 := by
  let a := F.degreeOf 0
  let b := F.degreeOf 1
  let c := G.degreeOf 0
  let d := G.degreeOf 1
  let t := T.card
  let ψ : rect k t t →ₗ[k] rect k (c+t) (d+t) × rect k (a+t) (b+t) :=
    (times G le_rfl le_rfl t t).prod (times F le_rfl le_rfl t t)
  let f : rect k (c+t) (d+t) →ₗ[k] rect k (a+c+t) (b+d+t) :=
    within F (by dsimp [a]; omega) (by dsimp [b]; omega)
  let g : rect k (a+t) (b+t) →ₗ[k] rect k (a+c+t) (b+d+t) :=
    within G (by dsimp [c]; omega) (by dsimp [d]; omega)
  let φ : (rect k (c+t) (d+t) × rect k (a+t) (b+t)) →ₗ[k] rect k (a+c+t) (b+d+t) :=
    f.comp (LinearMap.fst k _ _) - g.comp (LinearMap.snd k _ _)
  let ε := evalMap T J (a+c+t) (b+d+t)
  have hφ : LinearMap.range φ ≤ LinearMap.ker ε := by
    rintro _ ⟨⟨U,V⟩,rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    unfold ε
    rw [evalMap_apply]
    change eval (J i.val) (F * U.val - G * V.val) = 0
    rw [map_sub, map_mul, map_mul, hf _ i.property, hg _ i.property, zero_mul, zero_mul, sub_zero]
  have hψ : LinearMap.ker φ ≤ LinearMap.range ψ := by
    rintro ⟨U,V⟩ h
    rw [LinearMap.mem_ker] at h
    have eq : F * U.val = G * V.val := by
      apply sub_eq_zero.mp
      exact congrArg Subtype.val h
    obtain ⟨W,hW⟩ := hcop.dvd_of_dvd_mul_left (show F ∣ G * V.val from ⟨U.val, eq.symm⟩)
    have hw : W ∈ rect k t t := cancel_mem hF (by rw [← hW]; exact V.property)
    refine ⟨⟨W,hw⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change G * W = U.val
      apply mul_left_cancel₀ hF
      rw [eq, hW, mul_left_comm F G]
    · exact hW.symm
  have hε : Function.Surjective ε := eval_surjective hinj (by unfold t; omega) (by unfold t; omega)
  have h := count ψ φ ε hψ hφ hε
  rw [finrank_pi, Fintype.card_coe, finrank_prod, dim_rect, dim_rect, dim_rect, dim_rect] at h
  exact arith a b c d t h

end BiBezout

variable {k ι : Type*} [Field k] {F G : MvPolynomial (Fin 2) k}
    {a b c d : ℕ} {T : Finset ι} {J : ι → Fin 2 → k}

/-- At most `a*d+b*c` points with distinct first coordinates can be common zeros
of relatively prime polynomials of bidegrees bounded by `(a,b)` and `(c,d)`. -/
theorem biBezout (hF : F ≠ 0) (_hG : G ≠ 0) (hcop : IsRelPrime F G)
    (ha : F.degreeOf 0 ≤ a) (hb : F.degreeOf 1 ≤ b)
    (hc : G.degreeOf 0 ≤ c) (hd : G.degreeOf 1 ≤ d)
    (hinj : Set.InjOn (fun i => J i 0) (↑T : Set ι))
    (hf : ∀ i ∈ T, eval (J i) F = 0) (hg : ∀ i ∈ T, eval (J i) G = 0) :
    T.card ≤ a*d+b*c :=
  (BiBezout.sharp hF hcop hinj hf hg).trans
    (Nat.add_le_add (Nat.mul_le_mul ha hd) (Nat.mul_le_mul hb hc))

/-- The same estimate expressed by excluding a common prime divisor. -/
theorem biBezout_prime (hF : F ≠ 0) (hG : G ≠ 0)
    (hcop : ∀ P, Prime P → P ∣ F → P ∣ G → False)
    (ha : F.degreeOf 0 ≤ a) (hb : F.degreeOf 1 ≤ b)
    (hc : G.degreeOf 0 ≤ c) (hd : G.degreeOf 1 ≤ d)
    (hinj : Set.InjOn (fun i => J i 0) (↑T : Set ι))
    (hf : ∀ i ∈ T, eval (J i) F = 0) (hg : ∀ i ∈ T, eval (J i) G = 0) :
    T.card ≤ a*d+b*c :=
  biBezout hF hG ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hF).mpr
    (fun P hP hQ hp => hcop P hp hP hQ)) ha hb hc hd hinj hf hg

end Aster71
end

end
section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option linter.all false

namespace Aster71
open MvPolynomial Finset
open scoped Classical

namespace BiHits

variable {k ι I : Type*} [Field k] [Fintype I]

/-- Discard indices that vanish on a whole set and find a dense remaining row. -/
theorem dense (S : Finset ι) (R : ι → I → Prop) (bad : I → Prop)
    (hn : Fintype.card I = 262144)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (univ.filter fun i => R x i ∧ R y i).card ≤ 136864)
    (hh : ∀ x ∈ S, 178180 ≤ (univ.filter fun i => R x i).card)
    (hb : ∀ i, bad i → ∀ x ∈ S, R x i)
    (hs : 123 < S.card) :
    ∃ i, ¬ bad i ∧ 12*S.card ≤ 25*(S.filter fun x => R x i).card := by
  let f (i : I) := (S.filter fun x => R x i).card
  have lower : S.card * 178180 ≤ ∑ i, f i := by
    calc
      S.card * 178180 = ∑ _x ∈ S, (178180 : ℕ) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ S, (univ.filter fun i => R x i).card := sum_le_sum hh
      _ = ∑ i, f i := by simp only [f,card_filter]; rw [sum_comm]
  have pair : (∑ i, f i*f i) ≤ S.card*(S.card*136864+125280) := by
    calc
      _ = ∑ x ∈ S, ∑ y ∈ S, (univ.filter fun i => R x i ∧ R y i).card := by
        simp only [f,card_filter,sum_mul,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => ?_
        by_cases h : R x i <;> simp [h]
      _ ≤ ∑ x ∈ S, ∑ y ∈ S, (136864 + if y = x then 125280 else 0) := by
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        by_cases h : y = x
        · rw [if_pos h]
          exact (card_filter_le ..).trans (by rw [card_univ,hn])
        rw [if_neg h,add_zero]
        exact hp x hx y hy (Ne.symm h)
      _ = _ := by
        simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',ite_true]
        rw [sum_congr (s₁:=S) rfl (g:=fun _ => 125280) (by intro i hi; simp [hi]),
          sum_const,smul_eq_mul,mul_add]
  by_contra! h
  have row (i : I) : 37*S.card*f i ≤ 25*(f i*f i)+12*(S.card*S.card) := by
    by_cases hi : bad i
    · have hfull : f i = S.card := congrArg card (filter_true_of_mem (fun x hx => hb i hi x hx))
      rw [hfull]
      exact le_of_eq (by ring)
    have hf : f i ≤ S.card := card_filter_le _ _
    have h' : 25*f i ≤ 12*S.card := (h i hi).le
    nlinarith [Nat.mul_le_mul_left (S.card - f i) h']
  have agg := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,smul_eq_mul,card_univ,hn] at agg
  have hm : 124 ≤ S.card := hs
  linarith only [Nat.mul_le_mul_left S.card hm, Nat.mul_le_mul_left (37*S.card) lower,
    agg,pair,hm]

/-- Every prime polynomial spends a positive unit of the bidegree budget. -/
theorem positive {P : MvPolynomial (Fin 2) k} {A B : ℕ}
    (hA : 124 ≤ A) (hB : 124 ≤ B) (hp : Prime P) :
    124 ≤ P.degreeOf 0 * B + P.degreeOf 1 * A := by
  have nz : P.vars.Nonempty := by
    by_contra hn
    have he : P = C (P.coeff 0) := vars_eq_empty_iff_eq_C.mp (not_nonempty_iff_eq_empty.mp hn)
    have h0 : P.coeff 0 ≠ 0 := by
      intro h
      exact hp.ne_zero (he.trans (by rw [h,map_zero]))
    exact hp.not_unit (he.symm ▸ (isUnit_iff_ne_zero.mpr h0).map C)
  obtain ⟨i,hi⟩ := nz
  have hd : 0 < P.degreeOf i := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)
  fin_cases i
  · exact le_trans (Nat.mul_le_mul hd hB) (Nat.le_add_right ..)
  · exact le_trans (Nat.mul_le_mul hd hA) (Nat.le_add_left ..)

end BiHits
end Aster71

namespace Aster71
open MvPolynomial Finset
open scoped Classical

namespace BiHits
variable {k ι I : Type*} [Field k] [Fintype I]

def Bezout (k ι : Type*) [Field k] : Prop :=
  ∀ {F G : MvPolynomial (Fin 2) k} {a b c d : ℕ} {T : Finset ι} {J : ι → Fin 2 → k},
    F ≠ 0 → G ≠ 0 → (∀ P, Prime P → P ∣ F → P ∣ G → False) →
    F.degreeOf 0 ≤ a → F.degreeOf 1 ≤ b → G.degreeOf 0 ≤ c → G.degreeOf 1 ≤ d →
    Set.InjOn (fun i => J i 0) (↑T : Set ι) →
    (∀ i ∈ T, eval (J i) F = 0) → (∀ i ∈ T, eval (J i) G = 0) →
    T.card ≤ a*d+b*c

variable (T : Finset ι) (J : ι → Fin 2 → k) (H : I → MvPolynomial (Fin 2) k)
    {A B : ℕ} (hA : 124 ≤ A) (hB : 124 ≤ B)
    (hn : Fintype.card I = 262144)
    (hinj : Set.InjOn (fun x => J x 0) (↑T : Set ι))
    (hdeg : ∀ i, degreeOf 0 (H i) ≤ A ∧ degreeOf 1 (H i) ≤ B)
    (hpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      (univ.filter fun i => eval (J x) (H i) = 0 ∧ eval (J y) (H i) = 0).card ≤ 136864)
    (hhit : ∀ x ∈ T, 178180 ≤ (univ.filter fun i => eval (J x) (H i) = 0).card)

include hA hB hn hinj hdeg hpair hhit

/-- For a prime curve, select an equation not containing it and apply Bézout. -/
theorem onPrime (bez : Bezout k ι) {P : MvPolynomial (Fin 2) k} (hp : Prime P)
    {S : Finset ι} (hs : S ⊆ T) (hz : ∀ x ∈ S, eval (J x) P = 0) :
    12*S.card ≤ 25*(P.degreeOf 0 * B + P.degreeOf 1 * A) := by
  by_cases h : 123 < S.card
  · obtain ⟨i,hi,hm⟩ := dense S (fun x i => eval (J x) (H i) = 0) (fun i => P ∣ H i)
      hn (fun x hx y hy => hpair x (hs hx) y (hs hy)) (fun x hx => hhit x (hs hx))
      (fun i hd x hx => by
        have hq := map_dvd (eval (J x)) hd
        rw [hz x hx,zero_dvd_iff] at hq
        exact hq) h
    let U := S.filter fun x => eval (J x) (H i) = 0
    have hU : U ⊆ S := filter_subset _ _
    have hg : H i ≠ 0 := by
      intro e
      exact hi (e.symm ▸ dvd_zero P)
    have hc (Q : MvPolynomial (Fin 2) k) (hq : Prime Q) (h1 : Q ∣ P) (h2 : Q ∣ H i) : False :=
      hi ((hq.irreducible.dvd_symm hp.irreducible h1).trans h2)
    have hb : U.card ≤ P.degreeOf 0 * B + P.degreeOf 1 * A :=
      bez (T:=U) (J:=J) hp.ne_zero hg hc le_rfl le_rfl (hdeg i).1 (hdeg i).2
        (hinj.mono (show (↑U : Set ι) ⊆ ↑T from fun _ hu => hs (hU hu)))
        (fun x hx => hz x (hU hx)) (fun _ hx => (mem_filter.mp hx).2)
    exact hm.trans (Nat.mul_le_mul_left 25 hb)
  have hp' := positive hA hB hp
  omega

/-- Factor a nonzero equation and pay separately for its prime components. -/
theorem onPolynomial (bez : Bezout k ι) (F : MvPolynomial (Fin 2) k) (hf : F ≠ 0) :
    12*(T.filter fun x => eval (J x) F = 0).card ≤
      25*(F.degreeOf 0 * B + F.degreeOf 1 * A) := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ u hu =>
    have he : (T.filter fun x => eval (J x) u = 0) = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (hu.map (eval (J x))).ne_zero (mem_filter.mp hx).2
    rw [he,card_empty,mul_zero]
    exact Nat.zero_le _
  | h₃ f p hf' hp ih =>
    let U := T.filter fun x => eval (J x) p = 0
    let V := T.filter fun x => eval (J x) f = 0
    have hu : 12*U.card ≤ 25*(p.degreeOf 0*B+p.degreeOf 1*A) :=
      onPrime T J H hA hB hn hinj hdeg hpair hhit bez hp (filter_subset _ _)
        (fun _ hx => (mem_filter.mp hx).2)
    have hv : 12*V.card ≤ 25*(f.degreeOf 0*B+f.degreeOf 1*A) := ih hf'
    have sub : (T.filter fun x => eval (J x) (p*f) = 0) ⊆ U ∪ V := by
      intro x hx
      obtain ⟨hx,hz⟩ := mem_filter.mp hx
      rw [map_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hx,h⟩) (fun h => mem_filter.mpr ⟨hx,h⟩))
    have hc := (card_le_card sub).trans (card_union_le U V)
    rw [degreeOf_mul_eq hp.ne_zero hf',degreeOf_mul_eq hp.ne_zero hf',add_mul,add_mul]
    omega

theorem bound (bez : Bezout k ι) : 144*T.card ≤ 1250*A*B := by
  by_cases h : 123 < T.card
  · obtain ⟨i,hi,hm⟩ := dense T (fun x i => eval (J x) (H i) = 0) (fun i => H i = 0)
      hn hpair hhit (fun i he x _ => by rw [he,map_zero]) h
    have ht := onPolynomial T J H hA hB hn hinj hdeg hpair hhit bez (H i) hi
    have h0 := Nat.mul_le_mul_right B (hdeg i).1
    have h1 := Nat.mul_le_mul_right A (hdeg i).2
    rw [Nat.mul_comm B A] at h1
    rw [Nat.mul_assoc 1250]
    omega
  have hp := Nat.mul_le_mul hA hB
  rw [Nat.mul_assoc 1250]
  omega

end BiHits
end Aster71

namespace Aster71
open MvPolynomial Finset
open scoped Classical

/-- An incidence bound for a bivariate family with bounded pairwise overlap. -/
theorem biHits {k ι I : Type*} [Field k] [Fintype I]
    (T : Finset ι) (J : ι → Fin 2 → k) (H : I → MvPolynomial (Fin 2) k)
    {A B : ℕ} (hA : 124 ≤ A) (hB : 124 ≤ B)
    (hn : Fintype.card I = 262144)
    (hinj : Set.InjOn (fun x => J x 0) (↑T : Set ι))
    (hdeg : ∀ i, degreeOf 0 (H i) ≤ A ∧ degreeOf 1 (H i) ≤ B)
    (hpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      (univ.filter fun i => eval (J x) (H i) = 0 ∧ eval (J y) (H i) = 0).card ≤ 136864)
    (hhit : ∀ x ∈ T, 178180 ≤ (univ.filter fun i => eval (J x) (H i) = 0).card) :
    144*T.card ≤ 1250*A*B := by
  apply BiHits.bound T J H hA hB hn hinj hdeg hpair hhit
  intro F G a b c d U K
  exact biBezout_prime (F:=F) (G:=G) (a:=a) (b:=b) (c:=c) (d:=d) (T:=U) (J:=K)

end Aster71

end
section
/- A differential equation linear in three successive jets. -/
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace Koala29.LinearJet
open Finset MvPolynomial
open scoped Classical Polynomial
variable {k E I ι : Type} [Field k] [Field E] [Algebra k E]
variable {n : ℕ}
local notation "Bi" => MvPolynomial (Fin 2)
local notation "atSeed" => MvPolynomial.eval

def unpack (k : Type) [Field k] (n : ℕ) : (Fin n → k) →ₗ[k] Polynomial k :=
  (Polynomial.degreeLT k n).subtype.comp (Polynomial.degreeLTEquiv k n).symm.toLinearMap

theorem unpack_inj : Function.Injective (unpack k n) := by
  intro x y h
  apply (Polynomial.degreeLTEquiv k n).symm.injective
  exact Subtype.ext h

theorem unpack_mem (y : Fin n → k) : unpack k n y ∈ Polynomial.degreeLT k n :=
  ((Polynomial.degreeLTEquiv k n).symm y).property

theorem unpack_eq {f : Polynomial k} (hf : f ∈ Polynomial.degreeLT k n) :
    unpack k n (Polynomial.degreeLTEquiv k n ⟨f,hf⟩) = f := by
  simp [unpack]

theorem coord_sum (T : Polynomial k →ₗ[k] E) (x : Fin n → k) :
    ∑ v, T (unpack k n (Pi.single v 1)) * algebraMap k E (x v) = T (unpack k n x) := by
  have hv : (∑ v, x v • (Pi.single v 1 : Fin n → k)) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, apply_ite, mul_ite]
  calc
    _ = T (unpack k n (∑ v, x v • (Pi.single v 1 : Fin n → k))) := by
      rw [map_sum,map_sum]
      exact Finset.sum_congr rfl fun v hv => by
        rw [map_smul,map_smul,Algebra.smul_def,mul_comm]
    _ = T (unpack k n x) := by rw [hv]

def op (j : Polynomial k →ₐ[k] E) (a b c : E) : Polynomial k →ₗ[k] E :=
  a • j.toLinearMap + b • (j.toLinearMap.comp Polynomial.derivative) +
    c • (j.toLinearMap.comp (Polynomial.hasseDeriv 2))

theorem op_apply (j : Polynomial k →ₐ[k] E) (a b c : E) (f : Polynomial k) :
    op j a b c f =
      a * j f + b * j (Polynomial.derivative f) + c * j (Polynomial.hasseDeriv 2 f) :=
  rfl

def mult (P Q R : Bi E) (j : Polynomial k →ₐ[k] E) (f : Polynomial k) :=
  P * C (j f) + Q * C (j (Polynomial.derivative f)) + R * C (j (Polynomial.hasseDeriv 2 f))

theorem mult_deg (P Q R : Bi E) (j : Polynomial k →ₐ[k] E) (f : Polynomial k)
    {i : Fin 2} {m : ℕ} (p : P.degreeOf i ≤ m) (q : Q.degreeOf i ≤ m) (r : R.degreeOf i ≤ m) :
    (mult P Q R j f).degreeOf i ≤ m :=
  (degreeOf_add_le _ _ _).trans (max_le
    ((degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_mul_C_le _ _ _).trans p) ((degreeOf_mul_C_le _ _ _).trans q)))
    ((degreeOf_mul_C_le _ _ _).trans r))

theorem sampled [Infinite k] (s : Finset ι) (u : ι → Fin 2 → k)
    (j : Polynomial k →ₐ[k] E) (P Q R S : Bi E)
    (c r : Bool → k) (f : ι → Polynomial k) (d : Fin 2 → ℕ)
    (hp : ∀ i, degreeOf i P ≤ d i) (hq : ∀ i, degreeOf i Q ≤ d i)
    (hr : ∀ i, degreeOf i R ≤ d i) (hs : ∀ i, degreeOf i S ≤ d i)
    (hz : ∀ z ∈ s, f z ∈ Polynomial.degreeLT k n)
    (law : ι → Polynomial k →ₗ[k] E)
    (he : ∀ z ∈ s, law z = op j (atSeed (algebraMap k E ∘ u z) P)
        (atSeed (algebraMap k E ∘ u z) Q) (atSeed (algebraMap k E ∘ u z) R))
    (hl : ∀ z ∈ s, law z (f z) = -atSeed (algebraMap k E ∘ u z) S)
    (hits : ∀ z ∈ s, ∀ i, (f z).eval (c i) = r i)
    (uniq : ∀ z ∈ s, ∀ p ∈ Polynomial.degreeLT k n, law z p = 0 →
      (∀ i, p.eval (c i) = 0) → p = 0) :
    ∃ D : Bi k, ∃ A : Fin n → Bi k,
      (∀ i, D.degreeOf i ≤ n * d i) ∧
      (∀ v i, (A v).degreeOf i ≤ n * d i) ∧
      (∀ z ∈ s, atSeed (u z) D ≠ 0) ∧
      ∀ z ∈ s, ∀ t : k, ∑ v : Fin n, atSeed (u z) (A v) * t ^ v.val =
        (f z).eval t * atSeed (u z) D := by
  let x (z : ι) : Fin n → k :=
    if h : f z ∈ Polynomial.degreeLT k n then Polynomial.degreeLTEquiv k n ⟨f z,h⟩ else 0
  have hx (z) (h : z ∈ s) : unpack k n (x z) = f z := by
    simp only [x, dif_pos (hz z h), unpack_eq]
  let M (v : Fin n) : Option Bool → Bi E
    | none => mult P Q R j (unpack k n (Pi.single v 1))
    | some i => C (algebraMap k E ((c i)^v.val))
  let rhs : Option Bool → Bi E
    | none => -S
    | some i => C (algebraMap k E (r i))
  have hM (v w i) : degreeOf i (M v w) ≤ d i := by
    cases w with
    | none => exact mult_deg _ _ _ _ _ (hp i) (hq i) (hr i)
    | some t => simp only [M, degreeOf_C, Nat.zero_le]
  have hrhs (w i) : degreeOf i (rhs w) ≤ d i := by
    cases w <;> simp [rhs, hs i]
  have equations (z) (hw : z ∈ s) (y : Fin n → k) :
      (∀ w : Option Bool, ∑ v, atSeed (algebraMap k E ∘ u z) (M v w) * algebraMap k E (y v) =
        atSeed (algebraMap k E ∘ u z) (rhs w)) ↔
      law z (unpack k n y) = -atSeed (algebraMap k E ∘ u z) S ∧
        ∀ i, (unpack k n y).eval (c i) = r i := by
    have hnone :
        ∑ v, atSeed (algebraMap k E ∘ u z) (M v none) * algebraMap k E (y v) =
          law z (unpack k n y) := by
      rw [← coord_sum (law z) y]
      apply Finset.sum_congr rfl
      intro v hv
      rw [he z hw]
      simp only [M, mult, map_add, map_mul, eval_C, op_apply]
    have hsome (i) :
        ∑ v, atSeed (algebraMap k E ∘ u z) (M v (some i)) * algebraMap k E (y v) =
          algebraMap k E ((unpack k n y).eval (c i)) := by
      rw [Polynomial.eval_eq_sum_degreeLTEquiv (unpack_mem y), map_sum]
      have hd : Polynomial.degreeLTEquiv k n ⟨unpack k n y, unpack_mem y⟩ = y :=
        (Polynomial.degreeLTEquiv k n).apply_symm_apply _
      rw [hd]
      exact Finset.sum_congr rfl fun v hv => by simp [M, mul_comm]
    constructor
    · intro hall
      refine ⟨?_,fun i => ?_⟩
      · simpa only [hnone,rhs,map_neg] using hall none
      · apply (algebraMap k E).injective
        simpa only [hsome,rhs,eval_C] using hall (some i)
    · rintro ⟨h1,h2⟩ (_ | i)
      · rw [hnone,h1]; simp [rhs]
      · rw [hsome,h2]; simp [rhs]
  have sol (z) (hw : z ∈ s) := (equations z hw (x z)).mpr (by
    rw [hx z hw]; exact ⟨hl z hw, hits z hw⟩)
  obtain ⟨D,A,hD,hA,hne,hpoint⟩ := KoalaCramer.over s u M rhs x d hM hrhs sol
    (by
      intro z hw y h
      obtain ⟨h1,h2⟩ := (equations z hw y).mp h
      apply unpack_inj
      rw [hx z hw]
      apply sub_eq_zero.mp
      refine uniq z hw _ ((Polynomial.degreeLT k n).sub_mem (unpack_mem _) (hz _ hw)) ?_ ?_
      · rw [map_sub,h1,hl z hw,sub_self]
      · intro i
        rw [Polynomial.eval_sub,h2,hits z hw,sub_self])
  refine ⟨D,A,by simpa using hD,by simpa using hA,hne,?_⟩
  intro z hw t
  rw [Polynomial.eval_eq_sum_degreeLTEquiv (hz z hw), Finset.sum_mul]
  exact sum_congr rfl fun v hv => by
    rw [hpoint z hw v]
    simp only [x,dif_pos (hz z hw)]
    ring

theorem product_cap {a b : ℕ} (hab : a+11*b ≤ 64) : max 1 a * max 1 b ≤ 93 := by
  have : b ≤ 5 := by omega
  interval_cases b <;> norm_num <;> omega

variable [Fintype I]

theorem pair_hits (f : ι → Polynomial k) (grid word : I → k)
    (hg : Function.Injective grid) {z w : ι}
    (hd : (f z).natDegree ≤ 136864) (hd' : (f w).natDegree ≤ 136864)
    (hn : f z ≠ f w) :
    (univ.filter (fun i => (f z).eval (grid i) = word i ∧
      (f w).eval (grid i) = word i)).card ≤ 136864 := by
  let S := univ.filter fun i => (f z).eval (grid i) = word i ∧ (f w).eval (grid i) = word i
  have hs : (S.image grid).val ⊆ (f z - f w).roots := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ S.image grid from hx)
    obtain ⟨_,h₀,h₁⟩ := mem_filter.mp hi
    rw [Polynomial.mem_roots (sub_ne_zero.mpr hn),Polynomial.IsRoot.def,
      Polynomial.eval_sub,h₀,h₁,sub_self]
  change S.card ≤ _
  rw [← card_image_of_injective _ hg]
  exact (Polynomial.card_le_degree_of_subset_roots hs).trans
    ((Polynomial.natDegree_sub_le _ _).trans (max_le hd hd'))

theorem sparse (t : Finset ι) (u : ι → Fin 2 → k)
    (f : ι → Polynomial k) (grid word : I → k)
    (D : Bi k) (A : Fin 136865 → Bi k)
    (hinj : Function.Injective grid) (hc : Fintype.card I = 262144)
    (hU : Set.InjOn (fun z => u z 0) (↑t : Set ι))
    (hf : Set.InjOn f (↑t : Set ι))
    (hd : ∀ z ∈ t, (f z).natDegree ≤ 136864)
    (hh : ∀ z ∈ t, 178180 ≤ (univ.filter fun i => (f z).eval (grid i) = word i).card)
    (a b : ℕ) (hab : a+11*b ≤ 64)
    (hD : ∀ i, D.degreeOf i ≤ 136865 * ![a,b] i)
    (hA : ∀ v i, (A v).degreeOf i ≤ 136865 * ![a,b] i)
    (hne : ∀ z ∈ t, atSeed (u z) D ≠ 0)
    (hsum : ∀ z ∈ t, ∀ x : k, ∑ v : Fin 136865, atSeed (u z) (A v) * x ^ v.val =
        (f z).eval x * atSeed (u z) D) :
    144*t.card ≤ 1250 * 136865 * 136865 * 93 := by
  let H := fun i => (∑ v : Fin 136865, A v * C (grid i ^ v.val)) - D * C (word i)
  have hdeg (i : I) (j : Fin 2) : degreeOf j (H i) ≤ 136865 * max 1 (![a,b] j) := by
    apply le_trans _ (Nat.mul_le_mul_left 136865 (le_max_right 1 _))
    apply (degreeOf_sub_le j _ _).trans
    refine max_le ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
      ((degreeOf_mul_C_le _ _ _).trans (hD _))
    exact fun v _ => (degreeOf_mul_C_le _ _ _).trans (hA v _)

  have he (z) (hz : z ∈ t) (i : I) :
      atSeed (u z) (H i) = 0 ↔ (f z).eval (grid i) = word i := by
    simp only [H,map_sub,map_sum,map_mul,eval_C,hsum z hz,sub_eq_zero]
    rw [mul_comm (atSeed (u z) D),mul_left_inj' (hne z hz)]
  have hbase := Aster71.biHits t u H (A := 136865 * max 1 a) (B := 136865 * max 1 b)
    (by have := le_max_left 1 a; omega) (by have := le_max_left 1 b; omega)
    hc hU (fun i => ⟨hdeg i 0,hdeg i 1⟩)
    (by
      intro z hz w hw hzw
      have hwz : f z ≠ f w := fun h => hzw (hf hz hw h)
      simpa only [he z hz,he w hw] using pair_hits f grid word hinj (hd z hz) (hd w hw) hwz)
    (fun z hz => by simpa only [he z hz] using hh z hz)
  refine hbase.trans ?_
  calc
    _ = 1250 * 136865 * 136865 * (max 1 a * max 1 b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (product_cap hab)


theorem enough [Infinite k] [CharP k 2130706433]
    (grid word : I → k) (hinj : Function.Injective grid) (hc : Fintype.card I = 262144)
    (T : Finset ι) (u : ι → Fin 2 → k) (f : ι → Polynomial k)
    (hU : Set.InjOn (fun z => u z 0) (↑T : Set ι))
    (hf : Set.InjOn f (↑T : Set ι))
    (hd : ∀ z ∈ T, (f z).natDegree ≤ 136864)
    (hh : ∀ z ∈ T, 178180 ≤ (univ.filter fun i => (f z).eval (grid i) = word i).card)
    (j : Polynomial k →ₐ[k] E) (hj : Function.Injective j)
    (P Q R S : Bi E) (a b : ℕ) (hab : a+11*b ≤ 64)
    (hp : degreeOf 0 P ≤ a ∧ degreeOf 1 P ≤ b)
    (hq : degreeOf 0 Q ≤ a ∧ degreeOf 1 Q ≤ b)
    (hr : degreeOf 0 R ≤ a ∧ degreeOf 1 R ≤ b)
    (hs : degreeOf 0 S ≤ a ∧ degreeOf 1 S ≤ b)
    (hn : ∀ z ∈ T, atSeed (algebraMap k E ∘ u z) R ≠ 0)
    (hl : ∀ z ∈ T, op j (atSeed (algebraMap k E ∘ u z) P)
        (atSeed (algebraMap k E ∘ u z) Q) (atSeed (algebraMap k E ∘ u z) R)
        (f z) = -atSeed (algebraMap k E ∘ u z) S) :
    T.card ≤ 616980000000000 := by
  let law := fun z => op j (atSeed (algebraMap k E ∘ u z) P)
    (atSeed (algebraMap k E ∘ u z) Q) (atSeed (algebraMap k E ∘ u z) R)

  let W := fun z => Polynomial.degreeLT k 136865 ⊓ LinearMap.ker (law z)
  have hdeg (z) (_ : z ∈ T) (p) (hp : p ∈ W z) : p.natDegree ≤ 136864 := by
    have ha := Polynomial.mem_degreeLT.mp hp.1
    by_cases h : p = 0
    · simp [h]
    exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h).mpr ha)
  have hfin (z) (hz : z ∈ T) : Module.finrank k (W z) ≤ 2 := by
    exact KoalaJetKernel.finrank_le_two j.toRingHom hj (by decide : 136864 < 2130706433)
      (u := atSeed (algebraMap k E ∘ u z) P) (v := atSeed (algebraMap k E ∘ u z) Q)
      (Or.inr (Or.inr (hn z hz))) (W z) (hdeg z hz)
      (fun p hp => LinearMap.mem_ker.mp hp.2)
  let hits := fun z => univ.filter fun i => (f z).eval (grid i) = word i
  obtain ⟨i,l,s,sub,cnt,hhl,hu⟩ := Koala29.twoHits grid hinj hc T hits hh W hfin hdeg

  let c := fun w : Bool => if w then grid i else grid l
  let r := fun w : Bool => if w then word i else word l
  have di (F : Bi E) (h : degreeOf 0 F ≤ a ∧ degreeOf 1 F ≤ b) :
      ∀ v, degreeOf v F ≤ ![a,b] v := by
    intro v
    fin_cases v
    · exact h.1
    · exact h.2
  obtain ⟨D,A,hD,hA,hne,hsum⟩ := sampled (n:=136865) s u j P Q R S c r f ![a,b]
    (di _ hp) (di _ hq) (di _ hr) (di _ hs)
    (fun z hz => Polynomial.mem_degreeLT.mpr
      (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le (hd _ (sub hz))))))
    law (fun _ _ => rfl) (fun z hz => hl z (sub hz))
    (by
      intro z hz w
      cases w
      · exact (mem_filter.mp (hhl z hz).2).2
      · exact (mem_filter.mp (hhl z hz).1).2)
    (fun z hz p hp hv hm =>
      hu z hz p ⟨hp,LinearMap.mem_ker.mpr hv⟩ (hm true) (hm false))
  have hsp := sparse s u f grid word D A hinj hc
    (fun _ hz _ hw => hU (sub hz) (sub hw))
    (fun _ hz _ hw => hf (sub hz) (sub hw))
    (fun _ hz => hd _ (sub hz)) (fun _ hz => hh _ (sub hz))
    a b hab hD hA hne hsum
  omega


theorem bound [Infinite k] [CharP k 2130706433]
    (grid word : I → k) (hinj : Function.Injective grid) (hc : Fintype.card I = 262144)
    (T : Finset ι) (u : ι → Fin 2 → k) (f : ι → Polynomial k)
    (hU : Set.InjOn (fun z => u z 0) (↑T : Set ι))
    (hFrob : ∀ z ∈ T, u z 1 = (u z 0)^2130706433)
    (hf : Set.InjOn f (↑T : Set ι))
    (hd : ∀ z ∈ T, (f z).natDegree ≤ 136864)
    (hh : ∀ z ∈ T, 178180 ≤ (univ.filter fun i => (f z).eval (grid i) = word i).card)
    (j : Polynomial k →ₐ[k] E) (hj : Function.Injective j)
    (F : MvPolynomial (Fin 5) E)
    (hx : ∀ m ∈ F.support, m 0 + m 1 + m 2 ≤ 1)
    (hab : degreeOf 3 F + 11*degreeOf 4 F ≤ 64)
    (hw : ∃ m ∈ F.support, 1 < m 1 + 2 * m 2)
    (hv : ∀ z ∈ T, MvPolynomial.eval
      ![j (f z), j (Polynomial.derivative (f z)), j (Polynomial.hasseDeriv 2 (f z)),
        algebraMap k E (u z 0), algebraMap k E (u z 1)] F = 0) :
    T.card ≤ 617000000000000 := by
  obtain ⟨P,Q,R,S,hp,hq,hr,hs,hn,he⟩ := Koala29.Decode.linearize F hx le_rfl le_rfl hw
  let e := fun z => algebraMap k E ∘ u z
  have he₀ : Set.InjOn (fun z => e z 0) (↑T : Set ι) :=
    fun _ hz _ hw eq => hU hz hw ((algebraMap k E).injective eq)

  have he₁ (z) (hz : z ∈ T) : e z 1 = (e z 0)^2130706433 := by
    simp only [e,Function.comp_apply,hFrob z hz,map_pow]
  have bad := Koala29.Decode.seed_zeros_general T e he₀ he₁ R hn hr.1 hr.2 (by omega)
  let U := T.filter fun z => atSeed (e z) R ≠ 0
  have sub : U ⊆ T := filter_subset _ _
  have good := enough grid word hinj hc U u f
    (fun _ hz _ hw => hU (sub hz) (sub hw))
    (fun _ hz _ hw => hf (sub hz) (sub hw))
    (fun _ hz => hd _ (sub hz)) (fun _ hz => hh _ (sub hz))
    j hj P Q R S _ _ hab hp hq hr hs (fun _ hz => (mem_filter.mp hz).2) (by
      intro z hz
      have hg : ![algebraMap k E (u z 0),algebraMap k E (u z 1)] = algebraMap k E ∘ u z := by
        funext i
        fin_cases i <;> rfl
      have hvz := hv z (sub hz)
      rw [he] at hvz
      let v := ![algebraMap k E (u z 0),algebraMap k E (u z 1)]
      change op j (atSeed v P) (atSeed v Q) (atSeed v R) (f z) + atSeed v S = 0 at hvz
      dsimp only [v] at hvz
      rw [hg] at hvz
      exact eq_neg_of_add_eq_zero_left hvz)
  have heq : (T.filter fun z => atSeed (e z) R = 0).card + U.card = T.card :=
    card_filter_add_card_filter_not (s:=T) (fun z => atSeed (e z) R = 0)
  omega


end Koala29.LinearJet
end
end
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
/- AtlasQuillFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
variable {r : I → K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
/-- Any nonconstant slope occupies at least one unit of the total degree. -/
theorem slope_degree (H : Law) : degreeOf 1 H ≤ jetDegree H :=
  degreeOf_le_iff.mpr fun e he => (Nat.le_add_left _ _).trans (Quartz72.jet_index he)

theorem quartic_rest (q : Input r g Γ B₁ V₁ J a s)
    (pk : Agreement g s Γ h) (hh : h ≤ 5516) (hs : Δ ⊆ Γ) (hn : G ≠ 0)
    (hx₅ : jetDegree G ≤ 5) (hz₀ : 4 < jetDegree G → degreeOf 3 G = 0)
    (hv : degreeOf 1 G ≤ 1) (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G ≤ 7)
    (hc : Counts g Δ G) (b : ℕ) (hb₀ : 4 ≤ b) (hd : degreeOf 3 G ≤ b) :
    Δ.card ≤ 392000*(Soft.Twist.p*b+30100)+296000000000 := by
  by_cases hl : degreeOf 1 G = 0
  · have hu := scalar q hs hn ((Quartz72.degree0_jetDegree G).trans hx₅) hl ha hb hc
    exact hu.trans (le_trans (b:=392000*(Soft.Twist.p*4+30100)+296000000000)
      (by norm_num [Soft.Twist.p]) (by gcongr))
  by_cases hg0 : degreeOf 3 G = 0
  · have hu := active q pk hh hs ((Quartz72.degree0_jetDegree G).trans hx₅)
      (show degreeOf 1 G = 1 by omega) ha hg0 hc
    exact hu.trans (le_trans (b:=392000*(Soft.Twist.p*4+30100)+296000000000)
      (by norm_num [Soft.Twist.p]) (by gcongr))
  have hx : jetDegree G ≤ 4 := le_of_not_gt (fun h => hg0 (hz₀ h))
  obtain ⟨H,⟨W,rfl⟩,hi,hv'⟩ := capture (show degreeOf 1 G = 1 by omega)
  have hw := right_ne_zero_of_mul hn
  have he : jetDegree (H*W) = jetDegree H + jetDegree W :=
    weightedTotalDegree_mul _ H W hi.ne_zero hw
  rw [he] at hx
  rw [degreeOf_mul_eq hi.ne_zero hw] at hv ha hb hd
  let A := Δ.filter (fun z => eval (Quartz72.point g z) W = 0)
  let U := Δ.filter (fun z => ¬ eval (Quartz72.point g z) W = 0)
  have hA : A.card ≤ 296000000000 := by
    have h₃ := slope_degree H
    have hE : Quartz72.seedDegree W ≤ 14914945356 := by
      unfold Quartz72.seedDegree Soft.Twist.p
      omega
    have h₀ := q.value_small ((filter_subset ..).trans hs) hw
      ((Quartz72.degree0_jetDegree W).trans (show jetDegree W ≤ 3 by omega))
      (by omega) (by unfold Soft.Twist.p;omega) hE (by decide) (by decide)
      (fun _ hz => (mem_filter.mp hz).2) (Γ:=A)
    omega
  have hc' : Counts g U H := by
    intro z hz
    have hz' := hc z (mem_filter.mp hz).1
    rw [map_mul] at hz'
    exact (mul_eq_zero.mp hz').resolve_right (mem_filter.mp hz).2
  have hT : U.card ≤ 392000*(Soft.Twist.p*b+30100) := by
    have hsub : U ⊆ Γ := (filter_subset ..).trans hs
    by_cases hg : degreeOf 3 H = 0
    · refine (active q pk hh hsub ((Quartz72.degree0_jetDegree H).trans (by omega))
        hv' (by omega) hg hc').trans ?_
      unfold Soft.Twist.p
      omega
    exact q.quartic hsub hi (by omega) hv' (by omega) (Nat.pos_of_ne_zero hg) (by omega) hc'
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  omega
end Iris71.Geo.Ruling.Tuned.Quill
end
end
/- AtlasDivOffset71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable {Δ : Finset K} {z₀ : K}
open Slope Flow
open Quartz72 (Law jetDegree Counts)
theorem extract_narrow (hn : F ≠ 0) (hs : Slim F)
    (hy₀ : wt (idxF slots) F ≤ 1)
    (hz : ∀ z ∈ Δ, aeval (point g w₀ z) F = 0) :
    ∃ G : Law, G ≠ 0 ∧ jetDegree G ≤ wt (jetF slots) F ∧
      degreeOf 1 G ≤ wt (idxF slots) F ∧ degreeOf 2 G ≤ wt (seedF slots 0) F ∧
      degreeOf 3 G ≤ wt (seedF slots 1) F ∧ Counts g Δ G := by
  obtain ⟨H,l⟩ := choose_lift hn
  have hd (i : Fin 5) : degreeOf i (includeRaw H) ≤ degreeOf i F :=
    degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp le_rfl m (l.small hm)
  have hv : degreeOf 1 F ≤ wt (idxF slots) F := by
    apply degreeOf_le_iff.mpr
    intro m hm
    exact (Nat.le_add_right _ (2*m 2)).trans (Finset.le_sup (f:=idxF slots) hm)
  have hw : degreeOf 2 H = 0 := by
    rw [← raw_var]
    apply Nat.eq_zero_of_le_zero
    apply (hd 2).trans
    apply degreeOf_le_iff.mpr
    intro m hm
    have he : m 1 + 2*m 2 ≤ 1 := (Finset.le_sup (f:=idxF slots) hm).trans hy₀
    omega
  obtain ⟨G,hG⟩ := physical_pre hw
  have hg : G ≠ 0 := by
    intro hh
    exact l.ne (by rw [← hG,hh,map_zero])
  refine ⟨offset (moveSeeds w₀) G,(map_ne_zero_iff _ (translate (moveSeeds w₀)).injective).mpr hg,
    ?_,?_,?_,?_,?_⟩
  · change Quartz71.jetDegree (offset (moveSeeds w₀) G) ≤ _
    rw [offset_width,← embed_width,hG]
    exact Finset.sup_mono l.small
  · rw [offset_degree,← embed_degree,hG]
    exact (hd 1).trans hv
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 3
  · rw [offset_degree,← embed_degree,hG,seed_wt]
    exact hd 4
  intro z hz'
  change eval (Quartz71.point g z) (offset (moveSeeds w₀) G) = 0
  apply coeffIn.injective
  rw [← embed_eval,hG,raw_eval,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end DivisorBox
end Iris71.Geo
end
end


section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.DivisorBox
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (degreeOf aeval)
open scoped Classical

def movingFee (F : R) : ℚ :=
  444/100*staticFee slots F + 635/10000*wt (seedF slots 1) F

theorem movingFee_nonneg (F : R) : 0 ≤ movingFee F :=
  add_nonneg (mul_nonneg (by norm_num) (area_pos _ _)) (by positivity)

def fourBill (b : ℕ) := 392000*(Soft.Twist.p*b+30100)+296000000000

structure Available (F : R) (pay loss : ℚ) : Prop where
  nonneg : 0 ≤ pay
  tiny : 617000000000000 ≤ loss
  fourth : (fourBill 4 : ℚ) ≤ pay*(2055/1000)+loss
  fifth : (fourBill 5 : ℚ) ≤ pay*(2373/1000)+loss
  sixth : 4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F → 6 ≤ wt (seedF slots 1) F → (fourBill 6 : ℚ) ≤ pay*(2435/1000)+loss
  seventh : 4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F → 7 ≤ wt (seedF slots 1) F → (fourBill 7 : ℚ) ≤ pay*(2499/1000)+loss


private theorem point_eq_aux {k T E : Type} [Field k] [Field T] [Field E]
    (b : Polynomial k →+* T) (c : T →+* E) (x : k) (p : ℕ) (f : Polynomial k) :
    ![c (b f), c (b (Polynomial.derivative f)), c (b (Polynomial.hasseDeriv 2 f)),
      c (b (Polynomial.C x)), c (b (Polynomial.C (x^p)))] =
      fun i => c (![b f,b (Polynomial.derivative f),b (Polynomial.hasseDeriv 2 f),
        b (Polynomial.C x),b (Polynomial.C x)^p] i) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change c (b (Polynomial.C (x^p))) = c (b (Polynomial.C x)^p)
    rw [map_pow,map_pow]


set_option maxRecDepth 120000 in

open K1_14 (L liftPoly) in
theorem second_order_bound {g J : Decoders} {w : K} {Γ Δ : Finset K} {r : I → K}
    {B V : Polynomial K} {a : ℕ} {F : R}
    (u : Quartz72.Input r g Γ B V J a w) (hs : Δ ⊆ Γ)
    (hy : 1 < wt (idxF slots) F)
    (hxy : wt (jetF slots) F ≤ 1 ∧
      wt (seedF slots 0) F + 11 * wt (seedF slots 1) F ≤ 64)
    (hz : ∀ z ∈ Δ, aeval (point g w z) F = 0) :
    Δ.card ≤ 617000000000000 := by
  have bounded : degreeOf 3 F + 11*degreeOf 4 F ≤ 64 := by
    have h₂ := hxy.2
    rw [seed_wt,seed_wt] at h₂
    exact h₂.trans (by decide)
  have support : ∀ m ∈ F.support, m 0 + m 1 + m 2 ≤ 1 :=
    fun m hm => (Finset.le_sup (f:=jetF slots) hm).trans hxy.1
  have witness : ∃ m ∈ F.support, 1 < m 1 + 2*m 2 := by
    by_contra! h
    exact hy.not_ge (Finset.sup_le (f:=idxF slots) h)
  let grid : I → L := fun i => algebraMap K L (P1.node i)
  let word : I → L := fun i => algebraMap K L (r i)
  let f := fun z => liftPoly (g z)
  let seed : K → Fin 2 → L := fun z =>
    ![algebraMap K L (z-w), (algebraMap K L (z-w))^p7000]
  have hseed : Set.InjOn (fun z => seed z 0) (↑Δ : Set K) := by
    intro z hz y hy he
    exact sub_left_inj.mp ((algebraMap K L).injective he)

  have hinj : Set.InjOn f (↑Δ : Set K) := fun z hz y hy he =>
    u.inj (hs hz) (hs hy)
      (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective he)
  have deg (z) (hz : z ∈ Δ) : (f z).natDegree ≤ 136864 := by
    rw [show f z = liftPoly (g z) from rfl, liftPoly, Polynomial.natDegree_map]
    exact (u.degree71 (hs hz)).trans (by decide)
  have hits (z) (hz : z ∈ Δ) :
      178180 ≤ (univ.filter (fun i => (f z).eval (grid i) = word i)).card := by
    refine le_trans (le_trans (by decide) (u.hits z (hs hz))) (card_le_card ?_)
    intro i hi
    have hi' := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    dsimp only [f,liftPoly,grid,word]
    rw [Polynomial.eval_map_apply,hi']
  let j₀ := algebraMap (Polynomial L) BaseField
  let j₁ := algebraMap BaseField Ω
  let v := (j₁.comp j₀).comp Polynomial.C
  letI : Algebra L Ω := v.toAlgebra
  let j : Polynomial L →ₐ[L] Ω := { j₁.comp j₀ with commutes' := fun x => rfl }
  have ij : Function.Injective j :=
    j₁.injective.comp (IsFractionRing.injective (Polynomial L) BaseField)

  letI : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap K L).injective K1.p
  refine Koala29.LinearJet.bound grid word
    ((algebraMap K L).injective.comp P1.node.injective)
    (Fintype.card_fin _) Δ seed f hseed (fun _ _ => rfl) hinj deg hits j ij F
    support bounded witness ?_
  intro z h
  have h₀ := hz z h
  rw [MvPolynomial.aeval_eq_eval] at h₀
  have he : ![j (f z),j (Polynomial.derivative (f z)),j (Polynomial.hasseDeriv 2 (f z)),
        algebraMap L Ω (seed z 0),algebraMap L Ω (seed z 1)] = point g w z := by
    exact point_eq_aux j₀ j₁ (algebraMap K L (z-w)) p7000 (f z)
  rw [he]
  exact h₀


theorem Available.bound {g J : Decoders} {w : K} {Γ Δ : Finset K} {r : I → K}
    {B V : Polynomial K} {a : ℕ} {F : R} {pay loss : ℚ} (h : Available F pay loss)
    (u : Quartz72.Input r g Γ B V J a w) (hs : Δ ⊆ Γ) (hn : F ≠ 0)
    (hm : ∀ D : R, D ∣ F → Fixed D → IsUnit D)
    (ht : Slim F) (hz : ∀ z ∈ Δ, aeval (point g w z) F = 0) :
    (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
  have small : Δ.card ≤ 617000000000000 → (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
    intro h₁
    have h₂ : (Δ.card:ℚ) ≤ 617000000000000 := by exact_mod_cast h₁
    exact h₂.trans (h.tiny.trans (le_add_of_nonneg_left (mul_nonneg h.nonneg (movingFee_nonneg F))))
  by_cases hy₀ : wt (idxF slots) F ≤ 1
  case neg =>
    rcases ht.second (lt_of_not_ge hy₀) with hxy|⟨hx,ha,hb⟩
    · exact small (second_order_bound u hs (lt_of_not_ge hy₀) hxy hz)
    · exact small (no_second_quad u hs hn hx ht.y (ha.trans (by decide)) hb hm hz)
  obtain ⟨q,hq,hx,hy,ha,hb,hc⟩ := extract_narrow hn ht hy₀ hz
  have hu := ha.trans ht.a
  have hv := hb.trans ht.b
  by_cases h₀ : wt (idxF slots) F = 0
  · have hE : Quartz72.seedDegree q ≤ 72500000000 := by unfold Quartz72.seedDegree Soft.Twist.p;omega
    have h₁ := u.value_small hs hq ((Quartz72.degree0_jetDegree q).trans (hx.trans ht.x))
      (Nat.eq_zero_of_le_zero (hy.trans h₀.le)) (hu.trans_lt (by decide)) hE
      (by decide) (by decide) hc
    apply small
    omega
  by_cases h3 : wt (jetF slots) F ≤ 3
  · apply small
    refine (u.general_cubic hs (E := 63921230000) (by decide) hq
      (hu.trans_lt (by decide)) (hx.trans h3) (hy.trans hy₀) ?_ hc).trans (by decide)
    unfold Quartz72.seedDegree Soft.Twist.p
    omega
  obtain ⟨hx',hb',ha',hz'⟩ := (ht.rate (Nat.pos_of_ne_zero h₀)).resolve_left h3
  have hx₁ : (4:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast (show 4 ≤ wt (jetF slots) F by omega)
  have hx₂ : (1:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast (show 1 ≤ wt (idxF slots) F by omega)
  have pk : Ruling.Tuned.Agreement g w Γ (B.natDegree-a) :=
    ⟨r,B,V,J,a,u.toChord,u.hits,by have := u.lower;omega⟩
  have t := Ruling.Tuned.Quill.quartic_rest u pk (by have := u.upper;omega) hs hq (hx.trans hx')
    (fun h => Nat.eq_zero_of_le_zero (hb.trans (hz' (h.trans_le hx)).le))
    (hy.trans hy₀) (ha.trans ha') (hb.trans hb') hc
  have payAt (b : ℕ) (s : ℚ) (hl : 4 ≤ b) (hd : degreeOf 3 q ≤ b)
      (hp : (fourBill b:ℚ) ≤ pay*s+loss) (hf : s ≤ movingFee F) :
      (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
    have ht : Δ.card ≤ fourBill b := t b hl hd
    exact (Nat.cast_le.mpr ht).trans (hp.trans
      (add_le_add (mul_le_mul_of_nonneg_left hf h.nonneg) le_rfl))
  by_cases h₇ : 7 ≤ wt (seedF slots 1) F
  · apply payAt 7 _ (by decide) (by omega) (h.seventh (by omega) (by omega) h₇)
    have hi : (7:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₇
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  by_cases h₆ : 6 ≤ wt (seedF slots 1) F
  · apply payAt 6 _ (by decide) (by omega) (h.sixth (by omega) (by omega) h₆)
    have hi : (6:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₆
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  by_cases h₅ : 5 ≤ wt (seedF slots 1) F
  · apply payAt 5 _ (by decide) (by omega) h.fifth
    have hi : (5:ℚ) ≤ wt (seedF slots 1) F := by exact_mod_cast h₅
    rw [movingFee,staticFee,area_formula]
    linarith only [hx₁,hx₂,hi]
  apply payAt 4 _ (by decide) (by omega) h.fourth
  rw [movingFee,staticFee,area_formula]
  linarith only [hx₁,hx₂,Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) F)]
end Iris71.Geo.DivisorBox
end
end

section
set_option linter.all false
set_option maxHeartbeats 800000
namespace Koala29.Bivariate
open Finset MvPolynomial

theorem moving_only {E ι : Type} [Field E] (s : Finset ι) (F : ι → MvPolynomial (Fin 5) E)
    (hp : ∀ i ∈ s, Prime (F i)) (hm : ∀ i ∈ s, ¬((F i).degreeOf 3 = 0 ∧ (F i).degreeOf 4 = 0))
    (D : MvPolynomial (Fin 5) E) (hd : D ∣ ∏ i ∈ s, F i)
    (hf : D.degreeOf 3 = 0 ∧ D.degreeOf 4 = 0) : IsUnit D := by
  have hn : ∏ i ∈ s, F i ≠ 0 := prod_ne_zero_iff.mpr fun i hi => (hp i hi).ne_zero
  have hd₀ : D ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
  by_contra hu
  obtain ⟨q,hq,hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd₀
  obtain ⟨i,hi,hqf⟩ := (hq.prime.dvd_finsetProd_iff F).mp (hqd.trans hd)
  obtain ⟨G,hg⟩ := (hq.dvd_symm (hp i hi).irreducible hqf).trans hqd
  apply hm i hi
  rw [hg] at hf hd₀
  rw [degreeOf_mul_eq (hp i hi).ne_zero (right_ne_zero_of_mul hd₀),
      degreeOf_mul_eq (hp i hi).ne_zero (right_ne_zero_of_mul hd₀)] at hf
  omega

end Koala29.Bivariate
end

end UnitRevisedMoves

section UnitRevisedExchange
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox Settlement
open scoped Classical

variable {N : Net Ω (Fin 5)} {G C M : ℕ} {E z : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor

def ceilingFee (d : Settlement.Frame) :=
  max d.trim (max (Settlement.Frame.four 6 - 2435/1000*d.pay)
    (Settlement.Frame.four 7 - 2499/1000*d.pay))

theorem fee_valid (d : Settlement.Frame) (u : ℚ) (h : 0 ≤ d.pay) (hl : d.trim ≤ u)
    (hb : 4 ≤ wt (jetF slots) F → 1 ≤ wt (idxF slots) F →
      6 ≤ wt (seedF slots 1) F → ceilingFee d ≤ u) :
    Available F (d.pay*Settlement.scale) (u*Settlement.scale) := by
  unfold Settlement.Frame.trim at hl
  obtain ⟨ht,hl⟩ := max_le_iff.mp hl
  obtain ⟨h5,h4⟩ := max_le_iff.mp hl
  refine ⟨mul_nonneg h (by norm_num [Settlement.scale]),?_,?_,?_,?_,?_⟩
  · unfold Settlement.scale;linarith only [ht]
  · norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h4 ⊢
    linarith only [h4]
  · norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h5 ⊢
    linarith only [h5]
  · intro hx hy h₆
    have h6 := (max_le_iff.mp (max_le_iff.mp (hb hx hy h₆)).2).1
    norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h6 ⊢
    linarith only [h6]
  intro hx hy h₇
  have h7 := (max_le_iff.mp (max_le_iff.mp (hb hx hy (by omega))).2).2
  norm_num [fourBill,Settlement.Frame.four,Settlement.p,Soft.Twist.p,Settlement.scale] at h7 ⊢
  linarith only [h7]

theorem charge_of_shadow (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (hf : Force N (z*unitC C) C F)
    (hm : ∀ D : R, D ∣ F → Fixed D → IsUnit D)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (hs : Δ ⊆ Γ)
    (hz : ∀ v ∈ Δ, MvPolynomial.aeval (point g w v) F = 0) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : TagShadow N C z (304/100) → ceilingFee d ≤ loss) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee F + loss := by
  have ha : Available F (d.pay*Settlement.scale) (loss*Settlement.scale) := by
    refine fee_valid d loss hp hl ?_
    intro hx hy h₆
    rcases ss.tagAlternative b with q|q
    · exact hw q
    have hb := (q hf).2 hx hy
    omega
  have h₁ := ha.bound u hs hf.1 hm (b.moving hf) hz
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  linarith only [h₁]

theorem charge_travelling (d : Settlement.Frame) (hp : 0 ≤ d.pay)
    (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (u : Quartz72.Input r g Γ B₁ V₁ J a w) (sel : Assignment N C z g w Γ cut)
    (hs : Δ ⊆ Γ) (hc : ∀ v ∈ Δ, cut v ∈ A₀)
    (hr : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P))
    (loss : ℚ) (hl : d.trim ≤ loss) (hw : TagShadow N C z (304/100) → ceilingFee d ≤ loss) :
    (Δ.card:ℚ)/Settlement.scale ≤ d.pay*movingFee (∏ P ∈ A₀, φ P) + loss := by
  have moving : ∀ D : R, D ∣ ∏ P ∈ A₀, φ P → Fixed D → IsUnit D :=
    Koala29.Bivariate.moving_only A₀ φ (fun P hp => hr.prime P hp) hm
  refine charge_of_shadow d hp ss b (hr.force ?_) moving u hs (sel.product hs hc hr) loss hl hw
  intro P hP
  have hx := hr.span P hP
  have hv := he P hP
  obtain ⟨i,hi,hi'⟩ := moving_deriv b.weights (early_small hv b hx) (hm _ hP)
  exact force_one b.weights.valid hv.1 (hr.prime P hP) hx hv.2.2 ⟨i,hi,hi'.le⟩
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedExchange

section UnitRevisedPrincipal
set_option autoImplicit false
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial Finset
open Iris71.Geo
open scoped Classical
variable {h a b G C n r d l : ℕ} {N : Net Ω (Fin 5)} {P : Ideal R}
variable {τ F : Type} [Field F] [Algebra Ω F] [Finite τ]
variable {π : R →ₐ[Ω] MvPolynomial τ F} {J : Ideal (MvPolynomial τ F)}
variable {axis : Bool}
theorem Weigh.one4 (q : Weigh N G C) (hπ : Restriction π) (hj : J.IsPrime)
    (h : OneLight (J.comap π)) (hd : dim (J.comap π) = 4)
    (hn : dim J+r = dim (J.comap π)) (hn' : 5 = n+r) :
    ∃ Q : Probe N π J n C, Accounts Q r := by
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨i,hi,hw⟩ : ∃ i, pderiv i f ∉ J.comap π ∧ N.w i = C := by
    rcases hg with ht|ht
    · exact ⟨3,ht,q.first⟩
    · exact ⟨4,ht,q.second⟩
  have he : (univ.erase i).card = 4 := by simp
  refine get_exact_probe (u:=univ.erase i) hπ hj q.valid ?_ (fun j _ => q.high j)
    (by omega) hn ((Fintype.card_fin _).trans hn') ?_
  · let := hj.comap π
    apply exp_one (f:=f) N.bound
    · rwa [ker_geomPoint]
    · rwa [ker_geomPoint]
  · erw [exp_erase N.w (mem_univ i)]
    rw [he,hd,hw,show normalProduct N.w univ = 1 by simp [normalProduct],one_mul,
      show 4-4=0 by decide,pow_zero,mul_one]
end Atlas71.Physical
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.DivisorBox
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
abbrev stageBox := paddedBox slots Ω Atlas71.Physical.Revised.limits
def house : ℚ := 20*Settlement.A*Settlement.B*Settlement.V
def area5 (P : Ideal R) (d : ℕ) := deg P stageBox/88024^d
def normal5 (b₁ G C d : ℕ) := C^b₁*G^(5-d-b₁)
def fiveCost (b₁ : ℕ) (E : ℚ) (P : Ideal R) (d : ℕ) :=
  area5 P d/(house*E^(5-d-b₁))
theorem house_pos : 0 < house := by norm_num [house,Settlement.A,Settlement.B,Settlement.V]
theorem area5_nn (P : Ideal R) (d : ℕ) : 0 ≤ area5 P d :=
  div_nonneg (deg_nonneg (padded_good ..) _) (by positivity)
theorem fiveCost_nn (he : 0 < E) : 0 ≤ fiveCost b₁ E P d :=
  div_nonneg (area5_nn ..) (mul_pos house_pos (pow_pos he _)).le
theorem house_eq : (spaceMass 5 Atlas71.Physical.Revised.limits:ℚ) = house*88024^5 := by
  norm_num [spaceMass,Nat.factorial,Fin.prod_univ_two,house,Settlement.A,Settlement.B,Settlement.V,Atlas71.Physical.Revised.limits]
theorem five_mass (hs : ScaleEq G C E) (hd : d+b₁ ≤ 5) :
    fiveCost b₁ E P d * (spaceMass 5 Atlas71.Physical.Revised.limits:ℚ) / (unitC C)^(5-d) * normal5 b₁ G C d =
      deg P stageBox := by
  rw [fiveCost,area5,normal5,house_eq,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio,mul_pow,mul_pow]
  have hc := hs.pos
  have he := hs.large
  have hm := house_pos
  have he₁ : (C:ℚ)^(5-d) = C^b₁*C^(5-d-b₁) :=
    by rw [←pow_add,show b₁+(5-d-b₁)=5-d by omega]
  have he₂ : (88024:ℚ)^5 = 88024^d * 88024^(5-d) :=
    by rw [← pow_add,show d+(5-d) = 5 by omega]
  rw [he₁,he₂]
  field_simp
def divLevel (P : Ideal R) := if OneLight P then 1 else 0
def divWeight (E : ℚ) (P : Ideal R) := fiveCost (divLevel P) E P 4

theorem Pick.divSite (h : Pick N C z P) (ss : WindowSurvey N G C E rows) (hd : dim P = 4)
    (hb : z ≤ b) (a : ℚ) :
    Site N whole stageBox (unitC C) (spaceMass 5 Atlas71.Physical.Revised.limits) 5 P b (divWeight E P) 4 (fun _ => a) := by
  have hv : 4+divLevel P ≤ 5 := by unfold divLevel; split <;> decide
  have hp : Nonempty (Probe N whole P 5 (normal5 (divLevel P) G C 4)) := by
    unfold divLevel
    split
    · obtain ⟨Q,_⟩ := ss.weights.one4 (π:=whole) (restriction_id ..) h.prime (by assumption) hd
        (n:=5) (r:=0) rfl rfl
      simp only [normal5,show 5-4-1=0 from rfl,pow_zero,pow_one,mul_one]
      exact ⟨Q⟩
    letI := h.prime.comap whole
    refine get_probe (u:=univ) (restriction_id ..) h.prime ss.weights.valid
      (solves_all _ _) (fun i _ => ss.weights.high i)
      (by change dim P ≤ _;simp [hd]) (r:=0) rfl (Fintype.card_fin _) ?_
    change normalProduct N.w univ * G ^ ((univ : Finset (Fin 5)).card - dim P) ≤ _
    simp [normalProduct,hd,normal5]
  refine ⟨hd,fiveCost_nn ss.scale.large,⟨_,hp,(five_mass ss.scale hv).le⟩,?_,?_⟩
  · have ht := h.small
    rw [hd,atDim] at ht
    exact ht.trans hb
  intro J hj hJ hu
  have := dim_strict hj hJ h.prime.ne_top
  omega

theorem principal_cost (hf : F ≠ 0) (hd : dim (Ideal.span {F}) = 4) :
    movingFee F ≤ area5 (Ideal.span {F}) 4/house := by
  have hs : Sharp stageBox (envelope slots F) F :=
    box_sharp slots (D:=88024) (m:=14448) (by decide) _ hf
  have he : Multi.price slots stageBox 4 F = deg (Ideal.span {F}) stageBox := by
    unfold Multi.price deg mixed
    rw [hd,hs.symbol (n:=4) (padded_ample slots Ω Atlas71.Physical.Revised.limits) (padded_good ..)
      (envelope_good ..) (by rw [dim_zero_ideal];decide)]
  have hu := unit5 (E:=slots) Atlas71.Physical.Revised.limits hf
  rw [Multi.normalized,house_eq,he,spaceVolume] at hu
  have hn := area_pos (wt (jetF slots) F) (wt (idxF slots) F)
  norm_num [movingFee,area5,staticFee,Atlas71.Physical.Revised.limits,house,Settlement.A,Settlement.B,Settlement.V] at hu ⊢
  linarith only [hu,hn,Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 0) F),
    Nat.cast_nonneg (α:=ℚ) (wt (seedF slots 1) F)]
theorem seed_sum (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) :
    movingFee (∏ P ∈ A₀, φ P) = ∑ P ∈ A₀, movingFee (φ P) := by
  induction A₀ using Finset.induction_on with
  | empty =>
    simp [movingFee,staticFee,area_formula,wt,MvPolynomial.support_one,jetF,idxF,seedF]
  | @insert a s ha ih =>
    have hr := hs.sub (subset_insert a s)
    have hn := (hs.prime a (mem_insert_self _ _)).ne_zero
    rw [prod_insert ha,sum_insert ha,← ih hr]
    simp only [movingFee,staticFee,area_formula,wt,
      sup_weight_mul_field _ (jetF_add slots) hn hr.prod_ne,
      sup_weight_mul_field _ (idxF_add slots) hn hr.prod_ne,
      sup_weight_mul_field _ (seedF_add slots 1) hn hr.prod_ne,Nat.cast_add]
    ring
theorem fee_budget (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P)
    (th : Bounded N t G C) (hh : 0 < E) (hr : E ≤ 20)
    (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hn : 1/20 < r → ∀ P ∈ A₀, ¬ Fixed (φ P)) :
    r * movingFee (∏ P ∈ A₀, φ P) ≤ ∑ P ∈ A₀, divWeight E P := by
  rw [seed_sum hs,mul_sum]
  refine sum_le_sum fun P hP => ?_
  have hsp := hs.span P hP
  have hdim := (he P hP).2.1
  have hl : movingFee (φ P) ≤ area5 P 4/house := by
    rw [hsp] at hdim
    have hi := principal_cost (hs.prime P hP).ne_zero hdim
    rwa [← hsp] at hi
  have hg : 0 ≤ movingFee (φ P) := movingFee_nonneg _
  rw [divWeight,fiveCost,divLevel]
  split
  · simp only [show 5-4-1=0 from rfl,pow_zero,mul_one]
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right h1 hg).trans (by simpa only [one_mul] using hl : 1 * movingFee (φ P) ≤ _)
  rename_i hL
  have hr' : r ≤ 1/20 := by
    by_contra! h
    have hm := hn h P hP
    have hu := early_small (he P hP) th hsp
    have hv (i : Fin 5) (hd : degreeOf i (φ P) ≠ 0) : pderiv i (φ P) ∉ P := by
      have hi := small_deriv hu hd
      intro hq
      have hdv : φ P ∣ pderiv i (φ P) := by
        apply Ideal.mem_span_singleton.mp
        rwa [←hsp]
      exact (partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdv hi)
    apply hL
    have hz : φ P ∈ P := by
      have hi : φ P ∈ Ideal.span ({φ P}:Set R) := Ideal.subset_span (Set.mem_singleton _)
      rwa [←hsp] at hi
    refine ⟨φ P,hz,?_⟩
    by_cases h₃ : degreeOf 3 (φ P) = 0
    · exact .inr (hv 4 (fun h₄ => hm ⟨h₃,h₄⟩))
    exact .inl (hv 3 h₃)
  rw [show 5-4-0=1 from rfl,pow_one,←div_div]
  apply (le_div_iff₀ hh).mpr
  have hlt := mul_le_mul hr' hr hh.le (by norm_num)
  linarith only [hl,hg,mul_le_mul_of_nonneg_right hlt hg]

end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedPrincipal

section UnitRevisedStride
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K}  {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {a τ m₀ : ℚ} {I₀ : Finset (Ideal R)} {ω : Ideal R → ℚ}
def beginAt := value 215000
def median := value 900000
theorem begin_lt : beginAt < median := by norm_num [beginAt,median,value,rat]
theorem last_lt : lastAt < beginAt := by norm_num [lastAt,beginAt,value,rat]
def stair (z τ a : ℚ) : ℕ → ℚ
| 1 => lastAt
| 2 => beginAt
| 3 => τ
| 4 => z
| _ => a
def markAt : ℕ → ℚ
| 0 => 0
| 1 => lastAt
| _ => beginAt
structure Late (N : Net Ω (Fin 5)) (C : ℕ) (z : ℚ) (P : Ideal R) (d : ℕ) (τ : ℚ) : Prop where
  prime : P.IsPrime
  dimP : dim P = d
  lower : median ≤ τ
  upper : τ ≤ z
  top : age N C P ≤ markAt d
  above : ∀ J : Ideal R, J.IsPrime → J < P → dim J < 5 → stair z τ 0 (dim J) ≤ age N C J
theorem Late.site (hl : Late N C z P d τ) (hs : ScaleEq G C E) (hd : d+b₁ ≤ 5)
    (hq : Nonempty (Probe N whole P 5 (normal5 b₁ G C d))) (a : ℚ) :
    Site N whole stageBox (unitC C) (spaceMass 5 Atlas71.Physical.Revised.limits) 5 P (markAt d) (fiveCost b₁ E P d) d
      (stair z τ a) := by
  refine ⟨hl.dimP,fiveCost_nn hs.large,⟨_,hq,(five_mass hs hd).le⟩,hl.top,?_⟩
  intro J hj hJ hu
  have hv := hl.above J hj hJ hu
  have hd' := dim_strict hj hJ hl.prime.ne_top
  have hv' : 1 ≤ dim J := by omega
  change stair z τ a (dim J) ≤ age N C J
  have he : stair z τ a (dim J) = stair z τ 0 (dim J) := by interval_cases he : dim J <;> rfl
  rw [he];exact hv
theorem Late.raw (hl : Late N C z P d τ) (q : Weigh N G C) (hd : d ≤ 5) :
    Nonempty (Probe N whole P 5 (normal5 0 G C d)) := by
  letI := hl.prime.comap whole
  refine get_probe (u:=univ) (restriction_id ..) hl.prime q.valid (solves_all _ _) (fun i _ => q.high i)
    (by change dim P ≤ _;simp [hl.dimP,hd]) (r:=0) rfl (Fintype.card_fin _) ?_
  change normalProduct N.w univ * G ^ ((univ : Finset (Fin 5)).card - dim P) ≤ _
  simp [normalProduct,hl.dimP,normal5]
theorem Late.both (hl : Late N C z P d τ) (q : Weigh N G C) (hd : d ≤ 3)
    (ht : TwoLight P) : Nonempty (Probe N whole P 5 (normal5 2 G C d)) := by
  obtain ⟨Q,_⟩ := q.two (restriction_id ..) hl.prime ht (hl.dimP.le.trans hd) (n:=5) (r:=0) rfl rfl
  change Probe N whole P 5 (C*C*G^(3-dim P)) at Q
  rw [normal5,pow_two,show 5-d-2=3-d by omega,← hl.dimP]
  exact ⟨Q⟩
def width5 (z : ℚ) (d : ℕ) (τ : ℚ) :=
  match d with
  | 0 => lastAt*beginAt*τ*z
  | 1 => (beginAt-lastAt)*(τ-lastAt)*(z-lastAt)
  | _ => (τ-beginAt)*(z-beginAt)
theorem width5_pos (hz : median < z) (ht : median ≤ τ) (d : ℕ) : 0 < width5 z d τ := by
  have h₁ := lastAt_pos
  have h₂ := h₁.trans last_lt
  have h₃ := h₂.trans (begin_lt.trans_le ht)
  have h₄ := (lastAt_pos.trans (last_lt.trans (begin_lt.trans hz)))
  have hv := sub_pos.mpr last_lt
  have hw := sub_pos.mpr (last_lt.trans (begin_lt.trans_le ht))
  have hx := sub_pos.mpr (last_lt.trans (begin_lt.trans (hz)))
  have hy := sub_pos.mpr (begin_lt.trans_le ht)
  have hz := sub_pos.mpr (begin_lt.trans (hz))
  unfold width5;split <;> positivity
theorem mark_le (hz : median < z) (hd : d ≤ 2) : markAt d ≤ z := by
  have h₀ := (lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))).le
  have h₁ := (begin_lt.trans (hz)).le
  have h₂ := last_lt.le.trans h₁
  interval_cases d <;> assumption
theorem reach (hz : median < z) (hd : d ≤ 2) (ht : median ≤ τ) (ha : z < a)
    (j : ℕ) (hj : j < 5) (hl : d ≤ j) : markAt d ≤ stair z τ a (j+1) := by
  have h₀ := lastAt_pos.le
  have h₁ := last_lt.le
  have h₂ := begin_lt.le.trans ht
  have h₃ := begin_lt.le.trans (hz.le)
  have h₄ := ha.le
  interval_cases d <;> interval_cases j <;> simp [markAt,stair] <;> linarith
theorem under (hz : median < z) (ht : τ ≤ z) (j : ℕ) (hj : j < 4) : stair z τ a (j+1) ≤ z := by
  have h₁ := (begin_lt.trans (hz)).le
  have h₂ := last_lt.le.trans h₁
  interval_cases j <;> first | exact ht | exact h₁ | exact h₂ | exact le_refl _
theorem stair_eq (hz : median < z) (hd : d ≤ 2) (ht : τ ≤ z) (ha : z < a) (x : ℚ) :
    (a-markAt d)*(x*width5 z d τ) = rise a (markAt d) (stair z τ a) x d 5 := by
  have h₁ := (begin_lt.trans (hz)).le.trans ha.le
  have h₂ := last_lt.le.trans h₁
  interval_cases d <;>
    simp [width5,markAt,stair,rise,min_eq_right h₁,min_eq_right h₂,
      min_eq_right (ht.trans ha.le),min_eq_right ha.le] <;> ring
def jointShare (z E : ℚ) (P : Ideal R) (d : ℕ) (x : ℚ) :=
  (if d = 0 then 1 else 1/2 : ℚ) * (fiveCost 2 E P d * width5 z d x)

theorem joint_nonneg (hz : median < z) (he : 0 < E) (ht : median ≤ τ) : 0 ≤ jointShare z E P d τ := by
  have hh := mul_nonneg (fiveCost_nn (b₁:=2) (P:=P) (d:=d) he) (width5_pos hz ht d).le
  unfold jointShare
  split <;> exact mul_nonneg (by norm_num) hh

theorem joint_le (hz : median < z) (he : 0 < E) (hd : d ≤ 1) (ht : median ≤ τ) (hu : τ ≤ z)
    (ha : z < a) : a*jointShare z E P d τ ≤
      rise a (markAt d) (stair z τ a) (fiveCost 2 E P d) d 5 := by
  rw [← stair_eq hz (by omega) hu ha, jointShare, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (fiveCost_nn he) (width5_pos hz ht _).le)
  have hx : 2*lastAt ≤ z := by
    exact (show 2*lastAt ≤ median by norm_num [lastAt,median,value,rat]).trans hz.le
  interval_cases d <;> simp [markAt] <;> linarith

theorem blended_total (ss : WindowSurvey N G C E rows) (hz : median < z)
    (hm : z < m₀) (hu : m₀ < value M)
    (hp : ∀ i ∈ I₀, Pick N C z i)
    (hl : ∀ i ∈ I₀, dim i ≠ 4 → dim i ≤ 1 ∧ TwoLight i ∧ Late N C z i (dim i) (ω i)) :
    (m₀ - z + 1673/10000*z) *
      ((∑ i ∈ I₀, if dim i = 4 then 0 else jointShare z E i (dim i) (ω i)) +
      ((m₀-z)/m₀)*∑ i ∈ I₀, if dim i = 4 then divWeight E i else 0) ≤ 1673/10000 := by
  have hb : z ≤ z := le_rfl
  have hpos : 0 < z := lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))
  refine Focus.blended (L:=id) (U:=I₀) (b₀:=z)
    (z:=fun i => if dim i = 4 then z else markAt (dim i))
    (q:=fun i => if dim i = 4 then divWeight E i else fiveCost 2 E i (dim i))
    (k:=dim)
    (y₀:=fun i a j => if dim i = 4 then a else stair z (ω i) a j)
    (ℓ:=fun i => if dim i = 4 then 0 else jointShare z E i (dim i) (ω i))
    (fun i => if dim i = 4 then divWeight E i else 0) ss.five
    (fun i hi j hj => (hp i hi).antichain (hp j hj)) ?_ ?_ ?_ ?_ ?_
    (hpos.le.trans hb) ?_ ?_ hm hu ?_
  · intro a ha i hi
    by_cases hd : dim i = 4
    · simp only [hd,ite_true]
      exact (hp i hi).divSite ss hd le_rfl a
    simp only [if_neg hd]
    obtain ⟨hn,hq,ht⟩ := hl i hi hd
    exact ht.site ss.scale (by omega) (ht.both ss.weights (by omega) hq) a
  · intro a ha i hi j hj hk
    by_cases hd : dim i = 4
    · simpa only [hd,ite_true] using ha.le
    simp only [if_neg hd]
    obtain ⟨hn,hq,ht⟩ := hl i hi hd
    exact reach hz (by omega) ht.lower (hb.trans_lt ha) j hj hk
  · intro a _ i _;split <;> exact le_rfl
  · intro a ha i hi j hj hk hx
    by_cases hd : dim i = 4
    · omega
    simp only [if_neg hd]
    exact (under hz (hl i hi hd).2.2.upper j hx).trans hb
  · intro i hi
    split
    · exact ⟨hpos.le.trans hb,le_rfl⟩
    rename_i hd
    have he := (hl i hi hd).1
    refine ⟨?_,(mark_le hz (by omega)).trans hb⟩
    rcases he.eq_or_lt with h|h
    · rw [h];exact lastAt_pos.le
    rw [show dim i = 0 by omega];exact le_rfl
  · intro i hi;split
    · exact le_rfl
    rename_i hd
    exact joint_nonneg hz ss.scale.large (hl i hi hd).2.2.lower
  · intro i _;split
    · exact fiveCost_nn ss.scale.large
    exact le_rfl
  intro a ha i hi
  by_cases hd : dim i = 4
  · simp only [hd,ite_true,mul_zero,zero_add]
    simp [rise,mul_comm]
  simp only [if_neg hd,mul_zero,add_zero]
  obtain ⟨hn,_,ht⟩ := hl i hi hd
  exact joint_le hz ss.scale.large hn ht.lower ht.upper (hb.trans_lt ha)
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedStride

section UnitRevisedShare
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {J P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
theorem full_face : stageBox = «Y» * S^3120000 * T^276800 := by
  rw [← seedBox]
  change boxSpace slots Ω 88024 28896 _ = _
  congr 1
  funext i; fin_cases i <;> rfl
theorem wide_ge (hp : P.IsPrime) : 1 ≤ deg P stageBox := by
  have hh : 0 < deg P stageBox := deg_positive hp.ne_top (padded_good ..) (padded_ample slots Ω Atlas71.Physical.Revised.limits)
  unfold deg mixed at hh ⊢
  have hcast : (0:ℤ) < symbol P (List.replicate (dim P) stageBox) := by exact_mod_cast hh
  exact_mod_cast (show (1:ℤ) ≤ symbol P (List.replicate (dim P) stageBox) by omega)
theorem area5_line (hp : dim P = 1) :
    area5 P 1 = lineH P + Settlement.A*lineN P + Settlement.B*lineR P := by
  have h₀ : ProperList ([] : List System) := by simp [ProperList]
  rw [area5,deg,hp,List.replicate_succ,List.replicate_zero,full_face,
    mixed_plus h₀ hp.le (jet_good.mul (S_good.pow _)) T_good,
    mixed_plus h₀ hp.le jet_good S_good]
  unfold lineH lineN lineR Settlement.A Settlement.B
  push_cast;ring
variable {i₁ j₁ : Bin} {τ x m₀ b₀ : ℚ}
def lineError (P : Ideal R) (τ : ℚ) :=
  35*lineR P + lineN P + 710000000*(17/10000)*timeL τ*lineH P
def lineBill (I : Finset (Ideal R)) (t₀ : Ideal R → ℚ) :=
  ∑ P ∈ curvePart I, lineError P (t₀ P)

theorem curve_debit (hp : dim P = 1) (hn : median ≤ τ) (hz : median < z) :
    lineError P τ ≤ 710000000/(z-lastAt)*(area5 P 1*width5 z 1 τ) := by
  have h₁ : 0 ≤ lineN P := lineN_nn hp.le
  have h₂ : 0 ≤ lineR P := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hp.le
  have he : 171/20000 ≤ timeL τ := by
    unfold timeL
    norm_num [median,lastAt,value,rat] at hn ⊢
    linarith
  have hu := mul_le_mul_of_nonneg_right he h₁
  have hv := mul_le_mul_of_nonneg_right he h₂
  unfold lineError
  rw [area5_line hp]
  change _ ≤ _ * (_ * ((beginAt-lastAt)*timeL τ*(z-lastAt)))
  rw [←mul_assoc _ _ (z-lastAt),←mul_assoc _ _ (z-lastAt)]
  have hpos := sub_pos.mpr (last_lt.trans (begin_lt.trans hz))
  rw [mul_right_comm _ _ (z-lastAt),div_mul_cancel₀ _ hpos.ne']
  norm_num [lastAt,beginAt,value,rat,Settlement.A,Settlement.B]
  linarith only [hu,hv,h₁,h₂]

theorem joint_point (he : 0 < E) (hz : median < z) (hP : P.IsPrime)
    (hp : house*E^3/(lastAt*beginAt*median*z) ≤ b₀) :
    1 ≤ b₀ * jointShare z E P 0 median := by
  have hh : 1 ≤ area5 P 0 := by simpa [area5] using wide_ge hP
  have hn := house_pos
  have hd := width5_pos hz (le_refl median) 0
  have hv : 0 < b₀ := lt_of_lt_of_le (div_pos (mul_pos hn (pow_pos he _)) hd) hp
  rw [jointShare,ite_eq_left rfl,one_mul,fiveCost,div_mul_eq_mul_div,← mul_div_assoc,
    le_div_iff₀ (by positivity),one_mul]
  have h₀ := (div_le_iff₀ hd).mp hp
  exact h₀.trans (mul_le_mul_of_nonneg_left (by simpa using (mul_le_mul_of_nonneg_right hh hd.le)) hv.le)
theorem joint_line (he : 0 < E) (hz : median < z)
    (hp : 2*(house*E^2*710000000/(z-lastAt)) ≤ b₀)
    (hP : dim P = 1) (ht : median ≤ τ) :
    lineError P τ ≤ b₀ * jointShare z E P 1 τ := by
  apply (curve_debit hP ht hz).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (joint_nonneg hz he ht))
  rw [jointShare,ite_eq_right (by decide : ¬(1:ℕ)=0),fiveCost]
  have hn := house_pos
  have hd := sub_pos.mpr (last_lt.trans (begin_lt.trans hz))
  exact le_of_eq (by norm_num;field_simp)
theorem Pick.late (q : Pick N C z P) (hz : median < z) (hd : dim P ≤ 2) :
    Late N C z P (dim P) median := by
  refine ⟨q.prime,rfl,le_rfl,hz.le,?_,?_⟩
  · have hh := q.small
    interval_cases he : dim P
    · exact hh
    · exact (show age N C P ≤ value 45000 from hh).trans (by norm_num [markAt,lastAt,value,rat])
    exact hh
  intro J hj hl hv
  have hx := q.pure J hj hl hv
  have h₀ := dim_strict hj hl q.prime.ne_top
  have hpos : 1 ≤ dim J := by omega
  interval_cases he : dim J
  · exact (show age N C J > value 45000 from hx).le.trans' (by norm_num [stair,lastAt,value,rat])
  · exact hx.le
  · exact hx.le
  exact hx.le

theorem Chosen.late {F₀ : Ideal R} (h : Chosen N C i₁ P F₀) (q : Pick N C (gateTime j₁) P)
    (hc : median < value i₁.stop) (hu : value i₁.stop ≤ gateTime j₁) (hd : dim P ≤ 2) :
    Late N C (gateTime j₁) P (dim P) (closeTime i₁ N C F₀) := by
  have hq := q.late (hc.trans_le hu) hd
  refine ⟨q.prime,rfl,(h.low hc q hd).le,(h.high hc).trans hu,hq.top,?_⟩
  intro J hj hl hv
  have h₀ := hq.above J hj hl hv
  by_cases he : dim J = 3
  · rw [he]
    have hh := h.least J hj he hl.le
    change closeTime i₁ N C F₀ ≤ _
    unfold closeTime;split <;> rename_i hn
    · rwa [ite_eq_left hn] at hh
    rw [ite_eq_right hn] at hh
    exact max_le (begin_lt.le.trans (q.over 3 (by decide) J hj hl he)) hh
  interval_cases hh : dim J <;> first | exact h₀ | omega
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedShare

section UnitRevisedMixed
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {i₁ j₁ : Bin} {τ x m₀ b₀ : ℚ}
def pointsOnly (Γ : Finset K) (cut : K → Ideal R) := Γ.filter fun z => dim (cut z) = 0
theorem Regular.mixed_bill {p₁ : ℚ} (q : Regular N C i₁ j₁ g w₀ Γ Δ cut)
    (ss : WindowSurvey N G C E rows) (hsTime : value i₁.stop < gateTime j₁)
    (hb₀ : house*E^3/(lastAt*beginAt*median*gateTime j₁) ≤ b₀)
    (hb₁ : 2*(house*E^2*710000000/(gateTime j₁-lastAt)) ≤ b₀)
    (hm : gateTime j₁ < m₀) (hu : m₀ < value M)
    (hc : p₁*Census.scale ≤ b₀*((m₀-gateTime j₁)/m₀))
    (hmax : b₀*(1673/10000) ≤ x*Census.scale*(m₀-gateTime j₁+1673/10000*gateTime j₁)) :
    ((pointsOnly Γ cut).card:ℚ) + lineBill (kids Δ cut)
      (fun i => closeTime i₁ N C (seating N C i₁ i)) +
      p₁*Census.scale*(∑ i ∈ (divisors Γ cut).image cut, divWeight E i) ≤ x*Census.scale := by
  have hz : median < gateTime j₁ := q.time.trans hsTime
  let picks₀ := (pointsOnly Γ cut).image cut
  let picks₁ := curvePart (kids Δ cut)
  let t' := fun i => closeTime i₁ N C (seating N C i₁ i)
  let ω := fun i => if dim i = 0 then median else t' i
  have hs (v) (hv : v ∈ pointsOnly Γ cut) : cut v = stamp g w₀ v := by
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact prime_eq_of_dim (q.has v h).prime (stamp_prime g w₀ v).ne_top (q.onMark v h)
      (by rw [h'];exact Nat.zero_le _)
  have hx (i) (hi : i ∈ picks₀) : Pick N C (gateTime j₁) i ∧ dim i = 0 ∧ TwoLight i := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact ⟨q.has v h,h',by rw [hs v hv];exact stamp_light ..⟩
  have hy (i) (hi : i ∈ picks₁) : Pick N C (gateTime j₁) i ∧ dim i = 1 ∧ TwoLight i ∧ Late N C (gateTime j₁) i 1 (t' i) := by
    have hv : i ∈ kids Δ cut := (mem_filter.mp hi).1
    obtain ⟨h₀,hd,hu,hc⟩ := q.kid hv
    have hb := (mem_filter.mp hi).2
    unfold rankKid at hb
    have hi₁ : dim i = 1 := by omega
    have hline : Line i := by
      rcases hc with hl|hl
      · exact hl.2
      have := hl.2.size
      omega
    have hl := (seated N C i₁ i).late h₀ q.time hsTime.le hu
    rw [hi₁] at hl
    exact ⟨h₀,hi₁,hline.light,hl⟩
  have pick (i) (hi : i ∈ picks₀ ∪ picks₁) : Pick N C (gateTime j₁) i ∧ dim i ≤ 1 ∧ TwoLight i ∧
      Late N C (gateTime j₁) i (dim i) (ω i) := by
    dsimp only [ω]
    rcases mem_union.mp hi with h|h
    · obtain ⟨hp,hd,hl⟩ := hx i h
      rw [ite_eq_left hd]
      exact ⟨hp,by omega,hl,hp.late hz (by omega)⟩
    obtain ⟨hp,hd,hl,ht⟩ := hy i h
    rw [hd,ite_eq_right (by decide : ¬(1:ℕ)=0)]
    exact ⟨hp,le_rfl,hl,ht⟩
  let divs := (divisors Γ cut).image cut
  have hv (i) (hi : i ∈ divs) : Pick N C (gateTime j₁) i ∧ dim i = 4 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact ⟨q.has v h,h'⟩
  have ha (i) (hi : i ∈ picks₀ ∪ picks₁) : dim i ≠ 4 := by
    have := (pick i hi).2.1
    omega
  have hd : Disjoint (picks₀ ∪ picks₁) divs :=
    disjoint_left.mpr (fun i hi hj => ha i hi (hv i hj).2)
  have hh := blended_total (I₀:=(picks₀ ∪ picks₁) ∪ divs) (ω:=ω) ss hz hm hu
    (fun i hi => (mem_union.mp hi).elim (fun h => (pick i h).1) (fun h => (hv i h).1))
    (fun i hi hn => (pick i ((mem_union.mp hi).resolve_right (fun h => hn (hv i h).2))).2)
  have split_sum (u w : Ideal R → ℚ) :
      (∑ i ∈ (picks₀ ∪ picks₁) ∪ divs, if dim i = 4 then u i else w i) =
      (∑ i ∈ picks₀ ∪ picks₁, w i) + ∑ i ∈ divs, u i := by
    rw [sum_union hd]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => if_neg (ha i hi))
      (sum_congr rfl fun i hi => if_pos (hv i hi).2)
  rw [split_sum (fun _ => 0) (fun i => jointShare (gateTime j₁) E i (dim i) (ω i)),
    split_sum (divWeight E) (fun _ => 0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hh
  have hx' : 0 < gateTime j₁ := lastAt_pos.trans (last_lt.trans (begin_lt.trans hz))
  have hn : 0 ≤ b₀ := le_trans (div_nonneg (mul_nonneg house_pos.le (pow_nonneg ss.scale.large.le _))
    (width5_pos hz (le_refl median) 0).le) hb₀
  have hb : b₀*((∑ i ∈ picks₀ ∪ picks₁, jointShare (gateTime j₁) E i (dim i) (ω i))+
        ((m₀-gateTime j₁)/m₀)*∑ i ∈ divs, divWeight E i) ≤ x*Census.scale := by
    apply le_of_mul_le_mul_right _ (show 0 < m₀-gateTime j₁+1673/10000*gateTime j₁ from
      add_pos (sub_pos.mpr hm) (by positivity))
    linarith only [hmax,mul_le_mul_of_nonneg_left hh hn]
  have hdis : Disjoint picks₀ picks₁ := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have h := (hx i hi).2.1
    have h' := (hy i hj).2.1
    omega
  have hcard : picks₀.card = (pointsOnly Γ cut).card := by
    apply card_image_of_injOn
    intro i hi j hj he
    rw [hs i hi,hs j hj] at he
    exact stamp_inj g w₀ he
  rw [mul_add,mul_sum,←mul_assoc] at hb
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hc
    (sum_nonneg (s:=divs) (fun i _ => show 0 ≤ divWeight E i from fiveCost_nn ss.scale.large)))) hb
  rw [sum_union hdis]
  refine add_le_add ?_ ?_
  · rw [← hcard,show (picks₀.card:ℚ) = ∑ _ ∈ picks₀, (1:ℚ) by simp]
    refine sum_le_sum fun i hi => ?_
    have hd := (hx i hi).2.1
    rw [show ω i = median by exact ite_eq_left hd,hd]
    exact joint_point ss.scale.large hz (hx i hi).1.prime hb₀
  unfold lineBill
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,hd,_,hl⟩ := hy i hi
  rw [show ω i = t' i by exact ite_eq_right (by omega),hd]
  exact joint_line ss.scale.large hz hb₁ hd hl.lower
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedMixed

section UnitRevisedSprint
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {I₀ J₀ : Finset (Ideal R)} {m₀ τ : ℚ}
def quickStep (z : ℚ) (a : ℚ) (j : ℕ) := if j = 4 then z else a
structure Quick (N : Net Ω (Fin 5)) (C : ℕ) (z τ : ℚ) (P : Ideal R) : Prop where
  prime : P.IsPrime
  dimP : dim P = 3
  early : age N C P ≤ τ
  clear : ∀ J : Ideal R, J.IsPrime → J < P → dim J = 4 → z < age N C J
theorem Quick.advance_raw (hf : Quick N C z τ P) (q : Weigh N G C) :
    Nonempty (Probe N whole P 5 (normal5 0 G C 3)) := by
  letI := hf.prime.comap whole
  refine get_probe (u:=univ) (restriction_id ..) hf.prime q.valid
    (solves_all _ _) (fun i _ => q.high i)
    (by change dim P ≤ _;simp [hf.dimP]) (r:=0) rfl (Fintype.card_fin _) ?_
  change normalProduct N.w univ * G ^ ((univ : Finset (Fin 5)).card - dim P) ≤ _
  simp [normalProduct,hf.dimP,normal5]
theorem Quick.advance_one (hf : Quick N C z τ P) (q : Weigh N G C) (hh : OneLight P) :
    Nonempty (Probe N whole P 5 (normal5 1 G C 3)) := by
  obtain ⟨Q,_⟩ := q.one (π:=whole) (restriction_id ..) hf.prime hh hf.dimP (n:=5) (r:=0) rfl rfl
  rw [normal5,show 5-3-1=1 from rfl,pow_one,pow_one,mul_comm]
  exact ⟨Q⟩
theorem Quick.advance (hf : Quick N C z τ P) (ss : WindowSurvey N G C E rows) (a : ℚ) :
    Site N whole stageBox (unitC C) (spaceMass 5 Atlas71.Physical.Revised.limits) 5 P τ (fiveCost (divLevel P) E P 3)
      3 (quickStep z a) := by
  have hb : 3+divLevel P ≤ 5 := by unfold divLevel; split <;> decide
  have hq : Nonempty (Probe N whole P 5 (normal5 (divLevel P) G C 3)) := by
    unfold divLevel
    split
    · exact hf.advance_one ss.weights (by assumption)
    exact hf.advance_raw ss.weights
  refine ⟨hf.dimP,fiveCost_nn ss.scale.large,⟨_,hq,(five_mass ss.scale hb).le⟩,hf.early,?_⟩
  intro J hj hJ hu
  have hd := dim_strict hj hJ hf.prime.ne_top
  rw [hf.dimP] at hd
  have he : dim J = 4 := by omega
  rw [he]
  exact (hf.clear J hj hJ he).le

theorem speed (ss : WindowSurvey N G C E rows) (hs₀ : 0 ≤ τ) (hs : τ ≤ z)
    (hm : z < m₀) (hu : m₀ < value M)
    (h₃ : ∀ i ∈ I₀, Quick N C z τ i)
    (h₄ : ∀ i ∈ J₀, Pick N C z i ∧ dim i = 4) :
    (m₀-z+1673/10000*(z-τ))*
      ((∑ i ∈ I₀, fiveCost (divLevel i) E i 3 * (z-τ))+
      ((m₀-z)/(m₀-τ))*∑ i ∈ J₀, divWeight E i) ≤ 1673/10000 := by
  have hn : ∀ i ∈ I₀ ∪ J₀, ∀ j ∈ I₀ ∪ J₀, i ≤ j → i = j := by
    intro i hi j hj h
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact prime_eq_of_dim (h₃ i hi).prime (h₃ j hj).prime.ne_top h
        (by rw [(h₃ i hi).dimP,(h₃ j hj).dimP])
    · exact prime_eq_of_dim (h₃ i hi).prime (h₄ j hj).1.prime.ne_top h
        (by rw [(h₃ i hi).dimP,(h₄ j hj).2];decide)
    · by_contra hh
      obtain ⟨hp,hd⟩ := h₄ i hi
      have ht := hp.small
      rw [hd,atDim] at ht
      exact ht.not_gt ((h₃ j hj).clear _ hp.prime (lt_of_le_of_ne h hh) hd)
    exact (h₄ i hi).1.antichain (h₄ j hj).1 h
  have hd : Disjoint I₀ J₀ := by
    refine disjoint_left.mpr (fun i hi hj => ?_)
    have := (h₃ i hi).dimP
    have := (h₄ i hj).2
    omega
  have hh (i) (hi : i ∈ I₀ ∪ J₀) (h : i ∉ J₀) := h₃ i ((mem_union.mp hi).resolve_right h)
  have split_sum (u w : Ideal R → ℚ) :
      (∑ i ∈ I₀ ∪ J₀, if i ∈ J₀ then u i else w i) =
      (∑ i ∈ I₀, w i) + ∑ i ∈ J₀, u i := by
    rw [sum_union hd]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => if_neg (disjoint_left.mp hd hi))
      (sum_congr rfl fun i hi => if_pos hi)
  have hv := Focus.offset (L:=id) (U:=I₀ ∪ J₀) (b₀:=z) (x₀:=τ)
    (z:=fun i => if i ∈ J₀ then z else τ)
    (q:=fun i => if i ∈ J₀ then divWeight E i else fiveCost (divLevel i) E i 3)
    (k:=fun i => if i ∈ J₀ then 4 else 3)
    (y₀:=fun i a j => if i ∈ J₀ then a else quickStep z a j)
    (ℓ:=fun i => if i ∈ J₀ then 0 else fiveCost (divLevel i) E i 3 * (z-τ))
    (fun i => if i ∈ J₀ then divWeight E i else 0) ss.five hn
    (by
      intro a ha i hi
      by_cases hj : i ∈ J₀
      · simp only [if_pos hj]
        exact (h₄ i hj).1.divSite ss (h₄ i hj).2 le_rfl a
      simp only [if_neg hj]
      exact (hh i hi hj).advance ss a)
    (by
      intro a ha i hi j hj hk
      split
      · exact ha.le
      unfold quickStep
      split
      · exact hs
      exact hs.trans ha.le)
    (by intro a _ i _;split <;> exact le_rfl)
    (by
      intro a ha i hi j hj hk hx
      split <;> rename_i hv
      · rw [if_pos hv] at hk
        omega
      rw [if_neg hv] at hk
      rw [show j = 3 by omega]
      rfl)
    (by intro i _;split <;> simp [*])
    hs₀ hs
    (by intro i _;split;exact le_rfl;exact mul_nonneg (fiveCost_nn ss.scale.large) (sub_nonneg.mpr hs))
    (by intro i _;split;exact fiveCost_nn ss.scale.large;exact le_rfl)
    hm hu (by
      intro a ha i _
      by_cases hj : i ∈ J₀ <;> simp [hj,quickStep,rise,min_eq_right ha.le] <;> exact le_of_eq (by ring))
  rw [split_sum (fun _ => 0) (fun i => fiveCost (divLevel i) E i 3 * (z-τ)),
    split_sum (divWeight E) (fun _ => 0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hv
  exact hv
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedSprint

section UnitRevisedPartition
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g J : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {i₁ j₁ : Bin} {τ x m₀ b₀ : ℚ}
def badOwner (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) :=
  P ≠ ⊥ ∧ ¬ Parent P (isAxis P)
def drops (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => badOwner N C (home N C i₁ cut z)
def failsLine (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => dim (cut z) = 1 ∧ ¬Line (cut z)
def failsSurface (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => dim (cut z) = 2 ∧ ¬Surface (cut z)
def keepOnly (N : Net Ω (Fin 5)) (C : ℕ) (i₁ : Bin) (Γ : Finset K) (cut : K → Ideal R) :=
  Γ.filter fun z => Usable N C i₁ (cut z)
def extra3 (P : Ideal R) : ℚ :=
  if OneLight P then 371882391 * area5 P 3 else 6700000 * area5 P 3

theorem Assignment.keep (sel : Assignment N C (gateTime j₁) g w₀ Γ cut)
    (hc : median < value i₁.stop) : Regular N C i₁ j₁ g w₀ Γ (keepOnly N C i₁ Γ cut) cut :=
  ⟨sel,hc,Finset.filter_subset ..,fun _ h => (mem_filter.mp h).2⟩
theorem Assignment.cover (sel : Assignment N C (gateTime j₁) g w₀ Γ cut) (i₁ : Bin) : (Γ.card:ℚ) ≤ (keepOnly N C i₁ Γ cut).card + (Section.divisors Γ cut).card +
    (drops N C i₁ Γ cut).card + (pointsOnly Γ cut).card +
    (failsLine Γ cut).card + ((failsSurface Γ cut).card:ℚ) := by
  have hc : Γ ⊆ keepOnly N C i₁ Γ cut ∪ (Section.divisors Γ cut ∪ (drops N C i₁ Γ cut ∪
      (pointsOnly Γ cut ∪ (failsLine Γ cut ∪ failsSurface Γ cut)))) := by
    intro z hz
    simp only [keepOnly,Section.divisors,drops,pointsOnly,failsLine,failsSurface,mem_union,mem_filter,hz,true_and]
    by_cases ht : dim (cut z) = 4
    · exact .inr (.inl ht)
    by_cases hb : badOwner N C (home N C i₁ cut z)
    · exact .inr (.inr (.inl hb))
    by_cases h₀ : dim (cut z) = 0
    · exact .inr (.inr (.inr (.inl h₀)))
    by_cases hl : dim (cut z) = 1 ∧ ¬Line (cut z)
    · exact .inr (.inr (.inr (.inr (.inl hl))))
    by_cases hs : dim (cut z) = 2 ∧ ¬Surface (cut z)
    · exact .inr (.inr (.inr (.inr (.inr hs))))
    have h₅ := (sel.has z hz).proper
    left
    refine ⟨by omega,by omega,?_,fun he => Classical.byContradiction fun h => hb ⟨he,h⟩⟩
    intro hd
    have hh : dim (cut z) = 1 ∨ dim (cut z) = 2 := by omega
    rcases hh with hh|hh
    · exact .inl ⟨by rw [rankKid,hh],Classical.byContradiction fun h => hl ⟨hh,h⟩⟩
    exact .inr ⟨by rw [rankKid,hh],Classical.byContradiction fun h => hs ⟨hh,h⟩⟩
  have hu := Finset.card_le_card hc
  have hv : Γ.card ≤ (keepOnly N C i₁ Γ cut).card + ((Section.divisors Γ cut).card +
      ((drops N C i₁ Γ cut).card + ((pointsOnly Γ cut).card +
      ((failsLine Γ cut).card + (failsSurface Γ cut).card)))) := by
    apply le_trans hu
    iterate 4
      apply le_trans (card_union_le _ _)
      apply Nat.add_le_add_left
    exact card_union_le _ _
  simp only [←add_assoc] at hv
  exact_mod_cast hv
theorem Assignment.quick_bill (sel : Assignment N C (gateTime j₁) g w₀ Γ cut)
    (ss : WindowSurvey N G C E rows) (hg : value i₁.stop ≤ gateTime j₁)
    (hd : ∀ P : Ideal R, Quick N C (gateTime j₁) (value i₁.stop) P → (¬∃ axis, Parent P axis) →
      ∀ Δ ⊆ Γ, On g w₀ P Δ → (Δ.card:ℚ) ≤ extra3 P)
    (hm : gateTime j₁ < m₀) (hu : m₀ < value M)
    {u w : ℚ} (hp : 0 ≤ u)
    (hq : 371882391 * (house*E) ≤ u*Census.scale*(gateTime j₁-value i₁.stop))
    (hr : 6700000 * (house*E^2) ≤ u*Census.scale*(gateTime j₁-value i₁.stop))
    (hc : w ≤ u*((m₀-gateTime j₁)/(m₀-value i₁.stop)))
    (hx : u*(1673/10000) ≤ x*(m₀-gateTime j₁+1673/10000*(gateTime j₁-value i₁.stop))) :
    ((drops N C i₁ Γ cut).card:ℚ) +
      w*Census.scale*(∑ i ∈ (Section.divisors Γ cut).image cut, divWeight E i) ≤ x*Census.scale := by
  let B₀ := drops N C i₁ Γ cut
  let R₀ := B₀.image (home N C i₁ cut)
  have hh (P) (hP : P ∈ R₀) : Quick N C (gateTime j₁) (value i₁.stop) P ∧ ¬∃ axis, Parent P axis := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
    obtain ⟨hz,hne,hbad⟩ := mem_filter.mp hz
    have h₀ := seated N C i₁ (cut z)
    obtain ⟨hp,hd,hv⟩ := h₀.real hne
    refine ⟨⟨hp,hd,hv,?_⟩,?_⟩
    · intro J hj hJ he
      have h := (sel.has z hz).pure J hj (hJ.trans_le h₀.cover) (by omega)
      rw [he] at h
      exact h
    rintro ⟨axis,h⟩
    exact hbad (by rw [h.axis_eq];exact h)

  let V₀ := (Section.divisors Γ cut).image cut
  have hv (i) (hi : i ∈ V₀) : Pick N C (gateTime j₁) i ∧ dim i = 4 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hv
    exact ⟨sel.has v h,h'⟩
  have hh' := speed ss (by unfold value rat; positivity) hg hm hu (fun i hi => (hh i hi).1) hv
  have hs : 0 ≤ Census.scale := by norm_num [Census.scale]
  have he : u*Census.scale*((∑ i ∈ R₀, fiveCost (divLevel i) E i 3 * (gateTime j₁-value i₁.stop))+
      ((m₀-gateTime j₁)/(m₀-value i₁.stop))*∑ i ∈ V₀, divWeight E i) ≤ x*Census.scale := by
    apply le_of_mul_le_mul_right _ (show 0 < m₀-gateTime j₁+1673/10000*(gateTime j₁-value i₁.stop) from
      add_pos_of_pos_of_nonneg (sub_pos.mpr hm) (mul_nonneg (by norm_num) (sub_nonneg.mpr hg)))
    linarith only [mul_le_mul_of_nonneg_left hh' (mul_nonneg hp hs),mul_le_mul_of_nonneg_right hx hs]
  rw [mul_add,mul_sum] at he
  refine le_trans (add_le_add ?_ ?_) he
  swap
  ·
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg (s:=V₀) (fun _ _ => fiveCost_nn ss.scale.large))
    linarith only [mul_le_mul_of_nonneg_right hc hs]
  rw [← fiber_sum (I₀:=R₀) B₀ (home N C i₁ cut) (fun i hi => mem_image_of_mem _ hi)]
  refine le_trans (b:=∑ i ∈ R₀, extra3 i) (sum_le_sum ?_) (sum_le_sum ?_)
  ·
    intro P hP
    refine hd P (hh P hP).1 (hh P hP).2 _ ?_ ?_
    · exact fun _ hz => (mem_filter.mp (fiber_mem.mp hz).1).1
    intro z hz f hf
    obtain ⟨hz,he⟩ := fiber_mem.mp hz
    rw [←he] at hf
    exact sel.onMark z (mem_filter.mp hz).1 ((seated N C i₁ (cut z)).cover hf)
  let y := u*Census.scale
  intro i hi
  rw [fiveCost,div_mul_eq_mul_div (area5 i 3),mul_div_assoc' y]
  apply (le_div_iff₀ (mul_pos house_pos (pow_pos ss.scale.large _))).mpr
  have ha := area5_nn i 3

  have ht₁ := mul_le_mul_of_nonneg_left hq ha
  have ht₀ := mul_le_mul_of_nonneg_left hr ha
  by_cases hv' : OneLight i <;>
    norm_num [divLevel,hv',extra3,y] <;> linarith only [ht₁,ht₀]
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedPartition

section UnitRevisedPowers
set_option autoImplicit false
/- AtlasSimplex71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
theorem full_simplex (a : ℕ) (ha : a ≤ 14448) : standard (Fin 5) Ω ^ a ≤ stageBox := by
  rw [standard_pow]
  intro f hf
  rw [MvPolynomial.mem_restrictTotalDegree,MvPolynomial.totalDegree] at hf
  rw [stageBox,paddedBox,boxSpace,MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hh := (Finset.sup_le_iff.mp hf) m hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_five] at hh
  change m 0 + m 1 + m 2 ≤ 88024 ∧ m 1 + 2*m 2 ≤ 28896 ∧ _
  refine ⟨by omega, by omega,?_⟩
  intro i
  fin_cases i
  · change m 3 ≤ 3119999+1;omega
  change m 4 ≤ 276799+1;omega
theorem degree_power_sub {a : ℕ} (P : Ideal R) (h : standard (Fin 5) Ω ^ a ≤ stageBox) :
    (a:ℚ)^dim P*deg P (standard (Fin 5) Ω) ≤ deg P stageBox := by
  rw [←deg_pow (standard_good _ _)]
  exact deg_mono P ((standard_good _ _).pow a) (padded_good slots Ω Atlas71.Physical.Revised.limits) h
theorem area5_standard (hp : P.IsPrime) (hd : dim P = d) :
    (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω) ≤ area5 P d := by
  have h := degree_power_sub P (full_simplex 14448 le_rfl)
  rw [hd] at h
  rw [div_pow,div_mul_eq_mul_div,area5]
  exact div_le_div_of_nonneg_right h (by positivity)
theorem area5_floor (hp : P.IsPrime) (hd : dim P = d) :
    (14448/88024:ℚ)^d ≤ area5 P d := by
  let D := standard (Fin 5) Ω
  have hh : 0 < deg P D := deg_positive hp.ne_top (standard_good ..) (standard_ample _ _)
  have h : 1 ≤ deg P D := by
    unfold deg mixed at hh ⊢
    have hcast : (0:ℤ) < symbol P (List.replicate (dim P) D) := by exact_mod_cast hh
    exact_mod_cast (show (1:ℤ) ≤ symbol P (List.replicate (dim P) D) by omega)
  exact le_trans (le_mul_of_one_le_right (by positivity) h) (area5_standard hp hd)
theorem parts_count (hp : ∀ P ∈ I₀, P.IsPrime) (hd : ∀ P ∈ I₀, dim P = d)
    (hs : (∑ P ∈ I₀, area5 P d) ≤ x) : (I₀.card:ℚ)*(14448/88024:ℚ)^d ≤ x := by
  simpa using (sum_le_sum (s:=I₀) fun i hi => area5_floor (hp i hi) (hd i hi)).trans hs
end Iris71.Certificate.Corridor.Section
end
end

/- AtlasPowerBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
def PowersFree (π : R →ₐ[K] S) (J : Ideal S) (n : ℕ) (j : σ) : Prop :=
  ∀ r : Fin n → R, (∑ i, π (r i) * MvPolynomial.X j ^ i.val) ∈ J → ∀ i, π (r i) ∈ J
theorem PowersFree.indep (hp : PowersFree π (RingHom.ker δ) n j)
    (hm : Ratios θ) (h : δ.comp π = castTo θ L) :
    LinearIndependent E (fun i : Fin n => δ (MvPolynomial.X j) ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose a b hb ha using fun i => hm (c i)
  let D := ∏ i, b i
  let f := fun i => a i * ∏ j ∈ univ.erase i, b j
  have hn : θ D ≠ 0 := by
    unfold D;rw [map_prod];exact prod_ne_zero_iff.mpr fun i _ => hb i
  have hh (i) : θ (f i) = θ D * c i := by
    have hx : b i * (∏ j ∈ univ.erase i, b j) = D := mul_prod_erase _ b (mem_univ _)
    rw [←ha i,←hx,map_mul]
    rw [map_mul]
    field_simp [hb i]
  have hv (i) : δ (π (f i)) = algebraMap E L (θ D * c i) := by
    rw [← hh,←AlgHom.comp_apply,h]
    rfl
  have ht : (∑ i, π (f i) * MvPolynomial.X j ^ i.val) ∈ RingHom.ker δ := by
    rw [RingHom.mem_ker,map_sum]
    simp only [Algebra.smul_def] at hc
    simp only [map_mul,hv,map_pow,mul_assoc]
    rw [←mul_sum]
    exact mul_eq_zero_of_right _ hc
  have hz := RingHom.mem_ker.mp (hp f ht i)
  change δ (π (f i)) = 0 at hz
  rw [hv] at hz
  exact (mul_eq_zero.mp ((map_eq_zero_iff _ (algebraMap E L).injective).mp hz)).resolve_left hn
theorem PowersFree.size (hp : PowersFree π (RingHom.ker δ) n j)
    (hm : Ratios θ) (h : δ.comp π = castTo θ L) {m : ℕ} (he : n ≤ m) :
    n ≤ extensionSize E δ m := by
  have := ((standard_good σ K).pow m).2
  let U := «over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap)
  have hu (i : Fin n) : δ (MvPolynomial.X j) ^ i.val ∈ U := by
    apply over_mem
    refine ⟨MvPolynomial.X j ^ i.val,?_,map_pow δ _ _⟩
    change MvPolynomial.X j ^ i.val ∈ standard σ K ^ m
    rw [standard_pow,mem_restrictTotalDegree]
    exact ((totalDegree_pow _ _).trans (by simpa using (i.isLt.le.trans he)))
  haveI : Module.Finite E U := by unfold U;infer_instance
  simpa [extensionSize,U] using ((hp.indep hm h).codRestrict U hu).fintype_card_le_finrank
end Atlas71.Multi
end
end

/- AtlasPowerFloor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
variable [Infinite K]
theorem powers_projection (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hd : dim (RingHom.ker δ) = dim (RingHom.ker θ)) (hfree : PowersFree π (RingHom.ker δ) n j) :
    ∃ d : ℕ, n ≤ d ∧ ∀ l : List (Submodule K R), ProperList l →
      dim (RingHom.ker θ) ≤ l.length →
      mixed (RingHom.ker δ) (l.map (carry π)) = (d:ℚ)*mixed (RingHom.ker θ) l := by
  let I := RingHom.ker θ
  let p := List.replicate (dim I) (standard ι K)
  have hp : ProperList p := ProperList.replicate (standard_good _ _) _
  have hq : dim (RingHom.ker θ) ≤ p.length := (List.length_replicate ..).ge
  have hpos : 0 < mixed I p := deg_positive (RingHom.ker_isPrime θ).ne_top
    (standard_good _ _) (standard_ample _ _)
  obtain ⟨r,hr⟩ := horizontal hm h hp (hd.le.trans hq) hq
  refine ⟨extensionSize E δ (r+n),hfree.size hm h (Nat.le_add_left ..),?_⟩
  intro l hl hd'
  obtain ⟨s,hs⟩ := horizontal hm h hl (hd.le.trans hd') hd'
  have he := (hr (r+n+s) (by omega)).symm.trans (hr (r+n) (Nat.le_add_right ..))
  rw [hs (r+n+s) (by omega),mul_right_cancel₀ hpos.ne' he]
theorem projection_floor (hj : J.IsPrime)
    (π : R →ₐ[K] S) (hd : dim J = dim (J.comap π)) (hfree : PowersFree π J n j) :
    ∃ d : ℕ, n ≤ d ∧ ∀ l : List (Submodule K R), ProperList l →
      dim (J.comap π) ≤ l.length →
      mixed J (l.map (carry π)) = (d:ℚ)*mixed (J.comap π) l := by
  let I := J.comap π
  let : I.IsPrime := hj.comap π
  let L := FractionRing (S ⧸ J)
  let E := FractionRing (R ⧸ I)
  let ψ := (geomPoint J).comp π
  have he : RingHom.ker ψ = I := congrArg (fun Q : Ideal S => Q.comap π) (ker_geomPoint J)
  let g := Ideal.Quotient.liftₐ I ψ (fun x hx => show x ∈ RingHom.ker ψ by rw [he];exact hx)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← he];exact hx)
  let u : E →ₐ[K] L := IsFractionRing.liftAlgHom hg
  let : Algebra E L := u.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  have h : (geomPoint J).comp π = castTo (geomPoint I) L := by
    apply AlgHom.ext
    intro x
    change ψ x = u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
    rw [show u = IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  have hh := powers_projection (j:=j) (n:=n) (geom_ratios I) h (by rw [ker_geomPoint,ker_geomPoint];exact hd)
    (by rw [ker_geomPoint];exact hfree)
  rw [ker_geomPoint,ker_geomPoint] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasPowerTangent71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
variable {n p : ℕ} {j : σ}
theorem derivation_free [CharP K p] (hp : J.IsPrime) (D : Derivation K S S)
    (hj : D (MvPolynomial.X j) ∉ J) (hπ : ∀ r, D (π r) = 0)
    (hD : ∀ f ∈ J, D f ∈ J) (h : n ≤ p) : PowersFree π J n j := by
  induction n with
  | zero => exact fun _ _ i => Fin.elim0 i
  | succ n ih =>
    intro r hr i
    let x := (MvPolynomial.X j : S)
    let g : Fin n → R := fun i => (i.succ.val:R) * r i.succ
    have he : D (∑ i, π (r i) * x ^ i.val) = D x * (∑ i, π (g i) * x ^ i.val) := by
      rw [Fin.sum_univ_succ,map_add,Fin.val_zero,pow_zero,mul_one,hπ,zero_add,map_sum,mul_sum]
      apply sum_congr rfl
      intro b _
      rw [Derivation.leibniz,hπ,Derivation.leibniz_pow,smul_zero,add_zero,smul_eq_mul,
        nsmul_eq_mul,Fin.val_succ,Nat.add_sub_cancel]
      unfold g
      rw [map_mul,map_natCast,Fin.val_succ]
      ring
    have hm := hD _ hr
    rw [he] at hm
    have ht := ih (by omega) g ((hp.mem_or_mem hm).resolve_left hj)
    have hs (v : Fin n) : π (r v.succ) ∈ J := by
      have hn : (v.succ.val:K) ≠ 0 := by
        rw [Ne,CharP.cast_eq_zero_iff K p]
        exact Nat.not_dvd_of_pos_of_lt (by simp) (v.succ.isLt.trans_le h)
      have hh := ht v
      unfold g at hh
      rw [map_mul,map_natCast] at hh
      refine (hp.mem_or_mem hh).resolve_left ?_
      rw [←map_natCast (algebraMap K S)]
      exact fun hz => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz
        ((isUnit_iff_ne_zero.mpr hn).map _))
    refine Fin.cases ?_ hs i
    rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one] at hr
    exact (J.add_mem_iff_left (J.sum_mem fun v _ => Ideal.mul_mem_right _ _ (hs v))).mp hr
theorem kills_rename {f : ι → σ} (D : Derivation K S S)
    (hx : ∀ i, D (MvPolynomial.X (f i)) = 0) (a : R) :
    D (rename f a) = 0 := by
  induction a using MvPolynomial.induction_on with
  | C c => rw [rename_C];exact D.map_algebraMap _
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | mul_X a i ha => rw [map_mul,rename_X,Derivation.leibniz,hx,ha,smul_zero,smul_zero,add_zero]
end Atlas71.Multi
end
end

/- AtlasPowerJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
theorem one_free (h : ¬ OneLight P) (hf : F ∈ P) : pderiv 3 F ∈ P ∧ pderiv 4 F ∈ P :=
  ⟨Classical.byContradiction fun h' => h ⟨F,hf,Or.inl h'⟩,Classical.byContradiction fun h' => h ⟨F,hf,Or.inr h'⟩⟩
theorem seed_normal (hp : P.IsPrime) (h : ¬TwoLight P) :
    ∃ D : Derivation Ω R R, (∀ f ∈ P, D f ∈ P) ∧
      (∀ i, D (MvPolynomial.X (xSlot slots i)) = 0) ∧ ∃ j, D (MvPolynomial.X j) ∉ P := by
  by_cases hh : OneLight P
  · obtain ⟨F,hF,h'⟩ := hh
    let D : Derivation Ω R R := (pderiv 3 F) • pderiv 4 - (pderiv 4 F) • pderiv 3
    have he (i : Fin 5) : D (MvPolynomial.X i) = pderiv 3 F * pderiv 4 (MvPolynomial.X i : R) -
        pderiv 4 F * pderiv 3 (MvPolynomial.X i : R) := rfl
    refine ⟨D,fun f hf => Classical.byContradiction fun hn => h ⟨F,hF,f,hf,hn⟩,?_,?_⟩
    · intro i
      rw [he,pderiv_X_of_ne (show xSlot slots i ≠ 4 by fin_cases i <;> decide),
        pderiv_X_of_ne (show xSlot slots i ≠ 3 by fin_cases i <;> decide),mul_zero,mul_zero,sub_zero]
    rcases h' with h'|h'
    · exact ⟨4,by rw [he,pderiv_X_self,pderiv_X_of_ne (show (4:Fin 5) ≠ 3 by decide)]
                  simpa using h'⟩
    exact ⟨3,by rw [he,pderiv_X_self,pderiv_X_of_ne (show (3:Fin 5) ≠ 4 by decide)]
                simpa using h'⟩
  refine ⟨pderiv 3,fun f hf => (one_free hh hf).1,fun i =>
    pderiv_X_of_ne (show xSlot slots i ≠ 3 by fin_cases i <;> decide),3,?_⟩
  rw [pderiv_X_self]
  exact hp.one_notMem
theorem powers_jet (hp : P.IsPrime) (h : ¬ TwoLight P) :
    ∃ j, PowersFree fromJet P p7000 j := by
  let : CharP Ω p7000 := charP_of_injective_ringHom (algebraMap BaseField Ω).injective p7000
  obtain ⟨D,hd,hv,j,hj⟩ := seed_normal hp h
  exact ⟨j,derivation_free hp D hj (kills_rename D hv) hd le_rfl⟩
theorem jet_bound (hp : P.IsPrime) (h : ¬ TwoLight P) (hd : dim P = dim (jetIdeal P)) :
    (p7000:ℚ)*deg (jetIdeal P) jetBox ≤ deg P «Y» := by
  obtain ⟨j,hj⟩ := powers_jet hp h
  obtain ⟨a,ha,he⟩ := projection_floor hp fromJet hd hj
  have hh := he _ (ProperList.replicate jet_box_good (dim P)) (by
    rw [List.length_replicate];exact hd.ge)
  rw [List.map_replicate,show carry fromJet jetBox = «Y» from jet_box_eq] at hh
  rw [deg,deg,hh,hd]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (deg_nonneg jet_box_good _)
end Iris71.Certificate.Corridor.Section
end
end
/- AtlasPowerAxis71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
variable {cut : K → Ideal R} {z₀ : K} {Δ Λ : Finset K} {M₀ : Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable {j₀ : Fin 5} {S₀ : Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
def jetMass (P : Ideal R) := deg (jetIdeal P) jetBox/88024^(dim (jetIdeal P))
theorem jetMass_nn (P : Ideal R) : 0 ≤ jetMass P :=
  div_nonneg (deg_nonneg jet_box_good _) (by positivity)
theorem jetMass_top (hp : P.IsPrime) (hd : dim (jetIdeal P) = 3) :
    jetMass P = Dual.V := by
  have hz : jetIdeal P = ⊥ := (prime_eq_of_dim (show (⊥ : Ideal JetRing).IsPrime from inferInstance)
    (hp.comap fromJet).ne_top bot_le (by rw [dim_zero_ideal,Fintype.card_fin];exact hd.ge)).symm
  let V := boxSpace threeSlots Ω 88021 28892 (rest orderBoth limits)
  have hn : V ≠ ⊥ := by
    have he : (1:JetRing) ∈ V := box_one threeSlots
    intro h
    rw [h,Submodule.mem_bot] at he
    exact one_ne_zero he
  obtain ⟨d,q⟩ := data_exists (E:=threeSlots) (A:=rest orderBoth limits) MonomialOrder.lex
    (Fintype.card_fin 3) le_rfl hn le_rfl
  have he : d 0 = spaceMass 3 (rest orderBoth limits) := q.volume
  rw [jetMass,hd,hz,jetBox,q.stage.dim_deg.2,he,base_mass]
  ring
theorem jet_wide : «Y» ≤ stageBox := by
  intro f hf
  obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
  apply (box_mem slots).mpr
  exact ⟨h₁,h₂,fun i => (h₃ i).trans (by fin_cases i <;> exact Nat.zero_le _)⟩
theorem jet_cost (hp : P.IsPrime) (h : ¬TwoLight P) (hd : dim P = dim (jetIdeal P)) :
    (p7000:ℚ)*jetMass P ≤ area5 P (dim P) := by
  have hh := (jet_bound hp h hd).trans (deg_mono _ jet_good (padded_good ..) jet_wide)
  rw [area5,jetMass,←hd,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (by positivity)
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedPowers

section UnitRevisedUniform
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M d b₁ : ℕ} {E z b t : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w₀ : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R} {P : Ideal R}
variable {r : I → K} {B₁ V₁ : Polynomial K} {a : ℕ} {F : R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R

variable {τ : ℚ} {z₀ : K} {J : Ideal R}
theorem Late.threeJets (hl : Late N C z P 1 τ) (q : Weigh N G C) :
    Nonempty (Probe N whole P 5 (normal5 1 G C 1)) := by
  let := hl.prime.comap whole
  obtain ⟨v,hv,hsize,_⟩ := Solves.complete p7000
    (solves_all (geomPoint (P.comap whole)) N.w) N.bound (fun i _ => q.high i)
    (by rw [ker_geomPoint];change dim P ≤ _;simp [hl.dimP])
  rw [ker_geomPoint] at hsize
  have hh : v.card = 1 := hsize.trans hl.dimP
  obtain ⟨i,he⟩ := card_eq_one.mp hh
  refine get_probe (restriction_id ..) hl.prime q.valid hv (fun i _ => q.high i) hsize.ge
    (r:=0) rfl (Fintype.card_fin _) ?_
  rw [hsize,Nat.sub_self,pow_zero,mul_one,he]
  exact scale_one q i
variable {j₁ i₁ : Bin} {cost e h : ℕ} {D : Settlement.Frame}
theorem uniform (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hd : d ≤ 2) (hb : d+b₁ ≤ 5)
    (hl : ∀ i ∈ A₀, Late N C D.gate i d median)
    (hp : ∀ i ∈ A₀, Nonempty (Probe N whole i 5 (normal5 b₁ G C d))) :
    (∑ i ∈ A₀, area5 i d) ≤ house*D.slope^(5-d-b₁)*D.blend (markAt d) / width5 D.cut d median := by
  have hg : D.cut < D.gate := (Settlement.Frame.ordered s).2.1
  have hc : median < D.cut := by
    rw [show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]]
    exact s.2.2.1.trans s.2.2.2.1
  have hz := hc.trans hg
  have ht := s.2.2.2.2.1
  have hv := mark_le hz hd
  have hn : 0 ≤ markAt d := by
    have h₀ := lastAt_pos.le
    have h₁ := h₀.trans last_lt.le
    interval_cases d <;> first | exact le_rfl | exact h₀ | exact h₁
  have hh := Focus.offset (L:=id) (U:=A₀) (b₀:=D.gate) (x₀:=markAt d)
    (z:=fun _ => markAt d) (q:=fun i => fiveCost b₁ D.slope i d)
    (k:=fun _ => d) (y₀:=fun _ => stair D.gate median)
    (ℓ:=fun i => fiveCost b₁ D.slope i d * width5 D.gate d median) (fun _ => 0) ss.five
    (fun i hi j hj h => prime_eq_of_dim (hl i hi).prime (hl j hj).prime.ne_top h
      (by rw [(hl i hi).dimP,(hl j hj).dimP]))
    (fun a _ i hi => (hl i hi).site ss.scale hb (hp i hi) a)
    (fun _ ha _ _ => reach hz hd le_rfl ha)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ j _ _ hj => under hz hz.le j hj)
    (fun _ _ => Or.inl rfl) hn hv
    (fun i _ => mul_nonneg (fiveCost_nn s.1) (width5_pos hz le_rfl d).le)
    (fun _ _ => le_rfl) ht hm
    (fun a ha i _ => by rw [mul_zero,add_zero];exact (stair_eq hz hd hz.le ha _).le)
  simp only [sum_const_zero,mul_zero,add_zero,fiveCost,←sum_mul,←sum_div] at hh
  have hx : 0 < D.mass-D.gate+1673/10000*(D.gate-markAt d) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (mul_nonneg (by norm_num) (sub_nonneg.mpr hv))
  have hu := (le_div_iff₀ hx).mpr (by rw [mul_comm]; exact hh :
      ((∑ i ∈ A₀,area5 i d)/(house*D.slope^(5-d-b₁))*width5 D.gate d median) *
        (D.mass-D.gate+1673/10000*(D.gate-markAt d)) ≤ 1673/10000)
  have hw : width5 D.cut d median ≤ width5 D.gate d median := by
    have hp := lastAt_pos
    have hq := hp.trans last_lt
    have hr := hq.trans begin_lt
    have h₁ := sub_pos.mpr last_lt
    have h₂ := sub_pos.mpr (last_lt.trans begin_lt)
    have h₃ := sub_pos.mpr begin_lt
    interval_cases d <;> simp only [width5] <;>
      apply mul_le_mul_of_nonneg_left <;> first | positivity | linarith only [hg]
  apply (le_div_iff₀ (width5_pos hc le_rfl _)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hw (sum_nonneg (fun i _ => area5_nn i d)))
  rw [div_mul_eq_mul_div] at hu
  rw [mul_comm (house*_)]
  exact (div_le_iff₀ (mul_pos house_pos (pow_pos s.1 _))).mp hu

theorem line_limit (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hl : ∀ i ∈ A₀, Late N C D.gate i 1 median) :
    (∑ i ∈ A₀, area5 i 1) ≤ D.lines := by
  have hh := uniform ss s hm (by decide : 1 ≤ 2) (by decide : 1+1 ≤ 5) hl
    (fun i hi => (hl i hi).threeJets ss.weights)
  simp only [width5,markAt,show lastAt = Settlement.last by norm_num [lastAt,Settlement.last],
    show beginAt = Settlement.start by norm_num [beginAt,Settlement.start,value,rat],
    show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]] at hh
  exact hh

theorem surface_limit (ss : WindowSurvey N G C D.slope rows) (s : D.safe cost) (hm : D.mass < value M)
    (hl : ∀ i ∈ A₀, Late N C D.gate i 2 median) :
    (∑ i ∈ A₀, area5 i 2) ≤ D.surfaces := by
  have hh := uniform ss s hm (by decide : 2 ≤ 2) (by decide : 2+0 ≤ 5) hl
    (fun i hi => (hl i hi).raw ss.weights (by decide))
  simp only [width5,markAt,
    show beginAt = Settlement.start by norm_num [beginAt,Settlement.start,value,rat],
    show median = Settlement.mid by norm_num [median,Settlement.mid,value,rat]] at hh
  exact hh
end Iris71.Certificate.Corridor.Section
end
end
end UnitRevisedUniform
