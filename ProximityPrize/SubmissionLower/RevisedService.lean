import ProximityPrize.SubmissionLower.RevisedNorth046
import ProximityPrize.SubmissionLower.Sky046
import ProximityPrize.SubmissionLower.PriceRules7112

section PackLinesPhysical7112
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Physical
open Koala7000.IsolatedJet22J (Poly4)
theorem reviseCore {C : Ideal Poly4} (h : Quartz71.Census.Core C) : Quartz72.Census.Core C :=
  ⟨h.isPrime,h.dom_z,h.dom_Y,h.fin_over_z,h.deg_pos,h.deg_lt_p⟩
end Iris71.Physical
end
/- IrisPhysicalHeight -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Quartz72.Census
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ)
open Koala7014.Bezout4Cap (Cap4 Chamber4 deg4Cap zero_mem_Support4Cap)
open MvPolynomial (aeval restrictSupport)
open Iris71.Height
variable {E Ω σ : Type*} [Field E] [Field Ω] [Finite σ] [Infinite Ω]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E]
variable {y : Fin 3 → E} {S : Set (Fin 3 →₀ ℕ)}
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
local instance : Infinite BaseField :=
  Infinite.of_injective (algebraMap (Polynomial K1_14.L) BaseField)
    (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
theorem pole_zero72 {I : Ideal Poly4} {H : ℕ} (h : deg4Cap I (1,0,0,0) ≤ H) :
    PoleBound I 0 H := by
  intro D hC
  rw [Window.jet_weight hC (by unfold Chamber4;decide) (by decide)] at h
  unfold Window.weight Window.pole at h
  rw [← RevisedBezoutian4Cap7014.poleDivOfSet_congr hC flat_single]
  exact_mod_cast h
theorem Ready.pole72 (h : Ready Ω y S) (c : Chart J g y)
    {V : Submodule Ω (MvPolynomial σ Ω)} (hv : Good V) (ht : y 0 ∈ V.map g.toLinearMap)
    {H : ℕ} (hle : mixed J [V] ≤ H) : PoleBound (curve y) 0 H := by
  apply pole_zero72
  apply LE.le.trans _ hle
  apply h.cap c (by unfold Chamber4;decide) hv
  apply realize_support
  rw [flat_single]
  rintro d (rfl|hd)
  · simp only [MvPolynomial.monomial_zero',map_one]
    exact ⟨1,hv.1,map_one g⟩
  · rw [Set.mem_singleton_iff] at hd
    rw [hd,← MvPolynomial.X,MvPolynomial.aeval_X]
    exact ht
end Iris71.Physical
end
end

/- IrisPhysicalPlaces -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz72.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 RevisedBezoutian4Cap7014
open Bezoutian3Cap7000 (baseFieldEquivRatFunc toPoly3Z_X_lt)
variable {C : Ideal Poly4} {a d : ℕ}
abbrev FieldX72 (hC : Witness C a) := FiberX L (CurveK4 C hC)
def underlying72 (hC : Witness C a) : FieldX72 hC ≃+* (Poly3Z ⧸ C.map toPoly3Z) :=
  (toFX L (CurveK4 C hC)).symm.trans (CurveK4.ringEquivQuot C hC)
theorem underlying_base72 (hC : Witness C a) (r : BaseField) :
    underlying72 hC (algebraMap (RatFunc L) (FieldX72 hC) (baseFieldEquivRatFunc r)) =
      algebraMap RatZ (Poly3Z ⧸ C.map toPoly3Z) (algebraMap BaseField RatZ r) := by
  rw [← evalFX_C]
  change CurveK4.ringEquivQuot C hC (CurveK4.fromPoly4 C hC (MvPolynomial.C r)) = _
  rw [CurveK4.fromPoly4_C]
  rfl
theorem underlying_coord72 (hC : Witness C a) (i : Fin 3) :
    underlying72 hC (evalFX hC (MvPolynomial.X i.castSucc)) =
      Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  change Ideal.Quotient.mk _ (toPoly3Z (MvPolynomial.X i.castSucc)) = _
  rw [toPoly3Z_X_lt]
variable {E : Type*} [Field E] [Algebra RatZ E] [Algebra BaseField E]
variable [IsScalarTower BaseField RatZ E] {y : Fin 3 → E}
variable (hc : Witness (curve y) a) (hd : Witness (curve (flipped y)) d)
def exchangeFX72 : FieldX72 hc ≃ₐ[RatFunc L] FieldX72 hd where
  __ := ((underlying72 hc).trans (swapPayload y).toRingEquiv).trans (underlying72 hd).symm
  commutes' r := by
    obtain ⟨u,rfl⟩ := baseFieldEquivRatFunc.surjective r
    apply (underlying72 hd).injective
    change underlying72 hd ((underlying72 hd).symm (swapPayload y (underlying72 hc (algebraMap (RatFunc L) (FieldX72 hc) (baseFieldEquivRatFunc u))))) = _
    rw [RingEquiv.apply_symm_apply,underlying_base72,underlying_base72,AlgEquiv.commutes]
theorem exchangeFX_coordinate72 :
    exchangeFX72 hc hd (evalFX hc (MvPolynomial.X 1)) = evalFX hd (MvPolynomial.X 0) := by
  apply (underlying72 hd).injective
  change underlying72 hd ((underlying72 hd).symm (swapPayload y
    (underlying72 hc (evalFX hc (MvPolynomial.X (Fin.castSucc 1)))))) =
      underlying72 hd (evalFX hd (MvPolynomial.X (Fin.castSucc 0)))
  rw [RingEquiv.apply_symm_apply,underlying_coord72,underlying_coord72,swap_payload_mk,
    MvPolynomial.rename_X]
  rfl
end Iris71.Physical
end
end

/- IrisPhysicalPole -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Physical
open Module Submodule Koala7000.IsolatedJet22J Quartz72.Census
open K1_14 (L)
open CurveRR7000 CurveRRConst7000 CurveFiberDeg7000 TameJung7000 RevisedBezoutian4Cap7014
variable {C : Ideal Poly4} {a d : ℕ}
def simple72 (hc : Witness C a) (i : Fin 4) :=
  poleDivOfSet hc ({0,Finsupp.single i 1} : Set (Fin 4 →₀ ℕ))
theorem simple_at72 (hc : Witness C a) (i : Fin 4) (v : Place (RatFunc L) (FieldX72 hc)) :
    simple72 hc i v =
      ((max 0 (-Place.ord (RatFunc L) (FieldX72 hc) v (evalFX hc (MvPolynomial.X i)))).toNat : ℤ) := by
  classical
  let S := ({0,Finsupp.single i 1} : Set (Fin 4 →₀ ℕ))
  have hs : S.toFinite.toFinset = {0,Finsupp.single i 1} := by ext; simp [S]
  have ho : Place.ord (RatFunc L) (FieldX72 hc) v 1 = 0 := by simp [Place.ord]
  unfold simple72
  rw [poleDivOfSet_apply,hs,Finset.sup_insert,Finset.sup_singleton]
  simp [MvPolynomial.monomial_zero',MvPolynomial.X,ho]
variable {E : Type*} [Field E] [Algebra RatZ E] [Algebra BaseField E]
variable [IsScalarTower BaseField RatZ E] {y : Fin 3 → E}
theorem simple_swap72 (hc : Witness (curve y) a) (hd : Witness (curve (flipped y)) d) :
    Divisor.deg (RatFunc L) (FieldX72 hd) (simple72 hd 0) =
    Divisor.deg (RatFunc L) (FieldX72 hc) (simple72 hc 1) := by
  obtain ⟨e,_,ho,he⟩ := exists_place_equiv_of_ringEquiv (exchangeFX72 hc hd)
  have hv (P : Place (RatFunc L) (FieldX72 hc)) : simple72 hd 0 (e P) = simple72 hc 1 P := by
    rw [simple_at72,simple_at72,← exchangeFX_coordinate72 hc hd,ho]
  have hs : (simple72 hd 0).support = (simple72 hc 1).support.map e.toEmbedding := by
    ext Q
    simp only [Finsupp.mem_support_iff,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨e.symm Q,?_,e.apply_symm_apply Q⟩
      rwa [← hv,e.apply_symm_apply]
    · rintro ⟨P,hP,rfl⟩
      rwa [hv]
  unfold Divisor.deg
  rw [Finsupp.sum,Finsupp.sum,hs,Finset.sum_map]
  exact Finset.sum_congr rfl fun P _ => by simp only [Equiv.toEmbedding_apply,hv,he]
variable {Ω σ : Type*} [Field Ω] [Finite σ] [Infinite Ω]
variable [Algebra BaseField Ω] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable {S : Set (Fin 3 →₀ ℕ)}
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
open Atlas71.Multi
theorem Ready.pole_one72 (h : Ready Ω y S) (c : Chart J g y)
    (ht : Transcendental BaseField (y 1))
    {V : Submodule Ω (MvPolynomial σ Ω)} (hv : Good V) (hx : y 1 ∈ V.map g.toLinearMap)
    {H : ℕ} (hle : mixed J [V] ≤ H) : PoleBound (curve y) 1 H := by
  have h' := h.flip ht
  obtain ⟨d,hd⟩ := (reviseCore h'.core).witness
  have hp := h'.pole72 c.flip hv hx hle d hd
  intro a hc
  exact (simple_swap72 hc hd).symm.trans_le hp
end Iris71.Physical
end
end

noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Physical
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open Koala7000.IsolatedJet22J (BaseField Poly4 RatZ p7000)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3 Support4Cap3_finite zero_mem_Support4Cap3)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open MvPolynomial (aeval)
variable {Ω E σ : Type} [Field Ω] [Infinite Ω] [Field E] [Finite σ]
variable [Algebra BaseField Ω] [Algebra BaseField E] [Algebra Ω E] [IsScalarTower BaseField Ω E]
variable [Algebra RatZ E] [IsScalarTower BaseField RatZ E] [Normal BaseField Ω]
variable {J : Ideal (MvPolynomial σ Ω)} {g : MvPolynomial σ Ω →ₐ[Ω] E}
variable {y : Fin 3 → E} {W : Submodule Ω (MvPolynomial σ Ω)}
variable {S : Set (Fin 3 →₀ ℕ)}
variable [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
variable [Algebra RatZ (FieldOf Ω)] [IsScalarTower RatZ (FieldOf Ω) E] [Module.Finite (FieldOf Ω) E]
variable {r : I → K} {G F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Data.jet72 {keep : Keep} {s : Cap4} (c : Data J g y (point4 keep G) Γ)
    (h : Quartz72.Input r G t B V F a w) (hΓ : Γ ⊆ t) {k : ℕ} (hFloor : B.natDegree-a ≤ k) (hTop : k ≤ 5526)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000)
    (h0 : Transcendental BaseField (y 0))
    (hk : Admissible keep s) (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178305 (131071 + k) s < 129*p7000)
    (hy : ∀ i, y i = 0 ∨ Finsupp.single i 1 ∈ Quartz71.Census.Slice s)
    (hW : Good W) (hw : ∀ m ∈ Quartz71.Census.Slice s, value y m ∈ W.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y (Quartz71.Census.Slice s)) :
    (10000 : ℚ) * Γ.card ≤ (Kcost1 178305 (131071 + k) s : ℚ) * mixed J [W] := by
  rcases c.alternative hv hn h0 (zero_mem_Support4Cap3 ..) (Support4Cap3_finite ..) hy hW hw hspan
    with hl|hr
  · have hmin : (89000:ℚ) ≤ Kcost1 178305 (131071 + k) s := by
      exact_mod_cast (le_max_left _ _ : 89000 ≤ Kcost1 178305 (131071 + k) s)
    have hh := mixed_nonneg (l:=[W]) (I:=J) (by simpa [ProperList] using hW) c.small
    linarith only [hl,hh,mul_le_mul_of_nonneg_right hmin hh]
  · have he := h.spanning hΓ (k:=k) hFloor hTop ⟨keep.first,keep.second⟩ hk hch hp heps (reviseCore hr.core) hr.spans c.evaluation
    push_cast at he
    refine he.trans (mul_le_mul_of_nonneg_left (hr.cap c.toChart hch hW ?_) (Nat.cast_nonneg _))
    apply realize_support
    rw [← slice_flat]
    rintro _ ⟨m,hm,rfl⟩
    rw [window_eval]
    exact hw _ hm
theorem Data.rectangle72 {U T : Submodule Ω (MvPolynomial σ Ω)} {b : ℕ}
    (c : Data J g y (rectPoint G) Γ) (h : Quartz72.Input r G t B V F a w) (hΓ : Γ ⊆ t)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000) (hb : 1 ≤ b)
    (h0 : Transcendental BaseField (y 0)) (h1 : Transcendental BaseField (y 1)) (h2 : y 2 = 0)
    (hU : Good U) (hu : y 0 ∈ U.map g.toLinearMap) (hT : Good T) (ht : y 1 ∈ T.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y (Rectangle 1158 b)) :
    (10000 : ℚ)*Γ.card ≤ 89000 * (1158*mixed J [U] + b*mixed J [T]) := by
  obtain ⟨M,hm,he,hw⟩ := rectangle_system 1158 b c.small hU hu hT ht
  have hy (i : Fin 3) : y i = 0 ∨ Finsupp.single i 1 ∈ Rectangle 1158 b := by
    fin_cases i
    · exact .inr (by simp [Rectangle])
    · exact .inr (by simp [Rectangle,hb])
    · exact .inl h2
  rcases c.alternative hv hn h0 (by simp [Rectangle]) (rectangle_finite 1158 b) hy hm hw hspan
    with hl|hr
  · rw [he] at hl
    norm_num at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℚ) Γ.card]
  · obtain ⟨H,hH⟩ := mixed_nat hU c.small
    obtain ⟨n,hn⟩ := mixed_nat hT c.small
    rw [hH,hn]
    exact_mod_cast h.rectangle hΓ (reviseCore hr.core) hr.spans (hr.pole72 c.toChart hU hu hH.le)
      (hr.pole_one72 c.toChart h1 hT ht hn.le) c.evaluation
end Iris71.Physical
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def Packet72 (g : Decoders) (w : K) (t : Finset K) (h : ℕ) : Prop :=
  ∃ (r : I → K) (B V : Polynomial K) (F : Decoders) (a : ℕ),
    Chord r g t B V F a w ∧ (∀ z ∈ t, 178305 ≤ (marks r (g z)).card) ∧ (a+1070 ≤ B.natDegree ∧ 1070 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h
variable {g : Decoders} {w : K} {t : Finset K} {h : ℕ}
theorem Packet72.input (p : Packet72 g w t h) (hl : 1004 ≤ h) (hu : h ≤ 5526) :
    ∃ r B V F a, Quartz72.Input r g t B V F a w ∧ B.natDegree - a ≤ h := by
  obtain ⟨r,B,V,F,a,hc,hh,he⟩ := p
  exact ⟨r,B,V,F,a,⟨hc,hh,by omega,by omega⟩,by omega⟩
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Parameter
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Curve (Keep Admissible point4)
open Quartz71.Census (Rectangle rectPoint)
open Koala7014.Bezout4Cap (Cap4 Chamber4 Support4Cap3)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.jet_price72 (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G w J Γ) (p : Packet72 G w t h) (hl : 1004 ≤ h) (hh : h ≤ 5526) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178305 (131071 + h) s < 129*p7000)
    {W : System} (hW : Good W)
    (hw : ∀ m ∈ Quartz71.Census.Slice s, Physical.value (jet f (pick s)) m ∈ W.map f.toLinearMap)
    (hspan : ∀ q, aeval (R:=Generic 1) (jet f (pick s)) q ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    (10000 : ℚ)*Γ.card ≤ (Kcost1 178305 (131071 + h) s : ℚ)*mixed J [W] := by
  obtain ⟨r,B,V,F,a,hI,he⟩ := p.input hl hh
  rw [hf.degree] at hn
  apply with_seed E (trans (label w))
  intro _ _ _ _ _ _ hs
  have h0 : Transcendental BaseField (f (MvPolynomial.X 0)) :=
    Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
  exact (hf.jet_data hd hz hs (pick s)).jet72 hI hΓ he hh hs (by exact_mod_cast hn) h0
    (pick_ok s) hch hp heps (pick_coords f hch hp) hW hw hspan
theorem Fibre.rectangle_price72 (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (ht : Nonconstant J 4) (hz : On G w J Γ) (p : Packet72 G w t h)
    (hl : 1004 ≤ h) (hh : h ≤ 5526) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {b : ℕ} (hb : 1 ≤ b)
    (hspan : ∀ q, aeval (R:=Generic 1) (pair f w) q ∈
      space (Generic 1) (pair f w) (Rectangle 1158 b)) :
    (10000 : ℚ)*Γ.card ≤ 89000 * (1158*mixed J [U] + b*lineR J) := by
  obtain ⟨r,B,V,F,a,hI,_⟩ := p.input hl hh
  rw [hf.degree] at hn
  apply with_seed E (trans (label w))
  intro _ _ _ _ _ _ hs
  have h0 : Transcendental BaseField (f (MvPolynomial.X 0)) :=
    Transcendental.restrictScalars (algebraMap BaseField Ω).injective (coordinate_trans hf.vanish hu)
  have h1 : Transcendental BaseField (conjugate f w) :=
    Transcendental.restrictScalars (algebraMap BaseField Ω).injective (conjugate_trans hf.vanish ht w)
  exact (hf.rect_data hd hz hs).rectangle72 hI hΓ hs (by exact_mod_cast hn) hb h0 h1 rfl
    (varied_good _) (value_mem f) (box_good ..) (conjugate_mem f w) hspan
theorem Fibre.direct72 (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G w J Γ) (p : Packet72 G w t h) (hl : 1004 ≤ h) (hh : h ≤ 5526) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178305 (131071 + h) s < 129*p7000) {q : ℕ}
    (hD : s.1 ≤ q) (hW : 88024*s.2.2.2 ≤ 28896*q)
    (hspan : ∀ p, aeval (R:=Generic 1) (jet f (pick s)) p ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    (10000 : ℚ)*Γ.card ≤ (Kcost1 178305 (131071 + h) s : ℚ)*(q*lineH J) :=
  (hf.jet_price72 hd hu hz p hl hh hΓ hn hch hp heps (frame_good ..) (frame_value f s) hspan).trans
    (mul_le_mul_of_nonneg_left (frame_degree hd hD hW) (Nat.cast_nonneg _))
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Chamber4 Support4Cap3)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Polynomial
variable {E D : Type} [Field E] [Field D] [Algebra D E] [Module.Finite D E]
variable {J : Ideal R} [Algebra Ω E] [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
variable [Module.Finite (Generic 1) E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
theorem Fibre.scalar_price72 (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G w J Γ) (p : Packet72 G w t h) (hl : 1004 ≤ h) (hh : h ≤ 5526) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ 1159) :
    (Γ.card : ℚ) ≤ (51531/5)*lineH J := by
  obtain ⟨he,hK⟩ := Quartz72.Curve.cost_rectangle
    ((Quartz72.Curve.lam_mono (T:=178305) (L0:=(1158,0,0,0))
      (show 131071 + h ≤ 136597 by omega)).trans (by decide))
  have hspan : ∀ q, MvPolynomial.aeval (R:=Generic 1) (jet f (pick (1158,0,0,0))) q ∈
      space (Generic 1) (jet f (pick (1158,0,0,0))) (Quartz71.Census.Slice (1158,0,0,0)) := by
    have hy : jet f (pick (1158,0,0,0)) = ![f (MvPolynomial.X 0),0,0] := by simp [jet,pick]
    rw [hy]
    exact scalar_caps (d:=1158) hs
  have h₀ : 0 ≤ lineH J := div_nonneg
    (mixed_nonneg (l:=[«Y»]) (by simpa [ProperList] using (show Good «Y» from box_good ..)) hd)
    (by norm_num)
  have h₁ := hf.direct72 hd hu hz p hl hh hΓ hn (by unfold Chamber4;decide) (by decide)
    he (q:=1158) le_rfl (by decide) hspan
  have hk : (Kcost1 178305 (131071 + h) (1158,0,0,0) : ℚ) ≤ 89000 := by exact_mod_cast hK
  norm_num at h₁
  linarith only [h₁,h₀,mul_le_mul_of_nonneg_right hk h₀]
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open Quartz71 (physical seed XField)
open Quartz71.Curve (toBase_point scalarPoint point4 value)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc)
open scoped Polynomial.Bivariate
variable {w : K} {G : Decoders} {Γ t : Finset K} {h d u : ℕ}
theorem Packet72.value_price (p : Packet72 G w t h) (hl : 1004 ≤ h) (hh : h ≤ 5526)
    (hΓ : Γ ⊆ t) {P : Polynomial (Polynomial Ω)} (hP : P ≠ 0) (hg : Iris71.Rect.Grid P d u)
    (hd : 1 ≤ d) (hu : 1 ≤ u) (ht : u ≤ 448)
    (hv : ∀ z ∈ Γ, Polynomial.aevalAeval (label z) (point G w z 0) P = 0) :
    (Γ.card:ℚ) ≤ 89/10*u*d+u := by
  obtain ⟨r,B,V,F,a,hI,_⟩ := p.input hl hh
  obtain ⟨c,hc,h⟩ := to_labels hP hg hv
  rcases eq_or_lt_of_le hu with he|he
  · subst u
    have hd' := (build_grid c).1
    have hn := hI.linear_value hΓ hd ((horizontal_coeff _ 1).trans hd')
      ((horizontal_coeff _ 0).trans hd') (linear_ne hc)
      (fun z hz => (linear_eval (c:=c) _ _).trans (h z hz))
    have h₁ : (Γ.card:ℚ) < 7*d := by exact_mod_cast hn
    rw [Nat.cast_one]
    linarith only [h₁,show (0:ℚ) ≤ d from Nat.cast_nonneg _]
  · obtain ⟨h₀,h₁,h₂,h₃⟩ := pack_degree c
    apply law_le he
    apply hI.scalar_small hΓ (pack_ne hc) h₁ h₂ h₀ h₃ he ht
    intro z hz
    rw [pack_eval]
    exact h z hz
end Iris71.Geo
end
end PackLinesPhysical7112

section PackFarePoint7112
set_option Elab.async false
-- Source module RevisedSale
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000
variable {e : Entry} {w : Span} {k l u cap top q : ℕ} {p : Tariff} {a : Bounds}

/-- Common constraints for the five possible families of components. -/
structure Component (p : Tariff) (w : Span) (e : Entry) : Prop where
  points : 0 ≤ e.N
  ceiling : e.N ≤ 265
  late : e.t ≤ val w.time
  pay : e.Q ≤ rat 200 p.hi
  control : val p.tax.s * e.Q ≤ e.H
  degree : 0 ≤ e.G
  height : 0 ≤ e.H
  other : 0 ≤ e.J
  half : e.G/2 ≤ e.J

theorem Component.left (c : Component p w e) : 0 ≤ e.g ∧ 0 ≤ e.h := by
  unfold Entry.g Entry.h
  constructor <;> split <;> first | exact c.degree | exact c.height | exact le_rfl

theorem Component.under (c : Component p w e) (hr : val q * e.N ≤ e.Q) :
    val (times p.tax.s q)*e.N ≤ e.H := by
  apply le_trans (mul_le_mul_of_nonneg_right (times_le _ _) c.points)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hr (val_nn _)).trans c.control

theorem Component.share (c : Component p w e) (hr : val q * e.N ≤ e.Q) (n : ℕ) :
    val («over» (times n q) (p.hi*500000))*e.N ≤ val n := by
  have hx : e.Q ≤ val (p.hi*500000) := c.pay.trans_eq (by unfold val rat unit;push_cast;ring)
  have hy := mul_le_mul_of_nonneg_left (hr.trans hx) (val_nn n)
  rcases Nat.eq_zero_or_pos (p.hi*500000) with h|h
  · rw [h];simpa [«over»] using val_nn n
  apply le_of_mul_le_mul_right _ (val_pos h)
  rw [mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right ((over_le _ _).trans (times_le _ _)) c.points)
  rw [mul_assoc]
  exact hy

theorem maximum {n m : ℕ} {b : ℚ} (hz : 0 ≤ e.N)
    (h : val n * e.N ≤ b) (h' : val m * e.N ≤ b) : val (max n m) * e.N ≤ b := by
  rw [val_max,max_mul_of_nonneg _ _ hz]
  exact max_le h h'

structure Curve (p : Tariff) (w : Span) (e : Entry) (k l u cap top q : ℕ) : Prop where
  child : val q * e.N ≤ e.Q
  g : val l ≤ e.G
  h : e.H ≤ val cap
  population : e.N ≤ val top
  under : e.G/2 + val u*e.N ≤ e.H
  jet : k ≠ 9 ∧ k ≠ 11 → e.g = e.G ∧ e.G ≤ val (if k=10 then w.g else w.G)
  front : k ≠ 9 → e.h = e.H ∧ e.H ≤ val (if k=10 then w.h else if k=11 then w.J else w.H)

theorem Curve.base (f : Curve p w e k l u cap top q) (c : Component p w e) :
    val (perDegree l u cap top)*e.N ≤ e.G := by
  apply maximum c.points
  · exact (mul_le_mul_of_nonneg_left f.population (val_nn _)).trans ((over_le ..).trans f.g)
  have hl : val u*e.N ≤ val (cap-l/2) := by
    rw [val_ramp]
    apply le_max_of_le_right
    linarith only [f.under,f.h,f.g,val_half l]
  rcases Nat.eq_zero_or_pos (cap-l/2) with he|he
  · rw [he];simpa [«over»] using c.degree
  have hh := ((over_le _ (cap-l/2)).trans (times_le l u)).trans
    (mul_le_mul_of_nonneg_right f.g (val_nn _))
  apply le_of_mul_le_mul_right _ (val_pos he)
  rw [mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right hh c.points)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl c.degree

theorem Curve.covers (f : Curve p w e k l u cap top q) (c : Component p w e) :
    (p.direct w k l u cap top q).Covers e := by
  have hb := f.base c
  have hh : val (max (perDegree l u cap top/2+u) (times p.tax.s q))*e.N ≤ e.H := by
    apply maximum c.points _ (c.under f.child)
    rw [val_add,add_mul]
    have hl := mul_le_mul_of_nonneg_right (val_half (perDegree l u cap top)) c.points
    linarith only [hl,hb,f.under]
  have hb' := mul_le_mul_of_nonneg_right (val_half (perDegree l u cap top)) c.points
  have hx : val l/2 ≤ e.H := by
    linarith only [f.under,f.g,mul_nonneg (val_nn u) c.points]
  refine ⟨c.points,c.late,f.child,?_,?_,hh,?_,?_,?_,?_,?_,?_⟩
  · change val (if k ≠ 9 ∧ k ≠ 11 then perDegree l u cap top else 0)*e.N ≤ e.g
    split
    · exact hb.trans_eq (f.jet (by assumption)).1.symm
    simpa using c.left.1
  · change val (if k=9 then 0 else _)*e.N ≤ e.h
    split
    · simpa using c.left.2
    exact hh.trans_eq (f.front (by assumption)).1.symm
  · change val (perDegree l u cap top/2)*e.N ≤ e.J
    linarith only [hb',hb,c.half]
  · change val (if (k ≠ 9 ∧ k ≠ 11) ∧ 0 < perDegree l u cap top then l else 0) ≤ e.g
    split
    · rename_i h
      exact f.g.trans_eq (f.jet h.1).1.symm
    simpa using c.left.1
  · simp only [Tariff.direct]
    split
    · rename_i h
      exact ((val_half _).trans hx).trans_eq (f.front h.1).1.symm
    exact val_zero.le.trans c.left.2
  · change e.N ≤ val (265*unit)
    rw [val_whole]; norm_num; exact c.ceiling
  · simp only [Tariff.direct]
    split
    · exact hb.trans (f.jet (by assumption)).2
    simp only [show value 0 = 0 from val_zero,zero_mul]
    exact val_nn _
  · simp only [Tariff.direct]
    split
    · simp only [show value 0 = 0 from val_zero,zero_mul]
      exact val_nn _
    exact hh.trans (f.front (by assumption)).2

structure Axial (p : Tariff) (w : Span) (e : Entry) (a : Bounds) (q : ℕ) : Prop where
  debit : val q * e.N ≤ e.Q
  limit : e.N ≤ val a.fee
  degree : val a.G ≤ e.G
  height : val a.H ≤ e.H
  other : val a.J ≤ e.J
  base : val a.g*e.N ≤ e.G
  front : val a.h*e.N ≤ e.H
  reverse : val a.j*e.N ≤ e.J
  jet : 2 ≤ a.mode → e.g = e.G ∧ e.G ≤ val (if a.mode=2 then w.g else w.G)
  left : a.mode ≠ 0 → e.h = e.H ∧ e.H ≤ val (if a.mode=2 then w.h else if a.mode=1 then w.J else w.H)

def ratio (p : Tariff) (n b q : ℕ) := max b («over» (times n q) (p.hi*500000))

def axisFace (p : Tariff) (w : Span) (a : Bounds) (q : ℕ) : Price :=
  let g := ratio p a.G a.g q
  let h := max (ratio p a.H a.h q) (times p.tax.s q)
  let j := ratio p a.J a.j q
  ⟨w.time,q,if 2 ≤ a.mode then g else 0,if a.mode=0 then 0 else h,h,j,
    if 2 ≤ a.mode then a.G else 0,if a.mode=0 then 0 else a.H,a.fee,
    if a.mode=2 then w.g else w.G,if a.mode=2 then w.h else if a.mode=1 then w.J else w.H⟩

theorem Axial.face (f : Axial p w e a q) (c : Component p w e) :
    (axisFace p w a q).Covers e := by
  have hb : val (ratio p a.G a.g q)*e.N ≤ e.G :=
    maximum c.points f.base ((c.share f.debit a.G).trans f.degree)
  have hh : val (max (ratio p a.H a.h q) (times p.tax.s q))*e.N ≤ e.H :=
    maximum c.points (maximum c.points f.front ((c.share f.debit a.H).trans f.height))
      (c.under f.debit)
  have hj : val (ratio p a.J a.j q)*e.N ≤ e.J :=
    maximum c.points f.reverse ((c.share f.debit a.J).trans f.other)
  refine ⟨c.points,c.late,f.debit,?_,?_,hh,hj,?_,?_,f.limit,?_,?_⟩
  · change val (if 2 ≤ a.mode then ratio p a.G a.g q else 0)*e.N ≤ e.g
    split
    · exact hb.trans_eq (f.jet (by assumption)).1.symm
    simpa using c.left.1
  · change val (if a.mode=0 then 0 else _)*e.N ≤ e.h
    split
    · simpa using c.left.2
    exact hh.trans_eq (f.left (by assumption)).1.symm
  · change val (if 2 ≤ a.mode then a.G else 0) ≤ e.g
    split
    · exact f.degree.trans_eq (f.jet (by assumption)).1.symm
    simpa using c.left.1
  · change val (if a.mode=0 then 0 else a.H) ≤ e.h
    split
    · simpa using c.left.2
    exact f.height.trans_eq (f.left (by assumption)).1.symm
  · simp only [axisFace]
    split
    · exact hb.trans (f.jet (by assumption)).2
    simp only [show value 0 = 0 from val_zero,zero_mul]
    exact val_nn _
  · simp only [axisFace]
    split
    · simp only [show value 0 = 0 from val_zero,zero_mul]
      exact val_nn _
    exact hh.trans (f.left (by assumption)).2

theorem Axial.covers {i rt : ℕ} (f : Axial p w e a (p.axisPrice w a i rt).q)
    (c : Component p w e) : (p.axisPrice w a i rt).Covers e := f.face c

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

variable {e : Entry} {w : Span} {k l u cap top q : ℕ} {p : Tariff} {a : Bounds}
variable {m : Sheet} {s : Script} {P : ℕ → Prop} {b : QuotePanel}

structure Inputs where
  charge : ℕ
  cap : ℕ
  top : ℕ
  q : ℕ

def numbers (p : Tariff) (w : Span) (k l d v y : ℕ) : Inputs :=
  let f := p.tax
  if k ≤ 11 then
    ⟨«over» (f.lowAt k*reciprocalN (f.L₀*lowDegreeN d)) (lowDegreeN d),
      if k=9 then w.C else if k=10 then min w.C w.h else if k=11 then w.J else w.H,
      if k=9 then 417619641 else 265*unit,p.project w.r (lowDegreeN d) w.C⟩
  else
    let h := w.H-l/2
    let n := reciprocalN (f.L₂*d)
    let u := if k=12 then «over» (f.high*n) (areaCostN d) else if k=13 then
      «over» unit (timesUp f.g₁ (timesUp d d)+timesUp f.g₂ (timesUp h h)+timesUp f.g₃ (timesUp d h))
      else 0
    let top := if k=14 ∧ 0 < n then min (265*unit)
      (timesUp f.d₁ (timesUp d (w.J-l/2))+timesUp f.d₂ y) else 265*unit
    let q := p.project w.r (if k=12 then Tariff.jetAtN d w.r else Tariff.inv d w.r v) w.H
    ⟨u,w.H,top,q⟩

theorem numbers_eq (p : Tariff) (w : Span) (k l d v y : ℕ) :
    let x := numbers p w k l d v y
    p.curvePrice w k l d v y = p.direct w k l x.charge x.cap x.top x.q := by
  by_cases h : k ≤ 11 <;> simp only [numbers,Tariff.curvePrice,h,if_true,if_false]

structure FixedData (p : Tariff) (w : Span) (e : Entry) (k : ℕ) : Prop where
  child : val (p.pay w.r 0) * e.N ≤ e.Q
  proper : k=1 →
    val («over» unit (max 6000000 (timesUp p.tax.proper (w.C+35*unit)))) * e.N ≤ e.H
  second : k=2 → val («over» unit 3030000)*e.N ≤ e.J
  small : k ≠ 1 → k ≠ 2 →
    let x := max w.G w.J + 38*unit
    val («over» unit (timesUp p.tax.curve (timesUp x x))) * e.N ≤ e.H ∧
    e.h = e.H ∧ e.H ≤ val w.J

theorem FixedData.covers (f : FixedData p w e k) (c : Component p w e) :
    (p.fixed k w).Covers e := by
  have hz : val 0*e.N=0 := by simp
  have hv : e.N ≤ val (265*unit) := by rw [val_whole];norm_num;exact c.ceiling
  have he := c.left
  have h₀ := hz.le.trans he.1
  have h₁ := hz.le.trans he.2
  have b := val_zero.le.trans he.1
  have d := val_zero.le.trans he.2
  have n : val 0 * e.N ≤ val 0 := hz.le.trans val_zero.ge
  unfold Tariff.fixed
  dsimp only
  split
  next h => exact ⟨c.points,c.late,f.child,h₀,h₁,f.proper h,hz.le.trans c.other,b,d,hv,n,n⟩
  next h =>
    split
    next h' => exact ⟨c.points,c.late,f.child,h₀,h₁,hz.le.trans c.height,f.second h',b,d,hv,n,n⟩
    next h' =>
      obtain ⟨hm,ha,hb⟩ := f.small h h'
      exact ⟨c.points,c.late,f.child,h₀,hm.trans_eq ha.symm,hm,hz.le.trans c.other,b,d,hv,n,hm.trans hb⟩

def Evaluated (m : Sheet) (u : Part) (k v y : ℕ) (e : Entry) :=
  let w := m.window u
  let p := m.law
  if k ≤ 3 then FixedData p w e k
  else if k < 9 then
    let a := m.book u.tag
    Axial p w e a (p.axisPrice w a (v%16) (v/16)).q
  else
    let x := numbers p w k u.lo (m.top u k) v y
    Curve p w e k u.lo x.charge x.cap x.top x.q

theorem Evaluated.covers {v y : ℕ} {z : Part} (h : Evaluated m z k v y e)
    (c : Component m.law (m.window z) e) : (m.ticket z k v y).Covers e := by
  simp only [Evaluated] at h
  unfold Sheet.ticket
  split_ifs at h ⊢
  · exact h.covers c
  · exact h.covers c
  rw [numbers_eq]
  exact h.covers c

structure Assessment (m : Sheet) (s : Script) (e : Entry) (P : ℕ → Prop) : Prop where
  start : (m.beginAt s).Holds m s.kind P e
  split : ∀ a, 3 < s.kind → s.kind < 9 → P a → (m.book a).l ≠ 0 →
    P (m.book a).l ∨ P (m.book a).r
  cap : ∀ p : Part, p.Holds m s.kind P e → 9 ≤ s.kind → e.G ≤ value ((m.window p).cap s.kind)
  axis : ∀ p : Part, p.Holds m s.kind P e → 3 < s.kind → s.kind < 9 →
    (m.book p.tag).possible (m.window p) = true
  component : ∀ p : Part, p.Holds m s.kind P e → Component m.law (m.window p) e
  rate : ∀ (p : Part) (v y : ℕ), p.Holds m s.kind P e →
    m.legal p s.kind v y = true → Evaluated m p s.kind v y e

theorem Assessment.route (u : Assessment m s e P) : RouteData m s.kind P e :=
  ⟨u.split,u.cap,u.axis,fun x v y hx hy =>
    (u.rate x v y hx hy).covers (u.component x hx)⟩

def QuotePanel.Assessed (p : QuotePanel) (e : Entry) :=
  (0 ≤ e.N ∧ e.N ≤ 265 ∧ e.t ≤ val p.stop ∧ value p.free.q*e.N ≤ e.Q ∧
   0 ≤ e.g ∧ 0 ≤ e.h ∧ 0 ≤ e.H ∧ 0 ≤ e.J) ∨
  ∃ s ∈ p.scripts, ∃ P, Assessment p.sheet s e P

theorem QuotePanel.Assessed.classified (z : b.Assessed e) : b.Classified e := by
  rcases z with ⟨hn,hm,ht,hq,hg,hh,hH,hJ⟩|⟨v,hv,P,hP⟩
  · have hz : val 0*e.N=0 := by simp
    have hv : e.N ≤ val (265*unit) := by rw [val_whole];norm_num;exact hm
    have hh' : val 0*e.N ≤ val 0 := hz.le.trans val_zero.ge
    exact Or.inl ⟨hn,ht,hq,hz.le.trans hg,hz.le.trans hh,hz.le.trans hH,hz.le.trans hJ,
      val_zero.le.trans hg,val_zero.le.trans hh,hv,hh',hh'⟩
  exact Or.inr ⟨v,hv,P,hP.route,hP.start⟩

end Iris71.Certificate.Corridor.Auction
end
end

-- Source module FarePoint7112
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000

def Tariff.phase (p : Tariff) : Phase :=
  let f := p.tax
  ⟨f.C,f.L,f.L₀,f.L₂,f.base,f.s,0,0,f.axis,f.loss,f.proper,f.curve⟩

def OpenAt (e : Entry) (r : ℚ) : Prop :=
  val 900000 < e.t ∧ 0 < r ∧ r ≤ e.t - val 215000

def Tariff.limit (p : Tariff) (r : ℚ) :=
  let y := r+val 170000
  y^2*p.goal / max (p.rect/100:ℚ) (10*p.slope*y+p.rel/100)

def Tariff.receipt (p : Tariff) (s r : ℚ) := min (p.limit r) (max (p.phase.cart r) s)
def Tariff.Paid (p : Tariff) (e : Entry) (f : ℚ → ℚ) :=
  ∀ r, OpenAt e r → p.receipt (f r) r * e.N ≤ e.Q

def Tariff.Projected (p : Tariff) (e : Entry) (d : ℚ → ℚ) :=
  ∀ c ≥ e.H, p.Paid e (fun r => p.phase.direct r (val 101000000*d r) c)

variable {w : Span} {p : Tariff} {e : Entry} {q d c r : ℕ} {f : ℚ → ℚ}

theorem Span.live (hw : val w.start ≤ e.t) (hr : 0 < w.r) : OpenAt e (val w.r) := by
  have lt : 900000 < w.start := by
    unfold r at hr
    split at hr <;> omega
  refine ⟨(lt_of_not_ge (mt val_le.mp (not_le.mpr lt))).trans_le hw,val_pos hr,?_⟩
  unfold r
  rw [if_neg (not_le.mpr lt)]
  rw [val_ramp,max_eq_right (sub_nonneg.mpr (val_le.mpr (by omega : 215000 ≤ w.start)))]
  exact sub_le_sub hw le_rfl

theorem floor_div (a b : ℕ) : ((a/b:ℕ):ℚ) ≤ (a:ℚ)/b := by
  by_cases hb : b = 0
  · simp [hb]
  apply (le_div_iff₀ (by exact_mod_cast (Nat.pos_of_ne_zero hb) : (0:ℚ)<b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

theorem Tariff.limit_bound (p : Tariff) (r : ℕ) : val (p.eta r) ≤ p.limit (val r) := by
  let y := r+170000
  let a := y*y*p.goal
  let b := max (p.rect*1000000) (10*p.slope*y+1000000*p.rel)
  change ((a/b:ℕ):ℚ)/100000000 ≤ _
  apply le_trans (div_le_div_of_nonneg_right (floor_div a b) (by norm_num : (0:ℚ) ≤ 100000000))
  have h : (b:ℚ) = max (p.rect/100:ℚ) (10*p.slope*val y+p.rel/100)*100000000 := by
    unfold b
    rw [max_mul_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 100000000)]
    unfold val rat unit
    push_cast
    congr 1 <;> ring
  rw [h]
  unfold limit
  rw [← val_add]
  change (a:ℚ) / _ / 100000000 ≤ val y ^ 2 * p.goal / _
  unfold a y val rat unit
  push_cast
  exact le_of_eq (by ring)

theorem Tariff.Paid.local (h : p.Paid e f) (hp : 0 < p.tax.C)
    (hn : 0 ≤ e.N) (hq : 0 ≤ e.Q)
    (left : val w.start ≤ e.t)
    (guess : OpenAt e (val w.r) → val q ≤ f (val w.r)) :
    val (p.pay w.r q)*e.N ≤ e.Q := by
  rcases Nat.eq_zero_or_pos w.r with he|hr
  · simp [Tariff.pay,he,hq]
  have a := Span.live left hr
  apply le_trans _ (h _ a)
  apply mul_le_mul_of_nonneg_right _ hn
  unfold Tariff.pay Tariff.receipt
  rw [if_neg hr.ne',val_min,val_max]
  exact min_le_min (Tariff.limit_bound p w.r)
    (max_le_max (Phase.cartN_le (P:=p.phase) hp hr) (guess a))

theorem Tariff.Projected.bill (u : p.Projected e f) (hp : 0 < p.tax.C)
    (hn : 0 ≤ e.N) (hq : 0 ≤ e.Q) (left : val w.start ≤ e.t)
    (hc : 0 < c) (hh : e.H ≤ val c)
    (hd : OpenAt e (val w.r) → 0 < f (val w.r) ∧ f (val w.r) ≤ val d) :
    val (p.project w.r d c) * e.N ≤ e.Q := by
  apply (u _ hh).local hp hn hq left
  intro ha
  obtain ⟨hl,hr⟩ := hd ha
  exact p.phase.directN_le w.r (mul_pos (val_pos (by decide)) hl)
    ((mul_le_mul_of_nonneg_left hr (val_nn _)).trans (le_timesUp _ _)) hc

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000

def Span.range (w : Span) : Window := ⟨w.start,w.time,w.G,w.J,w.g,w.h,w.C⟩
structure Span.Inside (w : Span) (z : Entry) : Prop where
  left : val w.start ≤ z.t
  right : z.t ≤ val w.time
  G : z.sG ≤ val w.G
  H : z.sH ≤ val (if z.family = .front then w.J else w.H)
  J : z.sJ ≤ val w.J
  g : z.g ≤ val w.g
  h : z.h ≤ val w.h
  front : z.H ≤ val w.C
  back : z.J ≤ val w.C

def kinds : List ℕ := [1,2,3,4,5,6,7,9,10,11,12,13,14]
def QuotePanel.well (p : QuotePanel) : Bool :=
  let m := p.sheet
  decide (m.tick 0 = 215000 ∧ m.tick m.n = p.stop ∧ 900000 < p.stop ∧ 0 < m.law.tax.C) &&
  kinds.all (fun k => p.scripts.any fun s => decide (s.kind = k))

structure Observed (b : QuotePanel) (e : Entry) : Prop where
  start : val 215000 ≤ e.t
  stop : e.t ≤ val b.stop
  count : 0 ≤ e.N
  ceiling : e.N ≤ 265
  debit : 0 ≤ e.Q
  pay : e.Q ≤ rat 200 b.sheet.law.hi
  control : val b.sheet.law.tax.s * e.Q ≤ e.H
  degree : 0 ≤ e.G
  height : 0 ≤ e.H
  other : 0 ≤ e.J
  low : e.G/2 ≤ e.H
  half : e.G/2 ≤ e.J
  plain : b.sheet.law.Paid e (fun _ => 0)
  rows : ∀ j ≤ b.sheet.n, e.t ≤ val (b.sheet.tick j) →
    let w := b.sheet.row j
    e.sG ≤ val w.G ∧ e.sH ≤ val (if e.family = .front then w.J else w.H) ∧ e.sJ ≤ val w.J ∧ e.g ≤ val w.g ∧
    e.h ≤ val w.h ∧ e.H ≤ val w.C ∧ e.J ≤ val w.C

variable {b : QuotePanel} {e : Entry} {s : Script} {k : ℕ} {x : Part} {P : ℕ → Prop}

theorem QuotePanel.setup (h : b.well = true) :
    b.sheet.tick 0 = 215000 ∧ b.sheet.tick b.sheet.n = b.stop ∧
    900000 < b.stop ∧ 0 < b.sheet.law.tax.C := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem QuotePanel.script (h : b.well = true) (hk : k ∈ kinds) : ∃ s ∈ b.scripts, s.kind = k := by
  obtain ⟨s,hs,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 k hk)
  exact ⟨s,hs,of_decide_eq_true he⟩

theorem Observed.window (h : Observed b e) (u : x.Holds b.sheet k P e) :
    (b.sheet.window x).Inside e := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := h.rows _ u.stop u.after
  exact ⟨u.before,u.after,a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩

theorem Observed.component (h : Observed b e) (u : x.Holds b.sheet k P e) :
    Component b.sheet.law (b.sheet.window x) e :=
  ⟨h.count,h.ceiling,u.after,h.pay,h.control,h.degree,h.height,h.other,h.half⟩

theorem Observed.last (h : Observed b e) (a : b.well = true) (t : e.t = val b.stop) :
    b.Assessed e := by
  let w : Span := ⟨b.stop,b.stop,0,0,0,0,0,0⟩
  have u := a
  obtain ⟨_,_,hl,hp⟩ := QuotePanel.setup u
  have hq := h.plain.local (w:=w) (q:=0) hp h.count h.debit t.ge (fun _ => val_zero.le)
  have hr : w.r = b.stop-215000 := if_neg (not_le.mpr hl)
  rw [hr] at hq
  have hg : 0 ≤ e.g := by unfold Entry.g;split <;> first | exact h.degree | exact le_rfl
  have hh : 0 ≤ e.h := by unfold Entry.h;split <;> first | exact h.height | exact le_rfl
  refine Or.inl ⟨h.count,h.ceiling,h.stop,?_,hg,hh,h.height,h.other⟩
  simp only [QuotePanel.free]
  exact hq

def FixedCase (p : Tariff) (e : Entry) (k : ℕ) : Prop :=
  (k=1 → ∀ x ≥ e.H, e.N ≤ p.phase.smallFee x*e.H) ∧
  (k=2 → e.N ≤ val 3030000*e.J) ∧
  (k ≠ 1 → k ≠ 2 → (e.family = .front ∨ e.family = .full) ∧
    ∀ x ≥ e.sG, e.sH ≤ x → e.N ≤ p.phase.curveFee x*e.H)

theorem Observed.fixed (h : Observed b e) (a : b.well = true)
    (u : x.Holds b.sheet k P e) (f : FixedCase b.sheet.law e k) :
    FixedData b.sheet.law (b.sheet.window x) e k := by
  let w := (b.sheet.window x).range
  have hw : (b.sheet.window x).Inside e := h.window u
  have hp := (QuotePanel.setup a).2.2.2
  refine ⟨h.plain.local (w:=b.sheet.window x) hp h.count h.debit u.before (fun _ => val_zero.le),?_,?_,?_⟩
  · intro hk
    exact inverse_charge h.height ((f.1 hk _ hw.front).trans
      (mul_le_mul_of_nonneg_right (b.sheet.law.phase.smallN_bound w) h.height))
  · intro hk
    exact inverse_charge h.other (f.2.1 hk)
  intro h₁ h₂
  obtain ⟨hf,he⟩ := f.2.2 h₁ h₂
  have hg := hw.G.trans (val_le.mpr (le_max_left w.G w.H))
  have hfront : e.sH ≤ val w.H := by
    apply hw.H.trans
    apply val_le.mpr
    change _ ≤ (b.sheet.window x).J
    split
    · exact le_rfl
    exact le_max_left _ _
  have hh := hfront.trans (val_le.mpr (le_max_right w.G w.H))
  have hsmall := (he _ hg hh).trans
    (mul_le_mul_of_nonneg_right (b.sheet.law.phase.curveN_bound w) h.height)
  refine ⟨inverse_charge h.height hsmall,?_,?_⟩
  · rcases hf with u|u <;> simp [Entry.h,u,Family.useH]
  have hs := hfront
  rcases hf with v|v <;> simpa [Entry.sH,v,Family.strongH,w,Span.range] using hs

theorem Observed.minor (h : Observed b e) (a : b.well = true)
    (hk : k ∈ kinds) (hu : k ≤ 3) (f : FixedCase b.sheet.law e k) : b.Assessed e := by
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a hk
  obtain ⟨h₀,ht,_⟩ := QuotePanel.setup a
  refine Or.inr ⟨s,hs,fun _ => True,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,trivial,fun l => by omega,fun l => by omega⟩
  · intro i hi;omega
  · intro t _ ht;omega
  · intro t _ ht;omega
  · exact fun _ v => h.component v
  intro t v y hw _
  simp only [Evaluated,if_pos hu]
  exact h.fixed a hw f

theorem Observed.small (h : Observed b e) (a : b.well = true)
    (f : Small b.sheet.law.phase e) : b.Assessed e := by
  cases f with
  | front hf he => exact h.minor (k:=1) a (by decide) (by decide) ⟨fun _ => he,by simp,by simp⟩
  | back hf he => exact h.minor (k:=2) a (by decide) (by decide) ⟨by simp,fun _ => he,by simp⟩
  | proper hf he => exact h.minor (k:=3) a (by decide) (by decide) ⟨by simp,by simp,fun _ _ => ⟨hf,he⟩⟩

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000
variable {b : QuotePanel} {e : Entry} {p : Tariff} {w : Span} {g h l v y r : ℕ}

def Tax.lowRate (f : Tax) (k : ℕ) (x : ℚ) := f.lowAt k*reciprocal (f.L₀*lowDegree x) / lowDegree x
def Tax.highRate (f : Tax) (x : ℚ) := f.high*reciprocal (f.L₂*x) / areaCost x
def Tax.graphCost (f : Tax) (x z : ℚ) :=
  val f.g₁*x^2 + val f.g₂*z^2 + val f.g₃*(x*z)
def Tax.graphN (f : Tax) (g h : ℕ) :=
  timesUp f.g₁ (timesUp g g)+timesUp f.g₂ (timesUp h h)+timesUp f.g₃ (timesUp g h)

theorem Tax.low_bound (f : Tax) (k g : ℕ) :
    val («over» (f.lowAt k*reciprocalN (f.L₀*lowDegreeN g)) (lowDegreeN g)) ≤ f.lowRate k (val g) := by
  unfold lowRate
  apply (le_div_iff₀ (lowDegree_pos _)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (val_nn _))
  apply le_trans (over_le _ _)
  rw [val_scale]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply reciprocalN_le
  rw [val_scale]
  exact mul_le_mul_of_nonneg_left (lowDegreeN_bound g) (Nat.cast_nonneg _)

theorem Tax.high_bound (f : Tax) (g : ℕ) :
    val («over» (f.high*reciprocalN (f.L₂*g)) (areaCostN g)) ≤ f.highRate (val g) := by
  have hh : 0 < areaCost (val g) := by
    apply lt_of_lt_of_le _ (le_max_right _ _)
    have := val_nn 1330000000
    positivity
  unfold highRate
  apply (le_div_iff₀ hh).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (areaCostN_bound g) (val_nn _))
  apply le_trans (over_le _ _)
  rw [val_scale]
  exact mul_le_mul_of_nonneg_left (reciprocalN_le (val_scale _ _).ge) (Nat.cast_nonneg _)

theorem Tax.graph_bound (f : Tax) (g h : ℕ) :
    f.graphCost (val g) (val h) ≤ val (f.graphN g h) := by
  unfold graphCost graphN
  rw [val_add,val_add,sq,sq]
  exact add_le_add (add_le_add (timesUp₂ _ _ _) (timesUp₂ _ _ _)) (timesUp₂ _ _ _)

theorem Tax.graph_price (f : Tax) (g h : ℕ) (hc : 0 < f.g₁) (hg : 0 < val g) :
    val («over» unit (f.graphN g h)) ≤ 1 / f.graphCost (val g) (val h) := by
  have hh : 0 < f.graphCost (val g) (val h) := by
    unfold graphCost
    have h₀ := val_pos hc
    have h₁ := val_nn f.g₂
    have h₂ := val_nn f.g₃
    have h₃ := val_nn h
    positivity
  apply (le_div_iff₀ hh).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (f.graph_bound g h) (val_nn _))
  exact (over_le _ _).trans_eq val_unit

def Tariff.Sleeping (p : Tariff) (e : Entry) :=
  ∀ x ≥ e.G, ∀ z ≥ e.J-e.G/2, 0 < reciprocal (p.tax.L₂*x) →
    ∀ y ≥ 0, (x^2*z/reciprocal (p.tax.L₂*x))^3 ≤ y^4 →
      e.N ≤ val p.tax.d₁*x*z + val p.tax.d₂*y

theorem Tariff.Sleeping.ceiling (h₀ : p.Sleeping e) (hn : e.N ≤ 265)
    (hg : e.G ≤ val g) (hh : e.J-e.G/2 ≤ val h)
    (hu : 0 < p.phase.recN g → (p.phase.argument g h)^3*unit ≤ y^4) :
    e.N ≤ val (if 0 < reciprocalN (p.tax.L₂*g) then min (265*unit)
      (timesUp p.tax.d₁ (timesUp g h)+timesUp p.tax.d₂ y) else 265*unit) := by
  have hl : e.N ≤ val (265*unit) := by rw [val_whole];norm_num;exact hn
  split
  next hp =>
    rw [val_min,val_add]
    refine le_min hl ?_
    have hx := (val_pos hp).trans_le (p.phase.recN_bound _)
    have hy := root_bound (hu hp)
    have ht : (val g ^ 2 * val h / reciprocal (p.phase.L₂ * val g)) ^ 3 ≤ val y ^ 4 :=
      (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (val_nn _)) hx.le)
        (p.phase.argument_bound _ _ hp) _).trans hy
    apply le_trans (h₀ _ hg _ hh hx _ (val_nn y) ht)
    rw [mul_assoc]
    exact add_le_add (timesUp₂ _ _ _) (le_timesUp _ _)
  exact hl

def offset (v : ℕ) := (unit+v+1)/2
def jetAt (x r : ℚ) : ℚ :=
  if 16 ≤ 5*x*r then val 315000000*x else jetDegree x

theorem jetAt_pos {x : ℚ} (h : 0 < x) (r : ℚ) : 0 < jetAt x r := by
  unfold jetAt
  split
  · exact mul_pos (val_pos (by decide)) h
  exact jetDegree_pos h

theorem jetAt_min {x : ℚ} (h : 0 ≤ x) (r : ℚ) : 63/20*x ≤ jetAt x r := by
  unfold jetAt
  split <;> norm_num [jetDegree,val,Certificate.rat,unit] <;> linarith only [h]

theorem jetAt_fee {x : ℚ} (h : 0 ≤ x) (r : ℚ) : x ≤ jetAt x r*θ := by
  have h₀ := jetAt_min h r
  norm_num [θ]
  linarith only [h,h₀]

theorem jetAt_bound (g r : ℕ) : jetAt (val g) (val r) ≤ val (Tariff.jetAtN g r) := by
  have h : 16 ≤ 5*val g*val r ↔ 16*unit*unit ≤ 5*g*r := by
    rw [← Nat.cast_le (α:=ℚ)]
    norm_num [val,Certificate.rat,unit]
    constructor <;> intro hh <;> linarith only [hh]
  unfold jetAt Tariff.jetAtN
  simp only [h]
  split
  · exact le_timesUp _ _
  exact jetDegreeN_bound g

def inverseDegree (x r z : ℚ) :=
  let t := val 182300000*x
  max (max (jetAt x r) (2/r)) (max (t+1/r) (t/z+z/r))

theorem offset_bound (v : ℕ) : 1+val v ≤ 2*val (offset v) := by
  have hle : unit+v ≤ 2*offset v := by unfold offset;omega
  have hq := val_le.mpr hle
  rw [val_scale,val_add,val_unit] at hq
  norm_num at hq
  exact hq

theorem inverseDegree_bound (g v : ℕ) (hr : 0 < r) :
    inverseDegree (val g) (val r) (val (offset v)) ≤ val (Tariff.inv g r v) := by
  have hz : 0 < offset v := by unfold offset unit;omega
  have ht := le_timesUp 182300000 g
  have a := div_over (2*unit) hr
  rw [val_whole] at a
  norm_num at a
  have b := div_over unit hr
  rw [val_unit] at b
  unfold inverseDegree Tariff.inv
  rw [if_neg hr.ne',val_max,val_max,val_max,val_add,val_add]
  exact max_le_max (max_le_max (jetAt_bound g r) a)
    (max_le_max (add_le_add ht b) (add_le_add
      ((div_le_div_of_nonneg_right ht (val_nn _)).trans (div_over _ hz)) (div_over _ hr)))

def Tariff.Large (p : Tariff) (e : Entry) :=
  ∀ x ≥ e.G, ∀ z ≥ 1, 1 + val 119700000*x ≤ (2*z-1)^2 →
    p.Projected e (fun r => inverseDegree x r z)

theorem Tariff.Large.bill (u : p.Large e)
    (hp : 0 < p.tax.C) (hn : 0 ≤ e.N) (hq : 0 ≤ e.Q) (hw : val w.start ≤ e.t)
    (hc : 0 < w.H) (hh : e.H ≤ val w.H) (hg : e.G ≤ val g) (hx : 0 < val g)
    (hv : (unit+timesUp 119700000 g)*unit ≤ v^2) :
    val (p.project w.r (Tariff.inv g w.r v) w.H)*e.N ≤ e.Q := by
  have hs : 1+val 119700000*val g ≤ val v^2 :=
    Step.large_bound (a:=⟨g,v,0⟩) (decide_eq_true hv)
  have h₀ := offset_bound v
  have h₁ : 1 ≤ val v := by
    have hh := mul_nonneg (val_nn 119700000) hx.le
    nlinarith only [hh,hs,val_nn v]
  have h₂ : 1 ≤ val (offset v) := by linarith only [h₀,h₁]
  have h₃ := hs.trans (pow_le_pow_left₀ (val_nn v)
    (show val v ≤ 2*val (offset v)-1 by linarith only [h₀]) 2)
  apply (u _ hg _ h₂ h₃).bill hp hn hq hw hc hh
  intro ha
  have hr : 0 < w.r := Nat.pos_of_ne_zero fun h => ha.2.1.ne' (by rw [h,val_zero])
  refine ⟨?_,inverseDegree_bound g v hr⟩
  exact (jetAt_pos hx _).trans_le ((le_max_left _ _).trans (le_max_left _ _))
end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2800000
set_option maxRecDepth 31000
variable {b : QuotePanel} {e : Entry} {p : Tariff} {w : Span} {g h l v y r k : ℕ}
variable {t : Part} {P : ℕ → Prop}

def face (k : ℕ) : Dual.Family := if k=9 then .base else if k=10 then .weak else
  if k=11 then .front else .full

structure Profile (p : Tariff) (e : Entry) (k : ℕ) : Prop where
  first : 9 ≤ k
  last : k ≤ 14
  kind : e.family = face k
  minDegree : val 15000000 ≤ e.G
  low : k ≤ 11 → ∀ x ≥ e.G, e.G/2 + p.tax.lowRate k x * e.N ≤ e.H
  cheap : k = 9 → e.N ≤ val 417619641
  plane : k = 12 → ∀ x ≥ e.G, e.G/2 + p.tax.highRate x * e.N ≤ e.H
  graph : k = 13 → 0 < p.tax.g₁ ∧
    ∀ x ≥ e.G, ∀ z ≥ e.H-e.G/2, e.G/2 + (1 / p.tax.graphCost x z) * e.N ≤ e.H
  dormant : k = 14 → p.Sleeping e
  lowPaid : k ≤ 11 → ∀ x ≥ e.G, p.Projected e (fun _ => lowDegree x)
  properPaid : k = 12 → ∀ x ≥ e.G, p.Projected e (jetAt x)
  large : 13 ≤ k → p.Large e

theorem Profile.jet (u : Profile p e k) (a : w.Inside e) (ha : k ≠ 9 ∧ k ≠ 11) :
    e.g = e.G ∧ e.G ≤ val (if k=10 then w.g else w.G) := by
  by_cases hb : k=10
  · have hk : e.family = .weak := u.kind.trans (by rw [hb];rfl)
    have he : e.g=e.G := by simp [Entry.g,hk,Family.useG]
    rw [if_pos hb]
    exact ⟨he,he.ge.trans a.g⟩
  have hk : e.family = .full := u.kind.trans (by simp [face,ha.1,ha.2,hb])
  have he : e.sG=e.G := by simp [Entry.sG,hk,Family.strongG]
  rw [if_neg hb]
  exact ⟨by simp [Entry.g,hk,Family.useG],he.ge.trans a.G⟩

theorem Profile.front (u : Profile p e k) (a : w.Inside e) (ha : k ≠ 9) :
    e.h = e.H ∧ e.H ≤ val (if k=10 then w.h else if k=11 then w.J else w.H) := by
  by_cases hb : k=10
  · have hk : e.family = .weak := u.kind.trans (by rw [hb];rfl)
    have he : e.h=e.H := by simp [Entry.h,hk,Family.useH]
    rw [if_pos hb]
    exact ⟨he,he.ge.trans a.h⟩
  rw [if_neg hb]
  have aux : e.h=e.H ∧ e.sH=e.H := by
    have ht := u.kind
    unfold face at ht
    rw [if_neg ha, if_neg hb] at ht
    split at ht <;> simp [Entry.h,Entry.sH,ht,Family.useH,Family.strongH]
  have hh := aux.2.ge.trans a.H
  rw [u.kind] at hh
  by_cases hc : k = 11 <;>
    simpa [face,ha,hb,hc] using And.intro aux.1 hh

theorem Profile.back (u : Profile p e k) (a : w.Inside e) (ha : 12 ≤ k) :
    e.J ≤ val w.J := by
  have hk : e.family = .full := u.kind.trans (by
    simp only [face];split_ifs <;> first | rfl | omega)
  have he : e.sJ=e.J := by simp [Entry.sJ,hk,Family.strongJ]
  exact he.ge.trans a.J

theorem Profile.cap (u : Profile p e k) (a : w.Inside e) (lo : e.G/2 ≤ e.H) :
    e.G ≤ val (w.cap k) := by
  have twice {d : ℕ} (hh : e.H ≤ val d) : e.G ≤ val (2*d) := by
    rw [val_scale];norm_num;linarith only [lo,hh]
  unfold Span.cap
  split
  · exact twice a.front
  next h =>
    have hh := (u.front a h).2
    have hv := u.jet a
    split
    next ht => simpa only [if_pos ht] using (hv ⟨h,by omega⟩).2
    next ht =>
      rw [if_neg ht] at hh
      split
      next hc =>
        rw [if_pos hc] at hh
        exact twice hh
      next hc =>
        rw [if_neg hc] at hh
        rw [val_min]
        exact le_min (by simpa only [if_neg ht] using (hv ⟨h,hc⟩).2) (twice hh)

theorem Profile.paid (u : Profile p e k) (a : w.Inside e) (hn : 0 ≤ e.N) (hq : 0 ≤ e.Q)
    (lo : e.G/2 ≤ e.H) (hp : 0 < p.tax.C) (hg : e.G ≤ val g)
    (legal : p.roots w k l g v y = true) :
    val (numbers p w k l g v y).q*e.N ≤ e.Q := by
  have ht : 0 < e.G := (val_pos (by decide : 0 < 15000000)).trans_le u.minDegree
  have hc : 0 < e.H := (half_pos ht).trans_le lo
  have pos {n : ℕ} (he : e.H ≤ val n) : 0 < n :=
    Nat.pos_of_ne_zero fun h => (hc.trans_le he).ne' (by rw [h,val_zero])
  have hx : 0 < val g := ht.trans_le hg
  unfold numbers
  dsimp only
  split
  next hw =>
    apply (u.lowPaid hw _ hg).bill hp hn hq a.left (pos a.front) a.front
    exact fun _ => ⟨lowDegree_pos _,lowDegreeN_bound g⟩
  next hw =>
    have hh := (u.front a (by omega)).2
    rw [if_neg (by omega : k ≠ 10),if_neg (by omega : k ≠ 11)] at hh
    by_cases he : k = 12
    · simp only [if_pos he]
      apply (u.properPaid he _ hg).bill hp hn hq a.left (pos hh) hh
      exact fun _ => ⟨jetAt_pos hx _,jetAt_bound g _⟩
    have hr : 13 ≤ k := by omega
    simp only [Tariff.roots,decide_eq_true_eq] at legal
    simp only [if_neg he]
    exact (u.large hr).bill hp hn hq a.left (pos hh) hh hg hx (legal.1 hr)

theorem Profile.height (u : Profile p e k) (a : w.Inside e) :
    e.H ≤ val (numbers p w k l g v y).cap := by
  by_cases ht : k=9
  · simp only [numbers,if_pos (show k≤11 by omega),if_pos ht];exact a.front
  have hh := (u.front a ht).2
  by_cases he : k=10
  · rw [if_pos he] at hh
    simp only [numbers,if_pos (show k≤11 by omega),if_neg ht,if_pos he,val_min]
    exact le_min a.front hh
  rw [if_neg he] at hh
  unfold numbers
  dsimp only
  split
  · simpa only [if_neg ht,if_neg he] using hh
  next h => simpa only [if_neg (by omega : k ≠ 11)] using hh

theorem Profile.count (u : Profile p e k) (a : w.Inside e) (hn : e.N ≤ 265)
    (hl : val l ≤ e.G) (hg : e.G ≤ val g) (hs : e.G/2 ≤ e.J)
    (legal : p.roots w k l g v y = true) : e.N ≤ val (numbers p w k l g v y).top := by
  have ht : e.N ≤ val (265*unit) := by rw [val_whole];norm_num;exact hn
  by_cases hq : k = 14
  · have hh := (floor_half hl hs (u.back a (by omega))).2
    simp only [Tariff.roots,decide_eq_true_eq] at legal
    have h := (u.dormant hq).ceiling hn hg hh (y:=y) (legal.2 hq)
    simpa only [numbers, if_neg (show ¬14≤11 by decide),hq, true_and] using h
  by_cases he : k=9
  · simp only [numbers, if_pos (show k≤11 by omega),if_pos he]
    exact u.cheap he
  unfold numbers
  dsimp only
  split <;> simp only [he,hq,false_and,if_false] <;> exact ht
end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 2700000
set_option maxRecDepth 31000
variable {b : QuotePanel} {e : Entry} {p : Tariff} {w : Span} {g h l v y r k : ℕ}
variable {t : Part} {P : ℕ → Prop}

theorem Profile.cost (u : Profile p e k) (a : w.Inside e) (hn : 0 ≤ e.N)
    (hl : val l ≤ e.G) (hg : e.G ≤ val g) (hs : e.G/2 ≤ e.H) :
    e.G/2 + val (numbers p w k l g v y).charge*e.N ≤ e.H := by
  have aux {q : ℕ} {x : ℚ} (h : val q ≤ x) (he : e.G/2 + x*e.N ≤ e.H) :
      e.G/2 + val q * e.N ≤ e.H :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h hn)).trans he
  unfold numbers
  dsimp only
  split
  next hw => exact aux (p.tax.low_bound k g) (u.low hw _ hg)
  next hw =>
    split
    next ha => exact aux (p.tax.high_bound g) (u.plane ha _ hg)
    split
    next ht =>
      obtain ⟨hp,hb⟩ := u.graph ht
      have hh := (u.front a (by omega)).2
      rw [if_neg (by omega : k ≠ 10),if_neg (by omega : k ≠ 11)] at hh
      have hx := ((val_pos (by decide : 0 < 15000000)).trans_le u.minDegree).trans_le hg
      exact aux (p.tax.graph_price g _ hp hx) (hb _ hg _ (floor_half hl hs hh).2)
    simpa using hs

theorem Observed.direct (h : Observed b e) (a : b.well = true)
    (u : Profile b.sheet.law e k) (ht : t.Holds b.sheet k P e)
    (legal : b.sheet.legal t k v y = true) : Evaluated b.sheet t k v y e := by
  let w := b.sheet.window t
  have hw : w.Inside e := h.window ht
  have hk := u.first
  have h₀ : ¬ k ≤ 3 := by omega
  have h₁ : ¬ k < 9 := by omega
  have hg : e.G ≤ val (b.sheet.top t k) := by
    unfold Sheet.top
    rw [val_min]
    exact le_min (ht.far hk) (u.cap hw h.low)
  simp only [Sheet.legal,if_neg h₀,if_neg h₁] at legal
  simp only [Evaluated,if_neg h₀,if_neg h₁]
  exact ⟨u.paid hw h.count h.debit h.low (QuotePanel.setup a).2.2.2 hg legal,
    ht.near hk,u.height hw,u.count hw h.ceiling (ht.near hk) hg h.half legal,
    u.cost hw h.count (ht.near hk) hg h.low,u.jet hw,u.front hw⟩

theorem Observed.profile (h : Observed b e) (a : b.well = true)
    (u : Profile b.sheet.law e k) : b.Assessed e := by
  have hk := u.first
  have hl := u.last
  have hmem : k ∈ kinds := by simp [kinds];omega
  obtain ⟨s,hs,rfl⟩ := QuotePanel.script a hmem
  obtain ⟨h₀,ht,_⟩ := QuotePanel.setup a
  refine Or.inr ⟨s,hs,fun _ => True,?_,?_,?_,?_,?_,?_⟩
  · have hc := (h.rows _ le_rfl (h.stop.trans (congrArg val ht).ge)).2.2.2.2.2.1
    have hh : e.G ≤ val (2*(b.sheet.row b.sheet.n).C) := by
      rw [val_scale];norm_num;linarith only [hc,h.low]
    exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,trivial,fun _ => u.minDegree,fun _ => hh⟩
  · intro i _ h';omega
  · exact fun _ v _ => u.cap (h.window v) h.low
  · intro t _ _ ht;omega
  · exact fun _ v => h.component v
  exact fun _ _ _ hw he => h.direct a u hw he

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
variable {a : Bounds} {p : Tariff} {A z tick U v n C i : ℕ} {r d : ℚ}

def axisCost (A z : ℚ) (tick : ℕ) (r d : ℚ) := A*r/d + z*r*max 0 (d-tick)

theorem supportLine {a x t b : ℚ} (h : (x+t*b)^2 ≤ 4*a*b) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hr : 0 < r) (hd : 0 < d) : x*r ≤ a*r/d + b*r*max 0 (d-t) := by
  have hu : (x+t*b)*d ≤ a + b*d^2 := by
    by_cases hz : a = 0
    · rw [hz] at h ⊢
      have h₀ : x+t*b ≤ 0 := by nlinarith only [h]
      exact (mul_nonpos_of_nonpos_of_nonneg h₀ hd.le).trans (by positivity)
    by_contra! hlt
    have hp := mul_pos (mul_pos (by norm_num : (0:ℚ) <4) (lt_of_le_of_ne ha (Ne.symm hz))) (sub_pos.mpr hlt)
    linarith only [hp,mul_le_mul_of_nonneg_right h (sq_nonneg d),
      sq_nonneg ((x+t*b)*d-2*a)]
  have hz : x ≤ a/d + b*max 0 (d-t) := by
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_max_right (0 : ℚ) (d-t)) hb))
    field_simp
    linarith only [hu]
  rw [← div_mul_eq_mul_div]
  linarith only [mul_le_mul_of_nonneg_right hz hr.le]

theorem endLine {a b t c : ℚ} (hb : 0 ≤ b) (hc : 0 < c)
    (hr : 0 < r) (hd : 0 < d) (he : d*r ≤ c) (hz : b*c^2 ≤ a*r^2) :
    a*r*r/c + b*(c-t*r) ≤ a*r/d+b*r*max 0 (d-t) := by
  have h₁ : b*d*c ≤ a*r := by
    apply le_of_mul_le_mul_right _ hr
    linarith only [hz,mul_le_mul_of_nonneg_left he (mul_nonneg hb hc.le)]
  apply le_trans _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_max_right (0 : ℚ) (d-t)) (mul_nonneg hb hr.le)))
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h₁)]

theorem clampSub {a b : ℕ} {x y : ℚ} (hx : val a ≤ x) (hy : y ≤ val b) :
    val ((a-b)/unit) ≤ max 0 ((x-y)/unit) := by
  have h := floor_div (a-b) unit
  have k : val ((a-b)/unit) ≤ val (a-b)/unit := by
    unfold val rat
    exact div_le_div_of_nonneg_right h unit_q.le
  refine k.trans ?_
  rw [val_ramp]
  rcases le_total 0 (val a-val b) with u|u
  · rw [max_eq_right u]
    exact le_max_of_le_right (div_le_div_of_nonneg_right (sub_le_sub hx hy) unit_q.le)
  rw [max_eq_left u,zero_div]
  exact le_max_left _ _

theorem stripEndpoint (ha : z*C*C ≤ A*n*n) (ht : n*tick ≤ C) (hc : 0 < C)
    (hr : 0 < val n) (hd : 0 < d) (he : d*val n ≤ val C) :
    val ((A*n*n/C + z*(C-n*tick) - U*n)/unit) ≤
      max 0 (axisCost (val A) (val z) tick (val n) d - val U*val n) := by
  have hz : val z * (val C)^2 ≤ val A*(val n)^2 := by
    have hh := Nat.cast_le (α:=ℚ) |>.mpr ha
    push_cast at hh
    unfold val rat unit
    linarith only [hh]
  have hw := endLine (t:=(tick:ℚ)) (val_nn z) (val_pos hc) hr hd he hz
  have hx := floor_div (A*n*n) C
  push_cast at hx
  have ht' := Nat.cast_sub (R:=ℚ) ht
  have hh : val (A*n*n/C + z*(C-n*tick)) ≤
      (val A * val n * val n / val C + val z*(val C-tick*val n))*unit := by
    unfold val rat unit
    rw [Nat.cast_add,Nat.cast_mul,ht',Nat.cast_mul]
    apply le_trans (div_le_div_of_nonneg_right (add_le_add hx le_rfl) (by norm_num : (0:ℚ) ≤ 100000000))
    exact le_of_eq (by ring)
  have hu : val U*val n*unit = val (U*n) := by unfold val rat unit;push_cast;ring
  apply le_trans (clampSub hh hu.le)
  rw [← sub_mul,mul_div_cancel_right₀ _ unit_q.ne']
  exact max_le_max le_rfl (sub_le_sub hw le_rfl)

theorem stripTangent (hv : v^2 ≤ 4*A*z) (hr : 0 < val n) (hd : 0 < d) :
    val ((v-z*tick-U)*n/unit) ≤
      max 0 (axisCost (val A) (val z) tick (val n) d - val U*val n) := by
  have hh : (val v - tick*val z + tick*val z)^2 ≤ 4*val A*val z := by
    rw [sub_add_cancel]
    have h := Nat.cast_le (α:=ℚ) |>.mpr hv
    push_cast at h
    unfold val rat unit
    linarith only [h]
  have ht := supportLine hh (val_nn z) (val_nn A) hr hd
  rcases le_total v (z*tick+U) with h|h
  · rw [Nat.sub_sub,Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,val_zero]
    exact le_max_left _ _
  rw [Nat.sub_sub]
  apply le_trans (times_le (v-(z*tick+U)) n)
  rw [val_sub h,val_add,mul_comm z tick,val_scale]
  apply le_max_of_le_right
  unfold axisCost
  linarith only [ht]

theorem stripPrice (hc : 0 < p.tax.C) (hr : 0 < val n) (hd : 0 < d) (he : d*val n ≤ val p.tax.C)
    (ht : n*a.tick ≤ p.tax.C) (hv : v^2 ≤ 4*p.tax.A i*a.z) :
    val (p.stripCharge a n i v) ≤ max 0 (axisCost (val (p.tax.A i)) (val a.z) a.tick (val n) d -
       val (p.tax.U i)*val n) := by
  unfold Tariff.stripCharge
  dsimp only
  split
  · exact stripEndpoint (by assumption) ht hc hr hd he
  exact stripTangent hv hr hd

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

variable {a : Bounds} {p : Tariff} {C n i t : ℕ} {d : ℚ}
def Bounds.square (a : Bounds) := (a.root+a.tick*a.z)^2 ≤ 4*52152*a.z*unit
def Bounds.base (a : Bounds) (C n : ℕ) :=
  let t := times a.root n
  if a.z*C*C ≤ 52152*n*n*unit ∧ 28*n ≤ C then
      max t («over» (times (52152*n) n) C+times a.z (C-28*n)) else t

theorem wholeBase (a : Bounds) (hs : a.square) (ht : a.tick ≤ 28)
    (hc : 0 < C) (hr : 0 < val n) (hd : 0 < d) (he : d*val n ≤ val C) :
    val (a.base C n) ≤ axisCost 52152 (val a.z) a.tick (val n) d := by
  have hh : (val a.root+a.tick*val a.z)^2 ≤ 4*52152*val a.z := by
    have hh := Nat.cast_le (α:=ℚ) |>.mpr hs
    push_cast at hh
    unfold val rat unit
    unfold unit at hh
    norm_num at hh ⊢
    field_simp
    linarith only [hh]
  have h₀ := (times_le _ _).trans (supportLine hh (val_nn a.z) (by norm_num) hr hd)
  unfold Bounds.base
  dsimp only
  split
  next h =>
    rw [val_max,val_add]
    apply max_le h₀
    have hz : val a.z * (val C)^2 ≤ 52152*(val n)^2 := by
      have hv := Nat.cast_le (α:=ℚ) |>.mpr h.1
      unfold unit at hv
      push_cast at hv
      unfold val rat unit
      linarith only [hv]
    apply le_trans _ (endLine (t:=a.tick) (val_nn a.z) (val_pos hc) hr hd he hz)
    apply add_le_add
    · apply le_trans (over_div _ hc)
      apply div_le_div_of_nonneg_right _ (val_nn _)
      have hh := times_le (52152*n) n
      rw [val_scale] at hh
      norm_num at hh
      exact hh
    have hu := times_le a.z (C-28*n)
    rw [val_sub h.2,val_scale] at hu
    apply hu.trans
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hr.le)) (val_nn _)
  exact h₀

def Tax.lossAt (f : Tax) (r : ℚ) :=
  if f.L ≤ 68998 ∧ f.C ≤ 1960000000 then min (val f.loss) (max 0 (209/10-280*r))
  else val f.loss
def Tax.lossN (f : Tax) (n : ℕ) :=
  if f.L ≤ 68998 ∧ f.C ≤ 1960000000 then min f.loss (2090000000-280*n) else f.loss
theorem Tax.lossN_val (f : Tax) (n : ℕ) : val (f.lossN n) = f.lossAt (val n) := by
  unfold lossN lossAt
  split
  · rw [val_min,val_ramp,val_scale]
    norm_num [val,unit,rat]
  rfl

def Tariff.support (p : Tariff) (a : Bounds) (i : ℕ) (r d : ℚ) :=
  max 0 (axisCost (val (p.tax.A i)) (val a.z) a.tick r d - val (p.tax.U i)*r)

def Tariff.lower (p : Tariff) (a : Bounds) (i : ℕ) (r d : ℚ) :=
  val p.tax.axis * max (min (p.support a 0 r d) (p.support a i r d))
    (max 0 (axisCost 52152 (val a.z) a.tick r d - p.tax.lossAt r * r))

def Tariff.more (p : Tariff) (a : Bounds) (n i t : ℕ) :=
  if a.z=0 then 0 else
    let y := if i = 0 then 0 else min (p.stripCharge a n 0 a.first) (p.stripCharge a n i t)
    times p.tax.axis (max y (a.base p.tax.C n-timesUp (p.tax.lossN n) n))

def Safe (p : Tariff) (a : Bounds) (n i t : ℕ) :=
  i=0 ∨ (i ≤ 10 ∧ a.first^2 ≤ 4*p.tax.A 0*a.z ∧ t^2 ≤ 4*p.tax.A i*a.z ∧
    n*a.tick ≤ p.tax.C)

theorem Tariff.more_bound (hs : a.square) (ht : a.tick ≤ 28) (hc : 0 < p.tax.C)
    (hr : 0 < val n) (hd : 0 < d) (he : d*val n ≤ val p.tax.C) (ok : Safe p a n i t) :
    val (p.more a n i t) ≤ p.lower a (max 1 i) (val n) d := by
  unfold more lower
  split
  · rw [val_zero]
    exact mul_nonneg (val_nn _) ((le_max_left _ _).trans (le_max_right _ _))
  dsimp only
  apply le_trans (times_le _ _)
  apply mul_le_mul_of_nonneg_left _ (val_nn _)
  rw [val_max,val_ramp]
  apply max_le_max
  · split
    · rw [val_zero]
      exact le_min (le_max_left _ _) (le_max_left _ _)
    next h =>
      obtain ⟨_,h₁,h₂,h₃⟩ := ok.resolve_left h
      rw [val_min,max_eq_right (Nat.pos_of_ne_zero h : 1 ≤ i)]
      exact min_le_min (stripPrice hc hr hd he h₃ h₁) (stripPrice hc hr hd he h₃ h₂)
  apply max_le_max le_rfl
  rw [← Tax.lossN_val]
  exact sub_le_sub (wholeBase a hs ht hc hr hd he) (le_timesUp _ _)

def Tariff.AxisPaid (p : Tariff) (a : Bounds) (e : Entry) :=
  ∀ r, OpenAt e r → ∀ i, 1 ≤ i → i ≤ 10 → ∀ u, (∀ d, 0 < d → d*r ≤ val p.tax.C → u ≤ p.lower a i r d) →
    p.receipt u r * e.N ≤ e.Q

theorem Tariff.AxisPaid.pay {e : Entry} {w : Span}
    (ha : p.AxisPaid a e) (hs : a.square) (ht : a.tick ≤ 28) (hc : 0 < p.tax.C)
    (hn : 0 ≤ e.N) (hq : 0 ≤ e.Q) (hw : val w.start ≤ e.t) (ok : Safe p a w.r i t) :
    val (p.axisPrice w a i t).q*e.N ≤ e.Q := by
  change val (p.pay w.r (p.more a w.r i t))*e.N ≤ e.Q
  rcases Nat.eq_zero_or_pos w.r with he|hr
  · rw [he];simp [Tariff.pay,hq]
  have hi : i ≤ 10 := ok.elim (fun h => by omega) (fun h => h.1)
  have h := ha _ (Span.live hw hr) _ (le_max_left 1 i) (max_le (by decide) hi) _ (fun _ hd he =>
    Tariff.more_bound hs ht hc (val_pos hr) hd he ok)
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ hn
  unfold Tariff.pay Tariff.receipt
  rw [if_neg hr.ne',val_min,val_max]
  exact min_le_min (Tariff.limit_bound p w.r)
    (max_le_max (Phase.cartN_le (P:=p.phase) hc hr) le_rfl)

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 3000000
set_option maxRecDepth 28500
variable {a c : Bounds} {p : Tariff} {e : Entry} {x y z : ℕ} {F : ℕ → Bounds}
def Bounds.coarser (a c : Bounds) :=
  a.mode = c.mode ∧ a.G ≤ c.G ∧ a.H ≤ c.H ∧ a.J ≤ c.J ∧ a.g ≤ c.g ∧ a.h ≤ c.h ∧
  a.j ≤ c.j ∧ a.z ≤ c.z ∧ c.tick ≤ a.tick ∧ c.fee ≤ a.fee
instance (a c : Bounds) : Decidable (a.coarser c) := by unfold Bounds.coarser;infer_instance

def Bounds.ready (a : Bounds) :=
  a.square ∧ a.tick ≤ 28 ∧ a.mode ≤ 3
instance (a : Bounds) : Decidable a.ready := by unfold Bounds.ready Bounds.square;infer_instance

def inspect (F : ℕ → Bounds) : ℕ → ℕ → Bool
  | 0,_ => false
  | n+1,x =>
    let a := F x
    decide a.ready && (decide (a.l = 0) ||
      (decide (a.coarser (F a.l) ∧ a.coarser (F a.r)) &&
      inspect F n a.l && inspect F n a.r))

inductive Path (F : ℕ → Bounds) (x : ℕ) : ℕ → Prop
  | leaf (h : (F x).l=0) : Path F x x
  | left {y : ℕ} (h : (F y).l ≠ 0) (c : Path F x (F y).l) : Path F x y
  | right {y : ℕ} (h : (F y).l ≠ 0) (c : Path F x (F y).r) : Path F x y

theorem Path.split (h : Path F x y) (hy : (F y).l ≠ 0) :
    Path F x (F y).l ∨ Path F x (F y).r := by
  cases h with
  | leaf h => contradiction
  | left _ hc => exact Or.inl hc
  | right _ hc => exact Or.inr hc

theorem Bounds.coarser.trans {b : Bounds} (h : a.coarser b) (g : b.coarser c) :
    a.coarser c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  obtain ⟨g₀,g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈,g₉⟩ := g
  exact ⟨h₀.trans g₀,h₁.trans g₁,h₂.trans g₂,h₃.trans g₃,h₄.trans g₄,h₅.trans g₅,h₆.trans g₆,
    h₇.trans g₇,g₈.trans h₈,g₉.trans h₉⟩

def ValidPath (F : ℕ → Bounds) (x y : ℕ) := Path F x y ∧ ∃ n, inspect F n y = true

theorem ValidPath.leftOrRight (h : ValidPath F x y) (hy : (F y).l ≠ 0) :
    ValidPath F x (F y).l ∨ ValidPath F x (F y).r := by
  obtain ⟨u,n,s⟩ := h
  cases n with
  | zero => simp [inspect] at s
  | succ n =>
    simp only [inspect, Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq] at s
    obtain ⟨⟨_,hl⟩,hr⟩ := s.2.resolve_left hy
    exact (u.split hy).imp (fun t => ⟨t,n,hl⟩) (fun t => ⟨t,n,hr⟩)

theorem inspect.traces {n : ℕ} (h : inspect F n y = true) (u : Path F x y) :
    (F y).ready ∧ (F y).coarser (F x) := by
  induction n generalizing y with
  | zero => simp [inspect] at h
  | succ n ih =>
    simp only [inspect,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1,?_⟩
    cases u with
    | leaf => exact ⟨rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
    | left hn hu =>
      obtain ⟨⟨⟨ha,_⟩,hl⟩,_⟩ := h.2.resolve_left hn
      exact ha.trans (ih hl hu).2
    | right hn hu =>
      obtain ⟨⟨⟨_,hb⟩,_⟩,hr⟩ := h.2.resolve_left hn
      exact hb.trans (ih hr hu).2

theorem ValidPath.traces (h : ValidPath F x y) : (F y).ready ∧ (F y).coarser (F x) := by
  obtain ⟨u,n,s⟩ := h
  exact inspect.traces s u

theorem Bounds.coarser.cost (h : a.coarser c) (A r d : ℚ) (hr : 0 ≤ r) :
    axisCost A (val a.z) a.tick r d ≤ axisCost A (val c.z) c.tick r d := by
  obtain ⟨_,_,_,_,_,_,_,hz,ht,_⟩ := h
  exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_right (val_le.mpr hz) hr)
    (max_le_max le_rfl (sub_le_sub le_rfl (Nat.cast_le.mpr ht)))
    (le_max_left _ _) (mul_nonneg (val_nn _) hr))

theorem Bounds.coarser.lower (h : a.coarser c) (r d : ℚ) (i : ℕ) (hr : 0 ≤ r) :
    p.lower a i r d ≤ p.lower c i r d := by
  have hs (j : ℕ) : p.support a j r d ≤ p.support c j r d :=
    max_le_max le_rfl (sub_le_sub (h.cost _ r d hr) le_rfl)
  exact mul_le_mul_of_nonneg_left (max_le_max (min_le_min (hs _) (hs _))
    (max_le_max le_rfl (sub_le_sub (h.cost _ r d hr) le_rfl))) (val_nn _)

def Bounds.family (a : Bounds) : Dual.Family :=
  if a.mode=3 then .full else if a.mode=2 then .weak else if a.mode=1 then .front else .base

structure PricedAxis (p : Tariff) (a : Bounds) (e : Entry) : Prop where
  kind : e.family = a.family
  limit : e.N ≤ val a.fee
  degree : val a.G ≤ e.G
  height : val a.H ≤ e.H
  other : val a.J ≤ e.J
  base : val a.g*e.N ≤ e.G
  front : val a.h*e.N ≤ e.H
  reverse : val a.j*e.N ≤ e.J
  paid : a.z ≠ 0 → p.AxisPaid a e

theorem PricedAxis.parent (h : PricedAxis p c e) (hn : 0 ≤ e.N) (hu : a.coarser c) :
    PricedAxis p a e := by
  have hl := hu
  obtain ⟨he,hG,hH,hJ,hg,hh,hj,_,_,hf⟩ := hu
  refine ⟨h.kind.trans (by unfold Bounds.family;rw [he]),h.limit.trans (val_le.mpr hf),
    (val_le.mpr hG).trans h.degree,(val_le.mpr hH).trans h.height,(val_le.mpr hJ).trans h.other,
    (mul_le_mul_of_nonneg_right (val_le.mpr hg) hn).trans h.base,
    (mul_le_mul_of_nonneg_right (val_le.mpr hh) hn).trans h.front,
    (mul_le_mul_of_nonneg_right (val_le.mpr hj) hn).trans h.reverse,?_⟩
  intro hz r hr i h₀ hi u hq
  have hz' : c.z ≠ 0 := by
    have he := hl.2.2.2.2.2.2.2.1
    omega
  exact h.paid hz' r hr i h₀ hi u fun d hd hx => (hq d hd hx).trans (hl.lower r d i hr.2.1.le)

end Iris71.Certificate.Corridor.Auction
end
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 3400000
set_option maxRecDepth 31000
def firstTag (k : ℕ) := if k=4 then 0 else if k=5 then 9 else if k=6 then 422 else 605
structure Licensed (F : ℕ → Bounds) : Prop where
  a : inspect F 16 0 = true
  b : inspect F 16 9 = true
  c : inspect F 16 422 = true
  d : inspect F 16 605 = true

theorem Licensed.atStart {F : ℕ → Bounds} (u : Licensed F) (k : ℕ) :
    inspect F 16 (firstTag k) = true := by
  unfold firstTag
  split
  · exact u.a
  split
  · exact u.b
  split
  · exact u.c
  exact u.d
end Iris71.Certificate.Corridor.Auction
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {a : Bounds} {p : Tariff} {e : Entry} {b : QuotePanel} {w : Span} {k i x v y : ℕ}

theorem PricedAxis.possible (u : PricedAxis p a e) (hw : w.Inside e) :
    a.possible w = true := by
  have h := u.kind
  unfold Bounds.family at h
  have G := hw.G
  have H := hw.H
  have J := hw.J
  have g := hw.g
  have f := hw.h
  have back := val_le.mp (u.other.trans hw.back)
  unfold Bounds.possible
  split
  next h₃ =>
    rw [if_pos h₃] at h
    simp only [Entry.sG,Entry.sH,Entry.sJ,h,Family.strongG,Family.strongH,Family.strongJ,if_true,reduceCtorEq,if_false] at G H J
    exact decide_eq_true ⟨val_le.mp (u.degree.trans G),val_le.mp (u.height.trans H),val_le.mp (u.other.trans J)⟩
  next h₃ =>
    rw [if_neg h₃] at h
    split
    next h₂ =>
      rw [if_pos h₂] at h
      simp only [Entry.g,Entry.h,h,Family.useG,Family.useH,if_true] at g f
      exact decide_eq_true ⟨val_le.mp (u.degree.trans g),val_le.mp (u.height.trans f),back⟩
    next h₂ =>
      rw [if_neg h₂] at h
      split
      next h₁ =>
        rw [if_pos h₁] at h
        simp only [Entry.sH,h,Family.strongH,if_true] at H
        exact decide_eq_true ⟨val_le.mp (u.height.trans H),back⟩
      exact decide_eq_true ⟨val_le.mp (u.height.trans hw.front),back⟩

theorem PricedAxis.jet (u : PricedAxis p a e) (hs : a.ready)
    (hw : w.Inside e) (ha : 2 ≤ a.mode) :
    e.g = e.G ∧ e.G ≤ val (if a.mode=2 then w.g else w.G) := by
  have hi := hs.2.2
  by_cases he : a.mode=2
  · have h := u.kind.trans (show a.family=.weak by unfold Bounds.family;rw [he];rfl)
    have hg : e.g=e.G := by simp [Entry.g,h,Family.useG]
    rw [if_pos he]
    exact ⟨hg,hg.ge.trans hw.g⟩
  have h := u.kind.trans (show a.family=.full by
    unfold Bounds.family;rw [show a.mode=3 by omega];rfl)
  have hg : e.sG=e.G := by simp [Entry.sG,h,Family.strongG]
  rw [if_neg he]
  exact ⟨by simp [Entry.g,h,Family.useG],hg.ge.trans hw.G⟩

theorem PricedAxis.frontCap (u : PricedAxis p a e) (hs : a.ready)
    (hw : w.Inside e) (ha : a.mode ≠ 0) :
    e.h = e.H ∧ e.H ≤ val (if a.mode=2 then w.h else if a.mode=1 then w.J else w.H) := by
  have hi := hs.2.2
  by_cases he : a.mode=2
  · have h := u.kind.trans (show a.family=.weak by unfold Bounds.family;rw [he];rfl)
    have hg : e.h=e.H := by simp [Entry.h,h,Family.useH]
    rw [if_pos he]
    exact ⟨hg,hg.ge.trans hw.h⟩
  have h : e.family=.front ∨ e.family=.full := by
    rcases show a.mode=1 ∨ a.mode=3 by omega with hh|hh
    · exact Or.inl (u.kind.trans (by unfold Bounds.family;rw [hh];rfl))
    exact Or.inr (u.kind.trans (by unfold Bounds.family;rw [hh];rfl))
  have hh : e.h=e.H ∧ e.sH=e.H := by
    rcases h with h|h <;> simp [Entry.h,Entry.sH,h,Family.strongH,Family.useH]
  rw [if_neg he]
  have hcap := hh.2.ge.trans hw.H
  rw [u.kind] at hcap
  rcases show a.mode=1 ∨ a.mode=3 by omega with ha'|ha' <;>
    simpa [Bounds.family,ha'] using And.intro hh.1 hcap

def QuotePanel.indexed (b : QuotePanel) :=
  b.scripts.all (fun s => decide (3 < s.kind → s.kind < 9 → s.first = firstTag s.kind))

theorem Observed.axes (h : Observed b e) (ha : b.well = true)
    (hs : Licensed b.sheet.book) (hd : b.indexed = true)
    (hk : 4 ≤ k) (hu : k ≤ 7) (route : Path b.sheet.book x (firstTag k))
    (u : PricedAxis b.sheet.law (b.sheet.book x) e) : b.Assessed e := by
  have mem : k ∈ kinds := by simp [kinds];omega
  obtain ⟨s,hm,rfl⟩ := QuotePanel.script ha mem
  have hf : s.first = firstTag s.kind := (of_decide_eq_true
    (List.all_eq_true.mp hd s hm)) hk (by omega)
  obtain ⟨h₀,ht,_,hc⟩ := QuotePanel.setup ha
  let P := ValidPath b.sheet.book x
  have beginPath : P s.first := by rw [hf];exact ⟨route,16,hs.atStart _⟩
  have hb (i : ℕ) (hi : P i) : (b.sheet.book i).ready ∧ PricedAxis b.sheet.law (b.sheet.book i) e :=
    ⟨hi.traces.1,u.parent h.count hi.traces.2⟩
  refine Or.inr ⟨s,hm,P,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
      h.stop.trans (congrArg val ht).ge,beginPath,fun l => by omega,fun l => by omega⟩
  · exact fun i _ _ hi => hi.leftOrRight
  · intro t _ ht;omega
  · exact fun t v _ _ => (hb _ v.path).2.possible (h.window v)
  · exact fun _ v => h.component v
  intro t v y hv hl
  have h₁ : ¬ s.kind ≤ 3 := by omega
  have h₂ : s.kind < 9 := by omega
  simp only [Evaluated,if_neg h₁,if_pos h₂]
  simp only [Sheet.legal,if_neg h₁,if_pos h₂,decide_eq_true_eq] at hl
  have ok : Safe b.sheet.law (b.sheet.book t.tag) (b.sheet.window t).r (v%16) (v/16) :=
    hl.imp (fun c => c.1) (fun c => c.2)
  obtain ⟨hr,he⟩ := hb _ hv.path
  refine ⟨?_,he.limit,he.degree,
    he.height,he.other,he.base,he.front,he.reverse,he.jet hr (h.window hv),he.frontCap hr (h.window hv)⟩
  by_cases hz : (b.sheet.book t.tag).z = 0
  · simp only [Tariff.axisPrice,if_pos hz]
    exact h.plain.local (w:=b.sheet.window t) hc h.count h.debit hv.before (fun _ => val_zero.le)
  exact (he.paid hz).pay hr.1 hr.2.1 hc h.count h.debit hv.before ok

end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
variable {b : QuotePanel} {e : Entry}

inductive Item (b : QuotePanel) (e : Entry) : Prop where
  | free (ht : e.t = val b.stop)
  | small (hs : Small b.sheet.law.phase e)
  | curve {k : ℕ} (hp : Profile b.sheet.law e k)
  | axis {k x : ℕ} (hk : 4 ≤ k) (hu : k ≤ 7)
      (route : Path b.sheet.book x (firstTag k))
      (bound : PricedAxis b.sheet.law (b.sheet.book x) e)

theorem Item.assessed (u : Item b e) (o : Observed b e) (a : b.well = true)
    (l : Licensed b.sheet.book) (i : b.indexed = true) : b.Assessed e := by
  cases u with
  | free t => exact o.last a t
  | small h => exact o.small a h
  | curve h => exact o.profile a h
  | axis hk hu route bound => exact o.axes a l i hk hu route bound
end Iris71.Certificate.Corridor.Auction
end
end
end PackFarePoint7112

section PackRevisedLineFees
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Lines
open Iris71.Dual
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
def field : ℚ := 2130706433
def scale : ℚ := 1000000000000000
def A : ℚ := 3120000/88024
def B : ℚ := 276800/88024
def V : ℚ := 92151602049024/682029720077824
def gap : ℚ := 17/10000
def v : ℚ := 25063/1000000
def c : ℚ := 89/10*v
def rev (p : Tariff) (E : ℚ) := rat 200 p.hi * 4*A*V*E^2/(gap*field)
def forward (E : ℚ) := gap*scale/(4*B*V*field*E^2)
def rect (a : ℚ) := 89/10*11/1158*a
def off (a : ℚ) := c*(v+1/1158)*a
def unitFee (a u : ℚ) := max (rect a/u) (c+off a/u)
def tax (u n n' H : ℚ) := 35*n' + n + 710000000*gap*u*H
def bill (a u n n' H : ℚ) := unitFee a u*field*n + tax u n n' H

def Ready (p : Tariff) (E : ℚ) : Prop :=
  0 < E ∧ 0 < p.rect ∧ 0 < p.goal ∧
  rect (rev p E) * 100000000 ≤ p.rect ∧ c * 100000 ≤ p.slope ∧
  off (rev p E) * 100000000 ≤ p.rel ∧ p.goal ≤ 1000000*forward E ∧ rev p E ≤ 1 ∧
  rat 200 p.hi * (4*B*V*E^2) ≤ 8/1000 * field * gap
instance (p : Tariff) (E : ℚ) : Decidable (Ready p E) := by unfold Ready; infer_instance

theorem field_pos : 0 < field := by norm_num [field]
theorem scale_pos : 0 < scale := by norm_num [scale]
theorem test : Rect.Test 11 3 v := by constructor <;> norm_num [v]
theorem c_pos : 0 < c := by norm_num [c,v]
theorem nonneg (p : Tariff) (E : ℚ) : 0 ≤ rev p E := by
  unfold rev rat A V gap field
  positivity
theorem baseFee (a u : ℚ) (ha : 0 ≤ a) (hu : 0 < u) : c ≤ unitFee a u :=
  le_trans (le_add_of_nonneg_right (div_nonneg
    (show 0 ≤ off a by unfold off c v; positivity) hu.le)) (le_max_right ..)

variable {p : Tariff} {E a u n n' H N r y : ℚ}
theorem fee_step (ha : 0 ≤ a) (hy : 0 < y) (hu : y ≤ u) : unitFee a u ≤ unitFee a y := by
  apply max_le_max
  · exact div_le_div_of_nonneg_left (by unfold rect;positivity) hy hu
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by unfold off c v;positivity) hy hu)

theorem limitAt (h : Ready p E) (hy : 0 < y) :
    y^2*p.goal / max (p.rect/100:ℚ) (10*p.slope*y+p.rel/100) * unitFee (rev p E) y
      ≤ y * forward E := by
  obtain ⟨he,hp,hg,h₁,h₂,h₃,h₄,_⟩ := h
  have hp' : 0 < (p.rect:ℚ) := by exact_mod_cast hp
  let d := max (p.rect/100:ℚ) (10*p.slope*y+p.rel/100)
  have hd : 0 < d := lt_of_lt_of_le (by positivity) (le_max_left ..)
  have hx : 1000000*y*unitFee (rev p E) y ≤ d := by
    unfold unitFee
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℚ) ≤ 1000000*y)]
    apply max_le_max
    · field_simp
      linarith only [h₁]
    rw [mul_add,show (1000000*y)*(off (rev p E)/y) = 1000000*off (rev p E) by field_simp]
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂ hy.le]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  have hf : 0 < forward E := by unfold forward gap scale B V field;positivity
  have hb := c_pos.trans_le (baseFee _ _ (nonneg p E) hy)
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hy.le hf.le),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg (sq_nonneg y) hb.le)]

theorem payLine (h : Ready p E) (hr : 0 < r) (hu : r+gap ≤ u) (hn : 0 ≤ n) :
    p.limit r * (unitFee (rev p E) u*field*n/scale) ≤ u*gap*n/(4*B*V*E^2) := by
  have hy : 0 < r+gap := by unfold gap;positivity
  have he := h.1
  have hf : 0 < forward E := by unfold forward gap scale B V field;positivity
  have hz : 0 ≤ p.limit r := by
    unfold Tariff.limit
    rw [show val 170000 = gap by norm_num [val,rat,unit,gap]]
    have hm : 0 ≤ max (p.rect/100:ℚ) (10*p.slope*(r+gap)+p.rel/100) :=
      le_trans (by positivity) (le_max_left _ _)
    exact div_nonneg (by positivity) hm
  have hs : p.limit r * unitFee (rev p E) u ≤ u*forward E := by
    apply le_trans (mul_le_mul_of_nonneg_left (fee_step (nonneg p E) hy hu) hz)
    unfold Tariff.limit
    rw [show val 170000 = gap by norm_num [val,rat,unit,gap]]
    exact (limitAt h hy).trans (mul_le_mul_of_nonneg_right hu hf.le)
  have hb : 0 < 4*B*V*E^2 := by unfold B V;positivity
  calc
    _ = p.limit r * unitFee (rev p E) u * (field*n/scale) := by ring
    _ ≤ u*forward E * (field*n/scale) := mul_le_mul_of_nonneg_right hs
      (div_nonneg (mul_nonneg field_pos.le hn) scale_pos.le)
    _ = _ := by
      unfold forward
      have := field_pos
      have := scale_pos
      have hB : 0 < B := by norm_num [B]
      have hV : 0 < V := by norm_num [V]
      field_simp
end Iris71.Certificate.Corridor.Auction.Lines
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Lines
set_option maxHeartbeats 3200000
set_option maxRecDepth 31000
structure Caps (a u n n' H : ℚ) : Prop where
  pos : 0 ≤ a
  low : a ≤ 1
  time : 171/20000 ≤ u
  degree : 0 < n
  reverse : 0 ≤ n'
  height : 0 ≤ H
  cap : u*n' ≤ a*field

variable {a u n n' H N m j δ : ℚ}

theorem Caps.live (h : Caps a u n n' H) : 0 < u := by linarith only [h.time]
theorem Caps.loss (h : Caps a u n n' H) : (51531/5)*H ≤ 710000000*gap*u*H := by
  apply mul_le_mul_of_nonneg_right _ h.height
  unfold gap
  linarith only [h.time]
theorem Caps.main (h : Caps a u n n' H) : 0 ≤ unitFee a u*field*n :=
  mul_nonneg (mul_nonneg (c_pos.le.trans (baseFee _ _ h.pos h.live)) field_pos.le) h.degree.le
theorem Caps.value (h : Caps a u n n' H) : (51531/5)*H ≤ bill a u n n' H := by
  unfold bill tax
  linarith only [h.main,h.loss,h.reverse,h.degree]
theorem Caps.seed (h : Caps a u n n' H) : field*3*n/1158+n' ≤ bill a u n n' H := by
  have hf : 3/1158 ≤ unitFee a u := le_trans (by norm_num [c,v]) (baseFee _ _ h.pos h.live)
  have hg := mul_le_mul_of_nonneg_right hf (mul_nonneg field_pos.le h.degree.le)
  unfold bill tax
  linarith only [hg,h.reverse,h.degree,h.loss,h.height]

theorem Caps.small (h : Caps a u n n' H) (he : field*n ≤ n') : n ≤ 1158 := by
  have hr := (mul_le_mul_of_nonneg_left he h.live.le).trans
    (h.cap.trans (mul_le_mul_of_nonneg_right h.low field_pos.le))
  have hx := mul_le_mul_of_nonneg_right h.time (mul_nonneg field_pos.le h.degree.le)
  unfold field at hr hx
  linarith only [hr,hx]

theorem Caps.rectangle (h : Caps a u n n' H) :
    89/10*(11*n*n'/1158+1158*H) ≤ bill a u n n' H := by
  have h₀ : 89/10*11*n'/1158 ≤ unitFee a u * field := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) field_pos.le)
    rw [div_mul_eq_mul_div _ u field]
    apply (le_div_iff₀ h.live).mpr
    unfold rect
    linarith only [h.cap,mul_nonneg h.pos field_pos.le]
  unfold bill tax
  linarith only [mul_le_mul_of_nonneg_right h₀ h.degree.le,h.loss,h.reverse,h.height,h.degree]

theorem Caps.relation_height (h : Caps a u n n' H) (ha : 1 ≤ m) (hj : 1 ≤ j)
    (hn : Rect.Narrow 11 v 1158 n m j)
    (hd : δ*n ≤ (m*j+m+j)*(m*n'+j*H)) :
    j*δ ≤ (v+1/1158)*v*n*n' + v*(1158/11)*n' + (5/2)*v*(1158/11)^2*H := by
  have hv := test.pos
  have h₀ : 0 ≤ m := by linarith only [ha]
  have h₁ : 0 ≤ j := by linarith only [hj]
  have h₂ : m*j+m ≤ (v+1/1158)*n := by linarith only [hn.area,hn.horizontal]
  have h₃ : j ≤ 1158/11 := by linarith only [hn.vertical]
  have h₄ : m*j+m+j ≤ (5/2)*v*n := by
    have hx := hn.horizontal
    have hu := hn.area
    unfold v at hu ⊢
    linarith only [hx,hu,mul_le_mul_of_nonneg_right ha h₁,h.degree]
  have h₅ := mul_le_mul h₂ hn.area (mul_nonneg h₀ h₁)
    (mul_nonneg (by positivity) h.degree.le)
  have h₆ := mul_le_mul hn.area h₃ h₁ (mul_nonneg hv.le h.degree.le)
  have h₇ := mul_le_mul h₄ (pow_le_pow_left₀ h₁ h₃ 2) (sq_nonneg _)
    (mul_nonneg (by positivity) h.degree.le)
  apply le_of_mul_le_mul_right _ h.degree
  linarith only [mul_le_mul_of_nonneg_left hd h₁,mul_le_mul_of_nonneg_right h₅ h.reverse,
    mul_le_mul_of_nonneg_right h₆ h.reverse,mul_le_mul_of_nonneg_right h₇ h.height]

theorem Caps.relation (h : Caps a u n n' H) (ha : 1 ≤ m) (hj : 1 ≤ j)
    (hn : Rect.Narrow 11 v 1158 n m j)
    (hd : δ*n ≤ (m*j+m+j)*(m*n'+j*H)) :
    89/10*j*(field*m+δ)+j ≤ bill a u n n' H := by
  have h₀ := h.relation_height ha hj hn hd
  have h₁ := mul_le_mul_of_nonneg_left hn.area field_pos.le
  have h₂ : off a/u*field ≥ c*(v+1/1158)*n' := by
    rw [ge_iff_le,div_mul_eq_mul_div]
    apply (le_div_iff₀ h.live).mpr
    have hx : 0 ≤ c*(v+1/1158) := by norm_num [c,v]
    unfold off
    linarith only [mul_le_mul_of_nonneg_left h.cap hx]
  have h₃ : j ≤ n := by
    have h₄ := mul_le_mul_of_nonneg_right ha (show 0 ≤ j by linarith only [hj])
    have h₅ := mul_le_mul_of_nonneg_right test.small.le h.degree.le
    linarith only [h₄,h₅,hn.area,h.degree]
  have h₄ := mul_le_mul_of_nonneg_right
    (show c + off a/u ≤ unitFee a u from le_max_right ..) (mul_nonneg field_pos.le h.degree.le)
  have h₅ := mul_le_mul_of_nonneg_right h₂ h.degree.le
  unfold c at h₄ h₅
  unfold v at h₀ h₁ h₄ h₅
  unfold bill tax
  linarith only [h₀,h₁,h₃,h₄,h₅,h.loss,h.height,h.reverse]

theorem Caps.lift (h : Caps a u n n' H) {n₁ : ℚ} (hp : 0 < n₁) (hle : n₁ ≤ n) :
    Caps a u n₁ n' H ∧ bill a u n₁ n' H ≤ bill a u n n' H := by
  refine ⟨{h with degree:=hp},?_⟩
  have ht := mul_le_mul_of_nonneg_left hle
    (mul_nonneg (c_pos.le.trans (baseFee _ _ h.pos h.live)) field_pos.le)
  unfold bill tax
  linarith only [ht,hle]
end Iris71.Certificate.Corridor.Auction.Lines
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Lines
open Iris71.Dual (val)
variable {p : Tariff} {E u n n' H N r : ℚ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000

theorem Ready.financed (h : Ready p E) (hu : 171/20000 ≤ u)
    (hn : 0 < n) (hr : 0 ≤ n') (hh : 0 ≤ H)
    (hq : u*gap*(n/(4*B*V*E^2)) ≤ rat 200 p.hi)
    (hq' : u*gap*(n'/(4*A*V*E^2)) ≤ rat 200 p.hi) :
    n < field ∧ Caps (rev p E) u n n' H := by
  obtain ⟨he,_,_,_,_,_,_,ha,hf⟩ := h
  have bg : 0 < 4*B*V*E^2 := by unfold B V; positivity
  have ag : 0 < 4*A*V*E^2 := by unfold A V; positivity
  rw [← mul_div_assoc,div_le_iff₀ bg] at hq
  rw [← mul_div_assoc,div_le_iff₀ ag] at hq'
  refine ⟨?_,nonneg p E,ha,hu,hn,hr,hh,?_⟩
  · have hl := hq.trans hf
    unfold gap at hl
    linarith only [hl,mul_le_mul_of_nonneg_right hu hn.le,field_pos]
  have hg : 0 < gap := by norm_num [gap]
  unfold rev
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hg field_pos)]
  linarith only [mul_le_mul_of_nonneg_right hq' field_pos.le]

theorem Ready.adjust (h : Ready p E) (hr : 0 < r) (hu : r+gap ≤ u) (hn : 0 ≤ n)
    (hb : N ≤ bill (rev p E) u n n' H) :
    p.limit r * ((N-tax u n n' H)/scale) ≤ u*gap*(n/(4*B*V*E^2)) := by
  have hz : 0 ≤ p.limit r := by
    unfold Tariff.limit
    exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
  rw [← mul_div_assoc (u*gap) n]
  apply le_trans _ (payLine h hr hu hn)
  apply mul_le_mul_of_nonneg_left _ hz
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hb) scale_pos.le
end Iris71.Certificate.Corridor.Auction.Lines
end
noncomputable section
set_option maxHeartbeats 2500000
namespace Iris71.Certificate.Corridor.Auction.Lines
open Polynomial Module Rect
open scoped Polynomial.Bivariate
variable (k : Type*) {E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
structure Receipt (α β : E) (n' H N : ℚ) : Prop where
  generate : Algebra.adjoin k ({α,β} : Set E) = ⊤
  small : finrank k E ≤ 1158 → N ≤ (51531/5)*H
  value : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → horizontal F = 0 →
    0 < F.natDegree → F.natDegree ≤ 1158 → N ≤ (51531/5)*H
  span : let A := breadth 11 (finrank k E) 1158
    support k α β A 1158 = ⊤ → N ≤ 89/10*(A*n'+1158*H)
  seed : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 → F.natDegree = 0 →
    N ≤ field*horizontal F+n' ∨ n' = field*finrank k E
  relation : ∀ F : k[X][Y], Prime F → aevalAeval α β F = 0 →
    0 < F.natDegree → 0 < horizontal F →
    Narrow 11 v 1158 (finrank k E) (horizontal F) F.natDegree →
    finrank k (evalGrid k α β (horizontal F) F.natDegree).range =
      horizontal F*F.natDegree+horizontal F+F.natDegree →
    ∃ δ : ℚ, δ*finrank k E ≤
      ((horizontal F : ℚ)*F.natDegree+horizontal F+F.natDegree)*
        ((horizontal F : ℚ)*n'+(F.natDegree : ℚ)*H) ∧
      N ≤ 89/10*F.natDegree*(field*horizontal F+δ)+F.natDegree
variable {k} {α β : E} {n' H N u a : ℚ}
theorem Receipt.bound (h : Receipt k α β n' H N)
    (hc : Caps a u (finrank k E) n' H) : N ≤ bill a u (finrank k E) n' H := by
  rcases test.alternative (by decide : (0:ℕ) < 1158) h.generate with h₀|⟨F,hp,hf,h₀⟩
  · apply le_trans _ hc.rectangle
    have hh := h.span h₀
    have hl : (breadth 11 (finrank k E) 1158 : ℚ) ≤ 11*finrank k E/1158 := by
      unfold breadth
      push_cast
      exact Nat.floor_le (by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right hl hc.reverse]
  rcases h₀ with ⟨hz,ha⟩|⟨hj,hn,hr⟩
  · rcases h.seed F hp hf hz with he|he
    · apply le_trans _ hc.seed
      push_cast at ha
      linarith only [he,mul_le_mul_of_nonneg_left ha field_pos.le]
    · apply le_trans _ hc.value
      exact h.small (by exact_mod_cast hc.small he.ge)
  rcases Nat.eq_zero_or_pos (horizontal F) with hz|ha
  · apply le_trans _ hc.value
    apply h.value F hp hf hz hj
    have hh : (F.natDegree : ℚ) ≤ 1158 := by
      have hv := hn.vertical
      push_cast at hv
      linarith only [hv]
    exact_mod_cast hh
  obtain ⟨δ,hd,he⟩ := h.relation F hp hf hj ha hn hr
  exact he.trans (hc.relation (by exact_mod_cast ha) (by exact_mod_cast hj) hn hd)
end Iris71.Certificate.Corridor.Auction.Lines
end
namespace Iris71.Certificate.Corridor.Auction
def Fitted (p : QuotePanel) (i : Bin) (b : Scheme) (E : ℚ) : Prop :=
  p.sheet.law.hi = i.hi ∧ p.sheet.rate = b ∧ p.stop = i.stop ∧ p.well = true ∧
  Licensed p.sheet.book ∧ p.indexed = true ∧ Lines.Ready p.sheet.law E ∧ Verified p

end Iris71.Certificate.Corridor.Auction
end PackRevisedLineFees

section PackRevisedService
set_option Elab.async false
-- Source module PricedLines7112
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Census (Rectangle)
open MvPolynomial (aeval)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
structure Marked72 (J : Ideal R) (G : Decoders) (w : K) (Γ : Finset K) : Prop where
  prime : J.IsPrime
  size : dim J = 1
  seed : Nonconstant J 3
  value : Nonconstant J 0
  reverse : Nonconstant J 4
  small : lineN J < p7000
  samples : On G w J Γ
  input : ∃ t h, Packet72 G w t h ∧ 1004 ≤ h ∧ h ≤ 5526 ∧ Γ ⊆ t
theorem Marked72.nonnegative (h : Marked72 J G w Γ) :
    0 ≤ lineH J ∧ 0 ≤ lineR J := by
  constructor
  · exact div_nonneg (mixed_nonneg (l:=[«Y»])
      (by simpa [ProperList] using (show Good «Y» from box_good ..)) h.size.le) (by norm_num)
  · exact mixed_nonneg (l:=[T]) (by simpa [ProperList] using (show Good T from box_good ..)) h.size.le
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked72.scalar_price (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ 1159) :
    (Γ.card : ℚ) ≤ (51531/5)*lineH J := by
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  exact hf.scalar_price72 h.size.le h.value h.samples p hl hh hΓ h.small hs
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
theorem Marked72.small_price (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hy : e y = f (MvPolynomial.X 0)) (hs : finrank (Generic 1) F ≤ 1158) :
    (Γ.card : ℚ) ≤ (51531/5)*lineH J := by
  apply h.scalar_price hf
  rw [← hy,minpoly.algHom_eq _ e.injective]
  exact (minpoly.natDegree_le y).trans (hs.trans (by decide))
theorem Marked72.rect_price (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hs : Rect.support (Generic 1) x y (Rect.breadth 11 (finrank (Generic 1) F) 1158) 1158 = ⊤) :
    let b := Rect.breadth 11 (finrank (Generic 1) F) 1158
    (Γ.card : ℚ) ≤ 89/10 * (b*lineR J+1158*lineH J) := by
  intro b
  obtain ⟨h₀,h₁⟩ := h.nonnegative
  have hb : 0 ≤ (b:ℚ)*lineR J := mul_nonneg (Nat.cast_nonneg _) h₁
  by_cases he : b = 0
  · have hn := Certificate.Corridor.Auction.Lines.test.cap (J:=1158) (by decide) (finrank (Generic 1) F)
    change _ ≤ ((b:ℚ)+2)*_ at hn
    rw [he] at hn
    have hh : (finrank (Generic 1) F : ℚ) ≤ 1158 := by norm_num at hn;linarith only [hn]
    linarith only [h.small_price hf hy (by exact_mod_cast hh),hb]
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  have hh' := rectangle_span1158 e hs
  rw [hx,hy] at hh'
  have hh'' := hf.rectangle_price72 h.size.le h.value h.reverse h.samples p hl hh hΓ h.small
    (Nat.pos_of_ne_zero he) hh'
  linarith only [hh'',value_le h.size.le,hb,h₀]
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked72.delta (h : Marked72 J G w Γ) (hf : Fibre J f)
    {P : Polynomial (Polynomial (Generic 1))} {a j : ℕ} (hP : P ≠ 0)
    (hg : Iris71.Rect.Grid P a j) (hz : Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P = 0)
    (hr : finrank (Generic 1) (evalGrid (Generic 1) (conjugate f w) (f (MvPolynomial.X 0)) a j).range =
      a*j+a+j) :
    ∃ (t : Generic 1) (Q : ↥(shape a j) → Polynomial Ω) (δ : ℕ), t ≠ 0 ∧
      (∀ i, Polynomial.aeval (parameter (label w)) (Q i) = t*sample a j 0 0 P i) ∧
      (∀ i, (Q i).natDegree ≤ δ) ∧
      (δ:ℚ)*finrank (Generic 1) E ≤ ((a:ℚ)*j+a+j)*((a:ℚ)*lineR J+j*lineH J) := by
  let : CharP (Generic 1) p7000 := generic_char 1
  have hn := h.small
  rw [hf.degree] at hn
  let : Algebra.IsSeparable (Generic 1) E := finite_separable (p:=p7000) (by exact_mod_cast hn)
  have hfrac : Descent.Fractions Ω (Generic 1) (parameter (label w)) := by
    exact fractions (E:=Generic 1) (label w)
  obtain ⟨m,hm,hm'⟩ := hf.rect_growth h.size.le a j
  obtain ⟨t,Q,δ,ht,hQ,hb,hh⟩ := hm.equation (trans (label w)) hfrac hP hg hz hr
    (rectangular_mem f w a j)
  refine ⟨t,Q,δ,ht,hQ,hb,?_⟩
  exact le_trans (by exact_mod_cast hh)
    (mul_le_mul_of_nonneg_left hm' (show 0 ≤ (a:ℚ)*j+a+j by positivity))
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Polynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
variable {a u : ℚ}
theorem Marked72.receipt (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hg : Algebra.adjoin (Generic 1) ({x,y} : Set F) = ⊤)
    (hd : lineR J < (p7000:ℚ)*lineN J)
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    Certificate.Corridor.Auction.Lines.Receipt (Generic 1) x y (lineR J) (lineH J) Γ.card := by
  refine ⟨hg,h.small_price hf hy,?_,h.rect_price hf hx hy,?_,?_⟩
  · intro P hp he hz _ hle
    apply h.scalar_price hf
    rw [← hy,minpoly.algHom_eq _ e.injective]
    exact (Pair.value_degree hp.ne_zero he hz).trans (hle.trans (by decide))
  · intro P hp he hz
    left
    have hl := (hf.seed_price h.size.le h.samples).resolve_right (not_le.mpr hd)
    have ha : (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree ≤ horizontal P := by
      rw [← conjugate_degree f w,← hx,minpoly.algHom_eq _ e.injective]
      exact Pair.seed_degree hp.ne_zero he hz
    have ha' : ((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree : ℚ) ≤ horizontal P :=
      Nat.cast_le.mpr ha
    change (Γ.card : ℚ) ≤ lineR J + Census.p*_ at hl
    change (Γ.card:ℚ) ≤ Census.p*horizontal P+lineR J
    linarith only [hl,mul_le_mul_of_nonneg_left ha' Census.p_pos.le]
  · intro P hp he hj ha hn hg
    have hj' : P.natDegree ≤ 111 := by
      have ht := hn.vertical
      have hu : (P.natDegree : ℚ) < 112 := by linarith only [ht]
      exact Nat.le_of_lt_succ (by exact_mod_cast hu)
    rw [← hx,← hy] at hr
    obtain ⟨δ,hδ,h₁,h₂⟩ := hr P hp (by rw [← Pair.eval_pair e,he,map_zero]) hj hj' ha
      (by rw [Pair.rank_grid e];exact hg)
    have hm : finrank (Generic 1) F ≤ finrank (Generic 1) E :=
      LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
    exact ⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem Marked72.bound (h : Marked72 J G w Γ) (hf : Fibre J f)
    (hc : Certificate.Corridor.Auction.Lines.Caps a u (lineN J) (lineR J) (lineH J))
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    (Γ.card : ℚ) ≤ Certificate.Corridor.Auction.Lines.bill a u (lineN J) (lineR J) (lineH J) := by
  rcases lt_or_ge (lineR J) ((p7000:ℚ)*lineN J) with hd|hd
  · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
    intro F _ _ _ e x y hx hy hg
    have hm : (finrank (Generic 1) F : ℚ) ≤ lineN J := by
      rw [hf.degree]
      exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
        (f:=e.toLinearMap) e.injective)
    obtain ⟨hsmall,hbill⟩ := hc.lift (Nat.cast_pos.mpr finrank_pos) hm
    exact ((h.receipt hf hx hy hg hd hr).bound hsmall).trans hbill
  · have hn : (finrank (Generic 1) E : ℚ) ≤ 1158 := by
      rw [← hf.degree]
      exact hc.small hd
    exact (h.small_price hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
      (by exact_mod_cast hn)).trans hc.value
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked72.relation (h : Marked72 J G w Γ) (hf : Fibre J f) :
    RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card := by
  intro P hP hz hj hj' ha hr
  have hg : Iris71.Rect.Grid P (horizontal P) P.natDegree := ⟨le_rfl,le_rfl⟩
  obtain ⟨t,Q,δ,ht,hQ,hb,hh⟩ := h.delta hf hP.ne_zero hg hz hr
  refine ⟨δ,Nat.cast_nonneg _,hh,?_⟩
  have hn := specialize_ne_zero p7000 hg hP hj ht hQ
  have hm := hf.member P hg hz hQ
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  have he : 1 ≤ p7000 * horizontal P + δ :=
    le_trans (Nat.mul_pos (by decide) ha) (Nat.le_add_right _ _)
  have hv := p.value_price hl hh hΓ hn (specialize_grid _ hb) he hj (hj'.trans (by decide))
    (fun z hz => (sampleLaw w z Q G).symm.trans (h.samples z hz _ hm))
  rw [Nat.cast_add,Nat.cast_mul,show (p7000:ℚ) = Census.p by norm_num [p7000,Census.p]] at hv
  exact hv
theorem Marked72.census (h : Marked72 J G w Γ) {a u : ℚ}
    (hc : Certificate.Corridor.Auction.Lines.Caps a u (lineN J) (lineR J) (lineH J)) :
    (Γ.card : ℚ) ≤ Certificate.Corridor.Auction.Lines.bill a u (lineN J) (lineR J) (lineH J) := by
  apply via_line h.prime h.size h.seed
  intro E _ _ _ _ _ f hf
  exact h.bound hf hc (h.relation hf)
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ} {E : ℚ}
variable {M G C f : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ r : ℚ}
theorem Children.bothList {ls : List Bin} (c : Children N C i j)
    (s : Selection N G C E L f ls i j) :
    max (c.due firstProjection E) (c.due secondProjection E) < rat 200 i.hi := by
  apply max_lt
  · exact s.located.payment (Or.inl rfl) s.survey.left s.survey.weights s.survey.scale
      c.separate c.valid c.later c.nonneg c.stop
  exact s.located.payment (Or.inr rfl) s.survey.right s.survey.weights s.survey.scale
    c.separate c.valid c.later c.nonneg c.stop

namespace Lines
def due (P : Projection) (E τ : ℚ) (J : Ideal R) :=
  P.payment E (value 170000) τ J 0
def charge (J : Ideal R) (τ : ℚ) := tax (τ+gap) (lineN J) (lineR J) (lineH J)
def adjusted (J : Ideal R) (τ : ℚ) (Γ : Finset K) :=
  max 0 (((Γ.card:ℚ)-charge J τ)/scale)
theorem value_eq : value 170000 = gap := by norm_num [value,rat,gap]
theorem regular (hr : Ready p.sheet.law E) (hp : Packet72 g w t h)
    (lo : 1004 ≤ h) (hi : h ≤ 5526) (hg : Γ ⊆ t)
    (hl : Line J) (hon : On g w J Γ) (ht : value 900000 ≤ τ+value 215000)
    (hf : due firstProjection E τ J ≤ rat 200 p.sheet.law.hi)
    (hb : due secondProjection E τ J ≤ rat 200 p.sheet.law.hi)
    (hr₀ : 0 < r) (hr₁ : r ≤ τ) :
    p.sheet.law.limit r * adjusted J τ Γ ≤ due firstProjection E τ J := by
  have hu : 171/20000 ≤ τ+gap := by
    norm_num [value,rat] at ht
    unfold gap
    linarith only [ht]
  have hn : 0 < lineN J := lt_of_lt_of_le (by norm_num) (lineN_pos hl.prime hl.size hl.seed)
  have hn' : 0 ≤ lineR J := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hl.size.le
  unfold due at hf hb ⊢
  rw [value_eq] at hf hb ⊢
  change (τ+gap)*gap*(lineN J/(4*B*V*E^2)) ≤ _ at hf
  change (τ+gap)*gap*(lineR J/(4*A*V*E^2)) ≤ _ at hb
  change _ ≤ (τ+gap)*gap*(lineN J/(4*B*V*E^2))
  obtain ⟨hs,hc⟩ := hr.financed hu hn hn' (lineH_nn hl.size.le) hf hb
  have small : lineN J < p7000 := by norm_num [p7000,field] at hs ⊢; exact hs
  have hmarked : Marked72 J g w Γ := ⟨hl.prime,hl.size,hl.seed,hl.value,hl.other,
    small,hon,t,h,hp,lo,hi,hg⟩
  have hbill := hmarked.census hc
  unfold adjusted charge
  rcases le_total (((Γ.card:ℚ)-tax (τ+gap) (lineN J) (lineR J) (lineH J))/scale) 0 with hz|hz
  · rw [max_eq_left hz,mul_zero]
    have hh : 0 < τ+gap := hc.live
    have he := hr.1
    have hg' : 0 < gap := by norm_num [gap]
    have hd : 0 < 4*B*V*E^2 := by unfold B V; positivity
    positivity
  rw [max_eq_right hz]
  exact hr.adjust hr₀ (add_le_add_left hr₁ _) hn.le hbill

def LinePaid (g : Decoders) (w : K) (t : Finset K) (N : Net Ω (Fin 5)) (C : ℕ)
    (i j : Bin) (E : ℚ) (p : QuotePanel) : Prop :=
  ∀ (c : Children N C i j) (J : Ideal R), J ∈ c.nodes → c.dim J = 0 →
    ∀ Γ ⊆ t, On g w J Γ → value 900000 ≤ c.hours J + value 215000 →
    ∀ r, 0 < r → r ≤ c.hours J →
    p.sheet.law.limit r * adjusted J (c.hours J) Γ ≤ due firstProjection E (c.hours J) J

theorem pricedList {ls : List Bin} (hp : Packet72 g w t h) (lo : 1004 ≤ h) (hi : h ≤ 5526)
    (s : Selection N G C E L f ls i j) (hh : p.sheet.law.hi = i.hi) (hr : Ready p.sheet.law E) :
    LinePaid g w t N C i j E p := by
  intro c J hj hd Γ hg hon ht r hr₀ hr₁
  have hc := c.valid J hj
  rw [hd] at hc
  have hl : Line J := (hc.resolve_right (by simp)).2
  have bound (P : Projection) (hq : c.due P E < rat 200 i.hi) :
      due P E (c.hours J) J ≤ rat 200 p.sheet.law.hi := by
    rw [hh]
    unfold due
    apply le_trans _ hq.le
    unfold Children.due
    have hnn (a) (ha : a ∈ c.nodes) :=
      P.pay_nn hr.1 (show 0 ≤ value 170000 by norm_num [value,rat]) (c.nonneg a ha) (c.valid a ha)
    have hy := single_le_sum hnn hj
    rw [hd] at hy
    exact hy
  obtain ⟨hf,hb⟩ := max_lt_iff.mp (c.bothList s)
  exact regular hr hp lo hi hg hl hon ht (bound _ hf) (bound _ hb) hr₀ hr₁

theorem priced (hp : Packet72 g w t h) (lo : 1004 ≤ h) (hi : h ≤ 5526)
    (s : Selection N G C E L f (Settlement.lane laneNo) i j) (fit : Fitted p i base E) :
    LinePaid g w t N C i j E p := by
  obtain ⟨hh,_,_,_,_,_,hr,_⟩ := fit
  exact pricedList hp lo hi s hh hr
end Lines
end Iris71.Certificate.Corridor.Auction
end
end

-- Source module PriceSurfaces7112
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-- A uniform jet bound on each of the two finite height bands. -/
def jetCeiling71 (h : ℕ) : ℕ := if h ≤ 1208 then 11084 else if h ≤ 1686 then 11566 else 15437
theorem jetCeiling71_mono {a b : ℕ} (h : a ≤ b) : jetCeiling71 a ≤ jetCeiling71 b := by
  unfold jetCeiling71
  split_ifs <;> omega

def jetFrame72 (h : ℕ) : ℕ :=
  if h ≤ 1081 then 30932 else if h ≤ 1208 then 30996 else if h ≤ 1686 then 31492 else 35496

theorem jetFrame72_mono {a b : ℕ} (h : a ≤ b) : jetFrame72 a ≤ jetFrame72 b := by
  unfold jetFrame72
  split_ifs <;> omega

theorem jetCeiling71_le_jetFrame72 (h : ℕ) : jetCeiling71 h ≤ jetFrame72 h := by
  unfold jetCeiling71 jetFrame72
  split_ifs <;> omega

theorem jetCeiling71_bound {h d w : ℕ} (hh : h ≤ 5526)
    (he : 18720360 < (9792+h)*d+121279*w+140865) :
    (9792+h)*d+121279*w+140865 ≤ jetCeiling71 h*d + 122225*w := by
  unfold jetCeiling71
  split
  · have hu := Nat.mul_le_mul_right d (show 9792+h ≤ 11000 by omega)
    omega
  split
  · have hu := Nat.mul_le_mul_right d (show 9792+h ≤ 11478 by omega)
    omega
  have hu := Nat.mul_le_mul_right d (show 9792+h ≤ 15318 by omega)
  omega

noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Sheets
open Iris71.Dual
open Iris71.Census (p scale p_pos scale_pos)

set_option maxHeartbeats 2150000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
def norm (E : ℚ) := 4*Lines.B*Lines.V*E
theorem norm_pos {E : ℚ} (h : 0 < E) : 0 < norm E := by unfold norm Lines.B Lines.V;positivity
theorem B_pos : 0 < Lines.B := by norm_num [Lines.B]
structure Frame (P : Phase) (E : ℚ) : Prop where
  positive : 0 < E
  cart : val 101000000*(E+2) ≤ val P.C
  side : val P.s ≤ Lines.V*E
  base : P.base*p*norm E ≤ scale
  axis : val P.axis*norm E ≤ 1
  bound : P.L ≤ 72936
  slope : E ≤ 18
def GoodFrame (P : Phase) (E : ℚ) : Prop :=
  0 < E ∧ val 101000000*(E+2) ≤ val P.C ∧ val P.s ≤ Lines.V*E ∧
    P.base*p*norm E ≤ scale ∧ val P.axis*norm E ≤ 1 ∧ P.L ≤ 72936 ∧ E ≤ 18
instance (P : Phase) (E : ℚ) : Decidable (GoodFrame P E) := by unfold GoodFrame; infer_instance
theorem frame {P : Phase} {E : ℚ} (h : GoodFrame P E) : Frame P E := by
  rcases h with ⟨a,b,c,d,e,f,g⟩;exact ⟨a,b,c,d,e,f,g⟩
abbrev Card := Iris71.Dual.Sheet
def Card.mass (C : Card) := C.H+Lines.B*C.n
def Card.q (C : Card) (E t : ℚ) := (t-val 215000)*(Card.mass C)/norm E
def Card.Cartesian (C : Card) (P : Phase) (E t : ℚ) :=
  C.Span P (val 101000000*((E+2)/(t-val 215000))) ∧
  ((E+2)/(t-val 215000) ≤ 600 → C.Span P ((E+2)/(t-val 215000)))
def Card.PlaneCharge (C : Card) (P : Phase) (d cap : ℚ) :=
  ∀ x ≥ 0, x*d ≤ reciprocal (P.L*d) → x*(8*cap) ≤ 1 → x*C.N*scale ≤ p*(Card.mass C)
variable {P : Phase} {C : Card} {E r d d' cap : ℚ} {z : Entry}
theorem available (ha : OpenAt z r) : 0 < z.t-val 215000 := ha.2.1.trans_le ha.2.2
theorem height_mass (C : Card) : C.H ≤ (Card.mass C) :=
  le_add_of_nonneg_right (mul_nonneg B_pos.le C.degree)
theorem mass_nn (C : Card) : 0 ≤ (Card.mass C) := C.height.trans (height_mass C)
theorem charge (h : C.Span P d) (hd : 0 < d) : Card.PlaneCharge C P d cap := by
  intro x _ hx _
  unfold Iris71.Dual.Sheet.Span at h
  apply le_of_mul_le_mul_right _ hd
  linarith only [h,mul_le_mul_of_nonneg_right hx (mul_nonneg C.samples scale_pos.le),
    mul_le_mul_of_nonneg_left (height_mass C) (mul_nonneg hd.le p_pos.le)]
theorem Card.cut_charge (h : C.N*scale ≤ 8*cap*p*(Card.mass C)) :
    Card.PlaneCharge C P d cap := by
  intro x hx _ hk
  linarith only [mul_le_mul_of_nonneg_left h hx,
    mul_le_mul_of_nonneg_right hk (mul_nonneg p_pos.le (mass_nn C))]
theorem rate {y : ℚ} (hf : Frame P E) (ha : OpenAt z r)
    (hy : y*C.N*scale ≤ P.base*r*p*(Card.mass C)) : y*C.N ≤ Card.q C E z.t := by
  apply (le_div_iff₀ (norm_pos hf.positive)).mpr
  apply le_of_mul_le_mul_right _ scale_pos
  have ht := mul_le_mul_of_nonneg_right ha.2.2 (mul_nonneg (mass_nn C) scale_pos.le)
  have hb := mul_le_mul_of_nonneg_right hf.base (mul_nonneg ha.2.1.le (mass_nn C))
  linarith only [mul_le_mul_of_nonneg_right hy (norm_pos hf.positive).le,ht,hb]
theorem line_charge (hf : Frame P E) (ha : OpenAt z r)
    (hd : 0 < d) (h : C.Span P d) : P.line r d*C.N ≤ Card.q C E z.t := by
  apply rate hf ha
  unfold Phase.line
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  have hr := mul_nonneg (Nat.cast_nonneg P.base) ha.2.1.le
  linarith only [mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_left (height_mass C)
    (mul_nonneg hr (mul_nonneg hd.le p_pos.le))]
theorem Frame.cart_pos (hf : Frame P E) : 0 < val P.C := by
  apply lt_of_lt_of_le _ hf.cart
  exact mul_pos (val_pos (by decide)) (by linarith only [hf.positive])
theorem Card.Cartesian.bound (h : Card.Cartesian C P E z.t) (hf : Frame P E)
    (ha : OpenAt z r) : P.cart r*C.N ≤ Card.q C E z.t := by
  unfold Phase.cart Phase.cartSize
  split
  · rename_i ht
    have h₀ := hf.cart
    rw [show val 101000000 = 101/100 by norm_num [val,unit,Certificate.rat]] at h₀
    have h₁ : 100*P.C ≤ 101*P.narrow := by unfold Phase.narrow;omega
    have h₂ := val_le.mpr h₁
    rw [val_scale,val_scale] at h₂
    norm_num at h₂
    have hv : E+2 ≤ val P.narrow := by linarith only [h₀,h₂]
    have hpos : 0 < val P.narrow := by linarith only [hv,hf.positive]
    have hc : (E+2)/(z.t-val 215000) ≤ 600 := by
      apply (div_le_iff₀ (available ha)).mpr
      have hu := val_le.mpr ht.2
      have hl := ht.1.trans ha.2.2
      rw [show val 2000000000 = 20 by norm_num [val,unit,Certificate.rat]] at hu
      rw [show val 4000000 = 4/100 by norm_num [val,unit,Certificate.rat]] at hl
      linarith only [h₀,hu,hl]
    apply line_charge hf ha (div_pos hpos ha.2.1)
    exact Iris71.Dual.Sheet.Span.mono (h.2 hc) (div_le_div₀ hpos.le hv ha.2.1 ha.2.2)
  · apply line_charge hf ha (div_pos hf.cart_pos ha.2.1)
    apply Iris71.Dual.Sheet.Span.mono h.1
    rw [← mul_div_assoc]
    exact div_le_div₀ hf.cart_pos.le hf.cart ha.2.1 ha.2.2
theorem Card.PlaneCharge.bound (h : Card.PlaneCharge C P d cap) (hf : Frame P E)
    (ha : OpenAt z r) (hd : 0 < d) (hc : 0 < cap) :
    P.direct r d cap*C.N ≤ Card.q C E z.t := by
  have hr := ha.2.1
  have ht := P.direct_nn hr.le hd.le hc.le
  have h₀ := (min_le_left (P.line r d) (P.base*r/(8*cap)))
  have h₁ := (min_le_right (P.line r d) (P.base*r/(8*cap)))
  change P.direct r d cap ≤ _ at h₀ h₁
  apply rate hf ha
  rcases Nat.eq_zero_or_pos P.base with hz|hp
  · have hy : P.direct r d cap ≤ 0 := by simpa [hz] using h₁
    rw [le_antisymm hy ht,hz]
    simp
  have he := mul_pos (Nat.cast_pos (α := ℚ) |>.mpr hp) hr
  have hb := h (P.direct r d cap/(P.base*r)) (div_nonneg ht he.le)
    (by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ he).mpr
      linarith only [(le_div_iff₀ hd).mp h₀])
    (by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ he).mpr
      linarith only [(le_div_iff₀ (by positivity : (0:ℚ)<8*cap)).mp h₁])
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at hb
  linarith only [(div_le_iff₀ he).mp hb]

end Iris71.Certificate.Corridor.Auction.Sheets
end
namespace Koala7014.RevisedJet22J

open Koala7014.Bezout4Cap (Cap4)

/-- Absorb rounding at large degrees. At small degrees the fixed charge suffices. -/
theorem lam_upper {s : Cap4} (hs : s.2.1 ≤ s.1) {h : ℕ} (hl : 1004 ≤ h) (hh : h ≤ 5526) :
    lamMode1 178305 (131071+h) s ≤ max 18720360 (((jetCeiling71 h))*s.1 + 122225*s.2.1) := by
  have hx : (131071+h-121279)*(s.1-s.2.1)+140865+(131071+h)*s.2.1 =
      (9792+h)*s.1+121279*s.2.1+140865 := by
    rw [show 131071+h-121279=9792+h by omega]
    nlinarith only [congrArg (fun x => (9792+h)*x) (Nat.sub_add_cancel hs)]
  apply le_trans (lamMode1_intersection (T:=178305) (k:=131071+h) (s:=s))
  rw [hx]
  rcases le_or_gt ((9792+h)*s.1+121279*s.2.1+140865) 18720360 with he|he
  · exact le_max_of_le_left he
  exact le_max_of_le_right (jetCeiling71_bound hh he)

theorem lam_scale {s : Cap4} (hs : s.2.1 ≤ s.1) {h : ℕ} (hl : 1004 ≤ h) (hh : h ≤ 5526) :
    (lamMode1 178305 (131071+h) s:ℚ) ≤ max 18720360 (((((jetCeiling71 h):ℕ):ℚ))*s.1 + 122225*s.2.1) := by
  exact_mod_cast lam_upper hs hl hh

theorem lam_flat72 {d w h : ℕ} (hw : w ≤ d) (hh : h ≤ 5526) :
    (lamMode1 178305 (131071+h) (d,w,0,w):ℚ) ≤
      max 18720360 (((jetCeiling71 h:ℚ)+510)*d+59365*w) := by
  let v := lamMode1 178305 (131071+h) (d,w,0,w)
  by_cases he : v ≤ 18720360
  · exact le_max_of_le_left (by exact_mod_cast he : (v:ℚ) ≤ 18720360)
  apply le_max_of_le_right
  have hv : (18720360:ℚ) < v := by exact_mod_cast Nat.lt_of_not_le he
  have hc : v ≤ (9792+h)*d+57026*w+(731985+h) := by
    refine (lamMode1_binary (T:=178305) (k:=131071+h) (s:=(d,w,0,w))).trans ?_
    dsimp only
    rw [Nat.sub_zero,min_eq_right (Nat.zero_le _),mul_zero,
      show 131071+h-121279=9792+h by omega,
      show 131071+h+178305-2*121279=66818+h by omega]
    nlinarith only [congrArg (fun n => (9792+h)*n) (Nat.sub_add_cancel hw)]
  change (v:ℚ) ≤ ((jetCeiling71 h:ℚ)+510)*d+59365*w
  have hd := Nat.cast_nonneg (α:=ℚ) d
  have hw' := Nat.cast_nonneg (α:=ℚ) w
  unfold jetCeiling71
  split
  · have hm := Nat.mul_le_mul_right d (show 9792+h ≤ 11000 by omega)
    have hq : (v:ℚ) ≤ 11000*d+57026*w+733193 := by
      exact_mod_cast (show v ≤ 11000*d+57026*w+733193 by omega)
    push_cast
    linarith only [hv,hq,hd,hw']
  split
  · have hm := Nat.mul_le_mul_right d (show 9792+h ≤ 11478 by omega)
    have hq : (v:ℚ) ≤ 11478*d+57026*w+733671 := by
      exact_mod_cast (show v ≤ 11478*d+57026*w+733671 by omega)
    push_cast
    linarith only [hv,hq,hd,hw']
  have hm := Nat.mul_le_mul_right d (show 9792+h ≤ 15318 by omega)
  have hq : (v:ℚ) ≤ 15318*d+57026*w+737511 := by
    exact_mod_cast (show v ≤ 15318*d+57026*w+737511 by omega)
  push_cast
  linarith only [hv,hq,hd,hw']

end Koala7014.RevisedJet22J
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Dual
open Koala7014.Bezout4Cap (Cap4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
open Iris71.Geo (p7000)
variable {N D n h : ℕ} {x : ℚ}
theorem reciprocal_cost72 {T k : ℕ} {s : Cap4}
    (hn : (lamMode1 T k s:ℚ) ≤ x) (hx : 0 < reciprocal x) :
    reciprocal x * Kcost1 T k s ≤ 10000 := by
  let l := lamMode1 T k s
  let D := 129*p7000
  let N := D-1000*l
  have hm : 1000*l < D := active_lam hn hx
  have hd : N ≤ D := Nat.sub_le _ _
  have hN : 0 < N := Nat.sub_pos_of_lt hm
  have hq : (274860000:ℚ)*(1-(N:ℚ)/D) ≤ x := by
    apply le_trans _ hn
    change _ ≤ (l:ℚ)
    unfold N
    rw [Nat.cast_sub hm.le]
    norm_num [D,p7000]
    linarith only [Nat.cast_nonneg (α:=ℚ) l]
  unfold Kcost1
  dsimp only
  rw [Nat.cast_max,mul_max_of_nonneg _ _ hx.le]
  apply max_le
  · norm_num
    have hh : reciprocal x ≤ 10/89 := min_le_left _ _
    linarith only [hh]
  exact reciprocal_scaled hN hd hq
end Iris71.Dual
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Physical Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala7014.Bezout4Cap (Cap4 Chamber4)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
structure Tuning72 (P : Phase) (h : ℕ) : Prop where
  low : 1004 ≤ h
  high : h ≤ 5526
  value : (jetCeiling71 h) ≤ P.L₀
  jet : jetFrame72 h ≤ P.L
  doubled : 2*(59868+jetCeiling71 h) ≤ P.L₂
variable {P : Phase} {h : ℕ} {d w : ℕ} {D x : ℚ}
theorem Tuning72.jet_lam (ht : Tuning72 P h) {s : Cap4} (hs : Chamber4 s)
    (hshape : s.2.2.2=s.2.1 ∧ (s.2.2.1=0 ∨ s.2.1 ≤ 2*s.2.2.1+1))
    (hd : (s.1:ℚ) ≤ D) (hw : 88024*(s.2.2.2:ℚ) ≤ 28896*D) :
    (lamMode1 178305 (131071+h) s : ℚ) ≤ max 18720360 (P.L*D) := by
  let v := lamMode1 178305 (131071+h) s
  by_cases he : v ≤ 18720360
  · exact le_max_of_le_left (by exact_mod_cast he : (v:ℚ) ≤ 18720360)
  apply le_max_of_le_right
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans hd
  refine le_trans (b := (jetFrame72 h:ℚ)*D) ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.jet) hD)
  have hv : (18720360:ℚ) < v := by exact_mod_cast Nat.lt_of_not_le he
  obtain ⟨hu,htd,hw',_⟩ := hs
  have hw₀ := (max_le_iff.mp hw').2
  have hc : v ≤ (9792+h)*s.1+57026*s.2.2.2+768578 := by
    obtain ⟨heq,hcase⟩ := hshape
    have hh₀ := congrArg (fun n => (9792+h)*n) (Nat.sub_add_cancel htd)
    rcases hcase with hf|hf
    · refine (Koala7014.RevisedJet22J.lamMode1_binary
        (T:=178305) (k:=131071+h) (s:=s)).trans ?_
      rw [hf,Nat.sub_zero,min_eq_right (Nat.zero_le _),mul_zero,heq,
        show 131071+h-121279=9792+h by omega,
        show 131071+h+178305-2*121279=66818+h by omega]
      nlinarith only [hh₀,ht.high]
    have ht : 2*s.2.2.1 ≤ s.2.1 := hw₀.trans_eq heq
    have hs' : v ≤ (9792+h)*s.1+57026*s.2.1+704325+64253*(s.2.1-2*s.2.2.1) := by
      refine (Koala7014.RevisedJet22J.lamMode1_pair
        (T:=178305) (k:=131071+h) (s:=s) ⟨heq,ht,hf⟩).trans ?_
      rw [show 131071+h-121279=9792+h by omega,
        show 131071+h+178305-2*121279=66818+h by omega]
      nlinarith only [hh₀,congrArg (fun n => (66818+h)*n) (Nat.sub_add_cancel ht)]
    omega
  have hh := ht.high
  change (v:ℚ) ≤ (jetFrame72 h:ℚ)*D
  unfold jetFrame72
  split
  · have hm := Nat.mul_le_mul_right s.1 (show 9792+h ≤ 10873 by omega)
    have hq : (v:ℚ) ≤ 10873*s.1+57026*s.2.2.2+768578 := by
      exact_mod_cast (show v ≤ 10873*s.1+57026*s.2.2.2+768578 by omega)
    push_cast
    linarith only [hv,hq,hd,hw,hD]
  split
  · have hm := Nat.mul_le_mul_right s.1 (show 9792+h ≤ 11000 by omega)
    have hq : (v:ℚ) ≤ 11000*s.1+57026*s.2.2.2+768578 := by
      exact_mod_cast (show v ≤ 11000*s.1+57026*s.2.2.2+768578 by omega)
    push_cast
    linarith only [hv,hq,hd,hw,hD]
  split
  · have hm := Nat.mul_le_mul_right s.1 (show 9792+h ≤ 11478 by omega)
    have hq : (v:ℚ) ≤ 11478*s.1+57026*s.2.2.2+768578 := by
      exact_mod_cast (show v ≤ 11478*s.1+57026*s.2.2.2+768578 by omega)
    push_cast
    linarith only [hv,hq,hd,hw,hD]
  have hm := Nat.mul_le_mul_right s.1 (show 9792+h ≤ 15318 by omega)
  have hq : (v:ℚ) ≤ 15318*s.1+57026*s.2.2.2+768578 := by
    exact_mod_cast (show v ≤ 15318*s.1+57026*s.2.2.2+768578 by omega)
  push_cast
  linarith only [hv,hq,hd,hw,hD]
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
variable [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
variable {f : R →ₐ[Ω] E} {b : K} {G : Decoders} {Γ t : Finset K}
theorem Fibre.weighted72 (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G b J Γ) (p : Packet72 G b t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (hx : (lamMode1 178305 (131071+h) s:ℚ) ≤ max 18720360 x) {W : System} (hW : Good W)
    (hw : ∀ m ∈ Quartz71.Census.Slice s, Physical.value (jet f (pick s)) m ∈ W.map f.toLinearMap)
    (hspan : ∀ q, MvPolynomial.aeval (R:=Generic 1) (jet f (pick s)) q ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    reciprocal x * Γ.card ≤ mixed J [W] := by
  have h₀ := mixed_nonneg (I:=J) (l:=[W]) (by simpa [ProperList] using hW) hd
  rcases (reciprocal_nn x).eq_or_lt with he|he
  · rw [← he,zero_mul];exact h₀
  rcases le_max_iff.mp hx with hx|hx
  · have hl : lamMode1 178305 (131071+h) s ≤ 18720360 := by exact_mod_cast hx
    obtain ⟨hl,hk⟩ := Quartz72.Curve.cost_low hl
    have hh := hf.jet_price72 hd hu hz p ht.low ht.high hΓ hn hch hp hl hW hw hspan
    have hg : (Kcost1 178305 (131071+h) s : ℚ) ≤ 89000 := by exact_mod_cast hk
    have hc : reciprocal x ≤ 10/89 := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hg h₀)) he.le,
      mul_le_mul_of_nonneg_right hc h₀]
  have hh := hf.jet_price72 hd hu hz p ht.low ht.high hΓ hn hch hp (active_lam hx he) hW hw hspan
  have hc := reciprocal_cost72 hx he
  linarith only [mul_le_mul_of_nonneg_left hh he.le,mul_le_mul_of_nonneg_right hc h₀]
theorem Fibre.full_price72 (hf : Fibre J f) (hd : dim J ≤ 1) (hu : Nonconstant J 0)
    (hz : On G b J Γ) (p : Packet72 G b t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) (hp : 1 ≤ d) (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D)
    (hspan : lifted f d w = ⊤) :
    reciprocal (P.L*D) * Γ.card ≤ D*lineH J := by
  have h₀ := (Nat.cast_nonneg _).trans hD
  let n := max d w
  have hx : (n:ℚ) ≤ D := by
    rw [show n = max d w from rfl,Nat.cast_max]
    exact max_le hD (by linarith only [hw,h₀])
  have hs : lifted f n w = ⊤ :=
    top_unique (hspan.ge.trans (lifted_order (le_max_left _ _) le_rfl))
  apply le_trans _ (mixed_frame_line hd hx hw)
  have hh : Chamber4 (caps n w) := caps_chamber (le_max_right _ _)
  apply hf.weighted72 hd hu hz p ht hΓ hn hh (hp.trans (le_max_left _ _))
    (ht.jet_lam hh ⟨rfl,Or.inr (by change w ≤ 2*(w/2)+1; omega)⟩ hx hw) (frame_good n w) (frame_value f (caps n w))
  intro q
  exact lifted_le f n w (hs.ge mem_top)
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval)
variable {C J : Ideal R} {P : Dual.Phase} {b : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
theorem constant_value72 (hz : On G b J Γ) (hu : ¬ Nonconstant J 0)
    (p : Packet72 G b t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t) :
    (Γ.card : ℚ) ≤ 1 := by
  obtain ⟨r,B,V,F,a,hp,_⟩ := p.input ht.low ht.high
  obtain ⟨c,hc⟩ := not_forall_not.mp hu
  have he (z : K) (hx : z ∈ Γ) : point G b z 0 = c := by
    have hh := hz z hx _ hc
    simpa only [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
      Algebra.algebraMap_self_apply] using hh
  suffices Γ.card ≤ 1 by exact_mod_cast this
  apply Finset.card_le_one.mpr
  intro x hx y hy
  apply Quartz72.Curve.decoder_inj hp Quartz72.Curve.value (hΓ hx) (hΓ hy)
  exact (algebraMap BaseField Ω).injective ((he x hx).trans (he y hy).symm)
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C J : Ideal R} {L : List (Ideal R)} {P : Dual.Phase}
variable {b : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
theorem graph_aggregate72 (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥)
    (hn : surfaceN C < p7000) (hg : On G b C Γ) (p : Packet72 G b t h)
    (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    {x y z : ℚ} (hx : 0 ≤ x) (hy : 7*x ≤ y) (hz : x ≤ z)
    (hm : ∀ J : Ideal R, J.IsPrime → dim J = 1 → C ≤ J → pEquation ∈ J →
      Nonconstant J 3 → Nonconstant J 0 → lineN J < p7000 →
      ∀ Γ' ⊆ Γ, On G b J Γ' → x*(Γ':Finset K).card ≤ y*lineH J+z*lineN J) :
    x*Γ.card ≤ y*(p7000*surfaceH C+surfaceJ C)+z*surfaceN C := by
  obtain ⟨L,hL⟩ := proper_cut hp (graph_proper hi) (show dim C = 1+1 from hd)
  have h₁ : 0 ≤ y := by linarith only [hx,hy]
  have h₂ := hx.trans hz
  apply le_trans _ (graph_budget hL hp hd hi h₁ h₂)
  apply div_sum hL hp hd (graph_proper hi) hg (fun z _ => pEquation_zero G b z) hx
  intro J hj Γ' hsub h'
  obtain ⟨hJ,hl,hf,hj'⟩ := hL.has J hj
  have hu := lineH_nn hj'.le
  have hs := lineN_nn hj'.le
  by_cases h₃ : Nonconstant J 3
  · by_cases h₀ : Nonconstant J 0
    · have hh := list_bound (f:=lineN) hj (fun i hi => lineN_nn (hL.has i hi).2.2.2.le)
      exact hm J hJ hj' hl hf h₃ h₀ (hh.trans_lt ((graph_count hL hp hd hi).trans_lt hn)) Γ' hsub h'
    have hh := constant_value72 h' h₀ p ht (hsub.trans hΓ)
    linarith only [mul_le_mul_of_nonneg_left hh hx,mul_nonneg h₁ hu,hz,
      mul_le_mul_of_nonneg_left (lineN_pos hJ hj' h₃) h₂]
  have hh := vertical hJ hj' hf h₃ h'
  linarith only [mul_le_mul_of_nonneg_left hh hx,mul_le_mul_of_nonneg_right hy hu,mul_nonneg h₂ hs]
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71.Multi
open Koala73.Geometry (dim)
open Iris71.Dual Iris71.Census
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C J : Ideal R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {h d w : ℕ} {D x N : ℚ}
variable {E₀ : Type} [Field E₀] [Algebra Ω E₀] [Algebra (Generic 2) E₀]
variable [IsScalarTower Ω (Generic 2) E₀] {f₀ : R →ₐ[Ω] E₀}
theorem Fibre2.samples72 (hf₀ : Fibre2 C f₀) {δ : ℚ} (hδ : δ = 101/100 ∨ (δ = 1 ∧ D ≤ 600)) (hC : C.IsPrime) (hd : dim C = 2)
    (hi : seedIdeal C = ⊥) (hz : span (Generic 2) (f₀ '' (frame d w : Set R)) = ⊤)
    (h₁ : 1 ≤ d) (hD : (d:ℚ) ≤ D) (hw : 88024*(w:ℚ) ≤ 28896*D)
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet72 G b t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t) :
    reciprocal (P.L*(δ*D))*Γ.card ≤ (δ*D)*(p7000*surfaceH C+surfaceJ C)+
      reciprocal (P.L*(δ*D))*surfaceN C := by
  apply graph_aggregate72 hC hd hi hn hg pk ht hΓ (reciprocal_nn _) _ le_rfl
  · intro J hj hdJ hl hm hs hu hn' Γ' hsub hg'
    apply via_line hj hdJ hs
    intro E _ _ _ _ _ f hf
    rw [hf.vanish,pEquation,map_sub,map_pow,sub_eq_zero] at hm
    obtain ⟨d',w',he,hd',hw',hz'⟩ := hf₀.padded hδ hC hd hi hz hD hw hH hf hj hdJ hs hl hm
    exact (hf.full_price72 hdJ.le hu hg' pk ht (hsub.trans hΓ) hn' (h₁.trans he) hd' hw' hz').trans
      (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn _) (lineN_nn hdJ.le)))
  have he : (1:ℚ) ≤ d := by exact_mod_cast h₁
  have hv : reciprocal (P.L*(δ*D)) ≤ 10/89 := min_le_left _ _
  rcases hδ with rfl|⟨rfl,_⟩ <;> linarith only [hv,he,hD]
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Iris71.Dual
open Koala73.Geometry (dim)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C : Ideal R} {P : Phase} {b : K} {G : Decoders} {Γ t : Finset K}
variable {h d w : ℕ} {η τ D : ℚ}
theorem Reading.payment_at72 (q : Reading C D) {δ : ℚ} (hδ : δ = 101/100 ∨ (δ = 1 ∧ D ≤ 600)) (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥)
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet72 G b t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hu : δ*D ≤ 3252) :
    (surfaceSheet C hd.le Γ.card).Span P (δ*D) := by
  apply via_surface hp hd hi
  intro E _ _ _ _ _ f hf
  obtain ⟨d,w,h₁,hD,hw,hz⟩ := q.basis E f hf
  have hδ₀ : 0 ≤ δ := by rcases hδ with rfl|⟨rfl,_⟩ <;> norm_num
  have h₀ := (Nat.cast_nonneg d).trans hD
  apply sheet_span hd.le hL (by positivity) hu
  exact hf.samples72 hδ hp hd hi hz h₁ hD hw hH hn hg pk ht hΓ
theorem Reading.payment72 (q : Reading C D) (hp : C.IsPrime) (hd : dim C = 2) (hi : seedIdeal C = ⊥)
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet72 G b t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hu : 101/100*D ≤ 3252) :
    (surfaceSheet C hd.le Γ.card).Span P (val 101000000*D) := by
  rw [show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]]
  exact q.payment_at72 (Or.inl rfl) hp hd hi hH hn hg pk ht hΓ hL hu
def cartDegree72 (η τ : ℚ) := (η+2)/(τ-val 215000)
theorem cartesian_size72 (hη : η ≤ 18) (hτ : val 900000 < τ) :
    101/100*cartDegree72 η τ ≤ 3252 := by
  have hp : 0 < τ-val 215000 := by
    norm_num [val,Certificate.rat,unit] at hτ ⊢
    linarith only [hτ]
  rw [cartDegree72,← mul_div_assoc]
  apply (div_le_iff₀ hp).mpr
  norm_num [val,Certificate.rat,unit] at hτ hη ⊢
  linarith only [hτ,hη]
theorem Surface.cartesian72 (s : Surface C) (q : Reading C (cartDegree72 η τ))
    (hH : surfaceJ C ≤ 3490000) (hn : surfaceN C < p7000)
    (hg : On G b C Γ) (pk : Packet72 G b t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hL : P.L ≤ 72936) (hη : η ≤ 18) (hτ : val 900000 < τ) :
    Iris71.Certificate.Corridor.Auction.Sheets.Card.Cartesian (surfaceSheet C s.size.le Γ.card) P η τ :=
  by
    refine ⟨q.payment72 s.prime s.size s.seeds hH hn hg pk ht hΓ hL (cartesian_size72 hη hτ),?_⟩
    intro he
    have h₀ := q.payment_at72 (δ:=1) (Or.inr ⟨rfl,he⟩) s.prime s.size s.seeds hH hn hg pk ht hΓ hL
      (by change 1*cartDegree72 η τ ≤ 3252; linarith only [show cartDegree72 η τ ≤ 600 from he])
    simpa [cartDegree72] using h₀
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {J : Ideal R} {N : Net Ω (Fin 5)} {G C d w j : ℕ}
variable {g : Decoders} {b : K} {Γ : Finset K} {h a e : ℕ}
variable {E : Type} [Field E] [Algebra Ω E] [Algebra (Generic 2) E] [IsScalarTower Ω (Generic 2) E]
variable {f : R →ₐ[Ω] E}
variable {D : ℚ}
theorem Surface.represent72 (hJ : Surface J) (q : Weigh N G C) (ht : j ≤ N.T)
    (hs : N.V j ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hi : ∀ M : Ideal R, M.IsPrime → M < J → j ≤ N.top M)
    (hα : (G+2*C)*88021 < (j-N.top J)*(d+1))
    (hβ : (G+2*C)*28892 < (j-N.top J)*(w+1)) :
    ∀ x : Jet3, covered (jetF threeSlots) (idxF threeSlots) d w (J.map (generic slots Ω)) x := by
  let := hJ.prime
  obtain ⟨u,hu,hd,hc⟩ := hJ.normal_cost q
  have de : (instDecidableEqFin 5) = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  rw [de] at hc
  obtain ⟨hp,he⟩ := generic_prime slots hJ.prime (independent_slots hJ.seeds)
  have h₀ := Height.generic_zero slots hJ.prime (independent_slots hJ.seeds) (by simp [hJ.size])
  have hδ : RingHom.ker (geomPoint J) = (J.map (generic slots Ω)).comap (generic slots Ω) := by
    rw [ker_geomPoint,he]
  refine N.cartier q.valid ht (jetF_add threeSlots) (idxF_add threeSlots) (D:=88021) (W:=28892)
    ?_ hp h₀ hδ hu hd ?_ ?_ ?_
  · intro f hf
    have hz := (box_mem threeSlots).mp (alignBoth.box_le hs (change_mem (Generic 2) (generic slots Ω) hf))
    exact ⟨hz.1,hz.2.1⟩
  · rwa [ker_geomPoint]
  · rw [ker_geomPoint]
    exact (Nat.mul_le_mul_right _ hc).trans_lt hα
  · rw [ker_geomPoint]
    exact (Nat.mul_le_mul_right _ hc).trans_lt hβ
theorem Surface.reading72 (hJ : Surface J) (q : Weigh N G C) (ht : j ≤ N.T)
    (hs : N.V j ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hi : ∀ M : Ideal R, M.IsPrime → M < J → j ≤ N.top M)
    (hD : 1 ≤ D) (hc : ((G+2*C:ℕ):ℚ)*88024 ≤ ((j-N.top J:ℕ):ℚ)*D) :
    Reading J D := by
  have hB : 0 < G+2*C := by have := q.pos;omega
  obtain ⟨d,w,h₁,hd,hw,hα,hβ⟩ := cart_floors hB hD hc
  exact ⟨fun _ _ _ _ _ _ _ hf =>
    ⟨d,w,h₁,hd,hw,hf.frame_span (hJ.represent72 q ht hs hi hα hβ)⟩⟩
end Iris71.Geo
end
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate.Corridor (value)
variable {J P : Ideal R} {G C M : ℕ} {N : Net Ω (Fin 5)} {E τ s : ℚ}
variable {tab : Layers (value M)}
local notation "unitC" => Atlas71.Physical.factor
theorem WindowSurvey.floor72 (ss : WindowSurvey N G C E tab) : value M ≤ age N C ⊥ := by
  have hh : tab.Width (strip 1 0) (age N C ⊥) := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) ss.scale.fac.le
    intro i hi hr
    rw [strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,q⟩ := ss.five.layer i hi hr
    rw [← he,age]
    apply div_le_div_of_nonneg_right _ ss.scale.fac.le
    apply Nat.cast_le.mpr
    by_contra! hn
    have hzero : N.V t = ⊥ :=
      bot_unique fun _ hf => by have hv := N.vanish ht hn hf; rw [Submodule.mem_bot] at hv ⊢;exact hv
    apply q.pos
    rw [hzero,show liftSystem Ω (AlgHom.id Ω R) ⊥ = ⊥ by simp [liftSystem]]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  simpa using tab.integrate (N:=1) (by decide) (x:=fun _ => age N C ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)

theorem WindowSurvey.deep72 (ss : WindowSurvey N G C E tab)
    (hp : Surface J) (hl : Later N C J 1 (value 215000) s (value 170000) (τ-value 215000))
    (hm : τ ≤ value M) (hc : τ ≤ value 215000+s) (hu : P.IsPrime) (hj : P < J) :
    τ ≤ age N C P := by
  by_cases hb : P = ⊥
  · rw [hb]
    exact hm.trans ss.floor72
  have h₀ := low_dim hu hb
  have h₁ := dim_strict hu hj hp.prime.ne_top
  rw [hp.size] at h₁
  rcases (show dim P = 3 ∨ dim P = 4 by omega) with he|he
  · exact le_trans (by linarith : τ ≤ value 215000+(τ-value 215000)) (hl.2.2.1 P hu hj he)
  exact hc.trans (hl.2.1 P hu hj he)
theorem WindowSurvey.reading72 (ss : WindowSurvey N G C E tab)
    (hp : Surface J) (hl : Later N C J 1 (value 215000) s (value 170000) (τ-value 215000))
    (hm : τ ≤ value M) (hc : τ ≤ value 215000+s) (hu : τ ≤ value 5411000)
    (hn : value 900000 < τ) : Reading J (cartDegree72 E τ) := by
  obtain ⟨j,hj,hi,M,hM,hlt,he⟩ := under_top (N:=N) hp.prime (by rw [hp.size];decide)
  have ha : τ ≤ (j:ℚ)/unitC C := he.symm ▸ ss.deep72 hp hl hm hc hM hlt
  have hb : τ-value 215000 ≤ ((j-N.top J:ℕ):ℚ)/unitC C :=
    division_gap ss.scale.fac ha (show age N C J ≤ value 215000 from hl.1)
  have hu₀ := hu
  have hu : 0 < τ-value 215000 := sub_pos.mpr (lt_trans (show value 215000 < value 900000 by norm_num [value,Dual.val,Dual.unit,Certificate.rat]) hn)
  have hd : 1 ≤ cartDegree72 E τ := by
    apply (le_div_iff₀ hu).mpr
    have hh : value 5411000 < 1 := by norm_num [value,Dual.val,Dual.unit,Certificate.rat]
    have hz : 0 ≤ value 215000 := Dual.val_nn _
    linarith only [hu₀,hh,hz,ss.scale.large]
  apply hp.reading72 ss.weights hj (ss.box _) hi hd
  have heq : ((G+2*C:ℕ):ℚ)*88024 = (E+2)*unitC C := by
    push_cast
    rw [ss.scale.ratio,Atlas71.Physical.factor]
    ring
  rw [heq,cartDegree72,← mul_div_assoc]
  apply (le_div_iff₀ hu).mpr
  have hx := (le_div_iff₀ ss.scale.fac).mp hb
  have he := ss.scale.large
  change (E+2)*unitC C*(τ-value 215000) ≤ _
  convert mul_le_mul_of_nonneg_right hx (show 0 ≤ E+2 by linarith) using 1
  ring
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Sheets
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ E r : ℚ} {g : Decoders} {w : K} {t Γ : Finset K}

variable {ls : List Bin}
theorem sizes (s : Selection N G C E L f ls i j) (c : Children N C i j)
    (hj : J ∈ c.nodes) (hd : c.dim J = 1) (hp : Surface J) (hm : i.hi ≤ 8420) (he : E ≤ 18)
    (ht : value 900000 < τ) (hh : c.hours J = τ-value 215000) :
    surfaceJ J ≤ 3490000 ∧ surfaceN J < p7000 := by
  have hnn (a) (ha : a ∈ c.nodes) :=
    secondProjection.pay_nn s.survey.scale.large (show 0 ≤ value 170000 by norm_num [value,rat])
      (c.nonneg a ha) (c.valid a ha)
  have h := (single_le_sum hnn hj).trans ((max_lt_iff.mp (c.bothList s)).2.le.trans
    (show rat 200 i.hi ≤ 8420/200 by unfold rat; norm_num; linarith only [show (i.hi:ℚ) ≤ 8420 by exact_mod_cast hm]))
  rw [hd,hh] at h
  change (τ-value 215000)*((surfaceJ J+Lines.A*surfaceN J)/(4*Lines.A*Lines.V*E)) ≤ (8420/200) at h
  have ha : 0 < Lines.A := by norm_num [Lines.A]
  have hv : 0 < Lines.V := by norm_num [Lines.V]
  have he' := s.survey.scale.large
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  have h₁ : 0 ≤ surfaceJ J := secondProjection.surf_nn hp
  have h₂ : 0 ≤ surfaceN J := surfaceN_nn hp.size.le
  have hw : 685/100000 ≤ τ-value 215000 := by
    norm_num [value,rat] at ht ⊢
    linarith only [ht]
  have h' := (mul_le_mul_of_nonneg_right hw (add_nonneg h₁ (mul_nonneg ha.le h₂))).trans h
  norm_num [Lines.A,Lines.V,p7000] at h' ⊢
  constructor <;> linarith only [h₁,h₂,h',he]

theorem cartesian (s : Selection N G C E L f ls i j) (c : Children N C i j)
    (hj : J ∈ c.nodes) (hd : c.dim J = 1) (hp : Surface J) (hm : i.hi ≤ 8420)
    (hM : 5411000 ≤ M) (ht : value 900000 < τ) (hh : c.hours J = τ-value 215000)
    (pk : Packet72 g w t h) (tune : Tuning72 p.sheet.law.phase h)
    (hf : Frame p.sheet.law.phase E) (hg : Γ ⊆ t) (hon : On g w J Γ) :
    Card.Cartesian (surfaceSheet J hp.size.le Γ.card) p.sheet.law.phase E τ := by
  obtain ⟨hH,hn⟩ := sizes s c hj hd hp hm hf.slope ht hh
  have hlate := c.later J hj
  rw [hd,hh] at hlate
  have hstop := c.stop J hj
  rw [hh] at hstop
  have hc := hstop.trans (clock_range s.located.valid).2.2.1
  have hu : τ ≤ value 5411000 := by norm_num [value,rat] at hc ⊢;linarith only [hc]
  have hgap : τ ≤ value 215000+value j.gap := by
    have hs := hc.trans (clock_range s.located.valid').2.2.2
    linarith only [hs]
  have hread := s.survey.reading72 hp hlate (hu.trans (Dual.val_le.mpr hM)) hgap hu ht
  exact hp.cartesian72 hread hH hn hon pk tune hg hf.bound hf.slope ht

theorem surfacePay (s : Selection N G C E L f ls i j) (c : Children N C i j)
    (hj : J ∈ c.nodes) (hd : c.dim J = 1) (hm : i.hi ≤ 8420)
    (hM : 5411000 ≤ M) {e : Dual.Entry} (hr : OpenAt e r) (hh : c.hours J = e.t-value 215000)
    (pk : Packet72 g w t h) (tune : Tuning72 p.sheet.law.phase h)
    (hf : Frame p.sheet.law.phase E) (hg : Γ ⊆ t) (hon : On g w J Γ) :
    p.sheet.law.phase.cart r * max 0 (((Γ.card:ℚ)-surfaceLoss J)/Lines.scale)
      ≤ firstProjection.payment E (value 170000) (c.hours J) J (c.dim J) := by
  have q := c.valid J hj
  rw [hd] at q
  have hp : Surface J := (q.resolve_left (by simp)).2
  have hcart := cartesian s c hj hd hp hm hM hr.1 hh pk tune hf hg hon
  have hbound := hcart.bound hf hr
  unfold Card.q at hbound
  rw [hd,hh]
  change _ ≤ (e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/norm E)
  rw [← mul_div_assoc]
  exact hbound
end Iris71.Certificate.Corridor.Auction.Sheets
end
end

-- Source module RevisedService
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {J : Ideal R} {τ E r : ℚ} {g : Decoders} {w : K} {t Γ : Finset K}
variable {e : Dual.Entry} {c : Children N C i j}

/-- For a common parent, debit exactly one surface or line error per child. -/
def Children.loss (c : Children N C i j) (J : Ideal R) :=
  if c.dim J = 1 then surfaceLoss J else Lines.charge J (c.hours J)

def Children.samples (c : Children N C i j) (J : Ideal R) (Γ : Finset K) :=
  max 0 (((Γ.card:ℚ) - c.loss J)/Lines.scale)

def Children.pay (c : Children N C i j) (E : ℚ) (J : Ideal R) :=
  firstProjection.payment E (value 170000) (c.hours J) J (c.dim J)

structure Batch (c : Children N C i j) (g : Decoders) (w : K) (t : Finset K)
    (E : ℚ) (e : Dual.Entry) where
  nodes : Finset (Ideal R)
  some : nodes ⊆ c.nodes
  fibre : Ideal R → Finset K
  subset : ∀ J ∈ nodes, fibre J ⊆ t
  onCurve : ∀ J ∈ nodes, On g w J (fibre J)
  time : ∀ J ∈ nodes, c.hours J = e.t-value 215000
  count : value 900000 < e.t → e.N ≤ ∑ J ∈ nodes, c.samples J (fibre J)
  price : (∑ J ∈ nodes, c.pay E J) ≤ e.Q

structure Service (g : Decoders) (w : K) (t : Finset K) (N : Net Ω (Fin 5))
    (C : ℕ) (i j : Bin) (E : ℚ) (p : QuotePanel) : Prop where
  lines : Lines.LinePaid g w t N C i j E p
  face : ∀ (c : Children N C i j) (J : Ideal R), J ∈ c.nodes → c.dim J = 1 →
    ∀ Γ ⊆ t, On g w J Γ → ∀ (e : Dual.Entry) r, OpenAt e r → c.hours J = e.t-value 215000 →
    p.sheet.law.phase.cart r * c.samples J Γ ≤ c.pay E J

theorem service (pk : Packet72 g w t h) (tune : Tuning72 p.sheet.law.phase h)
    (frame : Sheets.Frame p.sheet.law.phase E) (hM : 5411000 ≤ M) (hm : i.hi ≤ 8100)
    (s : Selection N G C E L f (Settlement.lane laneNo) i j) (fit : Fitted p i base E) :
    Service g w t N C i j E p := by
  refine ⟨Lines.priced pk tune.low tune.high s fit,?_⟩
  intro c J hj hd Γ hg hon e r hr hh
  unfold Children.samples Children.loss
  rw [if_pos hd]
  exact Sheets.surfacePay s c hj hd (hm.trans (by decide)) hM hr hh pk tune frame hg hon

theorem Batch.paid (u : Batch c g w t E e) (q : Service g w t N C i j E p)
    {d : ℚ → ℚ} (hx : ∀ J ∈ u.nodes, c.dim J = 1 → ∀ r, OpenAt e r →
      d r * c.samples J (u.fibre J) ≤ c.pay E J) :
    p.sheet.law.Paid e d := by
  intro r hr
  have hl : 0 ≤ p.sheet.law.limit r := by
    unfold Tariff.limit
    exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
  have hp : 0 ≤ p.sheet.law.receipt (d r) r :=
    le_min hl (le_max_of_le_left (p.sheet.law.phase.cart_nn hr.2.1.le))
  apply (mul_le_mul_of_nonneg_left (u.count hr.1) hp).trans
  apply le_trans _ u.price
  rw [mul_sum]
  apply sum_le_sum
  intro J hj
  have hn : 0 ≤ c.samples J (u.fibre J) := le_max_left ..
  rcases c.valid J (u.some hj) with ⟨hd,_⟩|⟨hd,_⟩
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
    have hh : value 900000 ≤ c.hours J + value 215000 := by rw [u.time J hj,sub_add_cancel];exact hr.1.le
    have hh' : r ≤ c.hours J := by rw [u.time J hj];exact hr.2.2
    have hx' := q.lines c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) hh r hr.2.1 hh'
    simpa only [Children.samples,Children.loss,Children.pay,hd,zero_ne_one,if_false,
      Lines.adjusted,Lines.due] using hx'
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans
    rw [max_mul_of_nonneg _ _ hn]
    exact max_le (q.face c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) e r hr
      (u.time J hj)) (hx J hj hd r hr)

theorem Batch.plain (u : Batch c g w t E e) (q : Service g w t N C i j E p) :
    p.sheet.law.Paid e (fun _ => 0) := by
  apply u.paid q
  intro J hj hd r hr
  exact (mul_le_mul_of_nonneg_right (p.sheet.law.phase.cart_nn hr.2.1.le)
    (show 0 ≤ c.samples J (u.fibre J) by exact le_max_left ..)).trans
    (q.face c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) e r hr (u.time J hj))
end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Iris71.Dual
open Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable {M G C f h height : ℕ} {N : Net Ω (Fin 5)} {L : Layers (value M)}
variable {laneNo : ℕ} {i j : Bin} {p : QuotePanel} {base : Scheme}
variable {E : ℚ} {g : Decoders} {w : K} {t : Finset K}
variable {e : Entry} {c : Children N C i j}

def Qualified (p : QuotePanel) (E : ℚ) (height : ℕ) : Prop :=
  let P := p.sheet.law.phase
  Sheets.GoodFrame P E ∧ p.sheet.law.hi ≤ 8100 ∧
  (jetCeiling71 height) ≤ P.L₀ ∧ jetFrame72 height ≤ P.L ∧
  2*(59868+jetCeiling71 height) ≤ P.L₂
instance (p : QuotePanel) (E : ℚ) (height : ℕ) : Decidable (Qualified p E height) := by
  unfold Qualified;dsimp only;infer_instance

theorem Qualified.service (u : Qualified p E height) (lo : 1004 ≤ h)
    (hi : h ≤ 5526) (hh : h ≤ height) (pk : Packet72 g w t h)
    (s : Selection N G C E L f (Settlement.lane laneNo) i j) (fit : Fitted p i base E)
    (hM : 5411000 ≤ M) : Service g w t N C i j E p := by
  obtain ⟨hf,hm,ha,hb,hc⟩ := u
  have hjc := jetCeiling71_mono hh
  have hjFrame := jetFrame72_mono hh
  have ht : Tuning72 p.sheet.law.phase h := ⟨lo,hi,by omega,by omega,by omega⟩
  exact Auction.service pk ht (Sheets.frame hf) hM (fit.1.symm.trans_le hm) s fit

end Iris71.Certificate.Corridor.Auction
end
end
end PackRevisedService
