import ProximityPrize.SubmissionLower.RevisedNorth046
import ProximityPrize.SubmissionLower.Sky046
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
    (h : Quartz72.Input r G t B V F a w) (hΓ : Γ ⊆ t) {k : ℕ} (hFloor : B.natDegree-a ≤ k) (hTop : k ≤ 5505)
    {v : Ω} (hv : seed E = src E v) (hn : finrank (FieldOf Ω) E < p7000)
    (h0 : Transcendental BaseField (y 0))
    (hk : Admissible keep s) (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178315 (131071 + k) s < 129*p7000)
    (hy : ∀ i, y i = 0 ∨ Finsupp.single i 1 ∈ Quartz71.Census.Slice s)
    (hW : Good W) (hw : ∀ m ∈ Quartz71.Census.Slice s, value y m ∈ W.map g.toLinearMap)
    (hspan : ∀ p, aeval (R:=FieldOf Ω) y p ∈ space (FieldOf Ω) y (Quartz71.Census.Slice s)) :
    (10000 : ℚ) * Γ.card ≤ (Kcost1 178315 (131071 + k) s : ℚ) * mixed J [W] := by
  rcases c.alternative hv hn h0 (zero_mem_Support4Cap3 ..) (Support4Cap3_finite ..) hy hW hw hspan
    with hl|hr
  · have hmin : (89000:ℚ) ≤ Kcost1 178315 (131071 + k) s := by
      exact_mod_cast (le_max_left _ _ : 89000 ≤ Kcost1 178315 (131071 + k) s)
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
    Chord r g t B V F a w ∧ (∀ z ∈ t, 178315 ≤ (marks r (g z)).card) ∧ (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h
variable {g : Decoders} {w : K} {t : Finset K} {h : ℕ}
theorem Packet72.input (p : Packet72 g w t h) (hl : 1004 ≤ h) (hu : h ≤ 5505) :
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
    (hz : On G w J Γ) (p : Packet72 G w t h) (hl : 1004 ≤ h) (hh : h ≤ 5505) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178315 (131071 + h) s < 129*p7000)
    {W : System} (hW : Good W)
    (hw : ∀ m ∈ Quartz71.Census.Slice s, Physical.value (jet f (pick s)) m ∈ W.map f.toLinearMap)
    (hspan : ∀ q, aeval (R:=Generic 1) (jet f (pick s)) q ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    (10000 : ℚ)*Γ.card ≤ (Kcost1 178315 (131071 + h) s : ℚ)*mixed J [W] := by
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
    (hl : 1004 ≤ h) (hh : h ≤ 5505) (hΓ : Γ ⊆ t)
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
    (hz : On G w J Γ) (p : Packet72 G w t h) (hl : 1004 ≤ h) (hh : h ≤ 5505) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000) {s : Cap4} (hch : Chamber4 s) (hp : 1 ≤ s.1)
    (heps : 1000 * lamMode1 178315 (131071 + h) s < 129*p7000) {q : ℕ}
    (hD : s.1 ≤ q) (hW : 88024*s.2.2.2 ≤ 28896*q)
    (hspan : ∀ p, aeval (R:=Generic 1) (jet f (pick s)) p ∈
      space (Generic 1) (jet f (pick s)) (Quartz71.Census.Slice s)) :
    (10000 : ℚ)*Γ.card ≤ (Kcost1 178315 (131071 + h) s : ℚ)*(q*lineH J) :=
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
    (hz : On G w J Γ) (p : Packet72 G w t h) (hl : 1004 ≤ h) (hh : h ≤ 5505) (hΓ : Γ ⊆ t)
    (hn : lineN J < p7000)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ 1159) :
    (Γ.card : ℚ) ≤ (51531/5)*lineH J := by
  obtain ⟨he,hK⟩ := Quartz72.Curve.cost_rectangle
    ((Quartz72.Curve.lam_mono (T:=178315) (L0:=(1158,0,0,0))
      (show 131071 + h ≤ 136576 by omega)).trans (by decide))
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
  have hk : (Kcost1 178315 (131071 + h) (1158,0,0,0) : ℚ) ≤ 89000 := by exact_mod_cast hK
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
theorem Packet72.value_price (p : Packet72 G w t h) (hl : 1004 ≤ h) (hh : h ≤ 5505)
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
