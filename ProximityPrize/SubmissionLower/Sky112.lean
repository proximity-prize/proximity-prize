import ProximityPrize.SubmissionLower.Sky065
import ProximityPrize.SubmissionLower.Sky083
import ProximityPrize.SubmissionLower.Sky103
import ProximityPrize.SubmissionLower.Plane134
import ProximityPrize.SubmissionLower.Sky107
import ProximityPrize.SubmissionLower.Sky100

set_option Elab.async true

section
set_option autoImplicit false
set_option Elab.async true
/- QuartzRoundSet1 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
theorem cover_second {v : Profile} (hc : v.Condition) (hs : v.second) : Covered v false := by
  by_contra h
  have hb := base v hc
  have ht := second_row v hs
  have hx := Row.bounded hc
  rcases miss60 hc h with h60 | h60 | h60 | h60
  · rcases miss54 hc h with h54 | h54 | h54 | h54
    · rcases miss50 hc h with h50 | h50 | h50 | h50
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h7 172753587) (Row.mul hb.h8 9690183))) (Row.sum (Row.sum (Row.mul hb.h9 13947285) (Row.mul ht 78004966)) (Row.sum (Row.mul h60 353) (Row.mul h50 1426)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h5 41717181) (Row.mul hb.h7 92671025))) (Row.sum (Row.sum (Row.mul hb.h9 6643952) (Row.mul ht 42208827)) (Row.sum (Row.mul h54 758) (Row.mul h50 165174)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 200) (Row.mul hb.h4 200)) (Row.sum (Row.mul hb.h15 84) (Row.mul h50 1))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50) (Row.sum (Row.mul hb.h4 39) (Row.mul hb.h5 2))) (Row.sum (Row.mul hb.h6 18) (Row.sum (Row.mul ht 12) (Row.mul h50 1)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h5 463872) (Row.mul hb.h9 523711))) (Row.sum (Row.mul ht 202577) (Row.sum (Row.mul h60 9) (Row.mul h54 103094)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h4 5665) (Row.sum (Row.mul hb.h5 255824) (Row.mul hb.h7 500000))) (Row.sum (Row.mul ht 228275) (Row.sum (Row.mul h60 4) (Row.mul h54 243)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 8) (Row.sum (Row.mul hb.h4 20) (Row.mul hb.h5 8))) (Row.sum (Row.mul hb.h6 10) (Row.sum (Row.mul ht 6) (Row.mul h54 1)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h5 432067) (Row.mul hb.h9 469807))) (Row.sum (Row.mul hb.h12 2006) (Row.sum (Row.mul ht 310385) (Row.mul h60 108017)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 954) (Row.sum (Row.mul hb.h5 1168) (Row.mul hb.h6 2023))) (Row.sum (Row.mul hb.h7 5000) (Row.sum (Row.mul ht 214) (Row.mul h60 1)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h4 14) (Row.mul hb.h5 4))) (Row.sum (Row.sum (Row.mul hb.h6 6) (Row.mul hb.h11 1)) (Row.sum (Row.mul ht 5) (Row.mul h60 1)))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
set_option autoImplicit false
set_option Elab.async true
/- QuartzRoundSet1 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
theorem cover_thirdBound {v : Profile} (hc : v.Condition) (hs : v.thirdBound) : Covered v true := by
  by_contra h
  have hb := base v hc
  have ht := thirdBound_row v hs
  have hx := Row.bounded hc
  rcases miss52 hc h with h52 | h52 | h52 | h52
  · rcases miss48 hc h with h48 | h48 | h48 | h48
    · rcases miss53 hc h with h53 | h53 | h53 | h53
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h5 8232349) (Row.mul hb.h9 103522359))) (Row.sum (Row.mul ht 85910565) (Row.sum (Row.mul h48 1398) (Row.mul h53 1019)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 715992) (Row.mul hb.h9 10067787))) (Row.sum (Row.mul ht 9728851) (Row.sum (Row.mul h48 239) (Row.mul h53 357996)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 409) (Row.sum (Row.mul hb.h7 786570) (Row.mul hb.h8 665692))) (Row.sum (Row.mul ht 1000000) (Row.sum (Row.mul h52 20) (Row.mul h53 1)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h4 10)) (Row.sum (Row.mul ht 6) (Row.mul h53 1))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000) (Row.mul hb.h9 174419)) (Row.sum (Row.mul hb.h12 969) (Row.sum (Row.mul ht 302326) (Row.mul h48 52326)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h4 367021) (Row.sum (Row.mul hb.h5 131) (Row.mul hb.h8 36228))) (Row.sum (Row.mul ht 500000) (Row.sum (Row.mul h52 7) (Row.mul h48 1)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h4 2) (Row.mul hb.h8 2))) (Row.sum (Row.mul hb.h10 2) (Row.sum (Row.mul ht 3) (Row.mul h48 1)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000) (Row.mul hb.h9 178642)) (Row.sum (Row.mul hb.h12 943) (Row.sum (Row.mul ht 285433) (Row.mul h52 31004)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h4 666341) (Row.sum (Row.mul hb.h5 163) (Row.mul hb.h6 1333171))) (Row.sum (Row.mul hb.h7 2000000) (Row.sum (Row.mul ht 666504) (Row.mul h52 1)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 4) (Row.mul hb.h3 6)) (Row.sum (Row.mul hb.h4 10) (Row.sum (Row.mul ht 2) (Row.mul h52 1)))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
/- QuartzQuartic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
    (ha : degreeOf 2 H ≤ 400000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 340000*(p*b+(degreeOf 2 H+100)) :=
  h.quartic_of_adjusted hΓ hn hx hv ha hw hb hc Pressure.Axis.Shared.Fixed.approved
theorem Input.quartic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 30000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 340000*(p*b+30100) :=
  (h.wide_quartic hΓ hn hx hv (ha.trans (by decide)) hw hb hc).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
end Quartz71
end
end

/- AtlasQuillFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz71 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
variable {r : I → K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
theorem four : DivisorBox.Four := by
  intro r g Γ Δ B₁ V₁ J a s G q pp hs hn hx hv ha hb hc
  obtain ⟨h,hh,pk⟩ := pp
  by_cases hl : degreeOf 1 G = 0
  · exact (scalar q hs hn ((Quartz71.degree0_jetDegree G).trans hx) hl ha hb hc).trans (by decide)
  obtain ⟨H,⟨W,rfl⟩,hi,hv'⟩ := capture (show degreeOf 1 G = 1 by omega)
  have hw := right_ne_zero_of_mul hn
  have he : jetDegree (H*W) = jetDegree H + jetDegree W :=
    weightedTotalDegree_mul _ H W hi.ne_zero hw
  rw [he] at hx
  rw [degreeOf_mul_eq hi.ne_zero hw] at hv ha hb
  let A := Δ.filter (fun z => eval (Quartz71.point g z) W = 0)
  let U := Δ.filter (fun z => ¬ eval (Quartz71.point g z) W = 0)
  have hA : A.card ≤ 296000000000 :=
    scalar q ((filter_subset ..).trans hs) hw ((Quartz71.degree0_jetDegree W).trans (by omega))
      (by omega) (by omega) (by omega) (fun _ hz => (mem_filter.mp hz).2)
  have hc' : Counts g U H := by
    intro z hz
    have hh := hc z (mem_filter.mp hz).1
    rw [map_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right (mem_filter.mp hz).2
  have hU : U.card ≤ 3622220000000000 := by
    have hsub : U ⊆ Γ := (filter_subset ..).trans hs
    by_cases hg : degreeOf 3 H = 0
    · exact (active q pk hh hsub ((Quartz71.degree0_jetDegree H).trans (by omega))
        hv' (by omega) hg hc').trans (by decide)
    exact (q.quartic hsub hi (by omega) hv' (by omega) (Nat.pos_of_ne_zero hg)
      (b:=5) (by omega) hc').trans (by decide)
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  omega
theorem slender : DivisorBox.Slender := DivisorBox.slender four
end Iris71.Geo.Quill
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasRadValue71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
theorem samples (pk : Packet g w Γ h) (lo : 931 ≤ h) (hi : h ≤ 5349)
    (hs : Δ ⊆ Γ) : PointPrice (pair g w) Δ (weight h) := by
  intro f hf hl
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact simple_bound pk lo hi ((filter_subset _ _).trans hs) hf.ne_zero hl
    (fun z hz => (ord_pos hf.ne_zero).mp (mem_filter.mp hz).2)
theorem radial_value : ValuePrice := by
  intro g w t Γ h d e m f pk lo hi hs hp hl hf ha hd hv
  refine repeat_bound (pair_injective g w).injOn (samples pk lo hi hs)
    (weight_nn h) hp hl ?_ hf ha hd hv
  rw [radius_eq,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
end Iris71.Geo.Radial
end
end

/- QuartzQuarticReady -/
section
namespace Quartz71
theorem quarticPrice : Iris71.Geo.Slope.QuarticPrice := by
  intro r g t B V F a w Γ H b h hΓ hn hx hv ha hw hb _ hc
  exact h.wide_quartic hΓ hn hx.le hv ha hw hb hc
end Quartz71
end

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
open Koala7014.IsolatedJet22J (Kcost1 lamMode1 n7014)
open Quartz71.Curve (Model Family selectedJet value)
open Koala7014.IsolatedJet22J (Kcost134)

theorem weight134_nn (h : ℕ) : 0 ≤ weight134 h := by unfold weight134; positivity
theorem narrow134 (hl : weight134 h*d < 3/4) : weight h*d < 1 := by
  have hq : weight h*d = (134/129:ℚ)*(weight134 h*d) := by
    unfold weight weight134
    norm_num [p7000]
    ring
  linarith only [hq,hl]
theorem val_price134 (hl : weight134 h*d < 3/4) :
    (Kcost134 178402 (131071+h) (d,0,0,0):ℚ) ≤ 10000*cost (max knee134 (weight134 h*d)) := by
  have hx : 1000 * lamMode1 178402 (131071+h) (d,0,0,0) < 134 * p7000 :=
    (eps (narrow134 hl)).trans (by decide)
  have hu : max knee134 (weight134 h*d) < 1 := max_lt (by norm_num [knee134]) (by linarith)
  unfold Kcost134
  dsimp only
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · have hc : 10 ≤ cost knee134 := by norm_num [cost,knee134]
    have hm := hc.trans (cost_mono (le_max_left ..) hu)
    push_cast
    linarith only [hm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost_mono (le_max_right ..) hu) (by norm_num : (0:ℚ) ≤ 10000))
  refine ceil_price (Nat.sub_pos_of_lt hx) (Nat.sub_le _ _) (by linarith) ?_
  rw [Nat.cast_sub hx.le,lam_d,weight134]
  push_cast
  norm_num [p7000]
  ring
theorem num_bound134 (hl : weight134 h*d < 3/4)
    (h₀ : 10000 * Δ.card ≤ 10000*d + 10000*e + Kcost134 178402 (131071+h) (d,0,0,0)*d*e) :
    (Δ.card:ℚ) ≤ cost (max knee134 (weight134 h*d))*(e*(d:ℚ)) + (e+(d:ℚ)) := by
  have hn : 10000 * (Δ.card:ℚ) ≤ 10000*d + 10000*e +
      (Kcost134 178402 (131071+h) (d,0,0,0):ℚ)*d*e := by exact_mod_cast h₀
  have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (val_price134 hl)
    (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
  linarith only [hd,hn]
theorem simple_bound134 (pk : Packet g w Γ h) (lo : 931 ≤ h) (hi : h ≤ 5349)
    (hs : Δ ⊆ Γ) (hf : f ≠ 0) (hl : weight134 h*depth f < 3/4)
    (hv : ∀ z ∈ Δ, aeval (pair g w z) f = 0) :
    (Δ.card:ℚ) ≤ cost (max knee134 (weight134 h*depth f))*area f + (length f+depth f) := by
  rcases Nat.eq_zero_or_pos (degreeOf 1 f) with he|he
  · simpa [area,depth,he] using horizontal hf he hv
  obtain ⟨r,B,V,Q,a,q,hq⟩ := pk.input lo hi
  let M : Model := ⟨r,h,w⟩
  let G : Family M Γ := ⟨g,fun z hz =>
    { bad := ⟨marks r (g z),q.hits z hz⟩
      scalar_degree := by
        right
        have h₀ := q.degree z hz
        have h₁ := q.lower
        simp only [M]
        omega
      scalar_hits := fun i hi => (Finset.mem_filter.mp hi).2 },q.inj⟩
  obtain ⟨F,hn,h₁,h₂,hd,ha,hf⟩ := descend hf
  have hy (z : K) : ((algebraMap BaseField Ω) ∘ selectedJet value M G z ∘ vmap) = pair g w z := by
    funext i
    fin_cases i <;> rfl
  refine num_bound134 (d:=degreeOf 1 f) (e:=degreeOf 0 f) hl ?_
  have hp : 1000 * lamMode1 178402 (131071 + M.overhead.toNat) (degreeOf 1 f,0,0,0) < 129*p7000 := by
    simpa only [M,Int.toNat_natCast] using eps (d:=degreeOf 1 f) (narrow134 hl)
  have ht := Quartz71.Curve.value_plane134 M G (by simp [M]) (by simp [M]; omega) hs hn h₁ h₂ hd ha
    he (Nat.le_succ _) (below_p (narrow134 hl)) hp le_rfl (fun z hz => hf _ (by rw [hy];exact hv z hz))
  simpa only [M,Int.toNat_natCast] using ht
end Iris71.Geo.Radial
end


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
open Koala7014.IsolatedJet22J (Kcost1 lamMode1 n7014)
open Quartz71.Curve (Model Family selectedJet value)
open Koala7014.IsolatedJet22J (Kcost134)
def PointPrice134 (X₀ : K → Fin 2 → Ω) (Δ : Finset K) (μ : ℚ) :=
  ∀ f : W₂, Prime f → μ*depth f < 3/4 →
    ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then (1:ℚ) else 0) ≤
      cost (max knee134 (μ*depth f))*area f + (length f+depth f)
theorem prime_meter134 (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hrange : knee134 ≤ u ∧ u ≤ 1/2) (hc : PointPrice134 X₀ Δ μ) (hf : Prime f)
    (ha : 0 ≤ a) (hk : a ≤ b) (hd : μ*depth f*a ≤ u*b) :
    (∑ z ∈ Δ, meter c b (a*(ord (X₀ z) f:ℚ))) ≤ allowance c b a f := by
  have hL := add_nonneg (length_nn f) (depth_nn f)
  have hD := diagonal hi hf
  have hA := area_nn f
  rcases le_or_gt a (c*b) with hl|hl
  · refine (sum_le_sum (fun z (_ : z ∈ Δ) => h₀.light hb.le ha
      (Nat.cast_nonneg (α:=ℚ) (ord (X₀ z) f)) hl)).trans ?_
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left hD (sq_nonneg a)).trans ?_
    unfold allowance
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le) ha) hL]
  have hka : knee134*a ≤ u*b :=
    mul_le_mul hrange.1 hk ha h₀.lower
  have hbnd : max knee134 (μ*depth f)*a ≤ u*b := by
    rw [max_mul_of_nonneg _ _ ha]
    exact max_le hka hd
  obtain ⟨_,he⟩ := h₀.power hb hk hl hbnd
  have hsub : μ*depth f < 3/4 := by
    apply lt_of_mul_lt_mul_right _ ha
    have hb₀ := mul_le_mul_of_nonneg_right h₀.base hb.le
    have hb₁ := mul_le_mul_of_nonneg_right hrange.2 hb.le
    linarith only [hb₀,hb₁,hl,hd]
  have hp := hc _ hf hsub
  have h₁ (z : K) (_ : z ∈ Δ) := h₀.heavy hb hk hl (ord (X₀ z) f)
  refine (sum_le_sum h₁).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have hs : ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then a*(a-c*b) else 0) =
      a*(a-c*b) * ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then (1:ℚ) else 0) := by
    rw [mul_sum]
    simp
  rw [hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg ha (sub_nonneg.mpr hl.le)))
    (mul_le_mul_of_nonneg_left hD (mul_nonneg hb.le (sub_nonneg.mpr hk)))).trans ?_
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right he hA,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) hL]
theorem power_meter134 (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hrange : knee134 ≤ u ∧ u ≤ 1/2) (hc : PointPrice134 X₀ Δ μ) (hf : Prime f) (hm : 0 ≤ μ)
    (hd : μ*depth (f^k) ≤ u*b) : score X₀ Δ c b (f^k) ≤ bill c b (f^k) := by
  rw [← allowance_of_power hf.ne_zero]
  let a := min b (k:ℚ)
  have ha : 0 ≤ a := le_min hb.le (Nat.cast_nonneg _)
  have hk : a ≤ k := min_le_right _ _
  rw [(power_size hf.ne_zero k).2,← mul_assoc,mul_right_comm] at hd
  have he := (mul_le_mul_of_nonneg_left hk (mul_nonneg hm (depth_nn f))).trans hd
  refine le_trans ?_ (allowance_mono h₀ hb ha hk f)
  refine le_trans (le_of_eq ?_) (prime_meter134 hi h₀ hb hrange hc hf ha (min_le_left _ _) he)
  apply sum_congr rfl
  intro z _
  rw [ord_pow hf.ne_zero,Nat.cast_mul]
  exact reduce_power hb (Nat.cast_nonneg _) _ _
theorem score_bound134 (hi : Set.InjOn X₀ (Δ:Set K)) (h₀ : Band u c)
    (hb : 0 < b) (hrange : knee134 ≤ u ∧ u ≤ 1/2) (hc : PointPrice134 X₀ Δ μ) (hm : 0 ≤ μ)
    (hf : f ≠ 0) (hd : μ*depth f ≤ u*b) : score X₀ Δ c b f ≤ bill c b f := by
  induction f using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact (hf rfl).elim
  | h1 hx => exact score_unit h₀ hb.le hx
  | hpr i hp => exact power_meter134 hi h₀ hb hrange hc hp hm hd
  | @hcp x y hq hx hy =>
    have h₁ := left_ne_zero_of_mul hf
    have h₂ := right_ne_zero_of_mul hf
    rw [depth_mul h₁ h₂, mul_add] at hd
    exact score_product hi h₀ hb.le h₁ h₂ hq
      (hx h₁ (le_trans (le_add_of_nonneg_right (mul_nonneg hm (depth_nn y))) hd))
      (hy h₂ (le_trans (le_add_of_nonneg_left (mul_nonneg hm (depth_nn x))) hd))
theorem repeat_bound134 (hi : Set.InjOn X₀ (Δ:Set K)) (hc : PointPrice134 X₀ Δ μ)
    (hm : 0 ≤ μ) (hp : 0 < m) (hrange : knee134 ≤ u ∧ u ≤ 1/2) (hl : u < 1) (hu : μ*d ≤ u*m)
    (hf : f ≠ 0) (ha : degreeOf 0 f ≤ e) (hd : degreeOf 1 f ≤ d)
    (hq : ∀ z ∈ Δ, f ∈ thick (X₀ z) m) :
    (Δ.card:ℚ)*m^2 ≤ cost u*d*e + (e+(d:ℚ))*m := by
  have hb : (0:ℚ) < m := by exact_mod_cast hp
  obtain ⟨c,h₀⟩ := band (nonneg_of_mul_nonneg_left
    ((mul_nonneg hm (Nat.cast_nonneg _)).trans hu) hb) hl
  have hh : length f ≤ (e:ℚ) := Nat.cast_le.mpr ha
  have hv : depth f ≤ (d:ℚ) := Nat.cast_le.mpr hd
  have hz := score_bound134 hi h₀ hb hrange hc hm hf ((mul_le_mul_of_nonneg_left hv hm).trans hu)
  have he : score X₀ Δ c m f = Δ.card * ((1-c)*(m:ℚ)^2) := by
    unfold score
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro z hz
    simp only [meter,min_eq_left (Nat.cast_le (α:=ℚ) |>.mpr ((thick_ord hf).mp (hq z hz)))]
    ring
  rw [he] at hz
  have hr : area f ≤ (d:ℚ)*e := by
    rw [mul_comm]; exact mul_le_mul hh hv (depth_nn f) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₀.peak)
  unfold bill at hz
  linarith only [hz,hr,congrArg (fun t => t*(d:ℚ)*e) h₀.ratio,
    mul_le_mul_of_nonneg_left (add_le_add hh hv) (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le)]
theorem samples134 (pk : Packet g w Γ h) (lo : 931 ≤ h) (hi : h ≤ 5349)
    (hs : Δ ⊆ Γ) : PointPrice134 (pair g w) Δ (weight134 h) := by
  intro f hf hl
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact simple_bound134 pk lo hi ((filter_subset _ _).trans hs) hf.ne_zero hl
    (fun z hz => (ord_pos hf.ne_zero).mp (mem_filter.mp hz).2)

theorem radial_value134 (pk : Packet g w Γ h) (lo : 931 ≤ h) (hi : h ≤ 5349)
    (hs : Δ ⊆ Γ) (hp : 0 < m)
    (hr : weight134 h*d ≤ (1/2:ℚ)*m) (hf : f ≠ 0)
    (ha : degreeOf 0 f ≤ e) (hd : degreeOf 1 f ≤ d)
    (hv : ∀ z ∈ Δ, f ∈ thick ![point g w z 3,point g w z 0] m) :
    (Δ.card:ℚ)*m^2 ≤ cost (max knee134 (weight134 h*d/m))*d*e + (e+(d:ℚ))*m := by
  have hm : (0:ℚ) < m := by exact_mod_cast hp
  have hb := max_le (show knee134 ≤ (1/2:ℚ) by norm_num [knee134]) ((div_le_iff₀ hm).mpr hr)
  refine repeat_bound134 (pair_injective g w).injOn (samples134 pk lo hi hs)
    (weight134_nn h) hp ⟨le_max_left ..,hb⟩ (by linarith only [hb]) ?_ hf ha hd hv
  exact (div_le_iff₀ hm).mp (le_max_right ..)
end Iris71.Geo.Radial
end


namespace Iris71.Geo.Radial
theorem alternate : NarrowValue := by
  intro g w t Γ h d e m f pk lo hi hs hp hl hf ha hd hv
  exact radial_value134 pk lo hi hs hp hl hf ha hd hv
end Iris71.Geo.Radial
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisCue1080 -/
section
namespace Iris71.Geo.Radial
open Iris71.Certificate
def cue1080 (i : ℕ) : Cue :=
  ⟨
    Iris71.Certificate.entry 26 0x6cb8001b2e0006cb8001b2e0006cb8001b2e000000050cb881432e2050cb881432e2050cb88000000144a2935128a4d44a2935128a4d44a2930000000001b2e0006cb8001b2e0006cb8001b2e0006cb80000001432e2050cb881432e2050cb881432e200000005128a4d44a2935128a4d44a2935128a4c0000000006cb8001b2e0006cb8001b2e0006cb8001b2e0006cb80000001432e2050cb881432e2050cb881432e2050cb88000000144a2935128a4d44a2935128a4d44a2935128a4c0000000006cb8001b2e0006cb8001b2e0006cb8001b2e0006cb80000001432e2050cb881432e2050cb881432e2050cb88000000144a2935128a4d44a2935128a4d44a2935128a4c000000000f8c4003e31000f8c4003e31000f8c40000001946a88651aa21946a88651aa2000000195e76e6579db995e76e6579db8000000000f8c4003e31000f8c4003e31000f8c40000001946a88651aa21946a88651aa2000000195e76e6579db995e76e6579db995e76e0000000003e31000f8c4003e31000f8c4003e31000f8c40000001946a88651aa21946a88651aa21946a880000006579db995e76e6579db995e76e6579db8000000000f8c4003e31000f8c4003e31000f8c4003e310000000651aa21946a88651aa21946a88651aa21946a880000006579db995e76e6579db995e76e6579db995e76e0000000003e31000f8c4003e31000f8c4003e31000f8c40000001946a88651aa21946a88651aa21946a88651aa2000000195e76e6579db995e76e6579db995e76e6579db8000000000000000000000000000000000000000000000001e22c00788b001e22c00788b000000086f3cc21bcf3086f3cc21bcf30000000001e22c00788b001e22c00788b001e22c00000021bcf3086f3cc21bcf3086f3cc000000000788b001e22c00788b001e22c00000021bcf3086f3cc21bcf3086f3cc21bcf30000000001e22c00788b001e22c00788b001e22c00000021bcf3086f3cc21bcf3086f3cc21bcf3086f3cc00000021d5a3287568ca1d5a3287568ca1d5a3287568c8000000001e22c00788b001e22c00788b001e22c00000021bcf3086f3cc21bcf3086f3cc21bcf3086f3cc00000021d5a3287568ca1d5a3287568ca1d5a3287568c8000000001e22c00788b001e22c00788b001e22c00788b000000086f3cc21bcf3086f3cc21bcf3086f3cc21bcf3000000087568ca1d5a3287568ca1d5a3287568ca1d5a32000000000788b001e22c00788b001e22c00788b001e22c00000021bcf3086f3cc21bcf3086f3cc21bcf3086f3cc00000021d5a3287568ca1d5a3287568ca1d5a3287568c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed3f003b4fc00ed3f0000000caa62032a9880caa620000000000ed3f003b4fc00ed3f0000000caa62032a9880caa620000000000ed3f003b4fc00ed3f003b4fc00000032a9880caa62032a9880caa620000000000ed3f003b4fc00ed3f003b4fc00ed3f0000000caa62032a9880caa62032a9880caa620000000000ed3f003b4fc00ed3f003b4fc00ed3f0000000caa62032a9880caa62032a9880caa620000000000ed3f003b4fc00ed3f003b4fc00ed3f0000000caa62032a9880caa62032a9880caa620000000000ed3f003b4fc00ed3f003b4fc00ed3f0000000caa62032a9880caa62032a9880caa62000000032c3fb9cb0fee72c3fb9cb0fee72c3fb9000000000ed3f003b4fc00ed3f003b4fc00ed3f003b4fc00000032a9880caa62032a9880caa62032a9880caa62000000032c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee4000000003b4fc00ed3f003b4fc00ed3f003b4fc00ed3f003b4fc00000032a9880caa62032a9880caa62032a9880caa62032a9880000000cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee4000000003b4fc00ed3f003b4fc00ed3f003b4fc00ed3f003b4fc00ed3f003b4fc00ed3f003b4fc00000032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880000000cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee4000000003b4fc00ed3f003b4fc00ed3f003b4fc00ed3f003b4fc00ed3f003b4fc00ed3f003b4fc00ed3f003b4fc00000032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880caa62032a9880000000cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb9cb0fee72c3fb90000000024b5a0092d68000000656f47195bd1c0000000024b5a0092d68000000656f47195bd1c0000000024b5a0092d68000000656f47195bd1c0000000024b5a0092d68024b5a000000195bd1c656f47195bd1c0000000024b5a0092d68024b5a0092d68000000656f47195bd1c656f47195bd1c0000000024b5a0092d68024b5a0092d68000000656f47195bd1c656f47195bd1c0000000024b5a0092d68024b5a0092d68000000656f47195bd1c656f47195bd1c0000000024b5a0092d68024b5a0092d68024b5a000000195bd1c656f47195bd1c656f47195bd1c0000000024b5a0092d68024b5a0092d68024b5a000000195bd1c656f47195bd1c656f47195bd1c0000000024b5a0092d68024b5a0092d68024b5a0092d68024b5a0092d68024b5a000000195bd1c656f47195bd1c656f47195bd1c656f47195bd1c656f47195bd1c0000000024b5a0092d68024b5a0092d68024b5a0092d68024b5a0092d68024b5a0092d68024b5a0092d68024b5a0092d68024b5a000000195bd1c656f47195bd1c656f47195bd1c656f47195bd1c656f47195bd1c656f47195bd1c656f47195bd1c656f47195bd1c656f4700000000092d68024b5a0092d68024b5a0092d68024b5a0092d68024b5a0092d68024b5a0092d68024b5a0092d68024b5a000000195bd1c656f47195bd1c656f47195bd1c656f47195bd1c656f47195bd1c656f47195bd1c656f47195bd1c656f47195bd1c0000000024b5a0092d68024b5a0000000000000000000195bd1c656f47195bd1c0000000000000 i,
    Iris71.Certificate.entry 18 0x8f3c3517135807de641899ef060000023cf0b93c523a28c09ea690000023a00d05c51fb28ad1ea0800000230f0d6384fab21e00ff0380d880000080742dbd158b4a8dd80efc000007fd02e9515968a8b4810a80000068c420680bb0051af2319508e6849740000068c41f0c0bf645ac92c1d60daf000001a2c07c74305416c78b3a58379000000659823c30cd7454d2246c90d7e86808000005d641c2a0c6645e1c2db4e22c40000017980782c31d117b20bae5899e800000869c304d15470a17d735080000094c47789285f5c4370000024e61de24a17d710dc000007b8c2ae819cd4a2147caf00000085586277278e5dbd2000001ee3084cc6231278e5db30000001bf00839c2f4e16bcca7ce80944000006fc02747109c4a2657cc30000006f3423d412ce0a2647cf4800000665023430e6f45c9b2dbe216ac00000199407804299d16580b16384aa40000065c820450bd40599b2c6ca09ec0000014dd08d483b5517cc8bd588b4900000047941f910e4c05c442e156204b0000011e507504398b17284b96d88cc4000000000000000000000000000000008ec8b139446ca190d0000023b2123d0b1398643400000768c22ec16ba8ba068683000000768c853b2e81a1a0c000001b03140f0ba0686c30000006c0c1d4d1039cba0686c30000004c60279316948b05d7f7b4000004c6015d10adcc582b2c175fded000001201057442b7316638b0067f7b40000042f023f7171bcb596880fc0000042f012d209c3459d92ced21c2a0000010bc059fc2a85177b4b388874c0000003f501a0f0ad9452c32ed0a29c9000000fd40683c2a461466cb99b89b94000003f5019600a8a051ae2e7c227b0000000ebe04b48277e10a8cc1a08fdc0000003af8173309b6053cb302b23428000000ebe05ccc26f215050c0fd901700000000000000000000000000000000000000000000000000000000000000000000000004aa22ae0df643000004aa22ae0df6430000053742bfa5f6430000053742bfa5f643000001ffa15370b36f81318000007fe854dc2cc3a03b4000001b480ea34557f42f7a3f55000001b4809dd4557f42f7a3f55000001071079a44cc42e7b6384d000001071079a44cc42e942384d000001042094383a8d313ea413c000001042094383a8d313ea413c000000e0406dbc461131e324236000000e0406b9445bc30ff24236000000e44049d8252b4b3124236000000b3403f501b1311f18d2ed9724c000002cd00fd406b6444e63409261b7000000b7a03f501af611e60d07b98bf80000026140f910598c35311ace0d04d9db74000002a180ad90529835161af08d216a01280000026140ec70593034f11ae2cd29ca05600000026480c8a047a816ba0807035cb119dc6ca82951d4ff6a9fe80000026480b470433014c007fbc35cb11aec6d99385515646aa4600000024dc0b310439414ad07f9c359711b746d9e3877956d2ac2d80000025000aa903c4013170632822d30d5b048841c10ca67d3ab0567c3afa680000024d80a9e03c0812ef0627826290fb7c50081b6a0a9fd39c9562f9b8c780000024d80bab04168169707de0346e14cb071932a858e77658dc6e103000006ea58c8c400001ba9632310000075058e46400001dcb6391900000741a92e8000001d06a5760000002f562249254c3000002e6922f8e55ab0000019c30ff64adc696f9400000670c3fd92aaf6518d000001ee411d34ad3d9df78000002c744a362b61a79e0000000aee12548b171a2168000002bb8496f2bb128c1c000000c29063dc35353b3e68ccc000000c2404744354c3b9029126000000938048683a303d6e6cf44000000934048483cb53e026d790000000ceb0455014ee06c20384717ab8be656031ef45d000000ce60453414e506c20367517d9cc0c661b4ef45d0000009270332810b304908166106b1020980a5f447ed1746883d03134d0b6465f874d8f000000927027000da00491c14150625c1d8708d6c3a59149dc72732764cc8d2470fda18cd8da800000242c0b960368c0f9604f6c160c0866c346512f906c0d28c051e3f74f37a69e00000090b027980c5e038e411370583021c00a2a4350816164831f35005292674eefcf7f00000093902d8812d600000000000000093902d8812d6000000000 i,
    Iris71.Certificate.entry 25 0xd72e188df0b484f93674dd4d7534cbf3a1b440000001a029711be16909f26d381821ce86d20000000680a5c46dffa4265f84deba073a1b480000001462d410d1060fbbc9cdd18e6dda625dad16100000002900361d13351f7793a4e54136b458400000009ffd6874273c7db604936602dad1610000000258dd8136d030dbe2c0cf9e68d0764cd0e23fce5f1f80000002447920f151a0dbe2c0ed8501163b099cbe3f0000000473ca01e210c1b741b1da7cc22bd14b397c7e0000000664a904d64043bd8e230cf2730f4b431077a707b2960000000716d883905b033ca1237d2e84152c9e0f652c0000000e2db1071ebe86777d86f877a82822fc1eca580000002c16f8236e2a212d3ba6ebf239ad03c0000000b66d68cddba9375f91cd681e00000005b172c66cacc9b7b3ce6b40f00000002484e01cfc7c18579ba4cb38f68f06c000000081ac189eec452659c7b478360000000546f1025c65827ae52497f136d1e0d8000000120cb3077de587e87ec764f468aa9c2cdc40900000001ae81c1813e114a1fb19f8353371024000000081a890469b084adab467c222cdc40900000001da59c0c3d910eddc490383c1044ccd8297b200000003b4b38187b2219b7431bc6efa08999b052f6400000007066c83863283b66de40cf614101a3e0a5ec8000000083d5807cc4e883cadc79537e79a2cfb4d38c000000014b6f20b7dcb0dea6f0f2a6fcf3459f69a718000000022cae81a74361bce1a1e4d8b9e615fed34e3000000000000000000000000000000000000000000000290c2a2e4d1a74b647731aad00000001417d5171eb59d146c398d5680000000a9e1404134204f80fc92e850d9b89c00000001b9e8821872a495cec6cdc4e00000000c3d770daeb099eb10734ef46000000080ee60341c4c3f31b644e86fcd3bd18000000193e160c4227135a882073c5302fbea00000007043d02a09603362b026b51040e78a605f7d40000000ac52a061f64066a9804d553681ac3ac0befa80000000e16860f9099141d081e50942d1085c000000054a7d821922823e2ca283a103ca1285a210b80000000a94fb04313b8548fc467822a792545b4421700000000cef9c0ab0280b2c7e8c0a90ce16ae74f8a4f00000001f31c41257021658fd1815219c2d5ce9f149e00000003e638824a6442ca8ae30204e384f1bd3e293c00000007f20c0318a7835a8fc452d464e11cc9b482b00000000cfac8087ff1091c0a89bbf04d050fd369057000000019f59010fcfa12350213749c1a05c466d20ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000132df12132be3966d740000001327712127993966d740000000d88b8249d5036477780000000d84632491c336477780000000deac208e981113ce6d9940b000000006aad984736f489bed2cca05800000002f6de81a71da26b97940c621e01e2e80000000bdb7a069aac89abc6502d35d8078ba000000019f6cc165b941bc7642d579159de0f4000000067db305958c06f0300b5331b67783d00000001dd3200f637419d0ce21afe0d39dee40000000774c803d8100672e0486a3f54e77b9000000012a0d813d85c1c36d326ea3fcd5dcb800000004a83604f617070db4c9ba8ff35772e00000001b869c0c72160f721b136916cd5dcb80000000423af021bcd829e9b833c7b04767238e3b4e000000008475e04379b053d370678f608ece471c769c0000000108ebc086e2e0a792b0cf05f91d7a8238ed3800000001d5da80d4fbc109952114175128b2d95aaa7206ec060000000364fd00ca94c0c33660f36d5128b2d95aaa7206ec0600000001d5bb80d4edc1098401140591289fe15a944a06ec06000000010dc00098e5806beb2046da403292d025b28c195a66121c1d0d5fe08d4c500d3eeb2000000012df40092da8063b120414ec02bca4025b28c195a66121c1d0d5fe08d4c500d3eeb2000000012df40092188062f98040d9302bc68825a5b0195a66121a970d5ec08d4c500d3eeb20000000127898079e0c051ea8033e80023f1a01ae688114aae0b073508229c860e4504015ba2fb1be2f56168000000048ff801e0f00147aa00cfa0008fc6806a49f049894831a7b0208a7218391410056e8bec6f8bd585a000000010237807d5e8057c7e03665802d8088228998160e6a1045390c1c8a0802b745f637c5eac2d00000004d42b4b7473000000009a51a96e8e600000000f16602b51e000000001e233e56a3c000000002b4b20a347ce0000000567ce9468f9c00000007fcc40b61d917f442400000007fcc40b5ed217f4424000000073880054c828788684eee16e000000039c4002a5a043c35027770b7000000015455c17ee04219856378d5f80000000aa2ae0bf49410c8c39bc6afc00000005a74a04108187c1598cd898e00000002d3a50207eb43e00aa66c4c700000001556c4069ea80aea5e14540ba36ae340000000555b101a77802ba45c5146ae8dab8d00000000a410808902c0b3a7a1592b9a04a7c000000002901a0223e982ce7285645a08129f1000000005cb8c052ab4036f510258a181a7f6c1378ce0f58af11a7cf1a5f3f0000000016dec01486b00dbd440955b8069d1204de3383d5dcc469f3c697cfc000000004a82402a36e01b98d01019a009a2bc05f82403dbd10293ae0195fd01126a40b259608395a05621e83f55023df616000000005c93c02699801667b00ee60808c5e80575cc037e860245ab817cd900f621609b38606b0d5841cad02b10f41faa811efb0b0000000024e9a011f1a00ba89006939404035a02b9e9021e6801a1fb412e2ee0c25c00881ef0717de85523f85529820000000052098022486015d9a00c4850071e6804b06c03ae9702d42181ee3ac1540ae0e2cf80aa31c8717de85523f8552982000000003e6140304ba0328e0000000000000000000000f98500c12e80ca380000000000000 i,
    Iris71.Certificate.entry 32 0x23115b22204de5751f3180a31bfe62381b4f9f65197c31720000000024b7ae671af1b2af16fb8e901566f09e1ddf995b0000000024d8dc8222f104eb16ff2f3114c9dd0f1ddadfe1000000002788268820630af2209536891e4612dd1b98d4dd1bb2dd3f000000002aa913421d507a5118116167165aca52202fc8d6000000002b00a4211ca4129b18126ead165c9b6d201b2f14000000002eab78eb2bc89a121c688dee1a0437fb1f9694911d7c1fd51cc2bd7000000000319e1b2f30114a8e1e8fe5e619998f6718465c60209fcb330000000031fb537f2f72e0661e8991f7198b6e6421d99a8c208a25570000000027f88dc5242801b6204975d81bd33895211ca1d51e2663451d6668250000000038bbcfc62b9785af2095ba731b58272219d1147c219f369e0000000038bbb4a52c91f651207b0bda1b45f1ec1949a78e2170a1d6000000002225c3231828191c2229f2851d4295a61d243389000000001c0f14f7229044fd1d4295a61cb30621000000001be0e2f4229d35391d5719661cc445eb00000000270344ec25736e3a2357e3b91484163922f5a8c1000000001f73967924e87deb20e7fc8b2367763400000000275359b41faae65e23fe1d1820fe307c2367763f000000002cc2f90621f9745929074f0d1a83e2c31634200f244b6cdd000000002cc2f9062a69a1b41c1325c216475d69244cb50e000000002c9744ac20d40355272cc2e116492d2e25472f2a00000000335883452ed6a54a29c816d9276cc23c26cb5193246184c10000000033588345289d140a209782e427d6671226d539de25fc706b000000003365597a251139d31e7bfcf528ceb91926cd5c8d255cd0a3000000002f50d06326d6ba452ca0077a2925488d26faefc725a8d3d0000000003a2bb06f29862ea62d26e7c22a7b278228103c4126917a0d000000003b1099d02c1c2fe82cf4b1e92a5801da27ea9638267b7c46000000000000000000000000000000000000000000000000000000001fc7703d232009e21f7817a41f20f296000000001fc7703c212ae91c169ece871f20f29600000000255b9ba82413618325292e5b15697fd92229627c00000000255b9ba725d00004156ca5a82229627c000000002a6fba89273782c426159ca6258249c5000000002a6fba892a9f6f3127cb1ce2251c7c14258249c5000000002f32d5782f2374751ad99ead2b1625df2a868713000000002f32d5782378903f2bb500731b4850592b1625df2a86871300000000302a7b2c24cfdba72bb500731bdad8ce2b1625df2a9774160000000030fc6b5122f621632ee6d9682c9349882d1256a400000000370a4f1235663e8a33a64aa21bb08a3b2e736cd12d6b391700000000376ddef12b5c632a1fc9639d3128b1a32e5c3a8e2d6b593f0000000040339cff29ed3e9e225ae3fa1d2afd522e56c1c72dd6989b0000000040339cfe29ed3e9e22e9e6041d35c7b22ec288b72e1557fa000000004008c38b28c43d8a22ee99871d3bbe2d2ebf4cd32e3c43f1000000004b32e02d374d91422642f2152092c950300e62cc2e215584000000004b32e02d3080800c26537f901f53cf36304c56462ed8a1f2000000004b3246ae30a17b69264585821f4dc7e73051a5f62f9ff7b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028be1b19270656f02423b47f0000000028be1b19270656f12423b47f000000002b153e07296dfae727902e60000000002b153e08296dfae727902e60000000002d5650422cfb24902b614eeb2a423bb5000000002d5650422cfb24902b7942d92a5917dc000000003095f833306cf5ac1c99fd752d96b54d25d53c63000000003095f83323f174c91c9d88b42d96b54f25d53c63000000003930e720267d22c53365682330b5bc212b6e239a000000003930e7202681681a33656823321d61c12b6e239a00000000423f37383bcdff9b2146437231db00892ff5d12c00000000423f37383bcdff9b21496a3331db00892ff5d12c000000003baa172e2567bb3021d7e2403761fc8434be9cc2000000004d1e987e25fcd6a121dc19ec3673649c34be9cc2000000004dde029434982e7426e995e234d2ca4f34d628a3000000005b8cc34143d2fb7a283bc58924b5e18c3867320c39b7ef64000000005b8cc34143d2fb7a284489e524b6b69f38e5d5b839395c6d000000005b77fd28431ee02e283f44e824b7e73d38ebf3d139406dbf000000006168390d4a19b1e431037e8142c144ac3dda1adc3bc4066e39e01491000000006819c33351e4537f3448e9c0410935d03d809add3b30e2863ac631a900000000621cbc0549e92fe1311515db42ca4c363d5599533b5aa840394b2fde000000006f72a1895f00946f5da601bc52edc97b3d560aeb47791f804447445c40e846ff34fc827c3c96d3bf3b6984ac00000000701cfea86b539069664a6eca48048fc63bb7fb0447791f8043fe5e07404850be3c9fe47a3b53d0ad3afdcfce000000006fa331736bcaaef766684eda482ae2eb3b993d83472e830943da391a402c01953caf45243b58cf3d3b5d62d2000000007fc2542271fb1e9b6be3be8554d110a5490a36634b81601649a6f3c83c5d4f1541d21f533f62db013e1890793d23b52e3b8a659100000000810c3b9672d75b506cf8bb1654e4566a4918ac8145f01fcb468163ac438257d13a0f2c2f3debd0a93c676ced3b546b343a91287b0000000080ce2a1d70c11bad68fe52384b56a2904347bbd649742642419242e439f833453dd2c6903c6830b33b3d9c9f3a7d9900000000002c1de69e2852c76b000000002c1de69e2852c76b000000002e89d4c029adde13000000002de5e49229adde1300000000316670852bd1766f00000000316670852c7d17e7000000003928ce963351e68f2e4f683e000000003a0b40dc32895b352e3d1f740000000040ccd4963a8a0df733c566e13266d3fb0000000040ccd4963a8a0df63474f4e231841dcd0000000043ada73f3cf2590d37a849c333a70ada000000002da28f383cf2590d379057b8337c6aa300000000494a05a23e28ed0039e689f036470a6500000000494a05a23fd7d9343a85ba7b35f5a1d3000000005842913245aa48a22c880a013bd91e143b263e8e00000000586b95524183f4852c88736c3b7c373d3abcfedc00000000636609153c9192242e8a33dd3f48a7d93dfa015100000000639a319f3c966fbd2e8898793e9ee96a3d2e460200000000677b9ca45f468b995572e7594b5904ad4c76331547dca08943111f7e42fc53793e1ddce70000000067aa29fc5f6fdffa559a35174b5904ad4bddd42b4741e9b04224be7341d4259f3e1ddce7000000007728d6ec6e5868416d39d57a69181931622297055a1769e451cfe6874ba08c9a4afdcdae48badd2945e4663d4330cf2e41d345d9408f7ba5401369b5000000007765f0b37591b470692cebd86a6bf788657412485e9d3308566b5f3445d41f5f4cb633c748da498446716c3143194faa41b2c057404907fe3ee2a6123e43bd71000000008696c2c07f07ee37796ec2b071fa8794710f47195c3da1ce4c8a93a444f180944a2540d2474a96f73b8d2554416e8e59406aea6c3efe25f30000000086d9d7ac812bfbef7c1ca92775ea5e206e94017e676ce5825428cd1147ff21934405ee0d46eeb93e3cb18f314015d19d3ebe86c73d987d453c06925e000000009aaf3ed590f98093508c8d4b0000000000000000000000009af5babe9140b862508c8d4b0000000000000000 i,
    Iris71.Certificate.entry 34 0x1b1eaf48058dcf9ef0c4135f141edf928203f01b6840884243a0000000006b6527f61a584e4bc413866e3076ba37700756c6ba0000000006b09573a14a7a28fc4145160a07a1e25a80757de400000000007fbb5ffc1761fa49031b3532e0794b6e00107f3f2e0214e5b20000000001d87ac0a076d700e81080d4cf01e25640701cebb6a4000000001e0a6a418799d652c1085730101e2cbc1d01cfd38ac000000001d95cb1f07998aeae205e1eb684a70f51b07b99374c1073a452022173e7c000000001ce06daa48f3803441e384cd10420ec22807681c8980791b46000000000074d3c7d4244ba6ec4791d13da10912255815b67dbb01e59d59c0000000032612fe389280bc1a1a5baa3f04a570ab607dda95ec1128b93a02389a720000000002078fc6d4a664eb431e32371084211703c0772739e807d4360400000000081e42da328c4d4b0c7947a86d10932ec081e66b6f201f7a142c0000000021eef07a074db68cd0b44ca9e0163b800f01e1f059c0000000027781f6a4397a9a5a058ee003c07a39e140000000009f0c91420e5e74a6c1634646901e7d468800000000241a75ec45e9348ef0edf675dc20b8f22001ad192300000000031e0c201c45f6625905438ac74069ff7770000000007bf9f5142a87909ac47bd72fb0541dd7a8069ff7750000000008021a2eb322a6b1f84f743a95100ad8310204979f901b737498000000002afa09fa86521c12315cc9b84c2af6d35301b72891c0000000023ce02c88aff37db2118b586e02b004cc101ac356b4000000002231768ccb4e8b46414c4f99b8283d48d80517a17900749fd2900000000088c5da3333d526568799992340ba1e5e741459940001bfc139c00000000240a8e5d4c4611eb61c087d90826fb010c0518c0418071b69730000000010a271e8e2a72ef0ac4665f5260a54677d015b22e1301e293ae0000000002b647b6d8d839a64d149a35730281409430548c5fc4075f0985000000000cbab94812c54642f852d50f6a0a0f617cc153b337f01d8c2ce8000000000000000000000000000000000000000000000000000000000002702594583eebc1a2037632e240717ab460000000009f618fde10a118f7c25d50cf601c5ead18000000002059cc468ae40f746115e4e5081f83cee501b79da780000000031bedeafc51055aaa07e2608d406de769e000000000c6d4c60e17f89ce441a06411601aacedc00000000025c08b4f8ba080d43147948ac028210a7e01aacedc0000000002b8abba50b38ad080183b1fa1c127a668701933d9f400000000272946f4512a7b07f1705d04e05f7c6d28049e99a1c064cf67d000000000c82b3abb38e3ff2585c30426a176fc5b1c127f5de50192a4924000000004b48ba79cbc00bd160dbe87e14132619300197dbc68000000002ccca0630e8a012c61c16b42e45a9d1eca049a1a81806537e38000000000b1fc31394716047f0977378de0a363f3501275a9140194de7b8000000003facd09b0e6584c55214842838481389f504f66935006bcca84000000000d33e2705431ec5168831c85b211fea21d813adca5801ad002f80000000034ee7b47113fe25a620c9c5bd447fb9ffb04ecca00006ae98be000000000b44a41cd4c33dfd98c83c1221169d29c401baccf1401cf0d27800000000372eb54ccfbf3401a24ccc8fb4535d9a2f05292efe40721119c000000000dcbc67163ede8ee18937f25fd14deaf89414a602e401c11cb64000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083ebaba909ed00e740c59b4940000000008418703209f0570780c59b494000000000b13e247108804e0c80bfbf89f000000000b176f2250882fd7480bfbf89f000000000a428d7af204951f20228fe39c02fc3ca8c000000002ad4f6680814b814408a1f33e00beacaeb000000000b44ed6f1288d3d1085b5022e00462b1a14070fd3f4000000000b44ed6f135f377c885b5e01670463dda38070fd3f400000000119887ad93bbc13bd448ea9a9305e12d20c069f489500000000119887ad93bc42f68848fc0d0e05b9fe938069f4895000000000d6f23b7a38f16280876c7fcb307bd36e2c0678deb7000000000d6f23b7a38fd3f43876d5c27f07becc5940678deb70000000017915621645264a4d46af4a3ea060e0135806625afa0000000012cbe5a304424400186ae80a3106279109006625afa000000000c9c7dedf4f973c87cab23fc690cb46df0c065f9de600000000121dae7e95d0f65cf0f4614f591afa6de7c19f02b11019784c2c000000004876b9fa5743d973c3d0ba6da06be7651c066e1db1c066baa840000000012216c2a35df6c8ca0f46a80de1afc3f63c19b8dcef019ab9acc000000004d39248e9b422e3093fdc7a5185c4191e00b78fe56c143ba5ee01bd9e9400000000027493531da346038751a69c4546b0fc9b50b8789cc014673f7a01b7096e4000000004cbc3ca11b53e76763fca9d92c5c3c85e00b8f51534145c18d301c1fc2e80000000076d92fb1de59391d957207c2e52851d8cf43cc9d9249f06d3371ec6fd1005a19815012624a28c20937b1a042888aa800000000699736b81c41074885700741016cb6be0d5024799689f06d3371ee4175cc5addeaa2102fcee4c212d4670042f2b354000000006a01ad421c499e97a578a65b5d6e9eb983504f291489fd120b51ef299bcc5b08aef7102d9a0bc212adaa0042945548000000005f8e996560344953664d0fc7818c59ca3951cd51994d43bf90a2a3208c089da228b118c4069c044c6603a0d3bc158c240bf4ed04a54b484000000005fd0c905a06b020e463e49955d8c088a2851beed8a4e5fd5ae52941cb3747efa4dd81bac78628463195110d8e3b72c2500081f04b7574f0000000006c89f0d61f9f560186077b998da4a6eaf8457dbbd8ca969a15a24a9040a06edc3b2111929771c3638550e09431865812e374df0000000007968eca206f88e690000000001e6468dcc1be239a400000000093ade8440724ee8f400000000257594f581c93ba3d000000000c267dc7a073a530240000000030a8350441c7e965e000000000e4e9b1341646ba468175d13af000000000e18b730516a1b49b81765eda1000000000e24d284e2a26755fc42c150ed0451ed4a80000000038934a138a8c1e47f107e7aef01193b11900000000127c3c03a24056bea837d751f00489352bc000000006abbebfd89032f7ed0dfe77760123346fa0000000010341574d341dc39983a36685f04ace5b940000000040d055d34cbc8ec4a0e69b9c6812cec43f000000000e88156a573cc9db88d4ec44c60ac5069840c7d4243000000000e81f93887a4bb9de0d5034fdd0ad4e18980c922fd9000000001b231a016653511d18c66d806409aa9d2980d27541c000000001b17bcb5965343051cc68038e009c216fd80d4d7638000000002e46a671b6ff72f18173d82b7e4c2f4e9d4d50d6436264cb04cc674f1c1a0b3c984901012f9e1000000002ed408220708faef09733de23e4c97cf7ccd6e5c31f26966c61c689c13650b69031dc1012f9e100000000328d6f4b7bf9ca44c64fc04cb3835fc4729d37fc0c065fa05c85583d5a0e4522fc020e26001b82b056d2e88924d9f7180eeed7c4ad8ec5f0cf15292c1aa21c4000000000289c4f5a4c59c933e2f2b2dffc8c569f379f20f6bfd6aa03fb5d69cf50e6542b311e8ec7b36e22fe4abd1c9c7cf4211d9b731f4622748f3131ac23a034f9b80c06d3ca8a400000000b62eaa60b171f8e4f9eba7643e54d54e557b2d5972db51b5c17532fedd78eceb151a266753e687ba8151b19d83b91c391a943909a56a5c013ab2b9b0000000028e972e52cbd63a81297eab2839ad557752370663c472706ccc55fadba1241cd72a90cac20d38237f74d187a0e080e1363c98d43b3d79410a07feadc1483511c000000002f4b423aa81dd6e925aa50a9d800000000000000000000000002f36f5ad481a1909edaa50a9d800000000000000000 i,
    Iris71.Certificate.entry 39 0x71d5c3c2bef6307cb901fd09d153a46825468f3905a1ae85f343604211400000000036793136da9235db08f553bb9f904ad67fdc373424bf0ec420000000000d929457439c8e9070ecd4e24e2d76baa5d3d63f095795b1cc00000000032c1fc15347acbc44b50f42f9fb2fe0bb6fe85d4777d6ad648e7086215e0000000001797669c58c37ed67e8fa2a5c0a97f5cb27ef821ee172a86000000000005da513874113fef6ecee8a7c3b6d25725f807637bd12f24ee00000000015a3c447552e05114d5d8b115772f92e43bb5d75f6fd17bc7c32010c59b89740704d000000000014664f88e42a1117d16a81c16218cb32e842950a855cf9d5d3cf91008dc0000000000a20ce3d87154c2ce26cc0ed754b9799c43d5bc4eb791ff02de8fd5015800000000006472729458dd1f90efc5eca15628546e9dc357a783c4943a706e0b5be9a1a78b6d8e800000000047b0241820b8db5db745e857e61e74817c0737a983c81c542ecfeb4943800000000023d8229ccf5a7a5fd888f4ead17f2a422a3d53c4d9eca5fdf771c935eb80000000001d3090216b510ad2f83774b49e39ed0e74e87e7a1f00804ed80000000008cb5315898e6d64569da1ce9d0fcf44ddad6ca500000000011b23cf42c9cd07f968f4370646514896d15db5800000000019b3bdd66fb574117f9e70fcf69d5379f108e429c8af2db0200000000007e444241fed8d1625929e3cda35f2b866c494400000000000cc0cf73f89f5ca3a1be378553efcf78a5e964b8e19b10dbb40000000002d0d903aba75535dcc0ac3ed8785e651c817f3757bb37c29e6e28ba47180000000001686c81d54af728b9b838ca1e5e0ab5dd021f6c5b8940d25c80000000005a70063e56f272ec3b41999ad320bd76d5a9f866b616eb62800000000013bc9f93d52b21207435604511b6cecb8f06e4319d738abb836f46a20ff00000000009de4fc9ea98bb17c4173d07cf262b64c4efb84ace87495825a5dd1bb3880000000004edf758956d7eda7049a08476a592b13c7f11f56757acee7ed64bff7eb40000000002ab5e17c4b673fd2562eb4bde94dad86c94e170b37200a4376a572de62a000000000117e3f44f3b06bd10f32595b557324bd7f0907e990e63adfb33f89d553d000000000089e6ebf4456d8a17036acdda5fa405f0b000ac4c9283d2d49a0a846ace000000000000000000000000000000000000000000000000000000000000000000001f41db7174b8d42eb3397e3313c27eff0587c8940000000003e83b6e774780afedb0358d8c44001fe0b0f91280000000006b294f392edd984a2049aed134267dac5cc0bbc74b6725d640000000001aca53ce4234f6e8c9c1b57290f732e96ce4bac80000000002f6c00816a664bd48960d269303281aafe9465400000000005ed801009ebce430197d93814b326b5ebc280ac6abfa519500000000001568009eba2add7456dd92b1d149a8baf0600cd17a9cc529d800000000055a0027e22e13342420170c727b8bc83f580dd35d78300668bd4e6294ec00000000029fbe526826cae02f61eb86393dc4e36bbda2a32ebc17f8bd5e8315384800000000014a73763ca391529caf956258fe608b4ef93ea51660a2a392000000000049d22c9db29806981c9539fed8be9c73deb7fb156f396e70ab1b419b57400000000024a8f3c99f5ce6c107a6fa0043f9294954867a32b8ebaf15258d9d0562e0000000001006b801312ff99aa82b741619a7d10f445713355c9d72b62ac08e5ff7400000000008035c009b97fccd54c2b9283d67bd8772a923b0accbefec295e79998dc000000000040408aa3c6c52288ccf9c907376c643ac3b4fbc566bb8e5d8aeaed68a680000000001bdc7bb322497b54a970d17aa9be09e881df87aaa138b048857887cb35e0000000000dee3dd98aa9b422a63068920cb6fafd7bfc31f14efc4a5b72b1f5d520800000000006f72ba238d4cc7007e0b45b4b1caa7ed530c0f2a76c66cfcd538c07196000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000314fbf4f9366c738fff4dd38b37ddc000000000314fbf503166c738dd3add38b37ddc0000000002ebd09856c610de50abacae077a1a00000000002ebd0980d4610de50a9ecae077a1a00000000002c80bb443759aeeda3eeb9b9436cc97ce7ffad60000000000590176891ab35ddb4db572adee7152f845496f80000000000a6897f99d54e22d10174516c9a59c5888854792d3bf98a05400000000029a25fe6756f2ffddfdd143ab873b56222145ebb4efe6281500000000008e44144d61a0972dd5d276fafe39c531069029cb9848f05200000000002391051358681abd9caa9dbebf90d9434552f44ae6123c14800000000007cb858cc3110d553e2c3bd681ad7051391cb3a8a8a13ae2f80000000001f2e16330c443554f114ef4471ef2d44e472cba2a284eb8be000000000088b2202a91ac206ae503ae121c62349611fc3e699d953a8900000000001b3d3e33406976383414eb6892ae692a5ff7fca267654ea2400000000006c04a62f9d348bd4a18b387f61fa74cd04691ee9997172ddc0000000001753bbf0153d13fd123cc7a341aaedb3ddf4963a40c1c7dd44680e15ec40000000000ba9ddf80a9e89fe891e63bccd4cc4d9ea41edb51df38bffd238bedfee600000000005d623e1158f692c959631e4a866f66cf1c14db68eeae5afb11c3d700c600000000002c15a52d8c70eb6cbc9d4a457a87f9ef87c3022423bf4ad56887e7b9ce519460f3c38000000000297968c336673b1b8d3d364f9a1b61fb0d49a3642902c6a1689a5846a5d151b13c5b80000000002bcb4f8bd8712d8fa82549d35cfa11ef4ca54c642b8f093ae89514116991c09c586d000000000026f17f388c5a3583161cb6cc8ab4f998430a2a442b884ab52749c4121bcf2dfd8b7d9fbef8e0684c95d7bad686e05015311266beb8d000000000026bab2544a50a5b540aca898a30ba1cf4d4da00444b3954ac749c4121bcf3c61b5a320045e899b43675c6ef4895f0746d5141dee5f3000000000026e1d07cc450536b2760a86b676031ce724b93c4469e16c4a7508e43d00f438e7e75a010c651094358762c7e8954f8b071129785a098000000000224c1490224c4823e1f0a0846123f1900a467c93930c0c1526f0a4cf3c4e310b704721d415ecd73eb739a4b281a80f0b2d0806b2b01a1743d2b404478b8bc46000000000087e863afd12f01bc53027c2d60a0863ee063b84e49aab8809db860c3203b040514f27aa8e5ea29186919dd0a115b1e2fa439e4ae8e8895dd00459160e2cda900000000002209678c0e4d0cf28b88a498dbcbb1bd0a864353d83a25f2471ce62d93cfbb409b26a31a9727894242d240ce873b17cc1513179aed8a2cd0828310000000000b6be38d20d8e6c2f9b080000000005b5f1c722cc73617cd840000000002b65a5aa44607f2c138c00000000015fd639e64303f9609c60000000000a3e3cde4a56fe101ccc000000000051f1e6f4feb54657b46c0000000002395e594cc4efc4fdf9cae6958f878000000000230f6e12d8502ab8c442aeabb7f0b00000000001fcacbc038458bb72b469ca454faad417ed3b4a80000000003f959780708b176e56493553f2c7ea8e145713800000000007a63863df90c5f163202483b9efc74e7e9c3272000000000161c99c51d218be2c4134925e638469d7ab0f6200000000001c822d9f1141f2796c108c93d795292b4bb015a000000000039045b3e2280d78140091642c881425a004f99800000000006077796bd4ee965fd562d46e0ad86442a4bf3f889bb0c75540000000001813b529663ef91b8e94b519e695c9121bb290ca2a8a3b5d10000000000568c65c5e10dd50a7a6ab65504c2440eb8ff684843c477c8c0000000001598b3c8414370891d30ad9b063f3d0616a7cc0216f3184d6000000000053677fa750b3f1e5e8b98d5c455f4379fbdf3b66dcbe0c55ce8192ff319ed7eda0a83dc0c3327283f97faf0800000000014d1414f1d2ceaa94e70632dc38dbcde7ef7e599ba44d64e83a7648839a7ce458420cfad61ad3b20fe5febc200000000004932cc88bc9d367fd1e93d6774e1e291ce9df8a5791d4f01cbd5d76bde19d4962d3a3770ad68f66fb86d15f0e5a15b7e31dbccce61f3d962adb0e7d6c850350ff2ac982d201b94ea600000000000490ff486cc943caa0e4148ab4c2b328a3ccb73054f0000934b5182c74a98950c69c13b85e583266d79cf1b1ce5491a70e9d87f298983da935ccae7da333d535002072f33a0a3e9e85641d99f2690000000000082a972298913d8b519523f6105c784c4881987899b72b2f7972af47fb236d8d931aa78665ade68e1b76ba341d37faa47c4475f8ba4a7e1679ba88ffaa10ba920976d3e5e00000000004136403d5087c926974119e5aee4b24f544a4604e740e6620a6e4d7592192dd66ef739ed8cd86e79d711f95ceacccc7dd21ab1f7b8c40350c1cc882d17e56c509e6777c521feaa9f280000000000394f1ae08879d8da6bd9a31f04b16000000000000000000000000000000e4d9dcc8a1e6825a00668c7c12c580000000000000000000 i,
    Iris71.Certificate.entry 33 0x240ae1cb10a2219808099dfac39dd9e0c1c3ef7388d34346e0000000004b65ceab1be070e30bf16b150592a7f923da5944d0000000012ea1b1808fa9a3ba2fccfd2815ac08d68f67050b800000000510bfcc52159828290c5f57a07ce743de391144331ca2d3be800000000aea5f9d03c85c0d918fae7770ba0587208498064a000000002c0152a30ecabdef063efdb582e850c2721114e66800000000bebb19d45993be281d599d998d78b0ee4823036903cdd88da1db45464000000000ca8d277c622b041e1f8407e38d42fdef464c12cd2432d18c20000000019805d3f8c1dac6ae3efb56e81a77c1631168e5220860331800000000028f6c73d1291554bc84ff38903986c40c2213f7868f8cfb01c7963b6d00000000039c4e40b964c531448631bdf8388f19821abde42e114b91e8400000000738991b82d93ce8d10b8d04dc70d4e858346b05852268596e0000000008c7922063223988d23227c8f8f1a73de878596684000000001cff9ba611c4a00ac78d39ef43b490b68000000000e6890e608e58f9d43c9312091db5df25800000000a0029c324cdebbff2451b53e8ab2c7f4c8fbc4700000000002068e2ec12f1f37b0877c503648c2b03d000000001428818ac8281e4d849f1368c21f5624c1230ac134000000005b89e8eb22f1c80a1503364b86dc7a3a02e335e9f25463991800000000b713d1d656d3b7281d03b2ba0b968c1d8951e0c42000000002d9920bb10e5818a4a0a9282c2e5dd82f2642f460800000000d17ade9c5fb41f4b2ac7d0ff14354103c9f22056e4ab8cf73000000001a2f5bd38a66f6506431c742c28d4831113e9394cc9be3879800000000346b953f9306655a47dc010a6539b4f8c27ca8e2c932c555840000000060a916cf27d3f45c16d0f4eb4a891fafc4ff094df26a4f67d000000000ecd5dde4550b678f2e292a3895bdb786ca43a28424f1cea99000000001e0cd80a4b476ca2a5beda1a02b582df1947461d389de18da0000000000000000000000000000000000000000000000000000000000082f49c5c4833406a206d69d9900aea2c000000000417a4e2e22224f8e8bc2a633080575160000000002657748e9286fab4898935a242c9a6a932321ebde800000000995dd23a4d988f8d165062ab9190f5ef40000000056dff2572835137b938912d4c99f91ef2000000002b6ff92b95cfe9760a324bc684c302fd7267e47bc800000000c0d9f340604e235c1bc834f0160b72634ae1b5dde0000000030367cd01239420f8b2d8db98386f38b42c16e4c695c36bbbc00000000625d857a25cb2c77965b1b730732c38ca582dc98d2b97d1a1000000000c804db1647df15c82fea4e8996ca915c0b8522a2800000000381287d99b36cc5b0d2b2ae723940fa1e2f7694b11736d5c580000000070ec960a2c5d5745905f8e75cc8b661dc5ebea5812e6dcbca00000000102ddf24a55da2cd82353a45d8f0e96a2cbd6759245db2ab2700000000205bbe494abb459b047c684bd1e28074817e2f2d4cbc60ffe0000000004090fa6714e191be88f9febc23c5c0cc62fc2a79c179fa33c400000000953304a13855ecc0139fd29788625eb38622530e12f2445b88000000012a6609426309fc29275041f31024796ccc542cd625fb81b3500000000254c7c2f8c69838ae4e8475fa2042e3c498ab03320c28f990a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005379f7dd2803bbd0928f2c808000000005379f7dd2803bbd0928f2c80800000000582bf87e2a6d6c6d944706a1400000000582bf87e2a6d6c6d944706a14000000005cb168262dfd480b9631235d4ad095ae0000000002e58b41316fea405cb1e932a056b2899a0000000018cd41dd8c5c59d8a3b16af412e9946129368c48a0000000006335077624ebe6000ec774170ba65184c4da31228000000001d1d1a8209de82db068d747e131ba5b919637928740000000074746a08277e54a99a35d1f84cc8b74ac58de4a1d000000002147058dcf30f995e447b93b832e05415187cfb87800000000851c16373cc3e65791207a248cb81505461f3ee1e000000001e51d08cc998e7ef645a0200b386a627f1ae2cd9440000000098a6cd1d26f94882116a263c0dded3a4c6b8b365100000000267fb56c8d67c5e4e4fcdc1eb35d9d3d91aee9a03c00000000b296459d43f8e73d149d1c45496c462c872e0387f3ac17ee1800000001652c8b3a87f1ce7a2943045c12d8f74c4e7bbfafa74855ce0000000002c9c3bec90d5c2cfe527b75c825b320639cfa8fed0e9270cb4000000005e8e91ea24ce6908cc82139628605d7173e9ae9f39e5d77e70eba6dd740000000064925878284ea877cd53e9ab682eee3993e4a7afe9e1b59cbcef41076a000000005f30c73824b89d2e8c867c250861611cb3e23d4bc9e2e1f088e9522a54000000006b2c70bfae32ac9c16cb7a74ea317be7f3e243ad323a032f111185a05682b3b2303603a2f99ebc313a0f1a6646c000000006bc585b4b3bc324618bc8041c8f7b6a8d3cb01cbb23a032f11107f922281942ed53d8088179e2b0bf64f01fe846000000006b58139033f1b70d58c3365f28fc04c9f3c947c66237eac5d90ffda44281614ce43d8e59f79e2d4a7c0f17ac7780000000079d471f336b9926159fe7cbc2a67c557748a8d8d4257006ecd24d6d1a27a8962cb422c009c1ffdf04b0fb4c2f187bedfcdb3c872561000000001ebf37668dc72135568f2d73629a7be35d22d75f4a8bbe6fc14661c3e021d837898ec6396627d55a8f03d4dc8e41e2b51660ee6c7ebe000000007ac518dbb62c7e649957ee59895734a1f437bc333a484065b107ca71be7603c35c3e9453bb1ea73c6a8f1088e9c770f0deb00000000168fb5414a54537e8000000002d1f6a8294a8a6fd0000000005f1a17712aad8331800000000bba2b050555b0663000000001935bea28b34b080200000000326b7d4516bf7089400000000746431073458172217a93be2c000000007629f0cd338f16c997a0114880000000082825d093b9401d11a65ecca0cdb1ec840000000041412e849dca00e88d5ef29a8651279570000000021ebad988f72a896a7161a75e34ad6c42000000000ba94a0e07b9544b53898d56e1a4159d380000000091c461bc3ee1bffe1d7817ef4dd3b73da0000000048e230de203282540ee3eb1286dfa923e000000002b2b288b91681d0dc5b13b6293ccde4771e1691c7c00000000acf659a941e5c11916c522660f1e99b32778e156d00000000302c58108f5cea4a05f1ad62a3fe454e51f5bca91000000000c10f1d5f3d78089317c5e74e4fd2f225c7c00fa7e0000000032021df257290e18aa79f34114abbc959a5de08da51e67479886955e804337fe9f9f6be766400000000c85c21455cc95c0529f975f452aef25669666471d470ec825a13b2073908b749987daf9d9900000000390d2e279a8bb6146d25aae2b6576e31aaf9b051c95fee8adea115ebdb4afc11aba534e84852186277e8ba95cdf4367291ea11684a6104283274813518c3000000003928a17edc2b2238ecb13323e66a849143118b0c5570302d1aa95dc4f245c60dc125facb05921f71c7c8ca6d51443520b0e2107e79fd032af06a7f1151233ef9d90b800000001ffdd9e06f259ee0074253c1f36b94e871b27ce89ab3d426154bce61a3a27d32751269cd4ae8e2d28b93c899ddb20e942f5503a4bf047f42be8d000000004019d68e1ec6593c4ed1b108770fc33a9b53232f498fdc0b36a54dea6547b8d3efa213583411b1016067b20d14e409cb5e61fb419088f97fc7fa79ed7c06000000004902bcc8e2530ca5c9ed0c414000000000000000000000000124899915898c2ef5a7b4310500000000000000000 i,
    Iris71.Certificate.entry 14 0x5a4cb4b2d2cb4b5a4d69300016935a4cb4b2d2d69300016935a4cb4b2d2d6930000b4b2d2cb4b2d2d6935a4c0005a4cb4b2d2cb4b5a4c0005a4cb4b2d2cb4b5a4c0002d2cb4b2d2cb4b2d2d6935a4c0005a4cb4b2d2cb4b2d2d69300016932d2cb4b2d2cb4b5a4c0002d2cb4b2d2cb4b2d2d6935a4c0002d2cb4b2d2cb4b2d2d6930000b4b2d2cb4b2d2cb4b5a4c00070e5c393874e1d70e400070e5c393875c390001c3970e4e1d70e400070e5c393874e1d70e400070e4e1d3875c390001c3970e4e1d3875c390001bf170e4e1d3874e1d70e40006fc5c393874e1d70e40006f35c393874e1d70e40006654e1d3874e1d3875c39000199570e4e1d3874e1d70e400065cdc393874e1d3875c3900014dd3874e1d3874e1d70e40004794e1d3874e1d3875c3900011e53874e1d3874e1d70e400000000000000000000000072a5ca972a5ca90001ca972a5ca972a4000768df433e85f437d0c000768df437d0df430001b0344cd133898c0006c0dd4d898d133898c0004c652d14b452d1967c0004c655d1967d2d14b4659f0001201574659f4b452d1967c00042f51fd322d2d1967c00042f52d34b452d14b4659f00010bd59fd2d14b452d1967c0003f55a0f4b452d14b452d10000fd5683d2d14b452d1967c0003f559614b452d14b4659f0000ebf4b4d2d1322cc8b4b440003afd7334b44c8b4b452d10000ebf5ccd2d1322d2d14b44000000000000000000000000000000000000000000000000000000018916245891000189162458910001a7369cda730001a7369cda730001ca972a5ca972a400072a5ca972a5ca90001b497d0cfa17d0df430001b497d0cfa17d0df43000107179a513344ce263000107179a513344ce26300010434a1d31b4c6e63500010434a1d31b4c6e6350000e0536e557f395557f0000e0535cd57f395557f0000e4549dd29755fd57f0000b353f54d8b418506162440002cd4fd535b506141858910000b7b3f54d7b418506162440002614f91598d1bb4b44e1d70e40002a1cad9529d1b34b44e1d70e40002614ec759351a74b44e1d70e4000264cc8b47acb5d403d1ef38752d138752d14b44000264cb4743354c13fe51ef38752d14b452d14b4400024dcb3143954ad3fd51dd38752d14b452d14b440002504aa93c45317319516b356ce1d38752d14b452d14b4400024dca9f3c0d2ef313ccb93874e1d38752d14b452d14b4400024dcbab416cb4d3ef4d1d3874e1d4b452d14b452d1000157f55fc00055fd57f00016ed5bb40005bb56ed0001891624400062458910001a7369cda730001a7369cda7300019c372a5ca972a4000670dca972a5ca90001ee57d0df437d0c0002c75f437d0df430000aef898e263898c0002bbe263898e2630000c2963dd31b98d66350000c25474531b98d66350000939486ce5555fd57f0000935484ce5555fd57f0000ceb45554ef6c25891624589162458910000ce745354e56c25891624589162458910000927332d0b3490cb31358d04d3754e553954e554c6d31b4c6d31b00009272704da1491d4153134ec546bce553954e554c6d31b4c6d31b4c6c000242cb97368cf974f6cb07433d17744cd13337056ed5bb56ed000090b279cc5f38e51372c1d0e15154d433704dc15bb513344cd13300009392d8d2d7000000000009392d8d2d70000000 i,
    Iris71.Certificate.entry 3 0x29224129104a44249120a48829221249120a49105248849244849244249220948825104a20948829104a44129220948825220a49104a48825244149220a49105248800000924124825120924148824a20a48824a44125220a68825244129220949204a48825244129b4094d204a69000000000000124124124124124824904a24128904a44129105244149105268149a04a48129b4094da04a6d024b71024b71024b71024a4e38d82494e36d82494e36d82494a48db6092539236d824a5246db04824120904824124124124824904920924124824904a24128904b4812d204929248124a4920492927246db0492525246db60924a4e4adb04925252d724049001240 i,
    decide (Iris71.Certificate.entry 1 0x0 i = 1)⟩
private def task1080 := checkBook book1080 cue1080 1486 5349
private theorem chunk1080_0 : allN 180 (fun i => task1080 (0+i)) = true := by
  decide +kernel
private theorem chunk1080_180 : allN 180 (fun i => task1080 (180+i)) = true := by
  decide +kernel
private theorem chunk1080_360 : allN 180 (fun i => task1080 (360+i)) = true := by
  decide +kernel
private theorem chunk1080_540 : allN 149 (fun i => task1080 (540+i)) = true := by
  decide +kernel
theorem check1080 : allN book1080.size (checkBook book1080 cue1080 1486 5349) = true := by
  apply allN_eq.mpr
  intro i hi
  change i < 689 at hi
  change task1080 i = true
  by_cases h2 : i < 360
  · by_cases h1 : i < 180
    · have he : i = 0+(i-0) := by omega
      rw [he]
      exact allN_eq.mp chunk1080_0 (i-0) (by omega)
    have he : i = 180+(i-180) := by omega
    rw [he]
    exact allN_eq.mp chunk1080_180 (i-180) (by omega)
  by_cases h3 : i < 540
  · have he : i = 360+(i-360) := by omega
    rw [he]
    exact allN_eq.mp chunk1080_360 (i-360) (by omega)
  have he : i = 540+(i-540) := by omega
  rw [he]
  exact allN_eq.mp chunk1080_540 (i-540) (by omega)
end Iris71.Geo.Radial
end

/- IrisBookReady -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000
noncomputable section
namespace Iris71.Geo.Radial
theorem book880_valid : book880.Valid 931 1485 := by
  apply from_split
  exact shared_valid (order_price radial_value alternate) (trim_price radial_value alternate)
    (bad_price radial_value) Atlas71.Physical.Free.supply_price check880
theorem book1080_valid : book1080.Valid 1486 5349 :=
  check_book_valid (order_price radial_value alternate) (bad_price radial_value)
    Atlas71.Physical.Free.supply_price check1080
end Iris71.Geo.Radial
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyLineLaw -/
section
noncomputable section
namespace Quartz71
open MvPolynomial
open scoped Classical
def OnLine (H : Law) {T : Type} [Field T] (ρ : Law →+* T) : Prop :=
  ∃ c b : T, ρ (MvPolynomial.X 1) = c * ρ (MvPolynomial.X 0) + b ∧
    ∀ u : T, eval₂Hom (ρ.comp MvPolynomial.C) ![u, c*u+b, ρ (MvPolynomial.X 2), ρ (MvPolynomial.X 3)] H = 0
def LineLaw : Prop :=
  ∀ {H : Law}, Irreducible H → jetDegree H = 5 → degreeOf 1 H = 3 →
    degreeOf 2 H ≤ 11000 →
    ∃ R : Law, ¬H ∣ R ∧ degreeOf 1 R ≤ 20 ∧ degreeOf 2 R ≤ 1000000 ∧
      ∀ {T : Type} [Field T] (ρ : Law →+* T), OnLine H ρ → ρ R = 0
end Quartz71
end
end

/- QuartzTinyBoard -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
structure Board where
  d : ℕ
  y : ℕ
  B : ℕ
  w : ℕ
  need : I → ℕ
namespace Board
variable (p : Board)
def regular : Prop := p.d ≤ p.B ∧ p.y ≤ p.w
def fullFee := ∑ i, area p.B p.w (p.need i)
def subFee (q : I → ℕ) := ∑ i, area (p.B-p.d) (p.w-p.y) (p.need i-q i)
end Board
end Tiny
variable {d y B w S h m n : ℕ} {P Q : Panel}
theorem strip_product_flex (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y) (hl : d ≤ B)
    (hw : y ≤ w) (hq : Q ∈ strip (B-d) (w-y) (S-degreeOf 3 P-B+(B-d)))
    (hs : degreeOf 3 P + B ≤ S) : P*Q ∈ strip B w S := by
  by_cases hn : Q = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₃⟩ := strip_caps hq hn
  exact strip_of ((weightedTotalDegree_mul_le ..).trans
      (show jdeg P+jdeg Q ≤ B by omega))
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable (A : Frame)
abbrev Small_flex (P : Panel) (d y B w S m n : ℕ) :=
  Local (B-d) (w-y) (S-degreeOf 3 P-B) (m-n)
def multiplier_flex (P : Panel) (d y B w S m n : ℕ) : (Small_flex P d y B w S m n → L) →ₗ[L] Panel :=
  mix A.restore
theorem multiplier_flex_room (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y) (hl : d ≤ B)
    (hw : y ≤ w) (f : Small_flex P d y B w S m n → L) :
    P*A.multiplier_flex P d y B w S m n f ∈ strip B w S := by
  rw [multiplier_flex,mix_apply,Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  have hi := i.hk
  exact Submodule.smul_mem _ _ (strip_product_flex hu hv hl hw
    (A.reverse.move_strip i.base_mem) (by omega))
theorem multiplier_flex_test (h : xVar^n ∣ A.shift P) (hn : ¬xVar^(n+1) ∣ A.shift P)
    {f : Small_flex P d y B w S m n → L}
    (hz : trim m (A.shift (P*A.multiplier_flex P d y B w S m n f)) = 0) : f = 0 := by
  rw [map_mul,trim_zero] at hz
  have hd := divide_product h hn hz
  simp only [multiplier_flex,mix_apply,map_sum,map_smul,A.shift_restore] at hd
  exact funext (Slot.out_test hd)
end Frame
open Module
namespace Tiny
namespace Board
variable (p : Board) (P : Panel) (A : I → Frame) (q : I → ℕ) (S : ℕ)
abbrev Extra := (i : I) → Frame.Small_flex P p.d p.y p.B p.w S (p.need i) (q i) → L
abbrev Report := (i : I) → hub p.B p.w (S+p.B) (p.need i)
theorem extra_rank : finrank L (p.Extra P q S) = (S-degreeOf 3 P-p.B)*p.subFee q := by
  rw [finrank_pi_fintype,subFee,mul_sum]
  exact sum_congr rfl fun i _ => (finrank_pi L).trans (Slot.local_card ..)
theorem report_rank : finrank L (p.Report S) ≤ (S+p.B)*p.fullFee := by
  let _ : ∀ i : I, Module.Free L (hub p.B p.w (S+p.B) (p.need i)) := fun _ => by infer_instance
  rw [finrank_pi_fintype,fullFee,mul_sum]
  exact sum_le_sum fun i _ => hub_rank ..
end Board
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyGate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
namespace Board
variable (p : Board) (P : Panel) (A : I → Frame) (q : I → ℕ) (S h : ℕ)
abbrev Grid := (box p.B p.w S h) × (p.Extra P q S)
def adjust (i : I) : p.Grid P q S h →ₗ[L] Panel :=
  ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
    (LinearMap.mulLeft L P).comp
      (((A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i)).comp
        ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate (i : I) : p.Grid P q S h →ₗ[L] Panel ⧸ curtain (p.need i) :=
  (trim _).comp ((A i).shift.toLinearMap.comp (p.adjust P A q S h i))
theorem gate_value (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x =
      trim (p.need i) ((A i).shift
        (x.1.val-P*(A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i) (x.2 i))) := rfl
variable {p P q A S h}
theorem gate_room (hp : p.regular) (hu : jdeg P ≤ p.d) (hv : degreeOf 1 P ≤ p.y)
    (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x ∈ hub p.B p.w (S+p.B) (p.need i) := by
  rw [gate_value]
  exact (A i).shift_room (Submodule.sub_mem _ (box_strip x.1.property)
    ((A i).multiplier_flex_room hu hv hp.1 hp.2 (x.2 i))) _
def gridMap (hp : p.regular) (hu : jdeg P ≤ p.d) (hv : degreeOf 1 P ≤ p.y) (A : I → Frame)
    (q : I → ℕ) (S h : ℕ) : p.Grid P q S h →ₗ[L] p.Report S :=
  LinearMap.pi fun i => (p.gate P A q S h i).codRestrict _ (gate_room hp hu hv i)
theorem gate_zero {hp : p.regular} {hu : jdeg P ≤ p.d} {hv : degreeOf 1 P ≤ p.y}
    {x : p.Grid P q S h} (hx : gridMap hp hu hv A q S h x = 0) (i : I) :
    p.gate P A q S h i x = 0 := congrArg Subtype.val (congrFun hx i)
theorem gate_test (hh : Exact A P q) {hp : p.regular} {hu : jdeg P ≤ p.d}
    {hv : degreeOf 1 P ≤ p.y} (f : p.Extra P q S)
    (hx : gridMap hp hu hv A q S h (0,f) = 0) : f = 0 := by
  funext i
  have he := gate_zero hx i
  rw [gate_value] at he
  apply (A i).multiplier_flex_test (hh.vanish i) (hh.exactOrder i)
  simpa only [Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Board
open Module
variable {P Q : Panel} {B w S h E : ℕ} {p : Board} {A : I → Frame} {q : I → ℕ}
instance (p : Board) (S : ℕ) : Module.Finite L (p.Report S) := by
  unfold Board.Report
  infer_instance
instance (P : Panel) (p : Board) (q : I → ℕ) (S : ℕ) : Module.Finite L (p.Extra P q S) := by
  unfold Board.Extra
  infer_instance
theorem fit_rank_flex (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
      finrank L (p.Report S) < S*layers p.B p.w h + finrank L (p.Extra P q S) := by
  rw [hu,hv,p.extra_rank]
  exact lt_of_le_of_lt (Nat.add_le_add_left (p.report_rank S) _) hc
theorem fit_grid_flex (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q : box p.B p.w S h, ∃ f : p.Extra P q S,
      Board.gridMap hp hu.le hv.le A q S h (Q,f) = 0 ∧ ¬P ∣ Q.val :=
  escape (B := p.B) (w := p.w) (S := S) (h := h)
    (M := p.Extra P q S) (N := p.Report S) (Board.gridMap hp hu.le hv.le A q S h) hn
    (Board.gate_test hh (hp := hp) (hu := hu.le) (hv := hv.le)) (fit_rank_flex hu hv hc)
def trained_flex (A : I → Frame) (q : I → ℕ) (p : Board) (P Q : Panel) : Prop :=
  ∀ i, ∃ M : Panel, xVar^(p.need i) ∣ (A i).shift (Q-P*M)
theorem train_flex (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = p.d) (hv : degreeOf 1 P = p.y)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-p.d) (p.w-p.y) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q ∈ box p.B p.w S h, ¬P ∣ Q ∧ trained_flex A q p P Q := by
  obtain ⟨Q,f,hf,hnd⟩ := fit_grid_flex hp hn hu hv hh hc
  refine ⟨Q,Q.property,hnd,fun i => ?_⟩
  have hz := Board.gate_zero (x := (Q,f)) (hp := hp) (hu := hu.le) (hv := hv.le) hf i
  rw [Board.gate_value,trim_zero] at hz
  exact ⟨(A i).multiplier_flex P p.d p.y p.B p.w S (p.need i) (q i) (f i),hz⟩
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyParts -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {i : Fin 4} {F : Panel} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Panel →ₐ[L] Polynomial Panel :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Panel →+* Polynomial Panel)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Panel) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : L) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Panel) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Panel) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Panel) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Panel) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
theorem parts_nonzero {F : Panel} {i : Fin 4} (h : F ≠ 0) :
    ∃ n, (parts i F).coeff n ≠ 0 := by
  by_contra! hh
  have he : parts i F = 0 := by apply Polynomial.ext; intro n; simp only [hh,Polynomial.coeff_zero]
  exact h ((parts_at i F).symm.trans (by rw [he,Polynomial.eval_zero]))
theorem parts_add (F G : Panel) (i : Fin 4) (n : ℕ) :
    (parts i (F+G)).coeff n = (parts i F).coeff n + (parts i G).coeff n := by
  rw [map_add,Polynomial.coeff_add]
theorem parts_mul {G : Panel} (F : Panel) (h : degreeOf i G = 0) (n : ℕ) :
    (parts i (F*G)).coeff n = (parts i F).coeff n * G := by
  rw [map_mul,parts_free h,Polynomial.coeff_mul_C]
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyMatrix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
abbrev Cells (w y : ℕ) := Fin w ⊕ Fin y
def spin (P Q : Panel) (i : Cells w y) : Panel :=
  match i with
  | .inl a => vVar^a.val*P
  | .inr a => vVar^a.val*Q
def ix (i : Cells w y) := (finSumFinEquiv i).val
def mat (P Q : Panel) (w y : ℕ) : Matrix (Cells w y) (Cells w y) Panel :=
  Matrix.of fun i j => (parts 1 (spin P Q i)).coeff (ix j)
theorem entry (i j : Cells w y) :
    mat P Q w y i j = (parts 1 (spin P Q i)).coeff (ix j) := rfl
theorem rank_v (P : Panel) (n : ℕ) : degreeOf 1 (vVar^n*P) ≤ n+degreeOf 1 P := by
  refine (degreeOf_mul_le ..).trans ?_
  refine Nat.add_le_add_right ((degreeOf_pow_le ..).trans ?_) _
  simp [vVar]
theorem short (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (parts 1 (spin P Q i)).natDegree < w+y := by
  refine lt_of_le_of_lt (parts_degree ..) ?_
  cases i with
  | inl a => exact lt_of_le_of_lt (rank_v ..) (by omega)
  | inr a => exact lt_of_le_of_lt (rank_v ..) (by omega)
theorem write_row (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (∑ j : Cells w y, mat P Q w y i j * vVar^(ix j)) = spin P Q i := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' (parts 1 (spin P Q i)) (short hp hq i)
  have he := congrArg (Polynomial.eval vVar) hh
  rw [parts_at] at he
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] at he
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [← Equiv.sum_comp finSumFinEquiv] at he
  exact he.symm
theorem dependence (hd : (mat P Q w y).det = 0) :
    ∃ u : Cells w y → Panel, u ≠ 0 ∧ (∀ i, degreeOf 1 (u i) = 0) ∧
      u ᵥ* mat P Q w y = 0 := by
  obtain ⟨z,hz,hz'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  obtain ⟨n,hn⟩ := parts_nonzero (i := 1) hi
  refine ⟨fun j => (parts 1 (z j)).coeff n,fun h => hn (congrFun h i),
    fun _ => parts_clean ..,?_⟩
  ext j : 1
  have ht := congrArg (fun f => (parts 1 f).coeff n) (congrFun hz' j)
  simp only [vecMul,dotProduct,Pi.zero_apply,map_sum,slot_sum,map_zero,Polynomial.coeff_zero] at ht ⊢
  rw [← ht]
  exact sum_congr rfl fun k _ => (parts_mul (z k) (parts_clean ..) n).symm
end Syl
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyInvert -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
def collapse (u : Fin n → Panel) := ∑ i, u i * vVar^i.val
theorem read_collapse {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (j : Fin n) : (parts 1 (collapse u)).coeff j.val = u j := by
  rw [collapse,map_sum,slot_sum,sum_eq_single_of_mem j (mem_univ _)]
  · rw [map_mul,parts_free (h _),map_pow,vVar,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro i _ hi
  rw [map_mul,parts_free (h _),map_pow,vVar,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow]
  split
  next he => exact False.elim (hi (by omega))
  rfl
theorem collapse_zero {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hh : collapse u = 0) (j : Fin n) : u j = 0 := by
  rw [← read_collapse h j,hh,map_zero,Polynomial.coeff_zero]
theorem collapse_degree {u : Fin n → Panel} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hn : 0 < n) : degreeOf 1 (collapse u) < n := by
  rw [collapse,degreeOf_eq_sup]
  apply lt_of_le_of_lt (b := n-1) _ (by omega)
  refine Finset.sup_le_iff.mpr fun t ht => ?_
  obtain ⟨i,_,hm⟩ := mem_biUnion.mp (support_sum ht)
  have he := rank_v (u i) i.val
  rw [mul_comm, h i] at he
  exact (monomial_le_degreeOf 1 hm).trans (by omega)
theorem det_ne (hi : Irreducible P) (hp : degreeOf 1 P = y) (hy : 0 < y)
    (hq : degreeOf 1 Q ≤ w) (hn : ¬P ∣ Q) : (mat P Q w y).det ≠ 0 := by
  intro hd
  obtain ⟨u,hu,hv,hm⟩ := dependence hd
  have h₀ : ∑ i, u i * spin P Q i = 0 := by
    simp_rw [← write_row hp.le hq,mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    exact mul_eq_zero_of_left (congrFun hm j) _
  have he : collapse (u ∘ Sum.inl)*P + collapse (u ∘ Sum.inr)*Q = 0 := by
    rw [Fintype.sum_sum_type] at h₀
    simpa only [collapse,sum_mul,mul_assoc,Function.comp_apply,spin] using h₀
  have hl : P ∣ collapse (u ∘ Sum.inr)*Q := by
    rw [show collapse (u ∘ Sum.inr)*Q = -(collapse (u ∘ Sum.inl)*P) from
      eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_left ..)
  have hr := (irreducible_iff_prime.mp hi).dvd_or_dvd hl |>.resolve_right hn
  have h₂ (i : Fin y) : degreeOf 1 ((u ∘ Sum.inr) i) = 0 := hv _
  have hz : collapse (u ∘ Sum.inr) = 0 := by
    by_contra h
    have hh : degreeOf 1 P ≤ degreeOf 1 (collapse (u ∘ Sum.inr)) := by
      obtain ⟨G,hG⟩ := hr
      rw [hG] at h ⊢
      rw [degreeOf_mul_eq hi.ne_zero (right_ne_zero_of_mul h)]
      omega
    rw [hp] at hh
    exact (collapse_degree h₂ hy).not_ge hh
  rw [hz,zero_mul,add_zero] at he
  have hz' := (mul_eq_zero.mp he).resolve_right hi.ne_zero
  exact hu (funext fun i => by
    cases i with
    | inl j => exact collapse_zero (u := u ∘ Sum.inl) (fun _ => hv _) hz' j
    | inr j => exact collapse_zero h₂ hz j)
end Syl
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyWitness -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
theorem det_zero {R : Type} [CommRing R] [IsDomain R] (f : Panel →+* R)
    (hy : 0 < y) (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (h₀ : f P = 0)
    (h₁ : f Q = 0) : f (mat P Q w y).det = 0 := by
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun j => f vVar ^ ix j,?_,?_⟩
  · intro he
    have hh := congrFun he (finSumFinEquiv.symm ⟨0,by omega⟩)
    simp [ix] at hh
  ext i : 1
  have hz := congrArg f (write_row hp hq i)
  have hs : f (spin P Q i) = 0 := by cases i <;> simp [spin,h₀,h₁]
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply,
      map_sum,map_mul,map_pow,hs] at hz
  exact hz
def raw (P Q : Panel) (i : Cells w y) : Panel := Sum.elim (fun _ => P) (fun _ => Q) i
def tilt (i : Cells w y) : ℕ := Sum.elim Fin.val Fin.val i
theorem spin_eq (i : Cells w y) : spin P Q i = vVar^(tilt i) * raw P Q i := by
  cases i <;> rfl
theorem entry_bound (i j : Cells w y) (hh : mat P Q w y i j ≠ 0) :
    degreeOf 0 (mat P Q w y i j) + ix j ≤ jdeg (raw P Q i) + tilt i := by
  rw [entry,spin_eq] at hh ⊢
  obtain ⟨d,hd⟩ := support_nonempty.mpr hh
  obtain ⟨g,hg,he,_⟩ := parts_support hd
  have hs : jdeg (vVar^(tilt i)*raw P Q i) ≤ jdeg (raw P Q i) + tilt i := by
    unfold jdeg
    refine (weightedTotalDegree_mul_le ..).trans ?_
    refine (Nat.add_le_add_right (weightedTotalDegree_pow_le ..) _).trans ?_
    rw [vVar,wt_var]
    simp [Nat.add_comm]
  have hl := (jdeg_index hg).trans hs
  have hU : degreeOf 0 ((parts 1 (vVar^(tilt i)*raw P Q i)).coeff (ix j)) ≤
      jdeg (raw P Q i) + tilt i - ix j := by
    apply degreeOf_le_iff.mpr
    intro e he'
    obtain ⟨b,hb,hm,rfl⟩ := parts_support he'
    rw [Finsupp.erase_ne (by decide : (0 : Fin 4) ≠ 1)]
    have := (jdeg_index hb).trans hs
    omega
  omega
theorem seed_bound (i j : Cells w y) :
    degreeOf 3 (mat P Q w y i j) ≤ degreeOf 3 (raw P Q i) := by
  rw [entry,spin_eq]
  refine (parts_other ..).trans ((degreeOf_mul_le ..).trans ?_)
  refine (Nat.add_le_add_right (degreeOf_pow_le ..) _).trans ?_
  simp [vVar,degreeOf_X_of_ne]
end Syl
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyDet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Panel} {x w d y n m : ℕ}
variable {i : Fin 4} {B J : ℕ}
theorem term_degree (h : ∀ σ : Equiv.Perm (Cells w y),
    (∀ j, mat P Q w y (σ j) j ≠ 0) → ∑ j, degreeOf i (mat P Q w y (σ j) j) ≤ n) :
    degreeOf i (mat P Q w y).det ≤ n := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun σ _ => ?_)
  by_cases hh : ∀ j, mat P Q w y (σ j) j ≠ 0
  · refine (degreeOf_mul_le ..).trans ?_
    rw [← map_intCast (MvPolynomial.C : L →+* Panel),degreeOf_C,zero_add]
    exact (degreeOf_prod_le ..).trans (h σ hh)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  rw [prod_eq_zero (f := fun i => mat P Q w y (σ i) i) (mem_univ j) hj,mul_zero,degreeOf_zero]
  exact Nat.zero_le _
theorem weight (w y : ℕ) : ∑ i : Cells w y, ix i = (∑ i : Cells w y, tilt i) + y*w := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [ix,tilt,sum_add_distrib]
  ring
theorem term_raw (c : Panel → ℕ) (P Q : Panel) (w y : ℕ) :
    ∑ i : Cells w y, c (raw P Q i) = w*c P + y*c Q := by
  rw [Fintype.sum_sum_type]
  simp [raw]
theorem degree_U (hp : jdeg P = d) (hq : jdeg Q ≤ B) (hy : y ≤ d) :
    degreeOf 0 (mat P Q w y).det ≤ y*B+(d-y)*w := by
  refine term_degree fun σ hs => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ => entry_bound _ _ (hs j)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun i => jdeg (raw P Q i)),
    Equiv.sum_comp σ tilt,weight,term_raw jdeg,hp] at hh
  rw [Nat.sub_mul]
  have hm := Nat.mul_le_mul_right w hy
  rw [Nat.mul_comm w d] at hh
  have := Nat.mul_le_mul_left y hq
  omega
theorem degree_V (P Q : Panel) (w y : ℕ) : degreeOf 1 (mat P Q w y).det = 0 := by
  refine Nat.eq_zero_of_le_zero (term_degree fun σ _ => ?_)
  simp only [entry,parts_clean,sum_const_zero,le_refl]
theorem degree_Z (hp : degreeOf 3 P ≤ n) (hq : degreeOf 3 Q ≤ m) :
    degreeOf 3 (mat P Q w y).det ≤ y*m+w*n := by
  refine term_degree fun σ _ => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ =>
    seed_bound (P := P) (Q := Q) (σ j) j
  rw [Equiv.sum_comp σ (fun i => degreeOf 3 (raw P Q i)),term_raw] at hh
  rw [Nat.add_comm]
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_left w hp) (Nat.mul_le_mul_left y hq))
end Syl
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyReach -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
theorem sum_const_push {ι : Type} [Fintype ι] (hc : Fintype.card ι = sites) (n : ℕ) :
    ∑ _ : ι, n = sites*n := by
  rw [sum_const,smul_eq_mul,card_univ,hc]
theorem at_hit (ha : Function.Injective fun i => (A i).α)
    {F : Polynomial L} {z : L} (hf : F.natDegree ≤ d₀)
    (hh : target ≤ score A F z) (hx : ht Q < m*target)
    (hn : ∀ i, (A i).hit F z → (Polynomial.X - Polynomial.C (A i).α)^m ∣ sample F z Q) :
    sample F z Q = 0 := by
  by_contra h
  have hc := degree_floor ha hf h (fun i => if (A i).hit F z then m else 0) (by
    intro i
    split
    · exact hn i (by assumption)
    rw [pow_zero]; exact one_dvd _)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm] at hc
  exact hx.not_ge ((Nat.mul_le_mul_left _ hh).trans hc)
def savings (q : I → ℕ) (d y B w m : ℕ) :=
  ∑ i, area (B-d) (w-y) (m-q i)
def budget (P : Panel) (q : I → ℕ) (d y B w m S : ℕ) :=
    (S-degreeOf 3 P)*layers (B-d) (w-y) (m*target-ht P) + (S+B)*(sites*area B w m) <
      S*layers B w (m*target) + (S-degreeOf 3 P-B)*savings q d y B w m
theorem reach (hg : GridData A f Γ) (hi : Irreducible P) (hu : jdeg P = d)
    (hv : degreeOf 1 P = y) (hy : 0 < y) (hh : Exact A P q) (hz : Solves f Γ P)
    (he : degreeOf 3 P ≤ E) (hB : d ≤ B) (hw : y ≤ w)
    (hn : 2 ≤ y*B+(d-y)*w) (hd : y*B+(d-y)*w ≤ 450)
    (hc : budget P q d y B w m S) :
    let n := y*B+(d-y)*w
    let c := y*S+w*E+n
    10000*Γ.card ≤ 10000*n + 10000*c + 89000*(n-1)*c := by
  let p : Board := ⟨d,y,B,w,fun _ => m⟩
  have hp : p.regular := ⟨hB,hw⟩
  have hfull : p.fullFee = sites*area B w m := by
    simp only [p,Board.fullFee]
    exact sum_const_push (ι := I) (by rw [IRSProfile.card_index]) (area B w m)
  unfold budget at hc
  rw [← hfull] at hc
  simp only [savings,p,Board.fullFee] at hc
  obtain ⟨Q,hQ,hnd,hq⟩ := train_flex (S := S) (h := m*target) hp hi.ne_zero hu hv hh hc
  have hne : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hx⟩ := box_caps hQ hne
  have hxy := degree1 P
  rw [hv,hu] at hxy
  refine hg.values (Subset.refl _) (Syl.det_ne hi hv hy h₁ hnd) (Syl.degree_V ..)
    (Syl.degree_U hu h₀ hxy) (Syl.degree_Z he hz'.le) hn hd ?_
  intro z h
  refine Syl.det_zero _ hy hv.le h₁ (hz _ h)
    (at_hit hg.injective (hg.degree _ h) (hg.hits _ h) hx ?_)
  intro i hh
  obtain ⟨M,hM⟩ := hq i
  have ht := (A i).contact_at hh hM
  rw [map_sub,map_mul,hz _ h,zero_mul,sub_zero] at ht
  exact ht
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyOrigin -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {l r j k a : ℕ} {D : Submodule L Panel}
theorem origin_step (hj : j ≤ r) (hr : r < l) (a k : ℕ) :
    origin l r j a k = origin l (r+1) j (a+1) k - origin l (r+1) (j+1) a k := by
  have h : uVar^(l-r) = uVar^(l-(r+1))*uVar := by rw [← pow_succ]; congr 1; omega
  unfold origin
  rw [h,pow_succ xVar,show r+1-j=r-j+1 by omega,
    show r+1-(j+1)=r-j by omega,pow_succ vVar,pow_succ (xVar*vVar-uVar)]
  ring
theorem origin_in (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, k < S →
      origin l (min l w) j a k ∈ D)
    (hl : l ≤ B) (hj : j ≤ r) (hr : r ≤ min l w) (hk : k < S) (a : ℕ) :
    origin l r j a k ∈ D := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction n generalizing j r a with
  | zero =>
    simp only [add_zero] at hn
    subst r
    exact hc _ hl _ hj _ _ hk
  | succ n ih =>
    have hb : r < l := by omega
    rw [origin_step hj hb]
    exact Submodule.sub_mem _ (ih (by omega : j ≤ r+1) _ (by omega))
      (ih (by omega : j+1 ≤ r+1) _ (by omega))
theorem all_in (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, k < S →
      origin l (min l w) j a k ∈ D)
    (hp : P ∈ strip B w S) : P ∈ D := by
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  obtain ⟨hl,hj,hk⟩ := mem_strip.mp hp e he
  have hm := origin_in hc hl (Nat.zero_le _) (le_min (Nat.le_add_left ..) hj) hk (e 2)
  have hi : monomial e (P.coeff e) = P.coeff e • origin (e 0+e 1) (e 1) 0 (e 2) (e 3) := by
    rw [monomial4,smul_eq_C_mul,origin,pow_zero,Nat.add_sub_cancel,Nat.sub_zero]
    ring
  rw [hi]
  exact Submodule.smul_mem _ _ hm
theorem origin_rule (hu : jdeg P ≤ B) (hv : degreeOf 1 P ≤ w) (hh : xVar^m ∣ scale P)
    (hc : ∀ l ≤ B, ∀ j ≤ min l w, ∀ a k, m ≤ a+(l-min l w)+2*j →
      origin l (min l w) j a k ∈ D) : P ∈ D := by
  let S := degreeOf 3 P+1
  let F := mix (Slot.base : Local B w S m → Panel)
  let W := D ⊓ (curtain m).comap scale.toLinearMap
  have hm : P ∈ W ⊔ LinearMap.range F := by
    refine all_in ?_ (strip_of hu hv (Nat.lt_succ_self _))
    intro l hl j hj a k hk
    by_cases ha : a < spanAt w m l j
    · exact Submodule.mem_sup_right (in_mix _ (⟨l,j,a,k,hl,hj,ha,hk⟩ : Local B w S m))
    have hx : m ≤ a+(l-min l w)+2*j := by unfold spanAt at ha; omega
    apply Submodule.mem_sup_left
    refine ⟨hc _ hl _ hj _ _ hx,mem_curtain.mpr ?_⟩
    rw [AlgHom.toLinearMap_apply,scale_origin,wave]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
  obtain ⟨R,hR,_,⟨f,rfl⟩,he⟩ := Submodule.mem_sup.mp hm
  have hr : xVar^m ∣ scale R := mem_curtain.mp hR.2
  have hd := dvd_sub hh hr
  rw [← map_sub,← he,add_sub_cancel_left] at hd
  simp only [F,mix_apply,map_sum,map_smul,Slot.scale_base] at hd
  have hf : f = 0 := funext (Slot.out_test hd)
  rw [← he,hf,map_zero,add_zero]
  exact hR.1
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyOrders -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {e : Exp} {l r j k a n : ℕ}
theorem origin_weight (_hl : r ≤ l) (hd : e ∈ (origin l r j a k).support) :
    e 0 + e 2 = a+(l-r)+j := by
  let b : Fin 4 → ℕ := ![1,0,1,0]
  have h (i : Fin 4) : IsWeightedHomogeneous b (MvPolynomial.X i : Panel) (b i) :=
    isWeightedHomogeneous_X ..
  have h₀ : IsWeightedHomogeneous b (xVar*vVar-uVar) 1 :=
    ((h 2).mul (h 1)).sub (h 0)
  have ht := (((((h 2).pow a).mul ((h 3).pow k)).mul (h₀.pow j)).mul
    ((h 0).pow (l-r))).mul ((h 1).pow (r-j))
  have he := ht (mem_support_iff.mp hd)
  simp [b,exp_weight] at he
  omega
theorem origin_lower (_hl : l ≤ d) (hr : r = min l y) (hj : j ≤ r)
    (hh : m ≤ a+(l-r)+2*j) (hd : e ∈ (origin l r j a k).support) :
    m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y := by
  have hw := origin_weight (show r ≤ l by omega) hd
  have hJ := origin_wt ![1,1,0,0] l r j a k
  change jdeg _ ≤ _ at hJ
  have h₁ := (jdeg_index hd).trans hJ
  simp at h₁
  omega
theorem shift_lower (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) :
    m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y := by
  let D := restrictSupport L {e : Exp | m ≤ e 0+e 2+y ∧ m+e 1 ≤ e 0+2*e 2+y}
  have hp : P ∈ D := by
    refine origin_rule hu hv h ?_
    intro l hl j hj a k hh
    unfold D
    rw [mem_restrictSupport_iff]
    exact fun {_} hd => origin_lower hl rfl hj hh hd
  unfold D at hp
  rw [mem_restrictSupport_iff] at hp
  exact hp he
def cost (a y m : ℕ) := max ((m+1-a)/2) (m-a-y)
theorem cost_le (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) (ha : e 0 = a) (hy : e 1 = y) :
    cost a y m ≤ e 2 := by
  obtain ⟨h₀,h₁⟩ := shift_lower hu hv h he
  unfold cost
  omega
theorem residue_order (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (h : xVar^m ∣ scale P) (he : e ∈ P.support) (hz : e 2 = 0) :
    m+2*e 1 ≤ d+y ∧ m ≤ e 0+y := by
  have := shift_lower hu hv h he
  have := (jdeg_index he).trans hu
  omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyLead -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {i : Fin 4} {a : ℕ} {e : Exp}
theorem parts_at_exp (i : Fin 4) (he : e ∈ P.support) :
    ((parts i P).coeff (e i)).coeff (e.erase i) = P.coeff e := by
  conv_lhs => rw [as_sum P,map_sum,slot_sum,coeff_sum]
  rw [sum_eq_single_of_mem e he]
  · rw [parts_mono,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
  intro t _ ht
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    intro hh
    apply ht
    ext j
    by_cases hj : j = i
    · subst j;exact h.symm
    simpa only [Finsupp.erase_ne hj] using DFunLike.congr_fun hh j
  rfl
theorem part_exists (i : Fin 4) (hn : P ≠ 0) :
    ((parts i P).coeff (degreeOf i P)) ≠ 0 := by
  obtain ⟨e,he,hw⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hn)
    (fun d => d i)
  rw [degreeOf_eq_sup,hw]
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp i he,h]
  rfl
theorem parts_degree_exact (i : Fin 4) (hn : P ≠ 0) :
    (parts i P).natDegree = degreeOf i P :=
  le_antisymm (parts_degree i P) (Polynomial.le_natDegree_of_ne_zero (part_exists i hn))
variable (R : Frame)
theorem parts_move_v (P : Panel) :
    parts 1 (R.move P) = (parts 1 P).map R.move.toRingHom := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [Frame.move_C,parts_free (degreeOf_C _ _),Polynomial.map_C]
           exact congrArg Polynomial.C (R.move_C c).symm
  | add P Q hP hQ => rw [map_add,map_add,map_add,Polynomial.map_add,hP,hQ]
  | mul_X P j hP =>
    rw [map_mul,map_mul,map_mul,Polynomial.map_mul,hP]
    congr 1
    fin_cases j <;> simp [parts,Frame.center,uVar,vVar,xVar,zVar]
theorem parts_move_u (P : Panel) :
    parts 0 (R.move P) = Polynomial.taylor R.center ((parts 0 P).map R.move.toRingHom) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [Frame.move_C,parts_free (degreeOf_C _ _),Polynomial.map_C,Polynomial.taylor_C]
           exact congrArg Polynomial.C (R.move_C c).symm
  | add P Q hP hQ => rw [map_add,map_add,map_add,Polynomial.map_add,map_add,hP,hQ]
  | mul_X P j hP =>
    rw [map_mul,map_mul,map_mul,Polynomial.map_mul,Polynomial.taylor_mul,hP]
    congr 1
    fin_cases j <;> simp [parts,Frame.center,uVar,vVar,xVar,zVar]
theorem part_move_top (hn : P ≠ 0) (ha : degreeOf 0 P = a) :
    (parts 0 (R.move P)).coeff a = R.move ((parts 0 P).coeff a) := by
  have hin : Function.Injective R.move.toRingHom := Function.LeftInverse.injective R.move_back
  have hd := (Polynomial.natDegree_map_eq_of_injective hin (parts 0 P)).trans
    ((parts_degree_exact 0 hn).trans ha)
  rw [parts_move_u,← hd,Polynomial.coeff_taylor_natDegree,Polynomial.leadingCoeff,
    Polynomial.coeff_map]
  rfl
def tip₂ (a y : ℕ) (P : Panel) : Panel := (parts 0 ((parts 1 P).coeff y)).coeff a
theorem tip₂_move (hn : P ≠ 0) (hy : degreeOf 1 P = y)
    (ha : degreeOf 0 ((parts 1 P).coeff y) = a) :
    tip₂ a y (R.move P) = R.move (tip₂ a y P) := by
  have hc : (parts 1 P).coeff y ≠ 0 := hy ▸ part_exists 1 hn
  unfold tip₂
  rw [parts_move_v,Polynomial.coeff_map]
  exact part_move_top R hc ha
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyHeight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a : ℕ} {e : Exp} {R : Frame}
theorem tip₂_support (he : e ∈ (tip₂ a y P).support) :
    ∃ t ∈ P.support, t 0 = a ∧ t 1 = y ∧ e 0 = 0 ∧ e 1 = 0 ∧ e 2 = t 2 ∧ e 3 = t 3 := by
  obtain ⟨b,hb,hb',rfl⟩ := parts_support he
  obtain ⟨c,hc,hc',rfl⟩ := parts_support hb
  exact ⟨c,hc,by simpa using hb',hc',by simp⟩
theorem tip₂_fixed (a y : ℕ) (P : Panel) : jdeg (tip₂ a y P) = 0 := by
  apply Nat.eq_zero_of_le_zero;apply jdeg_le.mpr
  intro e he
  obtain ⟨_,_,_,_,h₀,h₁,_⟩ := tip₂_support he
  rw [h₀,h₁]
theorem tip₂_height (a y : ℕ) (P : Panel) :
    ht (tip₂ a y P) ≤ ht P-d₀*(a+y) := by
  apply ht_le.mpr
  intro e he
  obtain ⟨t,ht',h₀,h₁,hh₀,hh₁,hh₂,_⟩ := tip₂_support he
  have h := height_index ht'
  simp only [grade,h₀,h₁] at h
  simp only [grade,hh₀,hh₁,hh₂,add_zero,mul_zero,zero_add]
  omega
theorem tip₂_dvd (hn : P ≠ 0) (hy : degreeOf 1 P = y)
    (ha : degreeOf 0 ((parts 1 P).coeff y) = a) (hh : xVar^m ∣ R.shift P) :
    xVar^(cost a y m) ∣ R.shift (tip₂ a y P) := by
  rw [R.shift_scale] at hh ⊢
  rw [← tip₂_move R hn hy ha]
  have hd : xVar^(cost a y m) ∣ tip₂ a y (R.move P) := by
    apply divide_iff.mpr
    intro e he
    obtain ⟨t,ht',h₀,h₁,_,_,h₂,_⟩ := tip₂_support he
    rw [h₂]
    exact cost_le (R.move_jdeg P) ((R.move_slope P).trans hy.le) hh ht' h₀ h₁
  simpa only [map_pow,scale_x] using map_dvd scale hd
theorem total_cost (hg : GridData A f Γ) (hh : Exact A P q)
    (hn : P ≠ 0) (hy : degreeOf 1 P = y) (he : degreeOf 3 P ≤ E)
    (hs : 10*E+30 < Γ.card) :
    ∃ a : ℕ, a+y ≤ jdeg P ∧ ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y) := by
  let a := degreeOf 0 ((parts 1 P).coeff y)
  have hc : (parts 1 P).coeff y ≠ 0 := hy ▸ part_exists 1 hn
  have hne := part_exists 0 hc
  change tip₂ a y P ≠ 0 at hne
  have hfix := tip₂_fixed a y P
  refine ⟨a,?_,?_⟩
  · obtain ⟨e,he'⟩ := support_nonempty.mpr hne
    obtain ⟨t,ht',h₀,h₁,_⟩ := tip₂_support he'
    simpa only [h₀,h₁] using jdeg_index ht'
  have he' : degreeOf 3 (tip₂ a y P) ≤ E :=
    (parts_other _ _ _ _).trans ((parts_other _ _ _ _).trans he)
  by_cases hv : Solves f Γ (tip₂ a y P)
  · have hi := hg.values (Subset.refl _) hne
      (Nat.eq_zero_of_le_zero ((degree1 _).trans hfix.le))
      ((degree0 _).trans (hfix.le.trans (show 0 ≤ 2 by decide))) he' (by decide) (by decide) hv
    omega
  unfold Solves at hv
  push Not at hv
  obtain ⟨z,hz,hv⟩ := hv
  refine le_trans ?_ (tip₂_height a y P)
  apply degree_floor hg.injective (hg.degree z hz) hv
  intro i
  exact (A i).contact_fixed (tip₂_dvd hn hy rfl (hh.vanish i)) hfix
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyResidual -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {e : Exp} {R : Frame} {n : ℕ}
theorem base_nonempty (A : Frame) (hi : Irreducible P) (hv : 0 < degreeOf 1 P) :
    ∃ d ∈ (A.move P).support, d 2 = 0 := by
  by_contra! hn
  have hh : xVar ^ 1 ∣ A.move P := divide_iff.mpr fun d hd => Nat.pos_of_ne_zero (hn d hd)
  rw [pow_one] at hh
  have hc := map_dvd A.reverse.move hh
  rw [A.move_back] at hc
  rcases hi.dvd_iff.mp hc with hu|hu
  · have hx := hu.map A.move
    have he : A.move (A.reverse.move xVar) = xVar := by
      simpa only [Frame.reverse_reverse] using A.reverse.move_back xVar
    rw [he] at hx
    exact (prime_X (i := (2 : Fin 4))).not_isUnit hx
  · have hz := (deg_dvd 1 hu.dvd (A.reverse.move_nonzero (X_ne_zero 2))).trans
      (A.reverse.move_slope xVar)
    rw [xVar] at hz
    simp [degreeOf_X] at hz
    omega
theorem order_bound (R : Frame) (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : 0 < degreeOf 1 P) : ¬xVar^(d+degreeOf 1 P+1) ∣ R.shift P := by
  intro hh
  rw [R.shift_scale] at hh
  obtain ⟨e,he,hz⟩ := base_nonempty R hi hv
  have h := residue_order ((R.move_jdeg P).trans hu) (R.move_slope P) hh he hz
  omega
theorem exact_profile (A : I → Frame) (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : 0 < degreeOf 1 P) : ∃ q, (∀ i, q i ≤ d + degreeOf 1 P) ∧ Exact A P q := by
  have hh (i : I) : ∃ n, ¬xVar^(n+1) ∣ (A i).shift P := ⟨d+degreeOf 1 P,order_bound (A i) hi hu hv⟩
  refine ⟨fun i => Nat.find (hh i),fun i => Nat.find_min' (hh i) (order_bound (A i) hi hu hv),?_,
    fun i => Nat.find_spec (hh i)⟩
  intro i
  cases he : Nat.find (hh i) with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n => exact not_not.mp (Nat.find_min (hh i) (show n < Nat.find (hh i) by omega))
theorem base_ne_zero (R : Frame) (hi : Irreducible P) (hv : 0 < degreeOf 1 P) :
    (parts 2 (R.move P)).coeff 0 ≠ 0 := by
  obtain ⟨e,he,hz⟩ := base_nonempty R hi hv
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp 2 he,hz,h]
  rfl
theorem residue_shape (h : m+2 > d+y) (hu : jdeg P ≤ d) (hv : degreeOf 1 P ≤ y)
    (hh : xVar^m ∣ scale P) (he : e ∈ ((parts 2 P).coeff 0).support) :
    m-y ≤ e 0 ∧ e 0 ≤ d ∧ e 1 = 0 := by
  obtain ⟨t,ht,hx,rfl⟩ := parts_support he
  have hq := residue_order hu hv hh ht hx
  have hu' := (jdeg_index ht).trans hu
  simp
  omega
theorem divide_u (h : ∀ e ∈ P.support, n ≤ e 0) : uVar^n ∣ P := by
  rw [P.as_sum]
  refine Finset.dvd_sum fun d hd => ?_
  rw [monomial4]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (h d hd)) _) _) _) _
theorem x_dvd_rest (P : Panel) : xVar ∣ P - (parts 2 P).coeff 0 := by
  have hh : Polynomial.X ∣ parts 2 P - Polynomial.C ((parts 2 P).coeff 0) := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,sub_self]
  have hd := map_dvd (Polynomial.evalRingHom xVar) hh
  rw [map_sub,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C] at hd
  rw [xVar,parts_at] at hd
  exact hd
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyChip -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
theorem at_zero (R : Frame) (F : Polynomial L) (z : L) :
    Polynomial.X ∣ delta R F z ↔ R.hit F z := by
  rw [Polynomial.X_dvd_iff,delta,Polynomial.coeff_sub,Polynomial.taylor_coeff_zero,
    Polynomial.coeff_C_zero,sub_eq_zero,Frame.hit]
theorem at_miss (hs : sample F z P = 0) (hm : ¬ R.hit F z)
    (he : (parts 2 (R.move P)).coeff 0 = uVar^n*Q) :
    Polynomial.X ∣ sample (delta R F z) z Q := by
  have h := map_dvd (sample (delta R F z) z) (x_dvd_rest (R.move P))
  rw [map_sub,moved,hs,map_zero,zero_sub,he,map_mul,map_pow] at h
  rw [show sample (delta R F z) z xVar = Polynomial.X from insert_X ..,
    show sample (delta R F z) z uVar = delta R F z from insert_U ..] at h
  rw [dvd_neg] at h
  rcases Polynomial.prime_X.dvd_or_dvd h with hc|hc
  · exact (hm ((at_zero ..).mp (Polynomial.prime_X.dvd_of_dvd_pow hc))).elim
  exact hc
structure Chip (F : K → Polynomial L) (Γ : Finset K) (R : Frame) (E r : ℕ) where
  W : Panel
  nonzero : W ≠ 0
  valCap : degreeOf 0 W ≤ 2-r
  freeV : degreeOf 1 W = 0
  freeX : degreeOf 2 W = 0
  seed : degreeOf 3 W ≤ E
  miss : ∀ z ∈ Γ, 0 < r → ¬ R.hit (F z) (label z) →
    Polynomial.X ∣ sample (delta R (F z) (label z)) (label z) W
def rho (d y m : ℕ) := m+2-(d+y)
theorem make_chip (hi : Irreducible P) (hu : jdeg P ≤ d)
    (hv : degreeOf 1 P = y) (hy : 0 < y) (he : degreeOf 3 P+d ≤ E)
    (hz : Solves f Γ P) (hh : xVar^m ∣ R.shift P) :
    Nonempty (Chip f Γ R E (rho d y m)) := by
  by_cases ha : m+2 ≤ d+y
  · refine ⟨1,one_ne_zero,?_,?_,?_,?_,?_⟩
    · simp
    · simp
    · simp
    · simp
    intro z hz hs
    unfold rho at hs
    omega
  rw [R.shift_scale] at hh
  let U := (parts 2 (R.move P)).coeff 0
  have hs (e : Exp) (he : e ∈ U.support) : m-y ≤ e 0 ∧ e 0 ≤ d ∧ e 1 = 0 :=
    residue_shape (by omega) ((R.move_jdeg P).trans hu) ((R.move_slope P).trans hv.le) hh he
  obtain ⟨Q,hQ⟩ := divide_u (P := U) (n := m-y) (fun e he => (hs e he).1)
  have hn : U ≠ 0 := base_ne_zero R hi (by omega)
  have hq : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hn : uVar^(m-y)*Q ≠ 0)
  have hbound (i : Fin 4) := deg_dvd i (show Q ∣ U from hQ ▸ dvd_mul_left _ _) hn
  refine ⟨Q,hq,?_,?_,?_,?_,?_⟩
  · have hud : degreeOf 0 U ≤ d := degreeOf_le_iff.mpr fun e he => (hs e he).2.1
    rw [hQ,degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hq,degreeOf_X_self_pow] at hud
    unfold rho
    omega
  · apply Nat.eq_zero_of_le_zero
    exact (hbound _).trans (degreeOf_le_iff.mpr fun e he => (hs e he).2.2.le)
  · exact Nat.eq_zero_of_le_zero ((hbound _).trans (parts_clean 2 _ _).le)
  · exact (hbound _).trans ((parts_other _ _ _ _).trans ((R.move_seed P).trans (by omega)))
  intro z hz' _ hm
  exact at_miss (hz z hz') hm hQ
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyTile -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
abbrev tile (u S : ℕ) := Congruence.plane u 1 S 1
theorem tile_rank (u S : ℕ) : finrank L (tile u S) = S*u := by
  rw [Congruence.plane_rank,one_mul,mul_one]
theorem tile_row (R : Frame) (k : ℕ) (hp : P ∈ box B 0 S h) :
    (parts 2 (R.move P)).coeff k ∈ tile (B+1) (S+B) := by
  apply Congruence.shelf_mem.mpr
  intro e he
  obtain ⟨t,ht,_,rfl⟩ := parts_support he
  obtain ⟨hu,hv,hz⟩ := mem_strip.mp (R.move_strip (box_strip hp)) t ht
  simp
  omega
theorem tile_cap (hp : P ∈ tile u S) (hn : P ≠ 0) :
    degreeOf 0 P < u ∧ degreeOf 1 P = 0 ∧ degreeOf 2 P = 0 ∧ degreeOf 3 P < S := by
  obtain ⟨e,he⟩ := support_nonempty.mpr hn
  have hs := Congruence.shelf_mem.mp hp
  obtain ⟨hu,_,_,hz⟩ := hs e he
  refine ⟨(degreeOf_lt_iff (Nat.zero_lt_of_lt hu)).mpr (fun e he => (hs e he).1),
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_),
    (degreeOf_lt_iff (Nat.zero_lt_of_lt hz)).mpr (fun e he => (hs e he).2.2.2)⟩
  · exact fun e he => Nat.le_of_lt_succ (hs e he).2.1
  exact fun e he => Nat.le_of_lt_succ (hs e he).2.2.1
theorem tile_mem (hu : degreeOf 0 P < u) (hv : degreeOf 1 P ≤ 0)
    (hx : degreeOf 2 P ≤ 0) (hz : degreeOf 3 P < S) : P ∈ tile u S := by
  apply Congruence.shelf_mem.mpr
  intro e he
  exact ⟨(monomial_le_degreeOf 0 he).trans_lt hu,
    Nat.lt_succ_of_le ((monomial_le_degreeOf 1 he).trans hv),
    Nat.lt_succ_of_le ((monomial_le_degreeOf 2 he).trans hx),
    (monomial_le_degreeOf 3 he).trans_lt hz⟩
def Chip.piece (C : Chip f Γ R E r) (l k : ℕ) := uVar^l * C.W^k
theorem Chip.piece_ne (C : Chip f Γ R E r) (l k : ℕ) : C.piece l k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ C.nonzero)
abbrev room (r E B S l k : ℕ) := tile (B+1-(l+k*(2-r))) (S-k*E)
theorem room_fit (C : Chip f Γ R E r) (hp : P ∈ room r E B S l k) :
    C.piece l k * P ∈ tile (B+1) (S+B) := by
  by_cases hn : P = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨hu,hv,hx,hz⟩ := tile_cap hp hn
  have ht (i : Fin 4) : degreeOf i (C.piece l k * P) ≤
      l*degreeOf i uVar+k*degreeOf i C.W+degreeOf i P :=
    (degreeOf_mul_le ..).trans (Nat.add_le_add_right
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..))) _)
  apply tile_mem
  · refine (ht 0).trans_lt ?_
    rw [uVar,degreeOf_X_self,mul_one]
    have := Nat.mul_le_mul_left k C.valCap
    omega
  · refine (ht 1).trans ?_
    simp [C.freeV,hv,uVar,degreeOf_X]
  · refine (ht 2).trans ?_
    simp [C.freeX,hx,uVar,degreeOf_X]
  · refine (ht 3).trans_lt ?_
    simp [uVar,degreeOf_X]
    have := Nat.mul_le_mul_left k C.seed
    omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyPort -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
def row (R : Frame) (j : ℕ) : Panel →ₗ[L] Panel where
  toFun P := (parts 2 (R.move P)).coeff j
  map_add' P Q := by rw [map_add,map_add,Polynomial.coeff_add]
  map_smul' a P := by rw [map_smul,map_smul,AddMonoidAlgebra.coeff_smul_apply,RingHom.id_apply]
def rowMap (R : Frame) (B S h j : ℕ) :
    box B 0 S h →ₗ[L] tile (B+1) (S+B) :=
  ((row R j).comp (box B 0 S h).subtype).codRestrict _ (fun Q => tile_row R j Q.property)
namespace Chip
variable (C : Chip f Γ R E r)
def multiples (B S l k : ℕ) :
    room r E B S l k →ₗ[L] tile (B+1) (S+B) :=
  ((LinearMap.mulLeft L (C.piece l k)).comp (room r E B S l k).subtype).codRestrict _
    (fun P => room_fit C P.property)
theorem multiples_inj (B S l k : ℕ) : Function.Injective (C.multiples B S l k) := by
  intro x y he
  exact Subtype.ext (mul_left_cancel₀ (C.piece_ne l k) (congrArg Subtype.val he))
abbrev Port (B S l k : ℕ) := tile (B+1) (S+B) ⧸ LinearMap.range (C.multiples B S l k)
def test (B S l k h j : ℕ) : box B 0 S h →ₗ[L] C.Port B S l k :=
  (LinearMap.range (C.multiples B S l k)).mkQ.comp (rowMap R B S h j)
theorem test_zero {j : ℕ} {x : box B 0 S h} (hx : C.test B S l k h j x = 0) :
    C.piece l k ∣ (parts 2 (R.move x.val)).coeff j := by
  change (LinearMap.range (C.multiples B S l k)).mkQ (rowMap R B S h j x) = 0 at hx
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨y,hy⟩ := hx
  exact ⟨y.val,congrArg Subtype.val hy.symm⟩
def fee (r E B S l k : ℕ) := (S+B)*(B+1) - (S-k*E)*(B+1-(l+k*(2-r)))
theorem port_rank (B S l k : ℕ) :
    finrank L (C.Port B S l k) = fee r E B S l k := by
  have hc := Submodule.finrank_quotient_add_finrank (LinearMap.range (C.multiples B S l k))
  rw [LinearMap.finrank_range_of_inj (C.multiples_inj B S l k),tile_rank (B+1) (S+B),
    tile_rank (B+1-(l+k*(2-r))) (S-k*E)] at hc
  unfold fee
  rw [← hc,Nat.add_sub_cancel]
abbrev Site (B S m v : ℕ) := ∀ j : Fin (m+v*r), C.Port B S (m+v*r-j.val) (v*r-j.val)
def siteMap (B S m v h : ℕ) : box B 0 S h →ₗ[L] C.Site B S m v :=
  LinearMap.pi fun j => C.test B S (m+v*r-j.val) (v*r-j.val) h j.val
def siteFee (r E B S m v : ℕ) :=
  ∑ j ∈ range (m+v*r), fee r E B S (m+v*r-j) (v*r-j)
theorem site_rank (B S m v : ℕ) :
    finrank L (C.Site B S m v) = siteFee r E B S m v := by
  unfold Site siteFee
  let _ : ∀ j : Fin (m+v*r), Module.Free L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  rw [finrank_pi_fintype,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun j _ => C.port_rank ..)
end Chip
end Tiny
end Pressure
end Quartz71
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyContact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
theorem slot_order (P : Panel) (F : Polynomial L) (z : L) (n : ℕ)
    (hh : ∀ j < n, Polynomial.X^(n-j) ∣ sample F z ((parts 2 P).coeff j)) :
    Polynomial.X^n ∣ sample F z P := by
  conv_rhs => rw [← parts_at 2 P,Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _),map_sum]
  refine Finset.dvd_sum fun j _ => ?_
  rw [map_mul,map_pow]
  have hX : sample F z (MvPolynomial.X 2) = Polynomial.X := insert_X ..
  rw [hX]
  by_cases hj : j < n
  · have hd := mul_dvd_mul (hh j hj) (dvd_refl (Polynomial.X^j))
    rw [← pow_add,Nat.sub_add_cancel hj.le] at hd
    exact hd
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
theorem Chip.order (C : Chip f Γ R E r) {x : box B 0 S h} (y : K) (hy : y ∈ Γ)
    (hx : C.siteMap B S m v h x = 0) :
    (Polynomial.X - Polynomial.C R.α)^((if R.hit (f y) (label y) then m else 0)+v*r) ∣
      sample (f y) (label y) x.val := by
  apply Sheet.remove_taylor
  rw [← moved]
  apply slot_order
  intro j hj
  have hj' : j < m+v*r := by split at hj <;> omega
  have hd := C.test_zero (l := m+v*r-j) (k := v*r-j) (x := x) (j := j)
    (congrFun hx ⟨j,hj'⟩)
  have hs := map_dvd (sample (delta R (f y) (label y)) (label y)) hd
  rw [piece,map_mul,map_pow,map_pow,show sample (delta R (f y) (label y)) (label y)
    uVar = delta R (f y) (label y) from insert_U ..] at hs
  split
  next hh =>
    exact dvd_trans (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ((at_zero ..).mpr hh) _) _) hs
  next hh =>
    rw [zero_add]
    have hr : 0 < r := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn,hh] at hj
    exact dvd_trans (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (C.miss y hy hr hh) _) _) hs
variable {D : I → ℕ}
abbrev SiteTable (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :=
  ∀ i, (T i).Site B S m v
def report (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v h : ℕ) :
    box B 0 S h →ₗ[L] SiteTable T B S m v :=
  LinearMap.pi fun i => (T i).siteMap B S m v h
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 180000
instance Chip.site_free (C : Chip f Γ R E r) (B S m v : ℕ) : Module.Free L (C.Site B S m v) := by
  let _ : ∀ j : Fin (m+v*r), Module.Free L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  unfold Site
  infer_instance
instance Chip.site_finite (C : Chip f Γ R E r) (B S m v : ℕ) : Module.Finite L (C.Site B S m v) := by
  let _ : ∀ j : Fin (m+v*r), Module.Finite L (C.Port B S (m+v*r-j.val) (v*r-j.val)) :=
    fun _ => inferInstance
  unfold Site
  infer_instance
theorem table_rank (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :
    finrank L (SiteTable T B S m v) = ∑ i, Chip.siteFee (D i) E B S m v := by
  let _ : ∀ i : I, Module.Free L ((T i).Site B S m v) := fun _ => inferInstance
  rw [finrank_pi_fintype]
  exact sum_congr rfl (fun i _ => (T i).site_rank ..)
theorem table_solves (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    {x : box B 0 S h} (hn : x.val ≠ 0) (hx : report T B S m v h x = 0)
    (hh : h ≤ m*target + v*∑ i, D i) : Solves f Γ x.val := by
  intro y hy
  by_contra hs
  have hz i := (T i).order (m:=m) (v:=v) y hy (x:=x) (congrFun hx i)
  have hd := degree_floor hg.injective (hg.degree y hy) hs _ hz
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm,← mul_sum] at hd
  exact (box_caps x.property hn).2.2.2.not_ge
    ((hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left m (hg.hits y hy)) _)).trans hd)
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
variable {s a b c : ℕ} {D : I → ℕ}
def pureFee (r s B l k : ℕ) :=
  s*(B+1) - (s-k)*(B+1-(l+k*(2-r)))
def pureSite (r s B m v : ℕ) :=
  ∑ j ∈ range (m+v*r), pureFee r s B (m+v*r-j) (v*r-j)
theorem fee_scale (r s B l k E : ℕ) :
    Chip.fee r E B (s*E) l k ≤ pureFee r s B l k*E+B*(B+1) := by
  unfold Chip.fee pureFee
  rw [add_mul,← Nat.sub_mul,Nat.sub_mul (s*(B+1)),mul_right_comm s E,
    mul_right_comm (s-k) E]
  omega
theorem site_scale (hr : r ≤ 2) (hs : pureSite r s B m v ≤ a+b*r) (E : ℕ) :
    Chip.siteFee r E B (s*E) m v ≤ (a+b*r)*E+(m+2*v)*(B*(B+1)) := by
  unfold Chip.siteFee
  refine (sum_le_sum (s:=range (m+v*r)) (fun j _ => fee_scale r s B (m+v*r-j) (v*r-j) E)).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,card_range]
  have := Nat.mul_le_mul_left v hr
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ (by omega))
theorem site_total (hD : ∀ i, D i ≤ 2)
    (hs : ∀ r ≤ 2, pureSite r s B m v ≤ a+b*r) (E : ℕ) :
    ∑ i, Chip.siteFee (D i) E B (s*E) m v ≤
      (sites*a+b*∑ i,D i)*E + sites*((m+2*v)*(B*(B+1))) := by
  refine (sum_le_sum (s:=univ) (fun i _ => site_scale (hD i) (hs _ (hD i)) E)).trans ?_
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,sum_const_push hi,sum_const_push hi,← mul_sum]
theorem residual_room (hf : 20000 ≤ E)
    (ht : (sites*a+b*c) + 1 ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (he : sites*((m+2*v)*(B*(B+1))) < 20000*n)
    (hh : (sites*a+b*c)+n ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (hz : b ≤ s*cols B 0*v)
    (hd : c ≤ l) :
    (sites*a+b*l)*E+sites*((m+2*v)*(B*(B+1))) <
      s*E*layers B 0 (m*target+v*l) := by
  have h₀ : sites*((m+2*v)*(B*(B+1))) < n*E :=
    he.trans_le (by rw [mul_comm n]; exact Nat.mul_le_mul_right _ hf)
  have h₁ : d₀*weights B 0 ≤ cols B 0*(m*target+v*c) := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he.le,mul_zero] at ht
    omega
  rw [Nat.mul_sub,Nat.le_sub_iff_add_le (Nat.mul_le_mul_left _ h₁)] at hh
  have h₂ := Nat.mul_le_mul_right (l-c) hz
  have h₃ := Nat.mul_le_mul_left s (Miss.layer_floor B 0 (m*target+v*l))
  rw [Nat.mul_sub,Nat.mul_sub] at h₂
  have h₄ : sites*a+b*l+n ≤ s*layers B 0 (m*target+v*l) := by
    rw [mul_add (cols B 0),mul_add s] at hh h₃
    rw [← mul_assoc (cols B 0) v,← mul_assoc s _ c,← mul_assoc s _ v] at hh
    rw [mul_add s,← mul_assoc (cols B 0) v,← mul_assoc s _ l,← mul_assoc s _ v] at h₃
    have hd' := Nat.mul_le_mul_left (s*cols B 0*v) hd
    omega
  rw [mul_right_comm s E]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ h₄)
  rw [add_mul _ n]
  exact Nat.add_lt_add_left h₀ _
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyReg -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
open Germ
variable {e : Exp} {R : Frame} {n k l v r h : ℕ} {F : Polynomial L} {z : L}
open Module
variable {C : Chip f Γ R E r}
variable {s a b c : ℕ} {D : I → ℕ}
instance table_finite (T : ∀ i, Chip f Γ (A i) E (D i)) (B S m v : ℕ) :
    Module.Finite L (SiteTable T B S m v) := by
  unfold SiteTable
  infer_instance
theorem choices {M : Type} [AddCommMonoid M] [Module L M] [Module.Finite L M]
    (F : box B 0 S h →ₗ[L] M) (hc : finrank L M < finrank L (box B 0 S h)) :
    ∃ x : box B 0 S h, x.val ≠ 0 ∧ F x = 0 := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup L
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := F) hc)
  exact ⟨x,fun he => hn (Subtype.ext he),hx⟩
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 300000
theorem table_choose (T : ∀ i, Chip f Γ (A i) E (D i))
    (hc : (∑ i, Chip.siteFee (D i) E B S m v) < S*layers B 0 h) :
    ∃ x : box B 0 S h, x.val ≠ 0 ∧ report T B S m v h x = 0 := by
  exact @choices B S h (SiteTable T B S m v) inferInstance _
    (table_finite T B S m v) (report T B S m v h)
    ((table_rank T B S m v).trans_lt (hc.trans_eq (box_rank B 0 S h).symm))
theorem residual_test (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hB : 2 ≤ B) (hd : B ≤ 450)
    (hh : h ≤ m*target+v*∑ i, D i)
    (hc : (∑ i, Chip.siteFee (D i) E B S m v) < S*layers B 0 h) :
    10000*Γ.card ≤ 10000*B + 10000*(S+B) + 89000*(B-1)*(S+B) := by
  obtain ⟨x,hne,hx⟩ := table_choose T hc
  obtain ⟨hu,hv,he,_⟩ := box_caps x.property hne
  exact hg.values (Subset.refl _) hne (Nat.eq_zero_of_le_zero hv) ((degree0 _).trans hu)
    he.le hB hd (table_solves (x := x) (m := m) (v := v) T hg hne hx hh)
theorem residual_price (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 20000 ≤ E) (hB : 2 ≤ B) (hd : B ≤ 450)
    (hs : ∀ r ≤ 2, pureSite r s B m v ≤ a+b*r)
    (ht : (sites*a+b*c) + 1 ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (he : sites*((m+2*v)*(B*(B+1))) < 20000*n)
    (hh : (sites*a+b*c)+n ≤ s*(cols B 0*(m*target+v*c)-d₀*weights B 0))
    (hz : b ≤ s*cols B 0*v)
    (hc : c ≤ ∑ i, D i) :
    10000*Γ.card ≤ 10000*B + 10000*(s*E+B) + 89000*(B-1)*(s*E+B) :=
  residual_test T hg hB hd le_rfl ((site_total hD hs E).trans_lt (residual_room hf ht he hh hz hc))
theorem pure_31 (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 20000 ≤ E) (hc : 174750 ≤ ∑ i, D i) :
    Γ.card ≤ 13825*E := by
  have hs : ∀ r ≤ 2, pureSite r 51 31 17 7 ≤ 7803+9065*r := by
    intro r hr
    interval_cases r <;> decide +kernel
  have ht := residual_price (n := 600000) T hg hD hf (by decide) (by decide) hs
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) hc
  omega
theorem pure_90 (T : ∀ i, Chip f Γ (A i) E (D i)) (hg : GridData A f Γ)
    (hD : ∀ i, D i ≤ 2) (hf : 20000 ≤ E) (hc : 151700 ≤ ∑ i, D i) :
    Γ.card ≤ 301400*E := by
  have hs : ∀ r ≤ 2, pureSite r 380 90 50 20 ≤ 484500+542470*r := by
    intro r hr
    interval_cases r <;> decide +kernel
  have ht := residual_price (n := 100000000) T hg hD hf (by decide) (by decide) hs
    (by decide +kernel) (by decide) (by decide +kernel) (by decide) hc
  omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyLine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem trunc_line (h : ℕ) (hh : (a+b)*x = a*lo + b*hi) :
    (a+b)*(h-x) ≤ a*(h-lo)+b*(h-hi) := by
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,hh,add_mul]
  omega
theorem layers_line (B w h k : ℕ) (hh : (a+b)*x = a*lo + b*hi) :
    (a+b)*layers B w (h-(k+x)) ≤ a*layers B w (h-(k+lo)) + b*layers B w (h-(k+hi)) := by
  unfold layers
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (a+b),mul_left_comm a,mul_left_comm b,← mul_add,
    show h-(k+x)-d₀*i = h-k-d₀*i-x by omega,
    show h-(k+lo)-d₀*i = h-k-d₀*i-lo by omega,
    show h-(k+hi)-d₀*i = h-k-d₀*i-hi by omega]
  exact Nat.mul_le_mul_left _ (trunc_line _ hh)
theorem line_lift (B w h k : ℕ) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h₀ : a*lo + b*layers B w (h-(k+lo)) + c ≤ z)
    (h₁ : a*hi + b*layers B w (h-(k+hi)) + c ≤ z) :
    a*x + b*layers B w (h-(k+x)) + c ≤ z := by
  by_cases he : lo = hi
  · rwa [show x = lo by omega]
  let u := hi-x
  let v := x-lo
  have hv : 0 < u+v := by unfold u v;omega
  have hm : (u+v)*x = u*lo+v*hi := by
    conv_rhs => rw [show hi = x+u by unfold u;omega, mul_add v,← add_assoc,
      mul_comm v u, add_right_comm (u*lo),← mul_add, show lo+v = x by unfold v;omega]
    rw [add_mul]
  have hf := layers_line B w h k hm
  obtain hh := Nat.add_le_add (Nat.mul_le_mul_left u h₀) (Nat.mul_le_mul_left v h₁)
  apply Nat.le_of_mul_le_mul_left _ hv
  refine le_trans ?_ ((add_mul u v z).symm ▸ hh : _ ≤ (u+v)*z)
  rw [mul_add (u+v),mul_add (u+v),mul_left_comm (u+v) a,hm,mul_left_comm (u+v) b]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left b hf) _) _) ?_
  exact le_of_eq (by ring)
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyBlend -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem mix_width (he : e ≤ E) (hs : 1 ≤ k) (hE : 5000000 ≤ E)
    (hl : (k-1)*a+k*b+c ≤ k*d+(k-1)*y)
    (hh : k*a+k*b+c ≤ k*d+k*y)
    (hc : B*(b+y) < c*5000000) :
    (k*E-e)*a+(k*E+B)*b < k*E*d+(k*E-e-B)*y := by
  have hm := Nat.add_le_add (Nat.mul_le_mul_left e hl) (Nat.mul_le_mul_left (E-e) hh)
  have hm' : (k*E-e)*a+k*E*b+c*E ≤ k*E*d+(k*E-e)*y := by
    have ha : e*(k-1)+(E-e)*k=k*E-e := by
      rw [Nat.mul_sub,Nat.sub_mul,mul_one,mul_comm E k]
      have h₁ := Nat.mul_le_mul_left e hs
      rw [mul_one] at h₁
      have h₂ := Nat.mul_le_mul_right k he
      rw [mul_comm E k] at h₂
      omega
    have hf : e*k+(E-e)*k=k*E := by rw [← add_mul,Nat.add_sub_of_le he,mul_comm]
    conv_lhs => rw [← ha, ← hf, show c*E = e*c+(E-e)*c by rw [← add_mul,Nat.add_sub_of_le he,mul_comm]]
    conv_rhs => rw [← ha, ← hf]
    convert hm using 1 <;> ring
  have h₀ := hc.trans_le (Nat.mul_le_mul_left c hE)
  rw [mul_add] at h₀
  rw [add_mul,Nat.sub_mul (k*E-e) B]
  omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyRay -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
def extra (d y a : ℕ) := (d-y-a)*d₀
def limit (d y a : ℕ) := (d-a)*sites - extra d y a
structure Fare where
  base : ℕ
  cost : ℕ
  rho : ℕ
structure Rule where
  d : ℕ
  y : ℕ
  a : ℕ
  cap : ℕ
  B : ℕ
  w : ℕ
  m : ℕ
  s : ℕ
  lo : ℕ
  hi : ℕ
  lower : Fare
  upper : Fare
namespace Rule
variable (R : Rule)
def h := R.m*target
def n := R.y*R.B+(R.d-R.y)*R.w
def columns := layers R.B R.w R.h
def left (x : ℕ) := layers (R.B-R.d) (R.w-R.y) (R.h-(R.d*d₀+x))
def full := sites*area R.B R.w R.m
def sub := sites*area (R.B-R.d) (R.w-R.y) R.m
def margin := R.B*(R.full+R.sub)/5000000+1
def slot (T : Fare) (u j : ℕ) : Prop :=
  1000*(R.s*area R.B R.w R.m) ≤
    T.base+T.cost*cost R.a R.y j+T.rho*rho R.d R.y j+
    1000*(u*area (R.B-R.d) (R.w-R.y) (R.m-j))
def edge (T : Fare) (u x : ℕ) : Prop :=
  T.cost*x + (1000*u)*R.left x +
    (sites*T.base + T.cost*extra R.d R.y R.a + T.rho*R.cap + 1000*R.margin) ≤
      1000*(R.s*R.columns)
def good (T : Fare) (u : ℕ) : Prop :=
  (∀ j ≤ R.d+R.y, R.slot T u j) ∧ R.edge T u R.lo ∧ R.edge T u R.hi
def regular (z : ℕ) : Prop :=
  R.d ≤ R.B ∧ R.y ≤ R.w ∧ 1 ≤ R.s ∧ 2 ≤ R.n ∧ R.n ≤ 450 ∧
  10000*R.n + 10000*R.n + 89000*(R.n-1)*R.n ≤ 10000*5000000 ∧
  10000*(R.y*R.s+R.w) + 89000*(R.n-1)*(R.y*R.s+R.w) + 10000 ≤ 10000*z
structure Checked (z : ℕ) : Prop where
  valid : R.regular z
  low : R.good R.lower (R.s-1)
  high : R.good R.upper R.s
variable {R} {T : Fare}
theorem good.interior (hc : R.good T u)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) : R.edge T u x :=
  line_lift (R.B-R.d) (R.w-R.y) R.h (R.d*d₀) hlo hhi hc.2.1 hc.2.2
theorem good.upper_bound (hc : R.good T u)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) :
    u*R.left x+R.s*R.full+R.margin ≤ R.s*R.columns+u*savings q R.d R.y R.B R.w R.m := by
  have hs := sum_le_sum (s:=univ) (fun i _ => hc.1 _ (hq i))
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [sum_const_push hi,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const_push hi,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at hs
  have he := hc.interior hlo hhi
  unfold edge at he
  have hk' := Nat.mul_le_mul_left T.cost hk
  rw [mul_add] at hk'
  have hr' := Nat.mul_le_mul_left T.rho hr
  rw [mul_left_comm sites 1000,mul_left_comm sites R.s] at hs
  rw [mul_assoc 1000 u] at he
  unfold full savings
  omega
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyRing -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
theorem savings_sub (q : I → ℕ) (R : Rule) :
    savings q R.d R.y R.B R.w R.m ≤ R.sub := by
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [savings,sub,← sum_const_push hi]
  exact sum_le_sum fun i _ => Plan.area_mono (Nat.sub_le _ _)
theorem below_margin (R : Rule) (q : I → ℕ) :
    R.B*(R.full+savings q R.d R.y R.B R.w R.m) < R.margin*5000000 := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left R.B (Nat.add_le_add_left (savings_sub q R) _)) ?_
  unfold margin
  omega
theorem Checked.pays (hc : R.Checked z)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) (hx : R.d*d₀+x ≤ ht P)
    (he : degreeOf 3 P ≤ E) (hE : 5000000 ≤ E) :
    budget P q R.d R.y R.B R.w R.m (R.s*E) := by
  have hh := mix_width he hc.valid.2.2.1 hE (hc.low.upper_bound hq hr hk hlo hhi)
    (hc.high.upper_bound hq hr hk hlo hhi) (R.below_margin q)
  exact lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (layers_mono (Nat.sub_le_sub_left hx R.h))) _) hh
theorem regular.price (hr : R.regular z) (hE : 5000000 ≤ E)
    (hc : let t := R.y*(R.s*E)+R.w*E+R.n
          10000*k ≤ 10000*R.n+10000*t+89000*(R.n-1)*t) :
    k ≤ z*E := by
  obtain ⟨_,_,_,_,_,ha,hb⟩ := hr
  have hh := Nat.mul_le_mul_right E hb
  have he := ha.trans (Nat.mul_le_mul_left 10000 hE)
  rw [add_mul,add_mul,mul_assoc 10000,mul_assoc _ (R.y*R.s+R.w),
    mul_assoc 10000 z,add_mul,mul_assoc R.y] at hh
  dsimp only at hc
  rw [mul_add 10000 _ R.n,mul_add _ _ R.n] at hc
  omega
theorem Checked.apply (hc : R.Checked z) (hg : GridData A f Γ)
    (hi : Irreducible P) (hu : jdeg P = R.d) (hv : degreeOf 1 P = R.y)
    (hy : 0 < R.y) (hh : Exact A P q) (hz : Solves f Γ P)
    (hq : ∀ i, q i ≤ R.d+R.y)
    (hr : ∑ i, rho R.d R.y (q i) ≤ R.cap)
    (hk : ∑ i, cost R.a R.y (q i) ≤ x+extra R.d R.y R.a)
    (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) (hx : R.d*d₀+x ≤ ht P)
    (he : degreeOf 3 P ≤ E) (hE : 5000000 ≤ E) :
    Γ.card ≤ z*E := by
  have h := hc.valid
  exact h.price hE (reach hg hi hu hv hy hh hz he h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1
    (hc.pays hq hr hk hlo hhi hx he hE))
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyCheck -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
open Deck.Adjust.Round
def slotTest (R : Rule) (T : Fare) (u j : ℕ) : Bool :=
  decide (1000*(R.s*rows R.w R.m (R.B+1)) ≤
    T.base+T.cost*cost R.a R.y j+T.rho*rho R.d R.y j+
    1000*(u*rows (R.w-R.y) (R.m-j) (R.B-R.d+1)))
def edgeTest (R : Rule) (T : Fare) (u x : ℕ) : Bool :=
  let b := rows R.w R.m (R.B+1)
  let w := rows (R.w-R.y) R.m (R.B-R.d+1)
  let k := R.B*(sites*b+sites*w)/5000000+1
  decide (T.cost*x + (1000*u)*R.left x +
    (sites*T.base + T.cost*extra R.d R.y R.a + T.rho*R.cap + 1000*k) ≤
      1000*(R.s*R.columns))
def test (R : Rule) (T : Fare) (u : ℕ) : Bool :=
  (List.range (R.d+R.y+1)).all (R.slotTest T u) && R.edgeTest T u R.lo && R.edgeTest T u R.hi
theorem edge_test {T : Fare} (hc : R.edgeTest T u x) : R.edge T u x := by
  rw [edgeTest] at hc
  simpa only [edge,margin,full,sub,quick] using of_decide_eq_true hc
theorem by_test {T : Fare} (hc : R.test T u) : R.good T u := by
  simp only [test,Bool.and_eq_true,List.all_eq_true] at hc
  refine ⟨?_,edge_test hc.1.2,edge_test hc.2⟩
  intro j hj
  have hh := hc.1.1 j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [slotTest] at hh
  simpa only [slot,quick] using of_decide_eq_true hh
theorem by_tests (hv : R.regular z)
    (h₁ : R.test R.lower (R.s-1)) (h₂ : R.test R.upper R.s) : R.Checked z :=
  ⟨hv,by_test h₁,by_test h₂⟩
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyDuo -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c220 : Rule := ⟨2,2,0,174750,29,7,22,10,0,524288,⟨5051396,1293604,271198⟩,⟨3892662,1437338,301331⟩⟩
theorem c220_ok : c220.Checked 13825 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c320 : Rule := ⟨3,2,0,174750,33,7,25,7,0,655361,⟨5128834,955166,484834⟩,⟨3603639,1114361,565639⟩⟩
theorem c320_ok : c320.Checked 13825 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c321a : Rule := ⟨3,2,1,174750,28,7,21,9,0,349400,⟨5042143,1069858,185072⟩,⟨4097411,1203590,208206⟩⟩
theorem c321a_ok : c321a.Checked 13825 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c321b : Rule := ⟨3,2,1,174750,28,7,21,9,349401,524288,⟨6064000,48000,696000⟩,⟨5247000,54000,783000⟩⟩
theorem c321b_ok : c321b.Checked 13825 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyTri -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c330 : Rule := ⟨3,3,0,151700,47,14,36,38,0,786432,⟨65819155,16803423,3142288⟩,⟨60180860,17257570,3227215⟩⟩
theorem c330_ok : c330.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c430 : Rule := ⟨4,3,0,151700,47,12,36,35,0,917505,⟨61838248,12705876,5654124⟩,⟨56965844,13079578,5820422⟩⟩
theorem c430_ok : c430.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c431 : Rule := ⟨4,3,1,151700,47,12,35,35,0,786432,⟨67033443,12463279,2268360⟩,⟨62715308,12829846,2335077⟩⟩
theorem c431_ok : c431.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c440 : Rule := ⟨4,4,0,151700,47,12,36,21,0,1048576,⟨50130084,6729972,1225014⟩,⟨45811588,7066471,1286264⟩⟩
theorem c440_ok : c440.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyTall -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c530 : Rule := ⟨5,3,0,151700,112,25,83,29,0,1048578,⟨331003508,60222164,0⟩,⟨271168132,62372956,0⟩⟩
theorem c530_ok : c530.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c531 : Rule := ⟨5,3,1,151700,112,25,83,29,0,917505,⟨347433996,60544002,25107998⟩,⟨288185426,62706287,26004713⟩⟩
theorem c531_ok : c531.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyHigh -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c532a : Rule := ⟨5,3,2,151700,103,23,76,33,0,602500,⟨360002873,58256564,10855719⟩,⟨316006837,60077082,11194960⟩⟩
theorem c532a_ok : c532a.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c532b : Rule := ⟨5,3,2,151700,103,23,73,33,602501,786432,⟨443240000,672000,37632000⟩,⟨406560000,693000,38808000⟩⟩
theorem c532b_ok : c532b.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyEnd -/
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z k c e lo hi : ℕ}
namespace Rule
variable {R : Rule}
def c540 : Rule := ⟨5,4,0,151700,47,11,35,19,0,1179649,⟨43632311,5062563,2137437⟩,⟨39980549,5343817,2256183⟩⟩
theorem c540_ok : c540.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
def c541 : Rule := ⟨5,4,1,151700,75,19,56,29,0,1048576,⟨188935140,26978287,4878856⟩,⟨171084610,27941797,5053101⟩⟩
theorem c541_ok : c541.Checked 385000 := by
  apply by_tests
  · unfold regular; decide +kernel
  · decide +kernel
  · decide +kernel
end Rule
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyChoose -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
def Small (d y : ℕ) : Prop :=
  (y=2 ∧ 2 ≤ d ∧ d ≤ 3) ∨ (3 ≤ y ∧ y ≤ 4 ∧ y ≤ d ∧ d ≤ 5)
def cap (y : ℕ) := if y = 2 then 174750 else 151700
def charge (y : ℕ) := if y = 2 then 13825 else 385000
theorem choose_rule (hs : Small d y) (ha : a+y ≤ d) (hx : x ≤ limit d y a) :
    ∃ R : Rule, R.Checked (charge y) ∧ R.d = d ∧ R.y = y ∧ R.a = a ∧
      R.cap = cap y ∧ R.lo ≤ x ∧ x ≤ R.hi := by
  unfold Small at hs
  have hy : y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hy with rfl | rfl | rfl
  · have h₀ : (d = 2 ∧ a = 0) ∨ (d = 3 ∧ a = 0) ∨ (d = 3 ∧ a = 1) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c220,Rule.c220_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c320,Rule.c320_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · by_cases hh : x ≤ 349400
      · exact ⟨Rule.c321a,Rule.c321a_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hh⟩
      exact ⟨Rule.c321b,Rule.c321b_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge hh,hx⟩
  · have h₀ : (d = 3 ∧ a = 0) ∨ (d = 4 ∧ a = 0) ∨ (d = 4 ∧ a = 1) ∨ (d = 5 ∧ a = 0) ∨ (d = 5 ∧ a = 1) ∨ (d = 5 ∧ a = 2) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c330,Rule.c330_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c430,Rule.c430_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c431,Rule.c431_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c530,Rule.c530_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c531,Rule.c531_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · by_cases hh : x ≤ 602500
      · exact ⟨Rule.c532a,Rule.c532a_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hh⟩
      exact ⟨Rule.c532b,Rule.c532b_ok,rfl,rfl,rfl,rfl,Nat.lt_of_not_ge hh,hx⟩
  · have h₀ : (d = 4 ∧ a = 0) ∨ (d = 5 ∧ a = 0) ∨ (d = 5 ∧ a = 1) := by omega
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Rule.c440,Rule.c440_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c540,Rule.c540_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
    · exact ⟨Rule.c541,Rule.c541_ok,rfl,rfl,rfl,rfl,Nat.zero_le _,hx⟩
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyPiece -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
theorem height_ge (P : Panel) : jdeg P*d₀ ≤ ht P := by
  by_contra! h
  have he : jdeg P ≤ jdeg P - 1 := by
    refine jdeg_le.mpr fun d hd => ?_
    have hm := height_index hd
    unfold grade at hm
    unfold d₀ at *
    omega
  unfold d₀ at h
  omega
theorem cost_cap (hq : ∀ i, q i ≤ d+y) (ha : a+y ≤ d) :
    ∑ i, cost a y (q i) ≤ (d-a)*sites := by
  have hi : Fintype.card I = sites := by rw [IRSProfile.card_index]
  rw [mul_comm,← sum_const_push hi]
  refine sum_le_sum fun i _ => ?_
  have := hq i
  unfold cost
  omega
theorem level_arithmetic (ha : a+y ≤ d) {L T : ℕ}
    (hh : T ≤ L-d₀*(a+y)) (hx : d*d₀ ≤ L) (hc : T ≤ (d-a)*sites) :
    ∃ x ≤ limit d y a, d*d₀+x ≤ L ∧ T ≤ x+extra d y a := by
  refine ⟨min (L-d*d₀) (limit d y a),min_le_right ..,?_,?_⟩
  · exact (Nat.add_le_add_left (min_le_left ..) _).trans (Nat.add_sub_of_le hx).le
  unfold limit extra d₀ at *
  omega
theorem cost_level (ha : a+y ≤ d) (hq : ∀ i, q i ≤ d+y)
    (hh : ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y)) (hu : jdeg P = d) :
    ∃ x ≤ limit d y a, d*d₀+x ≤ ht P ∧
      ∑ i, cost a y (q i) ≤ x+extra d y a := by
  have hx := height_ge P
  rw [hu] at hx
  exact level_arithmetic ha hh hx (cost_cap hq ha)
theorem via_rule (hg : GridData A f Γ) (hi : Irreducible P) (hs : Small d y)
    (hu : jdeg P = d) (hv : degreeOf 1 P = y) (hy : 0 < y)
    (he : degreeOf 3 P ≤ E) (hE : 5000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) (hq : ∀ i, q i ≤ d+y)
    (hr : ∑ i, rho d y (q i) ≤ cap y)
    (ha : a+y ≤ d) (hk : ∑ i, cost a y (q i) ≤ ht P-d₀*(a+y)) :
    Γ.card ≤ charge y*E := by
  obtain ⟨x,hx,hd,hc⟩ := cost_level ha hq hk hu
  obtain ⟨R,hR,hd',hy',ha',hc',hlo,hhi⟩ := choose_rule hs ha hx
  refine hR.apply hg hi (hu.trans hd'.symm) (hv.trans hy'.symm)
    (hy.trans_eq hy'.symm) hh hz ?_ ?_ ?_ hlo hhi ?_ he hE
  · rw [hd',hy']; exact hq
  · rw [hd',hy',hc']; exact hr
  · rw [ha',hy',hd']; exact hc
  · rw [hd']; exact hd
theorem via_chip (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = d) (hv : degreeOf 1 P = y) (hy : 0 < y)
    (he : degreeOf 3 P+d ≤ E) (hE : 5000000 ≤ E)
    (hh : Exact A P q) (hz : Solves f Γ P) (hq : ∀ i, q i ≤ d+y)
    (hr : cap y ≤ ∑ i, rho d y (q i)) :
    Γ.card ≤ charge y*E := by
  let D i := rho d y (q i)
  let T : ∀ i, Chip f Γ (A i) E (D i) := fun i =>
    Classical.choice (make_chip hi hu.le hv hy he hz (hh.vanish i))
  have hD (i : I) : D i ≤ 2 := by unfold D rho; have := hq i; omega
  unfold cap at hr
  unfold charge
  split
  next he =>
    rw [ite_eq_left he] at hr
    exact pure_31 T hg hD (by omega) hr
  next he =>
    rw [ite_eq_right he] at hr
    exact (pure_90 T hg hD (by omega) hr).trans (Nat.mul_le_mul_right _ (by decide))
theorem piece (hg : GridData A f Γ) (hi : Irreducible P)
    (hs : Small (jdeg P) (degreeOf 1 P))
    (he : degreeOf 3 P+jdeg P ≤ E) (hE : 5000000 ≤ E)
    (hz : Solves f Γ P) : Γ.card ≤ charge (degreeOf 1 P)*E := by
  have hy : 0 < degreeOf 1 P := by unfold Small at hs; omega
  by_cases hs' : Γ.card ≤ 10*E+30
  · unfold charge
    split <;> omega
  obtain ⟨q,hq,hh⟩ := exact_profile A hi le_rfl hy
  rcases le_total (cap (degreeOf 1 P)) (∑ i, rho (jdeg P) (degreeOf 1 P) (q i)) with hr|hr
  · exact via_chip hg hi rfl rfl hy he hE hh hz hq hr
  obtain ⟨a,ha,hk⟩ := total_cost hg hh hi.ne_zero rfl (Nat.le_of_add_right_le he)
    (not_le.mp hs')
  exact via_rule hg hi hs rfl rfl hy (Nat.le_of_add_right_le he) hE hh hz hq hr ha hk
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyShift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
open Switch
variable {J : Switch} {n : ℕ}
theorem rev_spec (h : J.Base) : J.rev.map2.Respects inc J.back := by
  refine ⟨fun a => (h.back_spec.ground a).symm,h.back_spec.x.symm,h.back_spec.z.symm,?_,?_⟩
  · change inc (J.B * uVar + -J.G) = inc J.F * J.back uVar
    rw [back_u,backU,map_add,map_mul,map_neg,← sub_eq_add_neg,mul_div_cancel₀ _ (inc_ne h.fn)]
  · change inc (J.F * (pderiv 2 J.B * uVar + J.B * vVar + pderiv 2 (-J.G)) -
      pderiv 2 J.F * (J.B * uVar + -J.G)) = inc J.F ^ 2 * J.back vVar
    rw [back_v,backV,backU]
    simp only [map_sub,map_add,map_mul,map_neg]
    have hf := inc_ne h.fn
    field_simp
    ring
theorem recover (h : J.Base) (hx : jdeg P+degreeOf 1 P ≤ n) :
    J.rev.map2.lift n (J.map2.lift n P) = J.F^n * (J.B^n * P) := by
  apply IsFractionRing.injective Panel FieldP
  have he := h.base_linear
  have hx' : jdeg (J.map2.lift n P)+degreeOf 1 (J.map2.lift n P) ≤ n :=
    (Nat.add_le_add (he.jet n P) (he.slope n P)).trans hx
  change inc _ = inc _
  rw [(rev_spec h).read hx',h.back_spec.read hx,map_mul,map_mul,map_pow,map_pow]
  change inc J.F ^ n * (J.back J.B^n * inc P) = _
  rw [fixed_base _ h.b]
theorem exact_slope (h : J.Base) (hn : P ≠ 0) (hx : jdeg P+degreeOf 1 P ≤ n) :
    degreeOf 1 (J.map2.lift n P) = degreeOf 1 P := by
  apply le_antisymm (h.base_linear.slope _ _)
  refine le_trans ?_ (h.revBase.base_linear.slope n _)
  rw [recover h hx,degreeOf_mul_eq (pow_ne_zero _ h.fn)
    (mul_ne_zero (pow_ne_zero _ h.bn) hn),degreeOf_mul_eq (pow_ne_zero _ h.bn) hn]
  omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyLawRow -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
namespace LawRow
abbrev vLaw : Law := MvPolynomial.X 1
variable {i : Fin 4} {F : Law} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Law →ₐ[XField] Polynomial Law :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Law →+* Polynomial Law)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Law) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : XField) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Law) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Law) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Law) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Law) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
theorem parts_nonzero {F : Law} {i : Fin 4} (h : F ≠ 0) :
    ∃ n, (parts i F).coeff n ≠ 0 := by
  by_contra! hh
  have he : parts i F = 0 := by apply Polynomial.ext; intro n; simp only [hh,Polynomial.coeff_zero]
  exact h ((parts_at i F).symm.trans (by rw [he,Polynomial.eval_zero]))
theorem parts_add (F G : Law) (i : Fin 4) (n : ℕ) :
    (parts i (F+G)).coeff n = (parts i F).coeff n + (parts i G).coeff n := by
  rw [map_add,Polynomial.coeff_add]
theorem parts_mul {G : Law} (F : Law) (h : degreeOf i G = 0) (n : ℕ) :
    (parts i (F*G)).coeff n = (parts i F).coeff n * G := by
  rw [map_mul,parts_free h,Polynomial.coeff_mul_C]
open Matrix
open scoped Matrix
namespace Syl
variable {P Q : Law} {x w d y n m : ℕ}
abbrev Cells (w y : ℕ) := Fin w ⊕ Fin y
def spin (P Q : Law) (i : Cells w y) : Law :=
  match i with
  | .inl a => vLaw^a.val*P
  | .inr a => vLaw^a.val*Q
def ix (i : Cells w y) := (finSumFinEquiv i).val
def mat (P Q : Law) (w y : ℕ) : Matrix (Cells w y) (Cells w y) Law :=
  Matrix.of fun i j => (parts 1 (spin P Q i)).coeff (ix j)
theorem entry (i j : Cells w y) :
    mat P Q w y i j = (parts 1 (spin P Q i)).coeff (ix j) := rfl
theorem rank_v (P : Law) (n : ℕ) : degreeOf 1 (vLaw^n*P) ≤ n+degreeOf 1 P := by
  refine (degreeOf_mul_le ..).trans ?_
  refine Nat.add_le_add_right ((degreeOf_pow_le ..).trans ?_) _
  simp [vLaw]
theorem short (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (parts 1 (spin P Q i)).natDegree < w+y := by
  refine lt_of_le_of_lt (parts_degree ..) ?_
  cases i with
  | inl a => exact lt_of_le_of_lt (rank_v ..) (by omega)
  | inr a => exact lt_of_le_of_lt (rank_v ..) (by omega)
theorem write_row (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (i : Cells w y) :
    (∑ j : Cells w y, mat P Q w y i j * vLaw^(ix j)) = spin P Q i := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' (parts 1 (spin P Q i)) (short hp hq i)
  have he := congrArg (Polynomial.eval vLaw) hh
  rw [parts_at] at he
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X] at he
  rw [← Fin.sum_univ_eq_sum_range] at he
  rw [← Equiv.sum_comp finSumFinEquiv] at he
  exact he.symm
theorem dependence (hd : (mat P Q w y).det = 0) :
    ∃ u : Cells w y → Law, u ≠ 0 ∧ (∀ i, degreeOf 1 (u i) = 0) ∧
      u ᵥ* mat P Q w y = 0 := by
  obtain ⟨z,hz,hz'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  obtain ⟨n,hn⟩ := parts_nonzero (i := 1) hi
  refine ⟨fun j => (parts 1 (z j)).coeff n,fun h => hn (congrFun h i),
    fun _ => parts_clean ..,?_⟩
  ext j : 1
  have ht := congrArg (fun f => (parts 1 f).coeff n) (congrFun hz' j)
  simp only [vecMul,dotProduct,Pi.zero_apply,map_sum,slot_sum,map_zero,Polynomial.coeff_zero] at ht ⊢
  rw [← ht]
  exact sum_congr rfl fun k _ => (parts_mul (z k) (parts_clean ..) n).symm
def collapse (u : Fin n → Law) := ∑ i, u i * vLaw^i.val
theorem read_collapse {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (j : Fin n) : (parts 1 (collapse u)).coeff j.val = u j := by
  rw [collapse,map_sum,slot_sum,sum_eq_single_of_mem j (mem_univ _)]
  · rw [map_mul,parts_free (h _),map_pow,vLaw,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro i _ hi
  rw [map_mul,parts_free (h _),map_pow,vLaw,parts,aeval_X,ite_eq_left rfl,
      Polynomial.coeff_C_mul_X_pow]
  split
  next he => exact False.elim (hi (by omega))
  rfl
theorem collapse_zero {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hh : collapse u = 0) (j : Fin n) : u j = 0 := by
  rw [← read_collapse h j,hh,map_zero,Polynomial.coeff_zero]
theorem collapse_degree {u : Fin n → Law} (h : ∀ i, degreeOf 1 (u i) = 0)
    (hn : 0 < n) : degreeOf 1 (collapse u) < n := by
  rw [collapse,degreeOf_eq_sup]
  apply lt_of_le_of_lt (b := n-1) _ (by omega)
  refine Finset.sup_le_iff.mpr fun t ht => ?_
  obtain ⟨i,_,hm⟩ := mem_biUnion.mp (support_sum ht)
  have he := rank_v (u i) i.val
  rw [mul_comm, h i] at he
  exact (monomial_le_degreeOf 1 hm).trans (by omega)
theorem det_ne (hi : Irreducible P) (hp : degreeOf 1 P = y) (hy : 0 < y)
    (hq : degreeOf 1 Q ≤ w) (hn : ¬P ∣ Q) : (mat P Q w y).det ≠ 0 := by
  intro hd
  obtain ⟨u,hu,hv,hm⟩ := dependence hd
  have h₀ : ∑ i, u i * spin P Q i = 0 := by
    simp_rw [← write_row hp.le hq,mul_sum,← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← sum_mul]
    exact mul_eq_zero_of_left (congrFun hm j) _
  have he : collapse (u ∘ Sum.inl)*P + collapse (u ∘ Sum.inr)*Q = 0 := by
    rw [Fintype.sum_sum_type] at h₀
    simpa only [collapse,sum_mul,mul_assoc,Function.comp_apply,spin] using h₀
  have hl : P ∣ collapse (u ∘ Sum.inr)*Q := by
    rw [show collapse (u ∘ Sum.inr)*Q = -(collapse (u ∘ Sum.inl)*P) from
      eq_neg_of_add_eq_zero_right he]
    exact dvd_neg.mpr (dvd_mul_left ..)
  have hr := (irreducible_iff_prime.mp hi).dvd_or_dvd hl |>.resolve_right hn
  have h₂ (i : Fin y) : degreeOf 1 ((u ∘ Sum.inr) i) = 0 := hv _
  have hz : collapse (u ∘ Sum.inr) = 0 := by
    by_contra h
    have hh : degreeOf 1 P ≤ degreeOf 1 (collapse (u ∘ Sum.inr)) := by
      obtain ⟨G,hG⟩ := hr
      rw [hG] at h ⊢
      rw [degreeOf_mul_eq hi.ne_zero (right_ne_zero_of_mul h)]
      omega
    rw [hp] at hh
    exact (collapse_degree h₂ hy).not_ge hh
  rw [hz,zero_mul,add_zero] at he
  have hz' := (mul_eq_zero.mp he).resolve_right hi.ne_zero
  exact hu (funext fun i => by
    cases i with
    | inl j => exact collapse_zero (u := u ∘ Sum.inl) (fun _ => hv _) hz' j
    | inr j => exact collapse_zero h₂ hz j)
theorem det_zero {R : Type} [CommRing R] [IsDomain R] (f : Law →+* R)
    (hy : 0 < y) (hp : degreeOf 1 P ≤ y) (hq : degreeOf 1 Q ≤ w) (h₀ : f P = 0)
    (h₁ : f Q = 0) : f (mat P Q w y).det = 0 := by
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun j => f vLaw ^ ix j,?_,?_⟩
  · intro he
    have hh := congrFun he (finSumFinEquiv.symm ⟨0,by omega⟩)
    simp [ix] at hh
  ext i : 1
  have hz := congrArg f (write_row hp hq i)
  have hs : f (spin P Q i) = 0 := by cases i <;> simp [spin,h₀,h₁]
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply,
      map_sum,map_mul,map_pow,hs] at hz
  exact hz
def raw (P Q : Law) (i : Cells w y) : Law := Sum.elim (fun _ => P) (fun _ => Q) i
def tilt (i : Cells w y) : ℕ := Sum.elim Fin.val Fin.val i
theorem spin_eq (i : Cells w y) : spin P Q i = vLaw^(tilt i) * raw P Q i := by
  cases i <;> rfl
theorem seed_bound (i j : Cells w y) :
    degreeOf 2 (mat P Q w y i j) ≤ degreeOf 2 (raw P Q i) := by
  rw [entry,spin_eq]
  refine (parts_other ..).trans ((degreeOf_mul_le ..).trans ?_)
  refine (Nat.add_le_add_right (degreeOf_pow_le ..) _).trans ?_
  simp [vLaw,degreeOf_X_of_ne]
variable {i : Fin 4} {B J : ℕ}
theorem term_degree (h : ∀ σ : Equiv.Perm (Cells w y),
    (∀ j, mat P Q w y (σ j) j ≠ 0) → ∑ j, degreeOf i (mat P Q w y (σ j) j) ≤ n) :
    degreeOf i (mat P Q w y).det ≤ n := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun σ _ => ?_)
  by_cases hh : ∀ j, mat P Q w y (σ j) j ≠ 0
  · refine (degreeOf_mul_le ..).trans ?_
    rw [← map_intCast (MvPolynomial.C : XField →+* Law),degreeOf_C,zero_add]
    exact (degreeOf_prod_le ..).trans (h σ hh)
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  rw [prod_eq_zero (f := fun i => mat P Q w y (σ i) i) (mem_univ j) hj,mul_zero,degreeOf_zero]
  exact Nat.zero_le _
theorem term_raw (c : Law → ℕ) (P Q : Law) (w y : ℕ) :
    ∑ i : Cells w y, c (raw P Q i) = w*c P + y*c Q := by
  rw [Fintype.sum_sum_type]
  simp [raw]
theorem degree_V (P Q : Law) (w y : ℕ) : degreeOf 1 (mat P Q w y).det = 0 := by
  refine Nat.eq_zero_of_le_zero (term_degree fun σ _ => ?_)
  simp only [entry,parts_clean,sum_const_zero,le_refl]
theorem degree_Z (hp : degreeOf 2 P ≤ n) (hq : degreeOf 2 Q ≤ m) :
    degreeOf 2 (mat P Q w y).det ≤ y*m+w*n := by
  refine term_degree fun σ _ => ?_
  have hh := sum_le_sum (s := (univ : Finset (Cells w y))) fun j _ =>
    seed_bound (P := P) (Q := Q) (σ j) j
  rw [Equiv.sum_comp σ (fun i => degreeOf 2 (raw P Q i)),term_raw] at hh
  rw [Nat.add_comm]
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_left w hp) (Nat.mul_le_mul_left y hq))
end Syl
end LawRow
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyAffine -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
abbrev FieldL := FractionRing Law
abbrev readLaw := algebraMap Law FieldL
abbrev scalar : XField →+* FieldL := readLaw.comp MvPolynomial.C
def symbol (i : Fin 4) := readLaw (MvPolynomial.X i)
abbrev read : Panel →+* FieldL := readLaw.comp embed
theorem readLaw_ne (h : H ≠ 0) : readLaw H ≠ 0 :=
  (map_ne_zero_iff readLaw (IsFractionRing.injective ..)).mpr h
theorem read_ne (h : P ≠ 0) : read P ≠ 0 := readLaw_ne (embed_ne h)
theorem read_u : read uVar = symbol 0 := by rw [read,RingHom.comp_apply,embed_U]; rfl
theorem read_v : read vVar = symbol 1 := by rw [read,RingHom.comp_apply,embed_V]; rfl
theorem read_z : read zVar = symbol 3 := by rw [read,RingHom.comp_apply,embed_Z]; rfl
def lawAt (u v : FieldL) : Law →+* FieldL :=
  eval₂Hom scalar ![u,v,symbol 2,symbol 3]
def seedAt (u v : FieldL) : Law →+* FieldL :=
  eval₂Hom scalar ![u,v,symbol 3,symbol 3^p]
def panelAt (u v : FieldL) : Panel →+* FieldL := (lawAt u v).comp embed
@[simp] theorem lawAt_C (u v : FieldL) (a : XField) :
    lawAt u v (MvPolynomial.C a) = scalar a := eval₂Hom_C ..
@[simp] theorem lawAt_X (u v : FieldL) (j : Fin 4) :
    lawAt u v (MvPolynomial.X j) = ![u,v,symbol 2,symbol 3] j := eval₂Hom_X' ..
@[simp] theorem seedAt_C (u v : FieldL) (a : XField) :
    seedAt u v (MvPolynomial.C a) = scalar a := eval₂Hom_C ..
@[simp] theorem seedAt_X (u v : FieldL) (j : Fin 4) :
    seedAt u v (MvPolynomial.X j) = ![u,v,symbol 3,symbol 3^p] j := eval₂Hom_X' ..
theorem panelAt_u (u v : FieldL) : panelAt u v uVar = u := by
  rw [panelAt,RingHom.comp_apply,embed_U,lawAt_X]; rfl
theorem panelAt_v (u v : FieldL) : panelAt u v vVar = v := by
  rw [panelAt,RingHom.comp_apply,embed_V,lawAt_X]; rfl
theorem panelAt_x (u v : FieldL) : panelAt u v xVar = read xVar := by
  rw [panelAt,read,RingHom.comp_apply,RingHom.comp_apply,embed_X,lawAt_C];rfl
theorem panelAt_z (u v : FieldL) : panelAt u v zVar = read zVar := by
  rw [panelAt,RingHom.comp_apply,embed_Z,lawAt_X,read_z];rfl
theorem panelAt_C (u v : FieldL) (a : L) : panelAt u v (MvPolynomial.C a) = read (MvPolynomial.C a) := by
  rw [panelAt,read,RingHom.comp_apply,RingHom.comp_apply,embed_C,lawAt_C];rfl
theorem panelAt_fixed (u v : FieldL) (hp : jdeg P = 0) : panelAt u v P = read P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have hx := (jdeg_index hd).trans hp.le
  rw [monomial4,show d 0 = 0 by omega,show d 1 = 0 by omega,pow_zero,pow_zero]
  simp only [map_mul,map_one,map_pow,panelAt_x,panelAt_z,panelAt_C]
end Line
end Tiny
end Pressure
end Quartz71
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyPack -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
variable {u v c b : FieldL}
theorem law_monomial {T : Type} [CommRing T] (f : XField →+* T) (d : Exp) (a : XField)
    (u v x z : T) : eval₂Hom f ![u,v,x,z] (monomial d a) =
    f a * (u^d 0*v^d 1*x^d 2*z^d 3) := by
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
  rfl
theorem pack_row {T : Type} [CommRing T] (f : XField →+* T) (d : Exp) (a : XField)
    (u v x z : T) : eval₂Hom f ![u,v,x,z] (monomial (packExp d) a) =
    eval₂Hom f ![u,v,z,z^p] (monomial d a) := by
  rw [law_monomial,law_monomial,packExp0,packExp1,packExp2,packExp3,pow_zero,mul_one,
    tag,pow_add,pow_mul,mul_assoc (u ^ d 0 * v ^ d 1)]
theorem law_pack (H : Law) (u v : FieldL) :
    lawAt u v (pack H) = seedAt u v H := by
  rw [pack,reindex,map_sum]
  conv_rhs => rw [H.as_sum,map_sum]
  exact sum_congr rfl fun d _ => pack_row scalar d (H.coeff d) u v (symbol 2) (symbol 3)
theorem law_fixed (v : FieldL) (hv : degreeOf 1 H = 0) :
    lawAt (symbol 0) v H = readLaw H := by
  apply MvPolynomial.hom_congr_vars (f₁:=lawAt (symbol 0) v)
    (f₂:=readLaw) (p₁:=H) _ _ rfl
  · ext c : 1
    exact lawAt_C _ _ c
  intro j hj _
  have h : j ≠ 1 := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hv
  rw [lawAt_X]
  fin_cases j <;> first | rfl | contradiction
theorem seed_ne (v : FieldL) (hn : H ≠ 0) (hv : degreeOf 1 H = 0)
    (ha : degreeOf 2 H < p) : seedAt (symbol 0) v H ≠ 0 := by
  rw [← law_pack,law_fixed _ (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le))]
  exact readLaw_ne (pack_ne ha hn)
theorem along_aux {T : Type} [Field T] (f : XField →+* T) (a c b x z : T)
    (hh : ∀ u, eval₂Hom f ![u,c*u+b,x,z] H = 0) :
    OnLine H (eval₂Hom f ![a,c*a+b,x,z]) := by
  let ρ : Law →+* T := eval₂Hom f ![a,c*a+b,x,z]
  have hm : ρ.comp MvPolynomial.C = f := by
    ext t : 1
    exact eval₂Hom_C ..
  refine ⟨c,b,?_,?_⟩
  · rw [eval₂Hom_X',eval₂Hom_X'];rfl
  intro u
  rw [hm,eval₂Hom_X',eval₂Hom_X']
  exact hh u
theorem along (hh : ∀ u, seedAt u (c*u+b) H = 0) :
    OnLine H (seedAt (symbol 0) (c*symbol 0+b)) :=
  along_aux scalar (symbol 0) c b (symbol 3) (symbol 3 ^ p) hh
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyObstruct -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
variable {u v c b : FieldL}
theorem eliminated (hi : Irreducible H) (hv : degreeOf 1 H = y) (hy : 0 < y)
    (ha : degreeOf 2 H ≤ a) (hR : ¬H ∣ G) (hvR : degreeOf 1 G ≤ w)
    (haR : degreeOf 2 G ≤ n) :
    ∃ D : Law, D ≠ 0 ∧ degreeOf 1 D = 0 ∧ degreeOf 2 D ≤ y*n+w*a ∧
      ∀ ρ : Law →+* FieldL, ρ H = 0 → ρ G = 0 → ρ D = 0 :=
  ⟨(LawRow.Syl.mat H G w y).det,LawRow.Syl.det_ne hi hv hy hvR hR,
    LawRow.Syl.degree_V ..,LawRow.Syl.degree_Z ha haR,
    fun ρ => LawRow.Syl.det_zero ρ hy hv.le hvR⟩
theorem obstruction (line : LineLaw) (hi : Irreducible H)
    (hx : jetDegree H = 5) (hv : degreeOf 1 H = 3) (ha : degreeOf 2 H ≤ 11000)
    (hh : ∀ u, seedAt u (c*u+b) H = 0) : False := by
  obtain ⟨R,hR,hvR,haR,hG⟩ := line hi hx hv ha
  obtain ⟨D,hn,hd,he,hf⟩ := eliminated hi hv (by decide) ha hR hvR haR
  let ρ := seedAt (symbol 0) (c*symbol 0+b)
  exact seed_ne _ hn hd (he.trans_lt (by decide)) (hf ρ
    (hh (symbol 0)) (hG ρ (along hh)))
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyRoot -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem piece_linear {i : Fin 4} (hi : degreeOf i P ≤ 1) :
    P = (parts i P).coeff 0 + (parts i P).coeff 1 * MvPolynomial.X i := by
  have hh : (parts i P).natDegree < 2 := Nat.lt_succ_of_le ((parts_degree i P).trans hi)
  conv_lhs => rw [← parts_at i P,Polynomial.eval_eq_sum_range' hh]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
theorem coeff_free {i : Fin 4} (hi : i = 0 ∨ i = 1) (hp : jdeg P ≤ 1) :
    jdeg ((parts i P).coeff 1) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply jdeg_le.mpr
  intro t ht
  obtain ⟨e,he,hv,rfl⟩ := parts_support ht
  have hh := (jdeg_index he).trans hp
  rcases hi with rfl|rfl <;> simp <;> omega
theorem constant_low (hp : jdeg P ≤ 1) : jdeg ((parts 1 P).coeff 0) ≤ 1 := by
  apply jdeg_le.mpr
  intro t ht
  obtain ⟨e,he,hv,rfl⟩ := parts_support ht
  have hh := (jdeg_index he).trans hp
  simp
  omega
theorem line_root (hp : jdeg P ≤ 1) (hv : degreeOf 1 P = 1) :
    ∃ c b : FieldL, ∀ u, panelAt u (c*u+b) P = 0 := by
  let R := (parts 1 P).coeff 0
  let V := (parts 1 P).coeff 1
  let U := (parts 0 R).coeff 1
  let T₀ := (parts 0 R).coeff 0
  have hR : jdeg R ≤ 1 := constant_low hp
  have hV : jdeg V = 0 := coeff_free (Or.inr rfl) hp
  have hU : jdeg U = 0 := coeff_free (Or.inl rfl) hR
  have hZ : jdeg T₀ = 0 := by
    have h₀ := parts_clean 0 R 0
    have h₁ := (parts_other R 0 1 0).trans (parts_clean 1 P 0).le
    apply Nat.eq_zero_of_le_zero
    apply jdeg_le.mpr
    intro e he
    exact Nat.add_le_add (degreeOf_le_iff.mp h₀.le e he) (degreeOf_le_iff.mp h₁ e he)
  have hne : P ≠ 0 := by rintro rfl; simp at hv
  have hnv : read V ≠ 0 := read_ne (show V ≠ 0 by unfold V;rw [← hv];exact part_exists _ hne)
  have hs : P = R + V * vVar := piece_linear hv.le
  have hr : R = T₀ + U * uVar := piece_linear ((degree0 R).trans hR)
  refine ⟨-read U / read V,-read T₀ / read V,?_⟩
  intro u
  rw [hs,hr,map_add,map_mul,map_add,map_mul,panelAt_u,panelAt_v,
    panelAt_fixed _ _ hZ,panelAt_fixed _ _ hU,panelAt_fixed _ _ hV]
  field_simp
  ring
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyProduct -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
open Switch
theorem rev_rev (J : Switch) : J.rev.rev = J := by
  cases J
  simp [Switch.rev]
theorem product (hj : J.Base) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hb : jdeg (P*Q)+degreeOf 1 (P*Q) ≤ n) :
    J.map2.lift (jdeg P+degreeOf 1 P) P ∣ J.map2.lift n (P*Q) := by
  have ha : J.map2.Respects inc J.rev.back := by simpa only [rev_rev] using rev_spec hj.revBase
  let i := jdeg P+degreeOf 1 P
  have h : i + (jdeg Q+degreeOf 1 Q) ≤ n := by
    rw [show jdeg (P*Q) = jdeg P+jdeg Q from weightedTotalDegree_mul _ _ _ hp hq,
      degreeOf_mul_eq hp hq] at hb
    unfold i
    omega
  have hQ : jdeg Q+degreeOf 1 Q ≤ n-i := by omega
  refine ⟨J.map2.lift (n-i) Q, ?_⟩
  apply IsFractionRing.injective Panel FieldP
  change inc _ = inc _
  rw [ha.read hb,map_mul,map_mul,ha.read le_rfl,ha.read hQ,
    show inc J.map2.D^n = inc J.map2.D^i * inc J.map2.D^(n-i)
      by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  unfold i
  ring
def legal (P : Panel) : Prop :=
  ∀ C : Panel, C ∣ P → jdeg C ≤ 1 → degreeOf 1 C = 1 → False
theorem raw_vanish {b : XField} (hb : b ≠ 0)
    (he : embed P = MvPolynomial.C b * pack H)
    (hj : J.Base) {u v : FieldL}
    (hs : panelAt u v (J.F^n * (J.B^n*P)) = 0) : seedAt u v H = 0 := by
  rw [map_mul,map_mul,map_pow,map_pow,panelAt_fixed _ _ hj.f,panelAt_fixed _ _ hj.b] at hs
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
    (pow_ne_zero _ (read_ne hj.fn)))).resolve_left (pow_ne_zero _ (read_ne hj.bn))
  rw [panelAt,RingHom.comp_apply,he,map_mul,law_pack,lawAt_C] at hh
  exact (mul_eq_zero.mp hh).resolve_left (readLaw_ne (C_ne_zero.mpr hb))
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyExclude -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem no_line (line : LineLaw) (hi : Irreducible H)
    (hx : jetDegree H = 5) (hv : degreeOf 1 H = 3) (ha : degreeOf 2 H ≤ 11000)
    {b : XField} (hb : b ≠ 0) (he : embed P = MvPolynomial.C b * pack H)
    (hj : J.Base) (hn : P ≠ 0) (hk : jdeg P + degreeOf 1 P ≤ n) :
    legal (J.map2.lift n P) := by
  intro Q hq hu hv'
  let U := J.rev.map2.lift (jdeg Q+degreeOf 1 Q) Q
  have hd := hj.lift_ne hn hk
  obtain ⟨W,hW⟩ := hq
  have hq' : Q*W ≠ 0 := hW ▸ hd
  have hm := hj.base_linear
  have hc : jdeg (Q*W)+degreeOf 1 (Q*W) ≤ n := by
    rw [← hW]
    exact (Nat.add_le_add (hm.jet _ _) (hm.slope _ _)).trans hk
  have h₁ : U ∣ J.F^n * (J.B^n*P) := by
    rw [← recover hj hk,hW]
    exact product hj.revBase (left_ne_zero_of_mul hq') (right_ne_zero_of_mul hq') hc
  have h₂ : degreeOf 1 U = 1 :=
    (exact_slope hj.revBase (left_ne_zero_of_mul hq') le_rfl).trans hv'
  obtain ⟨c,t,hct⟩ := line_root ((hj.revBase.base_linear.jet _ _).trans hu) h₂
  apply obstruction (c := c) (b := t) line hi hx hv ha
  intro u
  apply raw_vanish hb he hj (n := n)
  have hm := map_dvd (panelAt u (c*u+t)) h₁
  rwa [hct u,zero_dvd_iff] at hm
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyExact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem tag_unique (hm : degreeOf 2 H < p) :
    Set.InjOn packExp (H.support : Set Exp4) := by
  intro u hu v hv he
  have hs (j : Fin 4) := DFunLike.congr_fun he j
  have h₀ := hs 0
  have h₁ := hs 1
  have h₃ := hs 3
  simp only [packExp0,packExp1,packExp3] at h₀ h₁ h₃
  exact tag_inj (i := v 0) (j := v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
    (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem exact_pack (hm : degreeOf 2 H < p) : degreeOf 1 (pack H) = degreeOf 1 H := by
  apply le_antisymm (pack_degree1 H)
  apply degreeOf_le_iff.mpr
  intro u hu
  have hc := reindex_coeff (H := H) (tag_unique hm) hu
  have he : packExp u ∈ (pack H).support :=
    mem_support_iff.mpr (hc.trans_ne (mem_support_iff.mp hu))
  simpa only [packExp1] using monomial_le_degreeOf 1 he
theorem lifted_slope {b : XField} (hb : b ≠ 0) (he : embed P = MvPolynomial.C b * pack H)
    (hm : degreeOf 2 H < p) (hn : H ≠ 0) (hs : degreeOf 1 P ≤ degreeOf 1 (pack H)) :
    degreeOf 1 P = degreeOf 1 H := by
  have hv := embed_deg P 1
  rw [he,degreeOf_mul_eq (C_ne_zero.mpr hb) (pack_ne hm hn),degreeOf_C,zero_add] at hv
  exact (le_antisymm hs hv).trans (exact_pack hm)
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyLight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
theorem entries_five_low (hn : H ≠ 0) (hm : degreeOf 3 H = 0) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hv d hd)
  have hh := slice_low_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem low_quadratic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1)
    (hm : degreeOf 3 H = 0) (hx : jetDegree H ≤ 2)
    (hc : Counts g Γ H) : Γ.card ≤ 4009 * seedDegree H + 23 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Allowed f l (anchor i) (symbol r i) (seedDegree H) := by
    exact allowed_of_value5 (f := f) (a := l) (entries_five_low hn hm le_rfl hx hv)
      (fun z => entries_apply le_rfl hx hv (hc z z.property)) _ _
  unfold Allowed at ht
  choose A hx hy hw using ht
  exact h.station_count hΓ A hx hy fun z hz i => hw i ⟨z,hz⟩
def Light (f : K → Polynomial L) (Γ : Finset K) : Prop :=
  ∀ {Δ : Finset K}, Δ ⊆ Γ → ∀ {P : Panel}, P ≠ 0 → degreeOf 1 P ≤ 1 → jdeg P ≤ 2 →
    Solves f Δ P → Δ.card ≤ 4009*(degreeOf 3 P+2)+23
theorem light (ht : Transfer J f g t) (h : Input r g t B V F a w) :
    Light (raw f) t := by
  intro Δ hs P hn hv hu hf
  let Q := J.map2.lift (jdeg P+degreeOf 1 P) P
  have hc := ht.toBase.base_linear
  have hd : degreeOf 3 Q ≤ degreeOf 3 P+2 :=
    (ht.toBase.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
      (Nat.add_le_add_left hu _)
  have hq : Q ≠ 0 := ht.toBase.lift_ne hn le_rfl
  have he := low_quadratic h hs (place_ne hq)
    ((place_deg₁ _).trans ((hc.slope _ _).trans hv)) (place_deg₃ _)
    ((place_jdeg _).trans ((hc.jet _ _).trans hu)) (place_count (ht.back hs hf))
  exact he.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ((place_seed _).trans hd)) _)
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyCost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
structure FieldData (A : I → Frame) (f : K → Polynomial L) (Γ : Finset K) : Prop where
  grid : GridData A f Γ
  low : Light f Γ
  weak : ∀ E, 42614129160 ≤ E → WeakPrices f Γ E
theorem FieldData.mono (h : FieldData A f Γ) (hΔ : Δ ⊆ Γ) : FieldData A f Δ :=
  ⟨h.grid.mono hΔ,fun {_} hs => h.low (hs.trans hΔ),
    fun E hE {_} hs => h.weak E hE (hs.trans hΔ)⟩
def weight (P : Panel) := degreeOf 3 P + 5000000*degreeOf 1 P
theorem weight_mul (hp : P ≠ 0) (hq : Q ≠ 0) : weight (P*Q) = weight P+weight Q := by
  rw [weight,weight,weight,degreeOf_mul_eq hp hq,degreeOf_mul_eq hp hq]
  omega
theorem find_slope (hv : 0 < degreeOf 1 P) :
    ∃ Q : Panel, Q ∣ P ∧ Irreducible Q ∧ 0 < degreeOf 1 Q := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hv
  | unit u hu =>
    have he := deg_dvd 1 (hu.dvd : u ∣ (1 : Panel)) one_ne_zero
    simp at he
    omega
  | mul Q J hQ hJ ih =>
    rw [degreeOf_mul_eq hJ.ne_zero hQ] at hv
    by_cases he : 0 < degreeOf 1 J
    · exact ⟨J,dvd_mul_right ..,hJ,he⟩
    obtain ⟨R,hR,hi,hr⟩ := ih (by omega)
    exact ⟨R,dvd_mul_of_dvd_right hR _,hi,hr⟩
theorem split_solves (hs : Solves f Γ (P*Q)) :
    ∃ Δ ⊆ Γ, ∃ Ω ⊆ Γ, Solves f Δ P ∧ Solves f Ω Q ∧ Δ.card+Ω.card=Γ.card := by
  let Δ := Γ.filter fun z => sample (f z) (label z) P = 0
  let Ω := Γ.filter fun z => ¬sample (f z) (label z) P = 0
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hΩ : Ω ⊆ Γ := filter_subset ..
  refine ⟨Δ,hΔ,Ω,hΩ,fun _ hz => (mem_filter.mp hz).2,?_,card_filter_add_card_filter_not _⟩
  intro z hz
  have he := hs z (hΩ hz)
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (mem_filter.mp hz).2
theorem scalar (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hu : jdeg P ≤ 5) (hv : degreeOf 1 P = 0) (hz : 13825 ≤ z) :
    Γ.card ≤ z*weight P+1024 := by
  have hc := hg.grid.values (Subset.refl _) hn hv ((degree0 P).trans hu) le_rfl
    (by decide) (by decide) hf
  have hh := Nat.mul_le_mul_right (weight P) hz
  unfold weight at *
  omega
theorem strong (hg : FieldData A f Γ) (hi : Irreducible P) (hf : Solves f Γ P)
    (hs : Small (jdeg P) (degreeOf 1 P)) (hz : 13825 ≤ z)
    (hh : 2 < degreeOf 1 P → 385000 ≤ z) :
    Γ.card ≤ z*weight P := by
  have hp : 2 ≤ degreeOf 1 P ∧ jdeg P ≤ 5 := by unfold Small at hs;omega
  have hc : charge (degreeOf 1 P) ≤ z := by unfold charge;split <;> omega
  refine (piece hg.grid hi hs ?_ ?_ hf).trans (Nat.mul_le_mul_right _ hc)
  · unfold weight;omega
  unfold weight;omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyNear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
theorem near_prime (hg : FieldData A f Γ) (hi : Irreducible P) (hf : Solves f Γ P)
    (hp : 0 < degreeOf 1 P) (hv : degreeOf 1 P ≤ 4)
    (hu : jdeg P ≤ degreeOf 1 P+1) (hz : 13825 ≤ z)
    (hh : 2 < degreeOf 1 P → 385000 ≤ z) :
    Γ.card ≤ z*weight P := by
  by_cases h₁ : degreeOf 1 P = 1
  · have hc := hg.low (Subset.refl _) hi.ne_zero h₁.le (by omega) hf
    refine le_trans ?_ (Nat.mul_le_mul_right (weight P) hz)
    unfold weight;omega
  have hm := degree1 P
  exact strong hg hi hf (by unfold Small; omega) hz hh
theorem near_count (n : ℕ) (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (he : degreeOf 1 P = n) (hv : n ≤ 4) (hu : jdeg P ≤ n+1) (hz : 13825 ≤ z)
    (hh : 2 < n → 385000 ≤ z) : Γ.card ≤ z*weight P+1024 := by
  induction n using Nat.strong_induction_on generalizing Γ P with
  | ind n ih =>
    by_cases hp : 0 < degreeOf 1 P
    · obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope hp
      have hR := right_ne_zero_of_mul hn
      have hm := degree1 Q
      have hk := degree1 R
      rw [degreeOf_mul_eq hi.ne_zero hR] at he
      rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
      obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
      have hc := near_prime (hg.mono hΔ) hi h₁ hQ (by omega) (by omega) hz (by omega)
      have hd := ih (degreeOf 1 R) (by omega) (hg.mono hΩ) hR h₂ rfl (by omega)
        (by omega) (by omega)
      rw [weight_mul hi.ne_zero hR,mul_add]
      omega
    exact scalar hg hn hf (by omega) (by omega) hz
theorem near_pair (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P ≤ 2) (hu : jdeg P ≤ 3) :
    Γ.card ≤ 13825*weight P+411250000000000 := by
  by_cases hp : degreeOf 1 P ≤ 1
  · let E := max 42614129160 (degreeOf 3 P + 3)
    have ht : 42614129160 ≤ E := le_max_left ..
    have hc := hg.grid.full ht (hg.weak E ht) hn hp hu (le_max_right ..) hf
    unfold E at hc
    unfold weight;omega
  exact (near_count _ hg hn hf rfl (by omega) (by omega) le_rfl (by omega)).trans
    (Nat.add_le_add_left (by decide) _)
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyWhole -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
def whole (y m : ℕ) := if y = 2 then 13825*m+1024 else
  max (385000*m+1024) (13825*m+822500000000000)
theorem fifth (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = 3) (hu : jdeg P ≤ 5) (hl : Line.legal P) :
    Γ.card ≤ whole 3 (weight P) := by
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show 0 < degreeOf 1 P by omega)
  have hR := right_ne_zero_of_mul hn
  have hm := degree1 Q
  have hk := degree1 R
  rw [degreeOf_mul_eq hi.ne_zero hR] at hv
  rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
  obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
  rw [whole,ite_eq_right (by decide),weight_mul hi.ne_zero hR,mul_add,mul_add]
  by_cases hz : degreeOf 1 Q = 3
  · have hc := strong (hg.mono hΔ) hi h₁ (by unfold Small;omega)
      (show 13825 ≤ 385000 by decide) (by omega)
    have hd := scalar (hg.mono hΩ) hR h₂ (by omega) (by omega) (show 13825 ≤ 385000 by decide)
    omega
  have hl₁ : ¬(jdeg Q ≤ 1 ∧ degreeOf 1 Q = 1) := fun he => hl Q (dvd_mul_right ..) he.1 he.2
  have hl₂ : ¬(jdeg R ≤ 1 ∧ degreeOf 1 R = 1) := fun he => hl R (dvd_mul_left ..) he.1 he.2
  have hc := near_pair (hg.mono hΔ) hi.ne_zero h₁ (by omega) (by omega)
  have hd := near_pair (hg.mono hΩ) hR h₂ (by omega) (by omega)
  omega
theorem all_count (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = y) (hu : jdeg P ≤ d) (hs : Small d y)
    (hl : d = 5 → y = 3 → Line.legal P) :
    Γ.card ≤ whole y (weight P) := by
  unfold Small at hs
  by_cases hy : y = 2
  · rw [whole,ite_eq_left hy]
    exact near_count y hg hn hf hv (by omega) (by omega) le_rfl (by omega)
  by_cases hx : d = 5 ∧ y = 3
  · rw [hx.2]
    exact fifth hg hn hf (by omega) (by omega) (hl hx.1 hx.2)
  rw [whole,ite_eq_right hy]
  exact le_max_of_le_left (near_count y hg hn hf hv (by omega) (by omega) (by decide) (by omega))
theorem final_count (hy : y ≤ 4) (hb : 1 ≤ b)
    (he : e ≤ 2130706433*b+11010+5000000*y) (hc : n ≤ whole y e) :
    n ≤ (if y = 2 then 14000 else 400000)*(2130706433*b+30100) := by
  unfold whole at hc
  split at hc
  next h => rw [ite_eq_left h];omega
  next h => rw [ite_eq_right h];omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyAngular -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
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
theorem angular (line : LineLaw) (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hs : Small (jetDegree H) (degreeOf 1 H))
    (ha : degreeOf 2 H ≤ 11000) (hc : Counts g Γ H) :
    ∃ Q : Panel, Q ≠ 0 ∧ Solves (raw f) Γ Q ∧ degreeOf 1 Q = degreeOf 1 H ∧
      jdeg Q ≤ jetDegree H ∧ degreeOf 3 Q ≤ seedDegree H+10 ∧
      (jetDegree H = 5 → degreeOf 1 H = 3 → Line.legal Q) := by
  have hm : degreeOf 2 H < p := ha.trans_lt (by decide)
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hi.ne_zero) h₀.symm
  have hv := Line.lifted_slope hb h₀ hm hi.ne_zero h₂
  have hu := h₁.trans (pack_jdeg H)
  have hx : jdeg P+degreeOf 1 P ≤ 10 := by unfold Small at hs; omega
  have hr := ht.toBase.revBase
  let Q := J.rev.map2.lift 10 P
  have he : degreeOf 3 Q ≤ degreeOf 3 P+10 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,hr.lift_ne hp hx,?_,(exact_slope hr hp hx).trans hv,
    (hr.base_linear.jet _ _).trans hu,
    he.trans (Nat.add_le_add_right (h₃.trans (pack_degree3 H)) _),
    fun hl hv' => Line.no_line line hi hl hv' ha hb h₀ hr hp hx⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  apply (hr.fit_spec hh).zero hx
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem field_data (ho : Output B V F g f w t)
    (h : Input r g t B V F a w) : FieldData (frame r B V F w) (raw f) t := by
  have ht := bank_transfer h ho
  refine ⟨?_,light ht h,fun _ hE => ht.weakPrices h hE⟩
  exact ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz => ho.degree h hz,
    fun _ hz => ho.hits h hz,ht.valuePrices h⟩
theorem direct (line : LineLaw) (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hs : Small (jetDegree H) (degreeOf 1 H))
    (ha : degreeOf 2 H ≤ 11000) (hb : 1 ≤ b) (he : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) :
    Γ.card ≤ (if degreeOf 1 H = 2 then 14000 else 400000)*(2130706433*b+30100) := by
  obtain ⟨f,ho⟩ := output_exists h
  obtain ⟨Q,hq,hf,hv,hu,hd,hl⟩ := angular line (bank_transfer h ho) hΓ hi hs ha hc
  have hg := (field_data ho h).mono hΓ
  have hw := all_count hg hq hf hv hu hs hl
  apply final_count _ hb _ hw
  · unfold Small at hs; omega
  unfold seedDegree Soft.Twist.p at hd
  unfold weight
  omega
end Tiny
end Pressure
end Quartz71
end
end

/- IrisLineParts -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {i : Fin 4} {F : Law} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Law →ₐ[XField] Polynomial Law :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Law →+* Polynomial Law)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Law) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : XField) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Law) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Law) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Law) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Law) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
variable {P : Law} {e : Fin 4 →₀ ℕ}
theorem parts_at_exp (i : Fin 4) (he : e ∈ P.support) :
    ((parts i P).coeff (e i)).coeff (e.erase i) = P.coeff e := by
  conv_lhs => rw [as_sum P,map_sum,slot_sum,coeff_sum]
  rw [sum_eq_single_of_mem e he]
  · rw [parts_mono,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
  intro t _ ht
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    intro hh
    apply ht
    ext j
    by_cases hj : j = i
    · subst j;exact h.symm
    simpa only [Finsupp.erase_ne hj] using DFunLike.congr_fun hh j
  rfl
theorem part_exists (i : Fin 4) (hn : P ≠ 0) :
    ((parts i P).coeff (degreeOf i P)) ≠ 0 := by
  obtain ⟨e,he,hw⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hn)
    (fun d => d i)
  rw [degreeOf_eq_sup,hw]
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp i he,h]
  rfl
theorem parts_degree_exact (i : Fin 4) (hn : P ≠ 0) :
    (parts i P).natDegree = degreeOf i P :=
  le_antisymm (parts_degree i P) (Polynomial.le_natDegree_of_ne_zero (part_exists i hn))
end Iris71.Line
end
end

/- IrisLineSlice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
def specialize (a : XField) : Law →+* Law :=
  (Polynomial.evalRingHom (C a)).comp (parts 0).toRingHom
def atSite (H : Law) (a : XField) (n : ℕ) : Law :=
  specialize a ((parts 1 H).coeff n)
theorem spec_C (a b : XField) : specialize a (C b) = C b :=
  by rw [specialize,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,parts_free (degreeOf_C ..),Polynomial.coe_evalRingHom,Polynomial.eval_C]
theorem spec_X (a : XField) (j : Fin 4) :
    specialize a (MvPolynomial.X j) = if j = 0 then C a else MvPolynomial.X j := by
  by_cases h : j = 0 <;> simp [specialize,parts,h]
theorem spec_degree (a : XField) (i : Fin 4) (H : Law) :
    degreeOf i (specialize a H) ≤ if i = 0 then 0 else degreeOf i H := by
  change degreeOf i ((parts 0 H).eval _) ≤ _
  rw [Polynomial.eval_eq_sum_range]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun k _ =>
    (degreeOf_mul_le ..).trans ?_)
  rw [← map_pow,degreeOf_C,add_zero]
  split
  next h => subst i; exact (parts_clean ..).le
  exact parts_other ..
theorem site_free (H : Law) (a : XField) (n : ℕ) :
    degreeOf 0 (atSite H a n) = 0 ∧ degreeOf 1 (atSite H a n) = 0 := by
  unfold atSite
  exact ⟨Nat.eq_zero_of_le_zero (spec_degree _ 0 _),
    Nat.eq_zero_of_le_zero ((spec_degree _ 1 _).trans_eq (by simp [parts_clean]))⟩
theorem site_height (H : Law) (a : XField) (n : ℕ) :
    degreeOf 2 (atSite H a n) ≤ degreeOf 2 H :=
  (spec_degree a 2 _).trans (by rw [ite_eq_right (by decide)]; exact parts_other ..)
theorem somewhere {P : Polynomial Law} (hp : P ≠ 0) : ∃ a : XField, P.eval (C a) ≠ 0 := by
  by_contra! h
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  let _ : Infinite XField := Infinite.of_injective _ (RatFunc.algebraMap_injective K1_14.L)
  exact (Set.infinite_range_of_injective
    (C_injective _ _ : Function.Injective (C : XField →+* Law))).mono (by
      rintro _ ⟨a,rfl⟩;exact h a)
theorem two_sites (hn : H ≠ 0) (hy : degreeOf 1 H = 3) :
    ∃ a b : XField, b ≠ a ∧ atSite H a 3 ≠ 0 ∧ atSite H b 3 ≠ 0 := by
  let P := parts 0 ((parts 1 H).coeff 3)
  have hp : P ≠ 0 := by
    intro h
    apply part_exists 1 hn
    rw [hy,←parts_at 0 ((parts 1 H).coeff 3),show parts 0 _ = 0 from h,Polynomial.eval_zero]
  obtain ⟨a,ha⟩ := somewhere hp
  obtain ⟨b,hb⟩ := somewhere (mul_ne_zero hp (Polynomial.X_sub_C_ne_zero (C a)))
  rw [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hb
  exact ⟨a,b,fun h => sub_ne_zero.mp (right_ne_zero_of_mul hb) (congrArg C h),ha,
    left_ne_zero_of_mul hb⟩
end Iris71.Line
end
end

/- IrisLineStem -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
def rootAt (ρ : Law →+* T) (a : XField) (c d : T) := c * ρ (C a) + d
def lineMap (ρ : Law →+* T) (v w : T) : Law →+* T :=
  eval₂Hom (ρ.comp MvPolynomial.C)
    ![v,w,ρ (MvPolynomial.X 2),ρ (MvPolynomial.X 3)]
theorem specialize_eval (ρ : Law →+* T) (a : XField) (w : T) (H : Law) :
    (parts 1 H).eval₂ (ρ.comp (specialize a)) w = lineMap ρ (ρ (C a)) w H := by
  have he : (Polynomial.eval₂RingHom (ρ.comp (specialize a)) w).comp
      (parts 1).toRingHom = lineMap ρ (ρ (C a)) w := by
    ext i
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        parts_free (degreeOf_C ..),Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,spec_C,
        lineMap,eval₂Hom_C]
    fin_cases i <;> simp [lineMap,parts,spec_X]
  exact DFunLike.congr_fun he H
def stem (H : Law) (a : XField) (i j : Fin 3) : Law :=
  if i = 2 then -atSite H a j else if j.val = i.val+1 then atSite H a 3 else 0
theorem stem_eval (hy : degreeOf 1 H = 3)
    (h : ∀ u : T, lineMap ρ u (c*u+d) H = 0) (a : XField) (i : Fin 3) :
    (∑ j : Fin 3, ρ (stem H a i j) * (rootAt ρ a c d)^j.val) =
      ρ (atSite H a 3) * rootAt ρ a c d * (rootAt ρ a c d)^i.val := by
  have hh := h (ρ (C a))
  rw [← specialize_eval,Polynomial.eval₂_eq_sum_range' _ (n:=4)
    ((parts_degree 1 H).trans_lt (by omega))] at hh
  change (∑ j ∈ range 4, ρ (atSite H a j) * (rootAt ρ a c d)^j) = 0 at hh
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero] at hh
  fin_cases i <;> simp [Fin.sum_univ_three,stem]
  · ring
  · linear_combination -hh
end Iris71.Line
end
end

/- IrisLineMatrix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
abbrev Pair := Fin 3 × Fin 3
def lead (H : Law) (a b : XField) :=
  (C b-C a) * atSite H a 3 * atSite H b 3
def side (H : Law) (a b : XField) (i j : Pair) : Law :=
  if j.2 = i.2 then (C b-MvPolynomial.X 0)*atSite H b 3*stem H a i.1 j.1 else 0
def traceAt (H : Law) (a b : XField) (i j : Pair) :=
  side H a b i j - side H b a i.swap j.swap
def block (H : Law) (a b : XField) : Matrix Pair Pair Law :=
  Matrix.of fun i j => (if j = i then lead H a b * MvPolynomial.X 1 else 0) - traceAt H a b i j
def pairVec (u v : T) (i : Pair) := u^i.1.val * v^i.2.val
theorem side_sum (ρ : Law →+* T) (u v : T) (H : Law) (a b : XField) (i : Pair) :
    ∑ j : Pair, ρ (side H a b i j) * pairVec u v j =
      (ρ (C b)-ρ (MvPolynomial.X 0))*ρ (atSite H b 3)*
      (∑ j : Fin 3, ρ (stem H a i.1 j)*u^j.val)*v^i.2.val := by
  rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  simp [side,pairVec,ite_mul,apply_ite]
  ring
theorem swap_sum (ρ : Law →+* T) (u v : T) (H : Law) (a b : XField) (i : Pair) :
    ∑ j : Pair, ρ (side H b a i.swap j.swap) * pairVec u v j =
    ∑ j : Pair, ρ (side H b a i.swap j) * pairVec v u j := by
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin 3) (Fin 3))
    (fun j : Pair => ρ (side H b a i.swap j) * pairVec v u j)]
  apply sum_congr rfl
  intro j _
  simp [pairVec,mul_comm]
theorem vanish (hy : degreeOf 1 H = 3) (a b : XField)
    (h : OnLine H ρ) : ρ (block H a b).det = 0 := by
  obtain ⟨c,d,he,h⟩ := h
  have hs (w : XField) := stem_eval (ρ:=ρ) (c:=c) (d:=d) hy h w
  let s := rootAt ρ a c d
  let t := rootAt ρ b c d
  rw [RingHom.map_det,← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨pairVec s t,fun h => ?_,?_⟩
  · have hh := congrFun h (0,0)
    simp [pairVec] at hh
  ext i
  simp only [Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,
    block,Matrix.of_apply,traceAt,map_sub,sub_mul,sum_sub_distrib,Pi.zero_apply]
  rw [swap_sum,side_sum,side_sum]
  have hb : (∑ j : Pair, ρ (if j = i then lead H a b * MvPolynomial.X 1 else 0)*pairVec s t j)
      = ρ (lead H a b * MvPolynomial.X 1)*pairVec s t i := by simp [ite_mul,apply_ite]
  rw [hb]
  change _ - (_ * (∑ j : Fin 3, ρ (stem H a i.1 j)*s^j.val)*_ -
     _ * (∑ j : Fin 3, ρ (stem H b i.swap.1 j)*t^j.val)*_) = 0
  rw [show (∑ j : Fin 3, ρ (stem H a i.1 j)*s^j.val) = ρ (atSite H a 3)*s*s^i.1.val
        from hs a i.1,
      show (∑ j : Fin 3, ρ (stem H b i.swap.1 j)*t^j.val) = ρ (atSite H b 3)*t*t^i.swap.1.val
        from hs b i.swap.1]
  simp only [lead,map_mul,map_sub,he,pairVec,s,t,rootAt,Prod.fst_swap,Prod.snd_swap]
  ring
end Iris71.Line
end
end

/- IrisLineDegree -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
variable {x y s x' y' s' : ℕ}
structure Cap (H : Law) (x y s : ℕ) : Prop where
  jet : jetDegree H ≤ x
  slope : degreeOf 1 H ≤ y
  tag : degreeOf 2 H ≤ s
theorem Cap.of_degrees (hx : degreeOf 0 H ≤ x) (hy : degreeOf 1 H ≤ y)
    (hs : degreeOf 2 H ≤ s) : Cap H (x+y) y s :=
  ⟨jetDegree_le fun d hd => Nat.add_le_add (degreeOf_le_iff.mp hx _ hd)
    (degreeOf_le_iff.mp hy _ hd),hy,hs⟩
theorem Cap.relax (h : Cap H x y s) (hx : x ≤ x') (hy : y ≤ y') (hs : s ≤ s') :
    Cap H x' y' s' := ⟨h.jet.trans hx,h.slope.trans hy,h.tag.trans hs⟩
theorem Cap.C (a : XField) : Cap (MvPolynomial.C a) 0 0 0 :=
  Cap.of_degrees (degreeOf_C ..).le (degreeOf_C ..).le (degreeOf_C ..).le
theorem Cap.zero (x y s : ℕ) : Cap 0 x y s := by
  rw [←map_zero (MvPolynomial.C : XField →+* Law)]
  exact (Cap.C _).relax (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
theorem Cap.sub (h : Cap H x y s) (g : Cap F x y s) : Cap (H-F) x y s := by
  refine ⟨jetDegree_le ?_,(degreeOf_sub_le ..).trans (max_le h.slope g.slope),
    (degreeOf_sub_le ..).trans (max_le h.tag g.tag)⟩
  intro d hd
  rcases mem_union.mp (support_sub _ _ _ hd) with hh|hh
  · exact (jet_index hh).trans h.jet
  exact (jet_index hh).trans g.jet
theorem Cap.mul (h : Cap H x y s) (g : Cap F x' y' s') :
    Cap (H*F) (x+x') (y+y') (s+s') :=
  ⟨(weightedTotalDegree_mul_le ..).trans (Nat.add_le_add h.jet g.jet),
   (degreeOf_mul_le ..).trans (Nat.add_le_add h.slope g.slope),
   (degreeOf_mul_le ..).trans (Nat.add_le_add h.tag g.tag)⟩
theorem Cap.sum {ι : Type} {t : Finset ι} {f : ι → Law}
    (h : ∀ i ∈ t, Cap (f i) x y s) : Cap (∑ i ∈ t, f i) x y s := by
  refine ⟨jetDegree_le ?_,(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi =>
    (h i hi).slope),(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => (h i hi).tag)⟩
  intro d hd
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp (support_sum hd)
  exact (jet_index he).trans (h i hi).jet
theorem Cap.prod {ι : Type} (t : Finset ι) {f : ι → Law}
    (h : ∀ i, Cap (f i) x y s) :
    Cap (∏ i ∈ t, f i) (x*t.card) (y*t.card) (s*t.card) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,card_empty,Nat.mul_zero]
    simpa only [map_one] using Cap.C 1
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,card_insert_of_notMem hi,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,
      mul_comm]
    exact ih.mul (h i)
theorem site_cap (hh : degreeOf 2 H ≤ 11000) (a : XField) (n : ℕ) :
    Cap (atSite H a n) 0 0 11000 :=
  Cap.of_degrees (site_free ..).1.le (site_free ..).2.le ((site_height ..).trans hh)
theorem stem_cap (hh : degreeOf 2 H ≤ 11000) (a : XField) (i j : Fin 3) :
    Cap (stem H a i j) 0 0 11000 := by
  unfold stem
  split
  · rw [←zero_sub];exact (Cap.zero ..).sub (site_cap hh ..)
  split
  · exact site_cap hh ..
  exact Cap.zero ..
theorem lead_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) :
    Cap (lead H a b) 0 0 22000 :=
  (((Cap.C b).sub (Cap.C a)).mul (site_cap hh ..)).mul (site_cap hh ..)
theorem side_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (side H a b i j) 1 0 22000 := by
  have hx : Cap (MvPolynomial.X 0) 1 0 0 :=
    Cap.of_degrees (degreeOf_X_self 0).le (degreeOf_X_of_ne (by decide)).le
      (degreeOf_X_of_ne (by decide)).le
  unfold side
  split
  · exact ((((Cap.C b).relax (by decide) le_rfl le_rfl).sub hx).mul
      (site_cap hh ..)).mul (stem_cap hh ..)
  exact Cap.zero ..
theorem trace_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (traceAt H a b i j) 1 0 22000 :=
  (side_cap hh ..).sub (side_cap hh ..)
theorem block_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (block H a b i j) 1 1 22000 := by
  have hy : Cap (MvPolynomial.X 1) 1 1 0 :=
    Cap.of_degrees (degreeOf_X_of_ne (by decide)).le (degreeOf_X_self 1).le
      (degreeOf_X_of_ne (by decide)).le
  rw [block,Matrix.of_apply]
  refine Cap.sub ?_ ((trace_cap hh ..).relax le_rfl (by decide) le_rfl)
  split
  · exact (lead_cap hh ..).mul hy
  exact Cap.zero ..
end Iris71.Line
end
end

/- IrisLineDet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
variable {x y s x' y' s' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem integer_cap (z : ℤ) : Cap (z:Law) 0 0 0 := by
  simpa only [map_intCast] using Cap.C (z:XField)
theorem det_cap {M : Matrix ι ι Law} (h : ∀ i j, Cap (M i j) 1 1 22000) :
    Cap M.det (Fintype.card ι) (Fintype.card ι) (22000*Fintype.card ι) := by
  rw [Matrix.det_apply']
  apply Cap.sum
  intro σ _
  simpa only [card_univ,Nat.one_mul,Nat.zero_add] using
    (integer_cap (Equiv.Perm.sign σ)).mul
      (Cap.prod (f:=fun i => M (σ i) i) univ (fun i => h _ _))
theorem diagonal_degree {M : Matrix ι ι Law}
    (hd : ∀ i, degreeOf 1 (M i i) = 1) (hoff : ∀ i j, i ≠ j → degreeOf 1 (M i j) = 0) :
    degreeOf 1 M.det = Fintype.card ι := by
  have hne (i : ι) : M i i ≠ 0 := by
    intro h
    have := hd i
    rw [h,degreeOf_zero] at this
    contradiction
  have he : degreeOf 1 (∏ i, M i i) = Fintype.card ι := by
    rw [degreeOf_prod_eq _ _ (fun i _ => hne i)]
    simp [hd]
  let term (σ : Equiv.Perm ι) := ((Equiv.Perm.sign σ : ℤ) : Law) * ∏ i, M (σ i) i
  have h₁ : degreeOf 1 (term 1) = Fintype.card ι := by simpa [term] using he
  have hp (σ : Equiv.Perm ι) (hs : σ ≠ 1) :
      degreeOf 1 (term σ) < Fintype.card ι := by
    have hx := (integer_cap (Equiv.Perm.sign σ : ℤ)).slope
    unfold term
    apply (degreeOf_mul_le ..).trans_lt
    rw [Nat.eq_zero_of_le_zero hx,zero_add]
    refine (degreeOf_prod_le ..).trans_lt ?_
    have hh : ∑ i : ι, degreeOf 1 (M (σ i) i) < ∑ _ : ι, 1 := by
      apply sum_lt_sum
      · intro i _
        by_cases h : σ i = i
        · rw [h,hd]
        rw [hoff _ _ h];decide
      obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
        by_contra! hh
        exact hs (Equiv.ext hh)
      exact ⟨i,mem_univ _,by rw [hoff _ _ hi];decide⟩
    simpa using hh
  by_cases hn : Nonempty ι
  · have hpos : 0 < Fintype.card ι := Fintype.card_pos
    have ht : degreeOf 1 (∑ σ ∈ univ.erase (1:Equiv.Perm ι), term σ) < degreeOf 1 (term 1) := by
      rw [h₁]
      refine (degreeOf_sum_le ..).trans_lt (lt_of_le_of_lt ?_ (show Fintype.card ι-1 < Fintype.card ι by omega))
      exact Finset.sup_le fun σ hs => Nat.le_sub_one_of_lt (hp σ (mem_erase.mp hs).1)
    rw [Matrix.det_apply']
    change degreeOf 1 (∑ σ, term σ) = _
    rw [← add_sum_erase _ _ (mem_univ (1:Equiv.Perm ι)),degreeOf_add_eq_of_degreeOf_lt ht,h₁]
  let _ : IsEmpty ι := not_nonempty_iff.mp hn
  simp
theorem lead_ne (ha : atSite H a 3 ≠ 0) (hb : atSite H b 3 ≠ 0) (hab : b ≠ a) :
    lead H a b ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fun h => hab (C_injective _ _ h))) ha) hb
theorem block_degree (hh : degreeOf 2 H ≤ 11000)
    (ha : atSite H a 3 ≠ 0) (hb : atSite H b 3 ≠ 0) (hab : b ≠ a) :
    degreeOf 1 (block H a b).det = 9 := by
  rw [show 9 = Fintype.card Pair by simp [Pair]]
  apply diagonal_degree
  · intro i
    rw [block,Matrix.of_apply,ite_eq_left rfl,sub_eq_add_neg]
    have hl : degreeOf 1 (lead H a b * MvPolynomial.X 1) = 1 := by
      rw [degreeOf_mul_eq (lead_ne ha hb hab) (X_ne_zero _),
        Nat.eq_zero_of_le_zero (lead_cap hh a b).slope,degreeOf_X_self]
    rw [degreeOf_add_eq_of_degreeOf_lt,hl]
    rw [degreeOf_neg,hl]
    exact (trace_cap hh ..).slope.trans_lt (by decide)
  intro i j h
  rw [block,Matrix.of_apply,ite_eq_right h.symm,zero_sub,degreeOf_neg]
  exact Nat.eq_zero_of_le_zero (trace_cap hh ..).slope
end Iris71.Line
end
end

/- IrisLineReady -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
theorem slope_le_jet (H : Law) : degreeOf 1 H ≤ jetDegree H :=
  degreeOf_le_iff.mpr fun e he => (Nat.le_add_left _ _).trans (jet_index he)
theorem exceeds (hx : jetDegree H = 5) (hy : degreeOf 1 H = 3)
    (ht : jetDegree F ≤ 9) (hu : degreeOf 1 F = 9) : ¬ H ∣ F := by
  have hn : F ≠ 0 := by rintro rfl; simp at hu
  rintro ⟨Q,rfl⟩
  have hh := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  have he : jetDegree (H*Q) = jetDegree H + jetDegree Q :=
    weightedTotalDegree_mul _ H Q hh hq
  rw [degreeOf_mul_eq hh hq] at hu
  have hs := slope_le_jet Q
  omega
theorem line_law : Quartz71.LineLaw := by
  intro H hi hx hy hh
  obtain ⟨a,b,hab,ha,hb⟩ := two_sites hi.ne_zero hy
  have hc := det_cap (block_cap hh a b)
  rw [show Fintype.card Pair = 9 by simp [Pair]] at hc
  have hd := block_degree hh ha hb hab
  refine ⟨_,exceeds hx hy hc.jet hd,hd.trans_le (by decide),hc.tag.trans (by decide),?_⟩
  intro T _ ρ h
  exact vanish hy a b h
end Iris71.Line
end
end

/- QuartzTinyReady -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71
open Iris71.Geo Iris71.Geo.Radial
open MvPolynomial
theorem tiny_small {d y : ℕ} (h : 0 < tinyFee d y) : Pressure.Tiny.Small d y := by
  unfold Pressure.Tiny.Small
  unfold tinyFee at h
  split at h <;> omega
theorem tinyLinear : Iris71.Geo.Radial.TinyLinear := by
  intro P c z E F H g s Γ t h ι κ I D sh cv host _ _ q b _ hb ha _ hp
  obtain ⟨G,l⟩ := Slope.represent b.lift b.proportional q host.labels
  obtain ⟨_,_,_,_,_,u,_⟩ := host.packet.input host.tuning.low host.tuning.high
  have hs : Pressure.Tiny.Small (jetDegree G) (degreeOf 1 G) := by
    rw [l.width,l.slope];exact tiny_small hp
  have hc := Pressure.Tiny.direct Iris71.Line.line_law u host.sample l.irred hs
    (l.first.trans_le ha) hb l.second.le l.samples
  rw [l.slope] at hc
  exact hc
end Quartz71
end
end

section
set_option autoImplicit false
/- AtlasAssembly71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Geo
open ProximityPrize.Benchmark
open Iris71.Dual.Data Iris71.Certificate.Data
def FirstParents : Prop :=
  ∀ {g w Γ h}, Packet g w Γ h → Tuning Dual.first h →
    ParentPrices Dual.first catalog880 Dual.E₁ g w Γ h
def SecondParents : Prop :=
  ∀ {g w Γ h}, Packet g w Γ h → Tuning Dual.second h → 1486 ≤ h →
    ParentPrices Dual.second catalog1080 Dual.E₂ g w Γ h
theorem finish (l : FirstParents) (l' : SecondParents) :
    GoalPacket7101.Exclude 931 5349 := by
  refine DivisorBox.high ?_ ?_ Quill.slender
  · intro g w Γ h pk ht _
    exact ⟨Ruling.static_first pk ht,l pk ht⟩
  intro g w Γ h pk ht hm
  exact ⟨Ruling.static_second pk ht,l' pk ht (hm.resolve_left (by decide))⟩
end Iris71.Geo
end

/- AtlasProof71 -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace Iris71.Geo
open ProximityPrize.Benchmark
open Iris71.Dual.Data
open Radial
theorem claim (l : book880.Valid 931 1485) (u : book1080.Valid 1486 5349)
    (tn : TinyLinear) : GoalPacket7101.Exclude 931 5349 := by
  apply finish
  · intro g w Γ h _ ht
    have hu : h ≤ 1485 := by
      have hm := ht.value
      change 36411+h ≤ 37896 at hm
      omega
    intro P axis z Γ' ι κ I D sh cv q hd
    exact parents (A₀:=catalog880) (.inl ⟨rfl,rfl⟩) ht.low hu (first_vote l) radial_value Quartz71.quarticPrice tn q hd
  intro g w Γ h _ ht hm
  intro P axis z Γ' ι κ I D sh cv q hd
  exact parents (A₀:=catalog1080) (.inr ⟨rfl,rfl⟩) hm ht.high (second_vote u) radial_value Quartz71.quarticPrice tn q hd
end Iris71.Geo
end

/- AtlasBook71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000
namespace Iris71.Geo
open ProximityPrize.Benchmark
theorem claim_of_tiny (tn : Radial.TinyLinear) : GoalPacket7101.Exclude 931 5349 :=
  claim Radial.book880_valid Radial.book1080_valid tn
end Iris71.Geo
end

theorem Iris71.Geo.high891 : GoalPacket7101.Exclude 931 5349 :=
  Iris71.Geo.claim_of_tiny Quartz71.tinyLinear

theorem Iris71.Geo.high7101 : GoalPacket7101.Exclude 931 5349 := by
  intro r g t B V F a w h hn hm hl hu
  exact Iris71.Geo.high891 h hn hm (by omega) hu
end
