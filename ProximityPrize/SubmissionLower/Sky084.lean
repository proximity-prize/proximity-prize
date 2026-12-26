import ProximityPrize.SubmissionLower.Sky065
import ProximityPrize.SubmissionLower.Sky083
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
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h5 7159925) (Row.mul hb.h9 100677872))) (Row.sum (Row.mul ht 97288513) (Row.sum (Row.mul h48 2389) (Row.mul h53 3579962)))) (by decide +kernel)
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
