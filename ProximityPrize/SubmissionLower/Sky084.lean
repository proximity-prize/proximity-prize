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
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h7 1745481641) (Row.mul hb.h9 194800694))) (Row.sum (Row.sum (Row.mul ht 801287381) (Row.mul h60 4800)) (Row.sum (Row.mul h54 362) (Row.mul h50 16295)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 811145235) (Row.mul hb.h7 1840945415))) (Row.sum (Row.sum (Row.mul hb.h9 139516639) (Row.mul ht 840257660)) (Row.sum (Row.mul h54 17791) (Row.mul h50 2649678)))) (by decide +kernel)
      · exact Row.reject hx (Row.mul h50 1) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200) (Row.mul hb.h4 77)) (Row.sum (Row.mul ht 50) (Row.mul h50 8))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 9249612) (Row.mul hb.h9 10480535))) (Row.sum (Row.mul ht 4038930) (Row.sum (Row.mul h60 212) (Row.mul h54 2028318)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 516664) (Row.mul hb.h7 1000000)) (Row.sum (Row.mul ht 449218) (Row.sum (Row.mul h60 9) (Row.mul h54 477)))) (by decide +kernel)
    · exact Row.reject hx (Row.mul h54 1) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.sum (Row.mul hb.h5 86413) (Row.mul hb.h9 93961))) (Row.sum (Row.mul hb.h12 401) (Row.sum (Row.mul ht 62077) (Row.mul h60 21603)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000) (Row.sum (Row.mul hb.h5 7366) (Row.mul hb.h6 12759))) (Row.sum (Row.mul hb.h7 31536) (Row.sum (Row.mul ht 1348) (Row.mul h60 7)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000) (Row.mul hb.h4 44)) (Row.sum (Row.mul hb.h10 371) (Row.sum (Row.mul ht 157) (Row.mul h60 44)))) (by decide +kernel)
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
      · rcases miss69 hc h with h69 | h69 | h69 | h69
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h5 38272119) (Row.mul hb.h9 517996043))) (Row.sum (Row.mul ht 428015828) (Row.sum (Row.mul h48 8690) (Row.mul h69 5596)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 66993600) (Row.mul hb.h9 1009128883))) (Row.sum (Row.mul ht 963484468) (Row.sum (Row.mul h48 27740) (Row.mul h69 33496800)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h4 818994) (Row.mul hb.h5 85029)) (Row.sum (Row.mul ht 1000000) (Row.sum (Row.mul h53 12) (Row.mul h69 1)))) (by decide +kernel)
        · exact Row.reject hx (Row.mul h69 1) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 66993600) (Row.mul hb.h9 1009128883))) (Row.sum (Row.mul ht 963484468) (Row.sum (Row.mul h48 27740) (Row.mul h53 33496800)))) (by decide +kernel)
      · exact Row.reject hx (Row.mul h53 1) (by decide +kernel)
      · exact Row.reject hx (Row.mul h53 1) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.mul hb.h9 872093)) (Row.sum (Row.mul hb.h12 4845) (Row.sum (Row.mul ht 1511628) (Row.mul h48 261628)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h4 734042) (Row.sum (Row.mul hb.h5 262) (Row.mul hb.h8 72457))) (Row.sum (Row.mul ht 1000000) (Row.sum (Row.mul h52 13) (Row.mul h48 1)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 667) (Row.mul hb.h4 1000)) (Row.sum (Row.mul ht 333) (Row.mul h48 333))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.mul hb.h9 89321)) (Row.sum (Row.mul hb.h12 472) (Row.sum (Row.mul ht 142717) (Row.mul h52 15502)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h4 3331707) (Row.sum (Row.mul hb.h5 813) (Row.mul hb.h6 6665854))) (Row.sum (Row.mul hb.h7 10000000) (Row.sum (Row.mul ht 3332520) (Row.mul h52 3)))) (by decide +kernel)
  · exact Row.reject hx (Row.mul h52 1) (by decide +kernel)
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
theorem Input.quartic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 30000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 300000*(p*b+30100) :=
  h.quartic_of_adjusted hΓ hn hx hv ha hw hb hc Pressure.Axis.Shared.Fixed.approved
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
  have hA : A.card ≤ 240000000000 :=
    scalar q ((filter_subset ..).trans hs) hw ((Quartz71.degree0_jetDegree W).trans (by omega))
      (by omega) (by omega) (by omega) (fun _ hz => (mem_filter.mp hz).2)
  have hc' : Counts g U H := by
    intro z hz
    have hh := hc z (mem_filter.mp hz).1
    rw [map_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right (mem_filter.mp hz).2
  have hU : U.card ≤ 3000000000000000 := by
    have hsub : U ⊆ Γ := (filter_subset ..).trans hs
    by_cases hg : degreeOf 3 H = 0
    · exact (active q pk hh hsub ((Quartz71.degree0_jetDegree H).trans (by omega))
        hv' (by omega) hg hc').trans (by decide)
    exact (q.quartic hsub hi (by omega) hv' (by omega) (Nat.pos_of_ne_zero hg)
      (b:=4) (by omega) hc').trans (by decide)
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  omega
theorem slender : DivisorBox.Slender := DivisorBox.slender four
end Iris71.Geo.Quill
end
end
