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
    have he : m 1 + 2*m 2 ≤ 1 := (Finset.le_sup (f:=idxF slots) hm).trans hs.y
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

theorem Available.bound {g J : Decoders} {w : K} {Γ Δ : Finset K} {r : I → K}
    {B V : Polynomial K} {a : ℕ} {F : R} {pay loss : ℚ} (h : Available F pay loss)
    (u : Quartz72.Input r g Γ B V J a w) (hs : Δ ⊆ Γ) (hn : F ≠ 0)
    (ht : Slim F) (hz : ∀ z ∈ Δ, aeval (point g w z) F = 0) :
    (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
  obtain ⟨q,hq,hx,hy,ha,hb,hc⟩ := extract_narrow hn ht hz
  have hu := ha.trans ht.a
  have hv := hb.trans ht.b
  have small : Δ.card ≤ 617000000000000 → (Δ.card:ℚ) ≤ pay*movingFee F + loss := by
    intro h₁
    have h₂ : (Δ.card:ℚ) ≤ 617000000000000 := by exact_mod_cast h₁
    exact h₂.trans (h.tiny.trans (le_add_of_nonneg_left (mul_nonneg h.nonneg (movingFee_nonneg F))))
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
      (hu.trans_lt (by decide)) (hx.trans h3) (hy.trans ht.y) ?_ hc).trans (by decide)
    unfold Quartz72.seedDegree Soft.Twist.p
    omega
  obtain ⟨hx',hb',ha',hz'⟩ := (ht.rate (Nat.pos_of_ne_zero h₀)).resolve_left h3
  have hx₁ : (4:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast (show 4 ≤ wt (jetF slots) F by omega)
  have hx₂ : (1:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast (show 1 ≤ wt (idxF slots) F by omega)
  have pk : Ruling.Tuned.Agreement g w Γ (B.natDegree-a) :=
    ⟨r,B,V,J,a,u.toChord,u.hits,by have := u.lower;omega⟩
  have t := Ruling.Tuned.Quill.quartic_rest u pk (by have := u.upper;omega) hs hq (hx.trans hx')
    (fun h => Nat.eq_zero_of_le_zero (hb.trans (hz' (h.trans_le hx)).le))
    (hy.trans ht.y) (ha.trans ha') (hb.trans hb') hc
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
  have h₁ := ha.bound u hs hf.1 (b.moving hf) hz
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
  refine charge_of_shadow d hp ss b (hr.force ?_) u hs (sel.product hs hc hr) loss hl hw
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
