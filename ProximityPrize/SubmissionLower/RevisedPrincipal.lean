import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.RevisedPayment
import ProximityPrize.SubmissionLower.RevisedMoves
import ProximityPrize.SubmissionLower.RevisedCut
set_option linter.all false

set_option Elab.async false
-- Source module RevisedExchange
section
set_option Elab.async false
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
set_option Elab.async false
set_option linter.all false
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
end

-- Source module RevisedPrincipal
section
set_option Elab.async false
set_option linter.all false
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
end
