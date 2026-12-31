import ProximityPrize.SubmissionLower.RevisedGuide
import ProximityPrize.SubmissionLower.Frost093
import ProximityPrize.SubmissionLower.RevisedScreen
import ProximityPrize.SubmissionLower.RevisedSprint
import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.RevisedCeiling

section PackRevisedStone
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
/- AtlasStaticRate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
theorem static_limit (hf : staticFee slots (fromJet f) ≤ 247000) : f.totalDegree < p7000 := by
  have hh := (static_width_bound f).trans hf
  have hk : (f.totalDegree:ℚ) < 2130706433 := by
    norm_num [Link.c,θ] at hh
    linarith
  exact_mod_cast hk
theorem partial_free (hw : 0 < degreeOf 2 f) (hd : f.totalDegree < p7000) :
    pderiv 2 f ∉ Ideal.span {f} := by
  have hn : pderiv 2 f ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (nat_ne hw ((degreeOf_le_totalDegree _ _).trans_lt hd))
  rw [Ideal.mem_span_singleton]
  exact fun h => (partial_smaller hn).not_ge (totalDegree_le_of_dvd_of_isDomain h hn)
theorem large_stage (hw : 0 < degreeOf 2 f) :
    mixed (Ideal.span {f}) [stage (extent f) (depth f),stage (extent f) (depth f)] ≤
      16*staticFee slots (fromJet f)^3/Dual.V^2 := by
  have hn : f ≠ 0 := by rintro rfl;simp at hw
  apply (stage_cut (depth_live hw) (le_max_right ..) hn (depth_mem f)).trans
  rw [Nat.cast_max,depth_fee]
  exact stage_arithmetic (depth_index f) le_rfl
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneJet71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
abbrev RawJet := MvPolynomial (Fin 3) BaseField
def rawPart (i : Fin 5) : Fin 3 := if h : i.val < 3 then ⟨i.val,h⟩ else 0
theorem retract (f : JetRing) : rename rawPart (fromJet f) = f := by
  have he : rawPart ∘ xSlot slots = id := by funext i;fin_cases i <;> rfl
  rw [fromJet,rename_rename,he,rename_id];rfl
theorem jet_prime (hp : Prime (fromJet f)) : Prime f := by
  apply Dew71.descend_prime fromJet.toRingHom hp
  intro q hq
  have hh : rename rawPart (fromJet f) ∣ rename rawPart (fromJet q) := map_dvd _ hq
  rwa [retract,retract] at hh
theorem raw_exists (he : includeRaw H = fromJet f) : ∃ A : RawJet,wide₃ A = f := by
  refine ⟨rename rawPart H,?_⟩
  rw [map_rename]
  change rename rawPart (includeRaw H) = _
  rw [he,retract]
def pj (g : Decoders) (s z : K) : Fin 3 → BaseField := physicalPoint g s z ∘ xSlot slots
theorem jet_eval (A : RawJet) :
    aeval (jets g s z) (wide₃ A) = algebraMap BaseField Ω (eval (pj g s z) A) := by
  rw [aeval_eq_eval,map_eval]
  rfl
theorem two_base : (2:BaseField) ≠ 0 := by
  exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by decide : 2 < 2130706433)
    ((CharP.cast_eq_zero_iff BaseField 2130706433 2).mp (by simpa using h))
theorem field_pj (hD : D.g = g) (s z : K) :
    Dew71.fieldJet BaseField ρ₀ D z = fun i => Dew71.stepSize 2 i * pj g s z i := by
  subst g
  funext i
  fin_cases i
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  change bX (liftPoly (D.g z)).derivative.derivative = 2 * bX (Polynomial.hasseDeriv 2 _)
  rw [←two_mul_hasse2,map_mul,map_ofNat]
theorem adjusted_eval (hD : D.g = g) (s z : K) (A : RawJet) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (Dew71.adjust x₀ A) = eval (pj g s z) A := by
  rw [Dew71.adjust_eval,field_pj hD s z]
  have he : (fun i => Dew71.stepSize x₀ i * (Dew71.stepSize 2 i * pj g s z i)) = pj g s z := by
    funext i
    rw [←mul_assoc]
    unfold Dew71.stepSize
    split <;> simp [two_base]
  rw [he]
theorem adjusted_zero (hD : D.g = g) (hA : wide₃ A = f)
    (hz : aeval (jets g s z) f = 0) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (Dew71.adjust x₀ A) = 0 := by
  rw [adjusted_eval hD s z]
  rwa [←hA,jet_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at hz
theorem adjusted_deriv (hD : D.g = g) (hA : wide₃ A = f)
    (hz : aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    eval (Dew71.fieldJet BaseField ρ₀ D z) (pderiv 2 (Dew71.adjust x₀ A)) ≠ 0 := by
  rw [Dew71.adjust_deriv,map_mul,eval_C,adjusted_eval hD s z]
  rw [←hA,pderiv_map,jet_eval] at hz
  exact mul_ne_zero (inv_ne_zero two_base) (fun h => hz (by rw [h,map_zero]))
theorem proper_lift (hD : D.g = g) (s : K) (hA : wide₃ A = f)
    (he : Dew71.ProperThrough (Dew71.adjust x₀ A) (Dew71.fieldJet BaseField ρ₀ D) Γ) :
    ∃ Q : JetRing, ¬f ∣ Q ∧ Q.totalDegree ≤ 500 ∧ ∀ z ∈ Γ,aeval (jets g s z) Q = 0 := by
  obtain ⟨Q,hq,hd,hu⟩ := he
  refine ⟨wide₃ (Dew71.adjust 2 Q),?_,?_,?_⟩
  · rw [←hA]
    intro h
    have hh := map_dvd (Dew71.adjust x₀) (Dew71.descend_dvd h)
    rw [Dew71.adjust_inverse (mul_inv_cancel₀ two_base)] at hh
    exact hq hh
  · rwa [Dew71.base_total,Dew71.adjust_total (mul_inv_cancel₀ two_base)]
  intro z hz
  have hh := hu z hz
  rw [field_pj hD s z] at hh
  rw [jet_eval,Dew71.adjust_eval,hh,map_zero]
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneRegular71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem short_limits (hf : staticFee slots (fromJet f) < 11) :
    f.totalDegree ≤ 204 ∧ depth f ≤ 40 := by
  have h₁ := (static_width_bound f).trans_lt hf
  rw [depth_fee] at hf
  have h₂ := ((depth_index f).jet_ge Dual.slope).trans_lt hf
  norm_num [Link.c,Plane.a,θ] at h₁ h₂
  have h₃ : (f.totalDegree:ℚ) < 205 := by linarith only [h₁]
  have h₄ : (depth f:ℚ) < 41 := by linarith only [h₂]
  have he : f.totalDegree < 205 := by exact_mod_cast h₃
  have he' : depth f < 41 := by exact_mod_cast h₄
  omega
theorem adjust_weights (hA : wide₃ A = f) :
    WeightCap Fin.val (depth f) (Dew71.adjust x₀ A) := by
  intro x hx
  rw [Dew71.index_sum]
  exact le_sup (f:=idxF threeSlots)
    (show x ∈ f.support by rw [←hA,Dew71.base_support];exact Dew71.adjust_support _ _ hx)
theorem regular_fork (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) (hb : ∀ z ∈ Γ,aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    (∃ Q : JetRing, ¬f ∣ Q ∧ Q.totalDegree ≤ 500 ∧ ∀ z ∈ Γ,aeval (jets g s z) Q = 0) ∨
    (Γ.card:ℚ) ≤ a*(a+1:ℚ)*(4*staticFee slots (fromJet f)^3/V^2) := by
  obtain ⟨A,hA⟩ := raw_exists he
  obtain ⟨ht,hu⟩ := short_limits hf
  have hq : Prime A := Dew71.base_prime (F:=Ω) (by rwa [hA])
  have hq' := Dew71.adjust_prime (inv_mul_cancel₀ two_base) hq
  have hd : (Dew71.adjust x₀ A).totalDegree = f.totalDegree := by
    rw [Dew71.adjust_total (inv_mul_cancel₀ two_base),←hA,Dew71.base_total]
  have h₁ : 1 ≤ f.totalDegree := hv.trans_le (degreeOf_le_totalDegree ..)
  have h₂ := depth_limit f
  letI : Infinite BaseField := Infinite.of_injective bX (IsFractionRing.injective ..)
  have h₃ := Dew71.field_bound hw hq' (depth_live hv) hu (adjust_weights hA)
    (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) (c:=staticFee slots (fromJet f))
    (by rw [depth_fee,hd]) hs
    (fun z h => adjusted_zero hD hA (hz z h))
    (fun z h => adjusted_deriv hD hA (hb z h))
  exact h₃.imp_left (proper_lift hD s hA)
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneVisible71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
variable {Q : JetRing}
theorem stage_in (hv : 1 ≤ w) (hd : w ≤ d) (hq : Q.totalDegree ≤ 500) :
    Q ∈ (stage d w)^500 := by
  have hu (i : Fin 3) : MvPolynomial.X i ∈ stage d w := by
    rw [stage_box]
    exact box_X threeSlots (fun i => Fin.elim0 i) (by omega) (by omega) _
  exact Dew71.tile_map (stage d w) (AlgHom.id Ω JetRing) (stage_good d w).1 hu hq
theorem surf_dim (hp : Prime f) : dim (Ideal.span {f}) = 2 := by
  have hd := natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero
    (Ideal.isPrime_span_singleton_of_prime hp).ne_top
  rw [Nat.card_fin] at hd
  exact Nat.succ.inj hd
theorem jet_sites (hz : ∀ z ∈ Γ, aeval (jets g s z) f = 0) :
    ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω (Ideal.span {f}) := by
  intro z h p hp
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
  rw [map_mul,hz z h,zero_mul]
theorem visible_proper (hp : Prime f) (hw : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet e) (hc : Bound H (extent f) (depth f) ![0,0])
    (hq : ¬f ∣ Q) (hd : Q.totalDegree ≤ 500) (hm : e = f ∨ e = Q)
    (hg : Agreement g s t h) (hh : h ≤ 5526) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0)
    (ht : ∀ z ∈ Γ,aeval (jets g s z) Q = 0)
    (hv : ∀ z ∈ Γ,visible e (jets g s z)) :
    (Γ.card:ℚ) ≤ 65895*500*(16*staticFee slots (fromJet f)^3/V^2) := by
  have hi := Ideal.isPrime_span_singleton_of_prime hp
  have hn := surf_dim hp
  have hu : Q ∉ Ideal.span {f} := fun he => hq (Ideal.mem_span_singleton.mp he)
  obtain ⟨L,hL⟩ := proper_cut (n:=1) hi hu hn
  let M := stage (extent f) (depth f)
  have hgood : Good M := stage_good ..
  have hl : ProperList [M] := by simpa [ProperList] using hgood
  have hw' := depth_live hw
  have he' : depth f ≤ extent f := le_max_right ..
  have hc' : ∀ I ∈ L, mass (jets g s) Γ 1 I ≤ 65895 * mixed I [M] := by
    intro I h
    obtain ⟨hi',hj,hq',hd'⟩ := hL.has I h
    apply visible_curve hw' he' he hc hi' hd' _ hg hh hs hv
    rcases hm with rfl|rfl
    · exact hj (Ideal.mem_span_singleton_self _)
    exact hq'
  have hh' := mass_cut hL hl rfl (hgood.pow 500) (stage_in hw' he' hd) hc' (by norm_num)
    (fun z h => thick_one.mpr (ht z h))
  rw [Nat.cast_one,one_mul,mixed_pow hl hn.le hgood,Nat.cast_ofNat] at hh'
  have hb := mass_card hi hn (jet_sites hz)
  have h₁ : mixed (Ideal.span {f}) [M,M] ≤ 16*staticFee slots (fromJet f)^3/V^2 :=
    large_stage hw
  linarith only [h₁,hb,hh']
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStonePrice71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
def trimRate (a : ℕ) := ((a:ℚ)*(a+1)+500000)*4/V^2
theorem size_floor (hw : 0 < degreeOf 2 f) : (1:ℚ) ≤ f.totalDegree := by
  exact_mod_cast (show 1 ≤ f.totalDegree from hw.trans_le (degreeOf_le_totalDegree ..))
theorem trim_nums {b x u v : ℚ} (ha : 75184 ≤ a) (hb : 1 ≤ b)
    (he : Link.c θ*b ≤ x)
    (h : (u ≤ 65895/4*(16*x^3/V^2) + b^2 ∧ v ≤ a*(a+1:ℚ)*(4*x^3/V^2)) ∨
       (u ≤ 549161*b^2 ∧ v ≤ 65895*500*(16*x^3/V^2))) :
    u + v ≤ trimRate a*x^3 := by
  have hh := pow_le_pow_left₀ (mul_nonneg (Link.c_pos Dual.slope).le
    (zero_le_one.trans hb)) he 3
  have hx : b^2 ≤ b^3 := by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
  have hy : (75184:ℚ) ≤ a := by exact_mod_cast ha
  have hz : (5650000000:ℚ) ≤ a*(a+1:ℚ) := by nlinarith
  have hn : 0 ≤ x := (mul_nonneg (Link.c_pos Dual.slope).le (zero_le_one.trans hb)).trans he
  have hr := mul_le_mul_of_nonneg_right hz (pow_nonneg hn 3)
  norm_num [trimRate,Link.c,θ,V] at hh h ⊢
  rcases h with h | h <;> linarith only [h.1,h.2,hh,hx,sq_nonneg b,hr]
theorem proper_num {x : ℚ} (ha : 75184 ≤ a) (hx : 0 ≤ x) :
    65895*500*(16*x^3/V^2) ≤ a*(a+1:ℚ)*(4*x^3/V^2) := by
  have hy : (75184:ℚ) ≤ a := by exact_mod_cast ha
  have hz : (65895*2000:ℚ) ≤ a*(a+1:ℚ) := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ 4*x^3/V^2 by positivity)
  exact le_trans (le_of_eq (by ring)) hh
theorem regular_price (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f)
    (hg : Agreement g s D.labels h) (hh : h ≤ 5526)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) (hb : ∀ z ∈ Γ,aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    (Γ.card:ℚ) ≤ a*(a+1:ℚ)*(4*staticFee slots (fromJet f)^3/V^2) := by
  rcases regular_fork hD hs hw hf hp hv he hz hb with ⟨Q,hq,hd,ht⟩ | hu
  · have ht' : ∀ z ∈ Γ,visible f (jets g s z) := fun z h => ⟨1,hb z h⟩
    exact (visible_proper hp hv he (static_bound he) hq hd (Or.inl rfl) hg hh hs hz ht ht').trans
      (proper_num hw.allow (area_pos ..))
  exact hu
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneRaw71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem raw_price (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f) (hg : Agreement g s D.labels h) (hh : h ≤ 5526)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  let test z := aeval (jets g s z) (pderiv 2 f) = 0
  let U := Γ.filter test
  let W := Γ.filter fun z => ¬test z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  have hw' := depth_live hv
  have he' : depth f ≤ extent f := le_max_right ..
  have hc := static_limit (hf.le.trans (by norm_num))
  have hn := partial_free hv hc
  have hi := Ideal.isPrime_span_singleton_of_prime hp
  have ht : ∀ z ∈ U, aeval (point g s z) (pderiv 2 (includeRaw H)) = 0 := by
    intro z h
    rw [he,show pderiv 2 (fromJet f) = fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
      partials_eval]
    exact (mem_filter.mp h).2
  have hl₀ := singular_price hw' he' he (static_bound he) hi (surf_dim hp) rfl hn hc hg hh
    (hU.trans hs) (fun z h => jet_sites hz z (hU h)) ht
  have hl₁ := regular_price hD (hW.trans hs) hw hf hp hv he hg hh
    (fun z h => hz z (hW h)) (fun z h => (mem_filter.mp h).2)
  have hm := hl₀.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (large_stage hv) (show (0:ℚ) ≤ 65895/4 by norm_num)) _)
  refine le_trans (le_of_eq ?_) (trim_nums hw.allow (size_floor hv) (static_width_bound f)
    (Or.inl ⟨hm,hl₁⟩))
  exact_mod_cast (card_filter_add_card_filter_not test).symm
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneFlat71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem plane_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (he : e ≠ 0) (hw : degreeOf 2 e = 0) (hd : e.totalDegree < p7000)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) e = 0) :
    (Γ.card:ℚ) ≤ 549161*(e.totalDegree:ℚ)^2 := by
  have hn : fromJet e ≠ 0 := (map_ne_zero_iff _ (rename_injective _ jet_inj)).mpr he
  have hw' : degreeOf 2 (fromJet e) = 0 := by
    change degreeOf (xSlot slots 2) (rename (xSlot slots) e) = 0
    rwa [degreeOf_rename_of_injective jet_inj]
  rw [←jet_width e]
  exact static_plane_count72 hg hh hs hn hw' (fixed_jet e) (by rwa [jet_width])
    (fun z h => by rw [partials_eval];exact hz z h)
theorem partial_terminal (he : e ≠ 0) (hd : e.totalDegree < p7000) :
    ∃ i, partials e i ≠ 0 ∧ degreeOf 2 (partials e i) = 0 ∧
      (partials e i).totalDegree ≤ e.totalDegree := by
  induction heq₀ : e.totalDegree using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases hu : degreeOf 2 e = 0
    · exact ⟨0,he,hu,heq₀.le⟩
    have hn : pderiv 2 e ≠ 0 :=
      pderiv_ne_zero_of_natCast_ne_zero _ _
        (nat_ne (Nat.pos_of_ne_zero hu) ((degreeOf_le_totalDegree ..).trans_lt hd))
    have hp := partial_smaller hn
    obtain ⟨i,hi,hj,hk⟩ := ih _ (hp.trans_eq heq₀) hn (hp.trans hd) rfl
    have heq (m : ℕ) : partials e (m+1) = partials (pderiv 2 e) m := by
      induction m with
      | zero => rfl
      | succ m h => exact congrArg (pderiv 2) h
    exact ⟨i+1,by rw [heq];exact hi,by rw [heq];exact hj,
      by rw [heq];exact hk.trans (hp.trans_eq heq₀).le⟩
theorem missing_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (he : e ≠ 0) (hd : e.totalDegree < p7000)
    (hz : ∀ z ∈ Γ,¬ visible e (jets g s z)) :
    (Γ.card:ℚ) ≤ 549161*(e.totalDegree:ℚ)^2 := by
  obtain ⟨i,hi,hj,hk⟩ := partial_terminal he hd
  refine (plane_price hg hh hs hi hj (hk.trans_lt hd) ?_).trans ?_
  · intro z h
    exact not_ne_iff.mp (fun hn => hz z h ⟨i,hn⟩)
  gcongr
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneDescent71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem extract_fixed (l : Lift (fromJet f) H) : ∃ e : JetRing, includeRaw H = fromJet e := by
  have hv (i : Fin 5) (h : degreeOf i (fromJet f) = 0) : degreeOf i (includeRaw H) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    exact fun m h' => degreeOf_le_iff.mp h.le m (l.small h')
  have hh : Fixed (includeRaw H) := ⟨hv _ (fixed_jet f).1,hv _ (fixed_jet f).2⟩
  obtain ⟨e,he⟩ := hh.of_jet
  exact ⟨e,he.symm⟩
theorem extract_size (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e) :
    e.totalDegree ≤ f.totalDegree ∧ Bound H (extent f) (depth f) ![0,0] := by
  have hm : fromJet f ∈ boxSpace slots Ω (extent f) (depth f) ![0,0] := by
    rw [fromJet_mem];exact depth_mem f
  constructor
  · rw [←jet_width,←jet_width,←he]
    exact Finset.sup_mono l.small
  rw [bound_raw,boxSpace,mem_restrictSupport_iff]
  rw [boxSpace,mem_restrictSupport_iff] at hm
  exact fun _ hx => hm (l.small hx)
theorem extract_zero (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e)
    (hz : aeval (point g s z) (fromJet f) = 0) : aeval (jets g s z) e = 0 := by
  rw [←partials_eval,←he,raw_eval,l.zeros _ _ _ hz,map_zero]
theorem descent_price (hg : Agreement g s t h) (hh : Span72 h) (hs : Γ ⊆ t)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (l : Lift (fromJet f) H) (he : includeRaw H = fromJet e) (hq : ¬ f ∣ e)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (fromJet f) = 0) (ha : 75184 ≤ a) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  let test z := ¬visible e (jets g s z)
  let U := Γ.filter test
  let W := Γ.filter fun z => ¬test z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  obtain ⟨hd,hc⟩ := extract_size l he
  have hn : e ≠ 0 := fun h => hq (h ▸ dvd_zero _)
  have hl₀ := missing_price hg hh (hU.trans hs) hn
    (hd.trans_lt (static_limit (hf.le.trans (by norm_num)))) (fun _ h => (mem_filter.mp h).2)
  have hl₀' : (U.card:ℚ) ≤ 549161*(f.totalDegree:ℚ)^2 := hl₀.trans (by gcongr)
  have hl₁ := visible_proper hp hv he hc hq (hd.trans ((short_limits hf).1.trans (by decide)))
    (Or.inr rfl) hg hh.high (hW.trans hs) (fun z h => by rw [←partials_eval];exact hz z (hW h))
    (fun z h => extract_zero l he (hz z (hW h))) (fun z h => not_not.mp (mem_filter.mp h).2)
  refine le_trans (le_of_eq ?_) (trim_nums ha (size_floor hv) (static_width_bound f)
    (Or.inr ⟨hl₀',hl₁⟩))
  exact_mod_cast (card_filter_add_card_filter_not test).symm
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneAll71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
theorem scaled_support {u : Ω} (hu : u ≠ 0) (f : JetRing) :
    (C u*f).support = f.support := by
  ext m
  rw [mem_support_iff,mem_support_iff,coeff_C_mul]
  exact ⟨right_ne_zero_of_mul,fun h => mul_ne_zero hu h⟩
theorem scaled_area {u : Ω} (hu : u ≠ 0) (f : JetRing) :
    staticFee slots (fromJet (C u * f)) = staticFee slots (fromJet f) := by
  rw [staticFee,staticFee,jet_weight,jet_weight,jet_index_weight,jet_index_weight]
  simp only [wt,scaled_support hu]
theorem static_W (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime (fromJet f)) (hv : 0 < degreeOf 2 f)
    (hg : Agreement g s D.labels h) (hh : Span72 h)
    (hz : ∀ z ∈ Γ,aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  obtain ⟨H,l⟩ := choose_lift hp.ne_zero
  obtain ⟨e,he⟩ := extract_fixed l
  by_cases hq : f ∣ e
  case neg => exact descent_price hg hh hs hf (jet_prime hp) hv l he hq hz hw.allow
  obtain ⟨u,hu,hu'⟩ := l.proportional (by rw [he];exact map_dvd fromJet hq)
  have hq' : Prime (C u*f) :=
    (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime (jet_prime hp)
  have he' : includeRaw H = fromJet (C u*f) := by rw [map_mul,fromJet,rename_C];exact hu'
  have hv' : 0 < degreeOf 2 (C u*f) := by
    rw [degreeOf_eq_sup,scaled_support hu,←degreeOf_eq_sup];exact hv
  have hz' : ∀ z ∈ Γ,aeval (jets g s z) (C u*f) = 0 := by
    intro z h
    rw [map_mul,←partials_eval g s z f,hz z h,mul_zero]
  rw [←scaled_area hu]
  exact raw_price hD hs hw (by rwa [scaled_area hu]) hq' hv' he' hg hh.high hz'
theorem static_jet (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime (fromJet f))
    (hg : Agreement g s D.labels h) (hh : Span72 h)
    (hz : ∀ z ∈ Γ,aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ trimRate a * staticFee slots (fromJet f)^3 := by
  rcases eq_zero_or_pos (degreeOf 2 f) with hv|hv
  case inr => exact static_W hD hs hw hf hp hv hg hh hz
  have hq := jet_prime hp
  have hm : 1 ≤ f.totalDegree := by
    by_contra! ht
    obtain he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht))
    have hn : f.coeff 0 ≠ 0 := fun h => hq.ne_zero (he.trans (by rw [h,map_zero]))
    exact hq.not_isUnit (by rw [he];exact (isUnit_iff_ne_zero.mpr hn).map C)
  have ha := plane_price hg hh hs hq.ne_zero hv (static_limit (hf.le.trans (by norm_num)))
    (fun z h => by rw [←partials_eval];exact hz z h)
  have hn : 0 ≤ staticFee slots (fromJet f) := area_pos ..
  have hx := trim_nums hw.allow (by exact_mod_cast hm) (static_width_bound f)
    (u:=Γ.card) (v:=0) (Or.inr ⟨ha,by positivity⟩)
  rwa [add_zero] at hx
end Iris71.Geo.Ruling.Tuned
end
end

/- AtlasStoneFinal71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical Pointwise
variable {H : Raw} {f e : JetRing} {g : Decoders} {s z : K} {t Γ Δ : Finset K}
variable {J : Ideal JetRing} {d w h n a : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
variable {A B : MvPolynomial (Fin 3) BaseField}
variable {D : Dew71.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap BaseField Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) BaseField
local notation "x₀" => (2:BaseField)⁻¹
open Iris71.Certificate.Data
theorem static_choice (p : Agreement g s t h) (ht : 264940000000000000 = t.card)
    (hw : (h ≤ 1455 ∧ a = 76142) ∨ (h ≤ 1686 ∧ a = 76606) ∨ (h ≤ 5526 ∧ a = 84286)) :
    ∃ D : Dew71.Family, D.g = g ∧ D.labels = t ∧ Dew71.Window D a := by
  obtain ⟨r,B,U,F,b,q,hm,hd⟩ := p
  let m := if a = 76142 then 19030 else if a = 76606 then 19146 else 21066
  have hl : 19030 ≤ m := by unfold m;split_ifs <;> decide
  have hu : m ≤ 21066 := by unfold m;split_ifs <;> decide
  have hf : ∀ {z}, z ∈ t → (g z).natDegree ≤ 94466+2*m := by
    intro z hz
    refine (q.degree z hz).trans ?_
    unfold m
    split_ifs <;> omega
  have htight : ∀ {z}, z ∈ t → (g z).natDegree ≤ 136597 := by
    intro z hz
    exact (q.degree z hz).trans (by omega)
  refine ⟨⟨r,g,t,ht,hm,m,hl,hu,hf,q.inj,htight⟩,rfl,rfl,?_⟩
  change (m = 19030 ∧ a = 76142) ∨ (m = 19146 ∧ a = 76606) ∨ (m = 21066 ∧ a = 84286)
  unfold m
  split_ifs <;> omega

theorem static_tuned (p : Agreement g s t h) (ht : 264940000000000000 = t.card) (hh : Span72 h)
    {F : R} (hp : Prime F) (hf : Fixed F) (hc : staticFee slots F < 11) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ,aeval (point g s z) F = 0) :
    (Γ.card:ℚ) ≤ trimRate 84286 * staticFee slots F^3 := by
  obtain ⟨D,hD,rfl,hw⟩ := static_choice (a:=84286) p ht (.inr (.inr ⟨hh.high,rfl⟩))
  obtain ⟨f,rfl⟩ := hf.of_jet
  exact static_jet hD hs hw hc hp p hh hz
end Iris71.Geo.Ruling.Tuned
end
end
end PackRevisedStone

section PackRevisedTotals
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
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
open Ruling.Tuned
variable {h : ℕ}

theorem fixed_rate (x y : ℚ) (hx : 0 ≤ x) (hl : x < 110/10) (hy : 95/100 ≤ y) :
    trimRate 84286 * x^3 ≤ y * (1/20 * (444/100*x)) * Settlement.scale := by
  have h : 0 ≤ trimRate 84286 := by norm_num [trimRate,Dual.V]
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hl.le 2) hx) h
  have h₂ := mul_le_mul_of_nonneg_right hy hx
  norm_num [trimRate,Dual.V,Settlement.scale] at h₁ ⊢
  linarith only [h₁,h₂,hx]

theorem fixed_budget (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, DivisorBox.Early N (z*unitC C) P)
    (th : Bounded N (z*unitC C) G C) (hl : 0 < E) (hu : E ≤ 20)
    (sel : Assignment N C z g w Γ cut) (hs₀ : Δ ⊆ Γ) (hm : ∀ v ∈ Δ, cut v ∈ A₀)
    (hf : ∀ P ∈ A₀, Fixed (φ P)) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (y : ℚ) (hy : 95/100 ≤ y) :
    (Δ.card:ℚ)/Settlement.scale ≤ y * ∑ P ∈ A₀, divWeight E P := by
  have hx := stationary_sum hs he th
  rw [hs.total] at hx
  have hh₀ (P : Ideal R) (_ : P ∈ A₀) : 0 ≤ staticFee slots (φ P) := area_pos _ _
  have hy₀ : 0 ≤ y := by linarith
  have hb := fee_budget hs he th hl hu (1/20) (by norm_num) (by norm_num) (by intro h;norm_num at h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hy₀)
  apply (div_le_iff₀ (show 0 < Settlement.scale by norm_num [Settlement.scale])).mpr
  rw [seed_sum hs,mul_sum,mul_sum,sum_mul,← fiber_sum Δ cut hm]
  refine sum_le_sum fun P hP => ?_
  have hz := hh₀ P hP
  have hsmall := (single_le_sum hh₀ hP).trans_lt hx
  have hin : φ P ∈ P := by
    have h : φ P ∈ Ideal.span ({φ P}:Set R) := Ideal.subset_span (Set.mem_singleton _)
    rwa [←hs.span P hP] at h
  have hon : On g w P (fiber Δ cut P) := by
    intro v hv F hF
    obtain ⟨h,he⟩ := fiber_mem.mp hv
    rw [←he] at hF
    exact sel.onMark v (hs₀ h) hF
  have hfit := static_tuned u hn hh (hs.prime P hP) (hf P hP) (hsmall.trans_le (by norm_num))
    (Γ:=fiber Δ cut P) ((filter_subset _ Δ).trans hs₀) (fun v hv => hon v hv _ hin)
  refine (hfit.trans (fixed_rate _ y hz hsmall hy)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (by norm_num)) hy₀)
    (by norm_num [Settlement.scale])

def loadFour (Γ : Finset K) (cut : K → Ideal R) (E : ℚ) :=
  ∑ P ∈ (divisors Γ cut).image cut, divWeight E P

theorem divisor_total (ss : WindowSurvey N G C E rows) (b : Bounded N (z*unitC C) G C)
    (sel : Assignment N C z g w Γ cut) (u : Agreement g w Γ h) (hh : Span72 h)
    (hn : 264940000000000000 = Γ.card) (hu : E ≤ 20)
    (d : Settlement.Frame) (hp : 95/100 ≤ d.pay) (loss : ℚ)
    (hl : d.trim ≤ loss) (hw : TagShadow N C z (304/100) → ceilingFee d ≤ loss) :
    ((divisors Γ cut).card:ℚ)/Settlement.scale ≤ d.pay*loadFour Γ cut E + loss := by
  let D := divisors Γ cut
  let I₀ := D.image cut
  have hs : D ⊆ Γ := filter_subset _ _
  have he : ∀ P ∈ I₀, DivisorBox.Early N (z*unitC C) P := sel.divisors ss.scale
  obtain ⟨φ,hφ⟩ := early_roots he
  let A₁ := I₀.filter (fun P => Fixed (φ P))
  let A₂ := I₀.filter (fun P => ¬Fixed (φ P))
  have hs₁ : A₁ ⊆ I₀ := filter_subset _ _
  have hs₂ : A₂ ⊆ I₀ := filter_subset _ _
  let f := fun v => Fixed (φ (cut v))
  have h₁ := fixed_budget (hφ.sub hs₁) (fun _ h => he _ (hs₁ h)) b ss.scale.large hu sel
    ((filter_subset f D).trans hs) (fun v hv => mem_filter.mpr
      ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (fun _ h => (mem_filter.mp h).2) u hh hn d.pay hp
  obtain ⟨r,B,V,J,a,ch,hg,ha⟩ := u
  have hc : Quartz72.Input r g Γ B V J a w :=
    ⟨ch,hg,by have := hh.low;omega,by have := hh.high;omega⟩
  have hpay : 0 ≤ d.pay := by linarith only [hp]
  have h₂ := charge_travelling d hpay ss b hc sel ((filter_subset (fun v => ¬ f v) D).trans hs) (fun v hv => mem_filter.mpr
    ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
    (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) (fun _ h => (mem_filter.mp h).2) loss hl hw
  have hb := fee_budget (hφ.sub hs₂) (fun _ h => he _ (hs₂ h)) b ss.scale.large hu
    1 (by norm_num) le_rfl (fun _ _ h => (mem_filter.mp h).2)
  rw [one_mul] at hb
  have ht := add_le_add h₁ (h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hb hpay) (le_refl loss)))
  rw [←add_div,←Nat.cast_add,card_filter_add_card_filter_not,←add_assoc,←mul_add] at ht
  have hw : (∑ P ∈ A₁, divWeight E P)+(∑ P ∈ A₂, divWeight E P) = loadFour Γ cut E :=
    sum_filter_add_sum_filter_not _ _ _
  rwa [hw] at ht
end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedTotals

section PackRevisedMaps
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {N : Net Ω (Fin 5)} {C : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

def nodeDebit (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (a : Ideal R) :=
  firstProjection.payment E (value 170000)
    (closeTime i N C (seating N C i a)-value 215000) a (rankKid a)

def posted (p : Projection) (E : ℚ) (P : Ideal R) :=
  if P = ⊥ then 0 else p.actual E (isAxis P) P

def reserveAt (E : ℚ) (P : Ideal R) :=
  586300000000 * posted firstProjection E P + 41700000000 * posted secondProjection E P

def adjustment (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (A : Ideal R) :=
  if rankKid A = 1 then surfaceLoss A else lineError A (closeTime i N C (seating N C i A))

def chargedAt (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (Δ : Finset K)
    (cut : K → Ideal R) (P : Ideal R) :=
  reserveAt E P + ∑ A ∈ mine (kids Δ cut) (seating N C i) P, adjustment N C i A

def netSamples (n : ℕ) (debit : ℚ) :=
  max 0 (((n:ℚ)-max 0 debit)/Settlement.scale)

theorem netSamples_le (n : ℕ) (debit : ℚ) : netSamples n debit ≤ (n:ℚ)/Settlement.scale := by
  have hs := Settlement.Frame.scale_pos
  exact max_le (by positivity)
    (div_le_div_of_nonneg_right (sub_le_self _ (le_max_left ..)) hs.le)

theorem netSamples_paid (n : ℕ) {debit : ℚ} (hd : 0 ≤ debit) :
    (n:ℚ) ≤ netSamples n debit * Settlement.scale + debit := by
  rw [← sub_le_iff_le_add,← div_le_iff₀ Settlement.Frame.scale_pos]
  unfold netSamples
  rw [max_eq_right hd]
  exact le_max_right ..

/-- Group the multiplicity, time and two section degrees at the same prime.
    The extra element accounts for children without a threefold parent. -/
def registerRow (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (E : ℚ) (Δ : Finset K) (cut : K → Ideal R)
    (pick : Ideal R → Family) (P : Ideal R) : Entry where
  family := if P = ⊥ then .base else pick P
  t := closeTime i N C P
  N := netSamples (fiber Δ (home N C i cut) P).card (chargedAt N C i E Δ cut P)
  Q := ∑ A ∈ mine (kids Δ cut) (seating N C i) P, nodeDebit N C i E A
  G := if P = ⊥ then 0 else multiplier (isAxis P) E * degreeG P
  H := if P = ⊥ then 0 else firstProjection.actual E (isAxis P) P
  J := if P = ⊥ then 0 else secondProjection.actual E (isAxis P) P

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut) (E : ℚ) (pick : Ideal R → Family)
include q

theorem credit_total :
    (∑ P ∈ sponsors N C i Δ cut, (registerRow N C i E Δ cut pick P).Q) =
      q.children.due firstProjection E := by
  have seats : ∀ A ∈ kids Δ cut, seating N C i A ∈ sponsors N C i Δ cut := by
    intro A ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
  rw [← q.node_paid]
  exact sum_fiberwise_of_maps_to seats (nodeDebit N C i E)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedMaps

section PackRevisedEnrol
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {N : Net Ω (Fin 5)} {C : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut) (E : ℚ) (pick : Ideal R → Family)
include q

theorem register (gap : i.gap ≤ j.gap) :
    Register N C E i (sponsors N C i Δ cut) isAxis (registerRow N C i E Δ cut pick) where
  time := by
    intro P _
    change value 215000 ≤ closeTime i N C P
    unfold closeTime
    split
    · exact (show value 215000 ≤ value 900000 by norm_num [value,rat]).trans q.time.le
    exact le_max_left _ _
  stop := by
    intro P hp
    by_cases hn : P = ⊥
    · change closeTime i N C P ≤ _
      rw [closeTime,ite_eq_left hn]
    exact (q.sponsor hp hn).2.2
  samples := by
    intro P _
    exact le_max_left ..
  idle := by
    intro P _ he
    simp only [registerRow,ite_eq_left he,and_self]
  parent := fun P hp hn => (q.sponsor hp hn).1
  start := by
    intro P hp hn
    obtain ⟨ht,ho⟩ := (q.sponsor hp hn).2.1
    exact ⟨ht,fun A ha hP hd => (add_le_add le_rfl (Dual.val_le.mpr gap)).trans (ho A ha hP hd)⟩
  jet := fun _ _ hn => if_neg hn
  first := fun _ _ hn => if_neg hn
  second := fun _ _ hn => if_neg hn

end Regular
end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedEnrol

section PackRevisedRetain
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {N : Net Ω (Fin 5)} {C : ℕ} {E : ℚ}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}

open Auction
variable {τ : ℚ} {M G k f : ℕ} {L : Layers (value M)} {J P : Ideal R}
variable {a : Certificate.Interval.Terms E}

theorem sheet_charge (hp : Surface J) (he : 0 < E) (hm : E ≤ 20)
    (ht : value 900000 < τ) :
    surfaceLoss J ≤ 50000000000 * secondProjection.payment E (value 170000)
      (τ-value 215000) J 1 := by
  change surfaceN J + 800000*surfaceJ J ≤ 50000000000 * ((τ-value 215000)*
    ((surfaceJ J+Settlement.A*surfaceN J)/(4*Settlement.A*Dual.V*E)))
  have hv : 0 < Settlement.A := by norm_num [Settlement.A]
  have hw := Dual.V_pos
  have h₂ := surfaceN_nn hp.size.le
  have h₃ := surfaceJ_nn hp.size.le
  have hz : 685/100000 ≤ τ-value 215000 := by norm_num [value,rat] at ht ⊢; linarith
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*Settlement.A*Dual.V by positivity)) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz
    (add_nonneg h₃ (mul_nonneg hv.le h₂))) (by norm_num))
  norm_num [Settlement.A,Dual.V]
  linarith only [h₂,h₃]

namespace Regular
variable (q : Regular N C i j g w Γ Δ cut)
include q

theorem heights (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) :
    (∑ P ∈ sponsors N C i Δ cut, posted firstProjection E P) ≤ 1460 ∧
    (∑ P ∈ sponsors N C i Δ cut, posted secondProjection E P) ≤ 1460 := by
  have reg := q.register E (fun _ => .base) s.located.gap
  exact ⟨h.bound s.located.row (reg.outer s.survey s.located.valid firstProjection Entry.H
      s.survey.left reg.first (fun P hp he => (reg.idle P hp he).2.1)) reg.stop,
    h.bound s.located.row (reg.outer s.survey s.located.valid secondProjection Entry.J
      s.survey.right reg.second (fun P hp he => (reg.idle P hp he).2.2)) reg.stop⟩

theorem charge_nn (he : 0 < E) (P : Ideal R) (hP : P ∈ sponsors N C i Δ cut) : 0 ≤ chargedAt N C i E Δ cut P := by
  have hadj (A) (hA : A ∈ kids Δ cut) : 0 ≤ adjustment N C i A := by
    obtain ⟨hp,h₁,h₂,hc⟩ := q.kid hA
    have ht := (seated N C i A).low q.time hp h₂
    unfold adjustment
    split
    · exact surfaceLoss_nn h₂
    next hf =>
      have hd : dim A ≤ 1 := by unfold rankKid at hf; omega
      have hu : 0 ≤ timeL (closeTime i N C (seating N C i A)) := by
        unfold timeL lastAt
        norm_num [value,rat] at ht
        linarith only [ht]
      have hR : 0 ≤ lineR A := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hd
      have hN := lineN_nn hd
      have hH := lineH_nn hd
      unfold lineError
      positivity
  have hpost (p : Projection) : 0 ≤ posted p E P := by
    unfold posted
    split
    · exact le_rfl
    next hn => exact p.actual_nn he (q.sponsor hP hn).1
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hpost _))
    (mul_nonneg (by norm_num) (hpost _))) (sum_nonneg fun _ h => hadj _ (mem_filter.mp h).1)

theorem child_adjustments (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) (hm : E ≤ 20) :
    (∑ A ∈ kids Δ cut, adjustment N C i A) ≤ 2025000000000 +
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) := by
  let R := kids Δ cut
  have hx := (max_lt_iff.mp (q.children.both s)).2.le.trans (h.prices s.located.row)
  have he := s.survey.scale.large
  have ht (A) (ha : A ∈ R) := (seated N C i A).low q.time (q.kid ha).1 (q.kid ha).2.2.1
  unfold lineBill curvePart
  rw [sum_filter]
  apply le_trans _ (add_le_add
    (show 50000000000 * q.children.due secondProjection E ≤ 2025000000000 by linarith only [hx]) le_rfl)
  unfold Children.due
  rw [mul_sum]
  change (∑ A ∈ R, adjustment N C i A) ≤
    (∑ A ∈ R, 50000000000 * secondProjection.payment E (value 170000)
      (closeTime i N C (seating N C i A)-value 215000) A (rankKid A)) + _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro A ha
  have hc := (q.kid ha).2.2.2
  unfold adjustment
  by_cases hf : rankKid A = 1
  · rw [if_pos hf,if_neg (not_not.mpr hf),add_zero,hf]
    exact sheet_charge ((hc.resolve_left (fun z => by have := z.1; omega)).2) he hm (ht A ha)
  rw [if_neg hf,if_pos hf]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
    (secondProjection.pay_nn he (Dual.val_nn _) (q.children.nonneg A ha) hc))

theorem sum_charged (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) (hm : E ≤ 20) :
    (∑ P ∈ sponsors N C i Δ cut, chargedAt N C i E Δ cut P) ≤
      lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 940/1000*Settlement.scale := by
  have seats : ∀ A ∈ kids Δ cut, seating N C i A ∈ sponsors N C i Δ cut := by
    intro A ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact mem_insert_of_mem (mem_image_of_mem (home N C i cut) hz)
  unfold chargedAt reserveAt mine
  rw [sum_add_distrib,sum_fiberwise_of_maps_to seats,sum_add_distrib,←mul_sum,←mul_sum]
  obtain ⟨h₁,h₂⟩ := q.heights s h
  unfold Settlement.scale
  linarith only [h₁,h₂,q.child_adjustments s h hm]

theorem net_total (s : Selection N G C E L f (Settlement.lane k) i j)
    (h : Limits M k a) (hm : E ≤ 20) (pick : Ideal R → Family) :
    (Δ.card : ℚ) ≤
      (∑ P ∈ sponsors N C i Δ cut, (registerRow N C i E Δ cut pick P).N)*Settlement.scale +
      (lineBill (kids Δ cut) (fun A => closeTime i N C (seating N C i A)) + 940/1000*Settlement.scale) := by
  apply le_trans _ (add_le_add le_rfl (q.sum_charged s h hm))
  rw [← q.count_bags,Finset.sum_mul,←sum_add_distrib]
  exact sum_le_sum fun P hp => netSamples_paid _ (q.charge_nn s.survey.scale.large P hp)
end Regular
end Iris71.Certificate.Corridor.Section
end
end
end PackRevisedRetain
