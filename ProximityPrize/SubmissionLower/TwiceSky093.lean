-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceFrost093
import ProximityPrize.SubmissionLower.TwiceSky061
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticRate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
theorem large_num {b x y u v : ℚ}
    (hb : 1 ≤ b) (he : Link.c θ*b ≤ x)
    (hk : y ≤ 16*x^3/Dual.V^2)
    (hi : u ≤ 65612/4*y+b^2) (hj : v ≤ 65611^2*y) :
    u + v ≤ (4*131222^2+400520)/Dual.V^2*x^3 := by
  have hh := pow_le_pow_left₀ (mul_nonneg (Link.c_pos Dual.slope).le
    (zero_le_one.trans hb)) he 3
  have hx : b^2 ≤ b^3 := by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
  norm_num [Link.c,θ,Dual.V] at hh hk ⊢
  linarith only [hi,hj,hk,hh,hx,sq_nonneg b]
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
end Iris71.Geo.Ruling
end
end

/- AtlasStaticLarge71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
theorem physical_surface (he : includeRaw H = fromJet f)
    (hp : J.IsPrime) (hd : dim J = 2) (hq : J = Ideal.span {f})
    (hw : 0 < degreeOf 2 f) (hl : staticFee slots (fromJet f) ≤ 247000)
    (pk : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ staticCoefficient*staticFee slots (fromJet f)^3 := by
  let test z := aeval (point g s z) (pderiv 2 (includeRaw H)) = 0
  let U := Γ.filter test
  let W := Γ.filter fun z => ¬test z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  have hon (z : K) (hm : z ∈ Γ) : jets g s z ∈ zeroLocus Ω J := by
    intro p h
    rw [hq,Ideal.mem_span_singleton] at h
    obtain ⟨r,rfl⟩ := h
    rw [map_mul,←partials_eval,hz z hm,zero_mul]
  have hw' := depth_live hw
  have he' : depth f ≤ extent f := le_max_right ..
  have hc := static_limit hl
  have hn := partial_free hw hc
  have hl₀ := singular_price hw' he' he (static_bound he) hp hd hq (hq.symm ▸ hn) hc
    pk hh (hU.trans hs) (fun z h => hon z (hU h)) (fun z h => (mem_filter.mp h).2)
  have hl₁ := static_price hw' he' (bound_raw.mp (static_bound he)) hp hd pk hh (hW.trans hs)
    (fun z h => hon z (hW h)) (fun z h => by rw [he,hz z (hW h)])
    (fun z h => (mem_filter.mp h).2)
  have hk := large_stage hw
  rw [←hq] at hk
  have hb : (1:ℚ) ≤ f.totalDegree := by
    exact_mod_cast (show 1 ≤ f.totalDegree from hw.trans_le (degreeOf_le_totalDegree ..))
  refine le_trans (le_of_eq ?_) (large_num hb (static_width_bound f) hk hl₀ hl₁)
  exact_mod_cast (card_filter_add_card_filter_not test).symm
theorem large_static (hp : Parent P false) (q : JetLaw P f i j) (he : includeRaw H = fromJet f)
    (hw : 0 < degreeOf 2 f) (hl : staticFee slots (fromJet f) ≤ 247000)
    (pk : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ staticCoefficient*staticFee slots (fromJet f)^3 :=
  physical_surface he (hp.prime.comap fromJet) (show dim (jetIdeal P) = 2 from hp.jets)
    q.equation hw hl pk hh hs (fun z h => hz z h _ q.mem)
end Iris71.Geo.Ruling
end
end

/- AtlasStoneJet71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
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
end Iris71.Geo.Ruling
end
end

/- AtlasStoneRegular71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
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
end Iris71.Geo.Ruling
end
end

/- AtlasStoneVisible71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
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
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0)
    (ht : ∀ z ∈ Γ,aeval (jets g s z) Q = 0)
    (hv : ∀ z ∈ Γ,visible e (jets g s z)) :
    (Γ.card:ℚ) ≤ 65612*500*(16*staticFee slots (fromJet f)^3/V^2) := by
  have hi := Ideal.isPrime_span_singleton_of_prime hp
  have hn := surf_dim hp
  have hu : Q ∉ Ideal.span {f} := fun he => hq (Ideal.mem_span_singleton.mp he)
  obtain ⟨L,hL⟩ := proper_cut (n:=1) hi hu hn
  let M := stage (extent f) (depth f)
  have hgood : Good M := stage_good ..
  have hl : ProperList [M] := by simpa [ProperList] using hgood
  have hw' := depth_live hw
  have he' : depth f ≤ extent f := le_max_right ..
  have hc' : ∀ I ∈ L, mass (jets g s) Γ 1 I ≤ 65612 * mixed I [M] := by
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
end Iris71.Geo.Ruling
end
end

/- AtlasStonePrice71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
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
    (h : (u ≤ 65612/4*(16*x^3/V^2) + b^2 ∧ v ≤ a*(a+1:ℚ)*(4*x^3/V^2)) ∨
       (u ≤ 546500*b^2 ∧ v ≤ 65612*500*(16*x^3/V^2))) :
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
    65612*500*(16*x^3/V^2) ≤ a*(a+1:ℚ)*(4*x^3/V^2) := by
  have hy : (75184:ℚ) ≤ a := by exact_mod_cast ha
  have hz : (65612*2000:ℚ) ≤ a*(a+1:ℚ) := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ 4*x^3/V^2 by positivity)
  exact le_trans (le_of_eq (by ring)) hh
theorem regular_price (hD : D.g = g) (hs : Γ ⊆ D.labels) (hw : Dew71.Window D a)
    (hf : staticFee slots (fromJet f) < 11) (hp : Prime f) (hv : 0 < degreeOf 2 f)
    (he : includeRaw H = fromJet f)
    (hg : Geo.Packet g s D.labels h) (hh : h ≤ 5433)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) f = 0) (hb : ∀ z ∈ Γ,aeval (jets g s z) (pderiv 2 f) ≠ 0) :
    (Γ.card:ℚ) ≤ a*(a+1:ℚ)*(4*staticFee slots (fromJet f)^3/V^2) := by
  rcases regular_fork hD hs hw hf hp hv he hz hb with ⟨Q,hq,hd,ht⟩ | hu
  · have ht' : ∀ z ∈ Γ,visible f (jets g s z) := fun z h => ⟨1,hb z h⟩
    exact (visible_proper hp hv he (static_bound he) hq hd (Or.inl rfl) hg hh hs hz ht ht').trans
      (proper_num hw.allow (area_pos ..))
  exact hu
end Iris71.Geo.Ruling
end
end

/- AtlasStoneRaw71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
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
    (he : includeRaw H = fromJet f) (hg : Geo.Packet g s D.labels h) (hh : h ≤ 5433)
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
    (mul_le_mul_of_nonneg_left (large_stage hv) (show (0:ℚ) ≤ 65612/4 by norm_num)) _)
  refine le_trans (le_of_eq ?_) (trim_nums hw.allow (size_floor hv) (static_width_bound f)
    (Or.inl ⟨hm,hl₁⟩))
  exact_mod_cast (card_filter_add_card_filter_not test).symm
end Iris71.Geo.Ruling
end
end

/- AtlasStoneFlat71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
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
theorem plane_price (hg : Geo.Packet g s t h) (hh : Tuning c h) (hs : Γ ⊆ t)
    (he : e ≠ 0) (hw : degreeOf 2 e = 0) (hd : e.totalDegree < p7000)
    (hz : ∀ z ∈ Γ,aeval (jets g s z) e = 0) :
    (Γ.card:ℚ) ≤ 546500*(e.totalDegree:ℚ)^2 := by
  have hn : fromJet e ≠ 0 := (map_ne_zero_iff _ (rename_injective _ jet_inj)).mpr he
  have hw' : degreeOf 2 (fromJet e) = 0 := by
    change degreeOf (xSlot slots 2) (rename (xSlot slots) e) = 0
    rwa [degreeOf_rename_of_injective jet_inj]
  rw [←jet_width e]
  exact static_plane_count hg hh hs hn hw' (fixed_jet e) (by rwa [jet_width])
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
theorem missing_price (hg : Geo.Packet g s t h) (hh : Tuning c h) (hs : Γ ⊆ t)
    (he : e ≠ 0) (hd : e.totalDegree < p7000)
    (hz : ∀ z ∈ Γ,¬ visible e (jets g s z)) :
    (Γ.card:ℚ) ≤ 546500*(e.totalDegree:ℚ)^2 := by
  obtain ⟨i,hi,hj,hk⟩ := partial_terminal he hd
  refine (plane_price hg hh hs hi hj (hk.trans_lt hd) ?_).trans ?_
  · intro z h
    exact not_ne_iff.mp (fun hn => hz z h ⟨i,hn⟩)
  gcongr
end Iris71.Geo.Ruling
end
end

/- AtlasStoneDescent71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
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
theorem descent_price (hg : Geo.Packet g s t h) (hh : Tuning c h) (hs : Γ ⊆ t)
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
  have hl₀' : (U.card:ℚ) ≤ 546500*(f.totalDegree:ℚ)^2 := hl₀.trans (by gcongr)
  have hl₁ := visible_proper hp hv he hc hq (hd.trans ((short_limits hf).1.trans (by decide)))
    (Or.inr rfl) hg hh.high (hW.trans hs) (fun z h => by rw [←partials_eval];exact hz z (hW h))
    (fun z h => extract_zero l he (hz z (hW h))) (fun z h => not_not.mp (mem_filter.mp h).2)
  refine le_trans (le_of_eq ?_) (trim_nums ha (size_floor hv) (static_width_bound f)
    (Or.inr ⟨hl₀',hl₁⟩))
  exact_mod_cast (card_filter_add_card_filter_not test).symm
end Iris71.Geo.Ruling
end
end

/- AtlasStoneAll71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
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
    (hg : Geo.Packet g s D.labels h) (hh : Tuning c h)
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
    (hg : Geo.Packet g s D.labels h) (hh : Tuning c h)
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
end Iris71.Geo.Ruling
end
end

/- AtlasStoneFinal71 -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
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
theorem static_choice (p : Geo.Packet g s t h)
    (hw : (h ≤ 1514 ∧ a = 76030) ∨ (h ≤ 5433 ∧ a = 83868)) :
    ∃ D : Dew71.Family, D.g = g ∧ D.labels = t ∧ Dew71.Window D a := by
  obtain ⟨r,B,U,F,b,q,hm,hd,ht,_⟩ := p
  let m := if a = 76030 then 19002 else 20962
  have hl : 19002 ≤ m := by unfold m;split <;> decide
  have hu : m ≤ 20962 := by unfold m;split <;> decide
  have hf : ∀ {z}, z ∈ t → (g z).natDegree ≤ 94581+2*m := by
    intro z hz
    refine (q.degree z hz).trans ?_
    unfold m
    split <;> omega
  have htight : ∀ {z}, z ∈ t → (g z).natDegree ≤ 136504 := by
    intro z hz
    exact (q.degree z hz).trans (by omega)
  refine ⟨⟨r,g,t,ht,hm,m,hl,hu,hf,q.inj,htight⟩,rfl,rfl,?_⟩
  change (m = 19002 ∧ a = 76030) ∨ (m = 20962 ∧ a = 83868)
  unfold m
  split <;> omega
theorem static_prices {Q : Iris71.Motion} (p : Geo.Packet g s t h) (hh : Tuning c h)
    (hw : (h ≤ 1514 ∧ a = 76030) ∨ (h ≤ 5433 ∧ a = 83868))
    (hl : Q.L = 11) (hq : 0 ≤ Q.A) (ha : trimRate a ≤ Q.A * Census.scale) :
    StaticPrices Q g s t := by
  obtain ⟨D,hD,rfl,hw'⟩ := static_choice p hw
  refine ⟨hq,?_⟩
  intro F hp hf _ hs Γ hΓ hz
  obtain ⟨f,rfl⟩ := hf.of_jet
  rw [hl] at hs
  have hh' := static_jet hD hΓ hw' hs hp p hh hz
  have hn : 0 ≤ staticFee slots (fromJet f) := area_pos ..
  rw [mul_right_comm Q.A]
  exact hh'.trans (mul_le_mul_of_nonneg_right ha (pow_nonneg hn _))
theorem static_first (p : Geo.Packet g s t h) (hh : Tuning Dual.first h) :
    StaticPrices cfg880G g s t := by
  have hl : h ≤ 1514 := by
    have h₀ := hh.value
    change 9920+h ≤ 11434 at h₀
    omega
  exact static_prices (a:=76030) p hh (.inl ⟨hl,rfl⟩) rfl
    (by norm_num [cfg880G]) (by norm_num [cfg880G,trimRate,V,Census.scale])
theorem static_second (p : Geo.Packet g s t h) (hh : Tuning Dual.second h) :
    StaticPrices cfg1080G g s t :=
  static_prices (a:=83868) p hh (.inr ⟨hh.high,rfl⟩) rfl
    (by norm_num [cfg1080G]) (by norm_num [cfg1080G,trimRate,V,Census.scale])
end Iris71.Geo.Ruling
end
end
end Twice
