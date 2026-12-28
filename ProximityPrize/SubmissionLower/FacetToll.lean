import ProximityPrize.SubmissionLower.JointToll
import ProximityPrize.SubmissionLower.Facet
import ProximityPrize.SubmissionLower.JointDeck
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section DiscretePulse
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

/-! A coefficient strictly above the minimum is at least one whole
valuation step above it. This permits rescaling the shifted prices until
the gain reaches one, separately for every pair of factors. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {Φ : Type} [Field Φ] {f g h : Polynomial Φ} {a b i k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {μ τ α β η : ℚ}

private theorem pulse_shift_discrete (f g : Polynomial Φ) (z : Φ) :
    pulse f g = resultant (taylor z f) (taylor z (if f = g then derivative g else g))
      f.natDegree g.natDegree :=
  (resultant_shift f (partner_degree f g) z).symm

theorem lift_second (hz : Holds v z 0) (hμ : 0 < μ) (hc : μ ≤ 1/48)
    (hf : f ≠ 0) (h : 1 < lift v μ z f) : 2 ≤ lift v μ z f := by
  obtain ⟨i,hi,he,_⟩ := v.first μ (taylor_ne z hf)
  have he' := gain_eq hμ v z f
  rw [gain,←he] at he'
  have hv := (price_shift hz hμ hf).plain i hi
  by_cases hu : 2 ≤ i
  · apply le_of_mul_le_mul_left _ hμ
    have hu' : (2:ℚ) ≤ i := by exact_mod_cast hu
    linarith only [mul_le_mul_of_nonneg_left hu' hμ.le,hv,he']
  have hi' : (i:ℚ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
  have hg := jump_score hf (show score v 0 f < v.val ((taylor z f).coeff i) by
    linarith only [mul_lt_mul_of_pos_left (hi'.trans_lt h) hμ,he'])
  apply le_of_mul_le_mul_left _ hμ
  linarith only [hg,hc,he',mul_nonneg hμ.le (Nat.cast_nonneg (α:=ℚ) i)]

def smallPart (x : ℚ) : ℚ := if x ≤ 1 then x else 0

theorem small_limits (hx : 0 ≤ α) :
    0 ≤ smallPart α ∧ smallPart α ≤ α ∧ smallPart α ≤ 1 := by
  unfold smallPart
  split <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem discrete_diag (hz : Holds v z 0) (hμ : 0 < μ) (hc : μ ≤ 1/48)
    (hf : f ≠ 0) :
    Holds v (pulse f f)
      (price v μ z f f + μ*(smallPart (lift v μ z f) * smallPart (lift v μ z f)) +
        μ*(lift v μ z f - 2*(smallPart (lift v μ z f))^2 -
          (lift v μ z f - smallPart (lift v μ z f))^2/40)) := by
  rcases le_or_gt (lift v μ z f) 1 with h|h
  · refine (pulse_plain hz hμ hf).mono ?_
    rw [smallPart,ite_eq_left h,price,ite_eq_left rfl]
    exact le_of_eq (by ring)
  rw [smallPart,ite_eq_right (not_le.mpr h)]
  rcases le_or_gt (lift v μ z f) 40 with ht|ht
  · have hl := lift_second hz hμ hc hf h
    have hl' := (lt_trans zero_lt_one h)
    have hp := discrete_shift hz hμ hf (inv_nonneg.mpr hl'.le) (inv_mul_cancel₀ hl'.ne').le
    have hd := hp.derivative_form (inv_pos.mpr hl')
    rw [max_eq_right (sub_nonneg.mpr h.le)] at hd
    rw [pulse_shift_discrete f f z,ite_eq_left rfl,taylor_derivative]
    refine (resultant_price hp hd (inv_nonneg.mpr hl'.le)).mono ?_
    rw [price,ite_eq_left rfl,←mul_assoc (lift v μ z f)⁻¹,inv_mul_cancel₀ hl'.ne']
    have hh := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)
    have hh' := mul_le_mul_of_nonneg_right hc (sq_nonneg (lift v μ z f))
    linarith only [hh,hh',hl]
  refine (pulse_price hz hμ hf hf).mono ?_
  rw [zero_mul,mul_zero,add_zero]
  refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le ?_)
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.le) (show 0≤lift v μ z f by linarith)]

theorem discrete_pair (hz : Holds v z 0) (hμ : 0 < μ) (hc : μ ≤ 1/48)
    (hf : f ≠ 0) (hg : g ≠ 0) (hne : g ≠ f) :
    Holds v (pulse f g)
      (price v μ z f g + μ*(smallPart (lift v μ z f)*smallPart (lift v μ z g))) := by
  by_cases hx : lift v μ z f ≤ 1
  · by_cases hy : lift v μ z g ≤ 1
    · have hp := discrete_shift hz hμ hf (zero_le_one : (0:ℚ) ≤ 1) (by simpa using hx)
      have hq := discrete_shift hz hμ hg (zero_le_one : (0:ℚ) ≤ 1) (by simpa using hy)
      rw [pulse_shift_discrete f g z,ite_eq_right (Ne.symm hne)]
      refine (resultant_price hp hq zero_le_one).mono ?_
      rw [price,ite_eq_right hne,smallPart,ite_eq_left hx,smallPart,ite_eq_left hy]
      have hn := mul_nonneg (lift_nonneg hz hμ hf) (lift_nonneg hz hμ hg)
      linarith only [mul_le_mul_of_nonneg_right hc hn,hn]
    simpa only [smallPart,ite_eq_right hy,mul_zero,add_zero] using pulse_price hz hμ hf hg
  simpa only [smallPart,ite_eq_right hx,zero_mul,mul_zero,add_zero] using pulse_price hz hμ hf hg

end Aster71.Gauge
end
end DiscretePulse

section DiscreteLoss
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false

/-! Sum the extra orders for distinct small lifts before paying for
the diagonal. The remaining loss is bounded by a completed square. -/
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {Φ : Type} [Field Φ] {f g h : Polynomial Φ} {a b i k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {μ τ α β η : ℚ}

theorem small_loss {ι : Type} (I : Finset ι) (liftSum S : ι → ℚ) (q : ℚ)
    (h : ∀ i ∈ I, 0 ≤ S i ∧ S i ≤ liftSum i ∧ S i ≤ q) :
    (∑ i∈I, (2*(S i)^2 + (liftSum i - S i)^2/40)) - (∑ i∈I, S i)^2 ≤
      q^2 + ((∑ i∈I, liftSum i)-q)^2/39 := by
  classical
  let U := ∑ i∈I, S i
  let V := ∑ i∈I, (liftSum i - S i)
  have hv : V = (∑ i∈I, liftSum i) - U := sum_sub_distrib liftSum S
  have hn (i) (hi : i∈I) : 0 ≤ liftSum i - S i := sub_nonneg.mpr (h i hi).2.1
  have hs : (∑ i∈I, (2*(S i)^2 + (liftSum i - S i)^2/40)) ≤
      ∑ i∈I, (2*q*S i + V*(liftSum i-S i)/40) := by
    refine sum_le_sum fun i hi => ?_
    have h₁ := mul_le_mul_of_nonneg_right (h i hi).2.2 (h i hi).1
    have h₂ := mul_le_mul_of_nonneg_right (show liftSum i - S i ≤ V from single_le_sum hn hi) (hn i hi)
    nlinarith only [h₁,h₂]
  conv_rhs at hs => rw [sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
  change _ ≤ 2*q*U+V*V/40 at hs
  have he : (∑ i∈I, liftSum i) = U+V := by linarith only [hv]
  rw [he]
  change _ - U^2 ≤ q^2 + (U+V-q)^2/39
  nlinarith only [hs,sq_nonneg (40*(U-q)+V)]

theorem discrete_base (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ)
    (hc : μ ≤ 1/48) (hh : h≠0) (hl : h.natDegree≤l) :
    Holds v (collision h l) (2*l*score v 0 h +
      μ*((lift v μ z h)^2-(a:ℚ)^2-(lift v μ z h-a)^2/39)) := by
  let liftSum := fun f => (copies h f:ℚ)*lift v μ z f
  let S := fun f => (copies h f:ℚ)*smallPart (lift v μ z f)
  let T := fun f => 2*(S f)^2+(liftSum f-S f)^2/40
  let D := fun f => (copies h f:ℚ)*liftSum f-T f
  have hp : Holds v (cluster h)
      (∑ f∈parts h,∑ g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
        μ*(S f*S g)+(if g=f then μ*D f else 0))) := by
    unfold cluster
    refine Holds.prod fun f hf => Holds.prod fun g hg => ?_
    by_cases he : g=f
    · subst g
      rw [ite_eq_left rfl]
      refine ((discrete_diag hz hμ hc (good hh hf).1.ne_zero).pow _).mono ?_
      unfold D T S liftSum
      push_cast
      exact le_of_eq (by ring)
    rw [ite_eq_right he,add_zero]
    refine ((discrete_pair hz hμ hc (good hh hf).1.ne_zero (good hh hg).1.ne_zero he).pow _).mono ?_
    unfold S
    push_cast
    exact le_of_eq (by ring)
  have hd (f) (hf : f∈parts h) :
      (∑ g∈parts h,if g=f then μ*D f else 0)=μ*D f := by rw [sum_ite_eq',ite_eq_left hf]
  have hS : (∑ f∈parts h,∑ g∈parts h,μ*(S f*S g)) = μ*(∑ f∈parts h,S f)^2 := by
    simp_rw [←mul_sum]
    rw [←sum_mul,pow_two]
  simp only [sum_add_distrib] at hp
  rw [sum_congr rfl hd,total_price _ _ _ hh,hS,←mul_sum] at hp
  have hD : (∑ f∈parts h,D f) = (∑ f∈parts h,(copies h f:ℚ)*(copies h f*lift v μ z f)) -
      (∑ f∈parts h,T f) := sum_sub_distrib (fun f => (copies h f:ℚ)*liftSum f) T
  rw [hD] at hp
  refine (((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
  have hT : (∑ f∈parts h,T f) - (∑ f∈parts h,S f)^2 ≤
      (a:ℚ)^2 + (lift v μ z h-a)^2/39 := by
    rw [lift_sum v μ z hh]
    apply small_loss (parts h) liftSum S a
    intro f hf
    have hx := lift_nonneg hz hμ (good hh hf).1.ne_zero
    obtain ⟨h₁,h₂,h₃⟩ := small_limits hx
    refine ⟨mul_nonneg (Nat.cast_nonneg _) h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _),?_⟩
    rcases hx.eq_or_lt with he|he
    · unfold S
      rw [←he,smallPart,ite_eq_left zero_le_one,mul_zero]
      positivity
    have ha : (copies h f:ℚ) ≤ a := by exact_mod_cast ht f hf he
    exact (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) (copies h f))).trans
      (by simpa using ha)
  have h₂ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (total_nonpos v hh)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hT hμ.le,h₂]

def discreteWidth (τ k : ℚ) := (38*τ+40*k)/39

theorem discreteRetained (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ)
    (hc : μ ≤ 1/48) (hh : h≠0) (hl : h.natDegree≤l) (hu : 0≤score v 0 h)
    (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : μ*τ≤score v μ (taylor z h)) :
    Holds v (collision h l) (μ*discreteWidth τ a*(τ-a)) := by
  refine (discrete_base ht hz hμ hc hh hl).mono ?_
  have hw : μ*τ≤score v 0 h+μ*lift v μ z h := by rw [gain_eq hμ,gain,add_sub_cancel]; exact hs
  have hn := (Nat.cast_nonneg (α:=ℚ) a).trans ha
  have h₁ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 76*τ+2*a by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (show 76*τ+2*a ≤ 78*(l:ℚ) by linarith only [ha,hl']) hu
  have h₃ := mul_nonneg hμ.le (sq_nonneg (lift v μ z h-τ))
  unfold discreteWidth
  linarith only [h₁,h₂,h₃]

end Aster71.Gauge
end
end DiscreteLoss

section FacetToll
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

def shiftWidth (μ τ k : ℚ) :=
  if μ ≤ 1/48 then discreteWidth τ k else 2*k

theorem shiftWidth_pos (μ : ℚ) (ht : 0 < τ) (ha : 0 < α) :
    0 < shiftWidth μ τ α := by
  unfold shiftWidth discreteWidth
  split <;> positivity

theorem shiftWidth_mono (μ τ : ℚ) (ha : α ≤ β) :
    shiftWidth μ τ α ≤ shiftWidth μ τ β := by
  unfold shiftWidth discreteWidth
  split <;> linarith only [ha]

theorem shiftedRetained (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ)
    (hh : h≠0) (hl : h.natDegree≤l) (hu : 0≤score v 0 h)
    (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : μ*τ≤score v μ (taylor z h)) :
    Holds v (collision h l) (μ*shiftWidth μ τ a*(τ-a)) := by
  unfold shiftWidth
  split
  next hc => exact discreteRetained ht hz hμ hc hh hl hu ha hl' hs
  exact strongRetained ht hz hμ hh hl hu ha hl' hs

/-- The local retention ratio dominates the difference of the two squared multiplicities. -/
theorem width_ratio (hμ : 0<μ) (hk : 0<α) (ha : α≤β) (hb : β≤τ) :
    (τ*τ-β*β)*(μ*shiftWidth μ τ α*(τ-α)) ≤
      μ*shiftWidth μ τ β*(τ-β)*(τ*τ) := by
  have hτ := hk.trans_le (ha.trans hb)
  have hw : (τ+β)*shiftWidth μ τ α ≤ shiftWidth μ τ β*(τ+α) := by
    unfold shiftWidth discreteWidth
    split <;> nlinarith only [mul_le_mul_of_nonneg_left ha hτ.le]
  have h := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (ha.trans hb))
  have h' : (τ+α)*(τ-α) ≤ τ*τ := by nlinarith only [sq_nonneg α]
  have hc := mul_le_mul_of_nonneg_left h' (shiftWidth_pos μ hτ (hk.trans_le ha)).le
  rw [mul_assoc (shiftWidth μ τ β)] at h
  have hh := mul_le_mul_of_nonneg_left (h.trans hc) (sub_nonneg.mpr hb)
  linarith only [mul_le_mul_of_nonneg_left hh hμ.le]

theorem Local.facet (hv : Local v φ.toRingHom u) (hd : Steady v δ) (hc : δ z=0)
    (hz : Holds v z 0) (hz' : IsAlgebraic E z) (hμ : 0<μ) (hh : h≠0)
    (hu : 0≤score v 0 h) (hl : h.natDegree≤l) (he : h.eval z≠0)
    (hm : Guarded E δ h a) (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : slanted φ u μ τ z h) :
    ∀ (x y : ℚ), 0 ≤ x → 0 ≤ y →
      v.val (collision h l) ≤ x → v.val (moving δ h l ⌈τ⌉₊) ≤ y →
      collision h l ≠ 0 → moving δ h l ⌈τ⌉₊ ≠ 0 →
      0<a → (a:ℚ) < τ → 1 ≤ x/(μ*shiftWidth μ τ a*(τ-a)) + y/(τ*τ) := by
  intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
  have ht := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  have h₁ := mul_pos (mul_pos hμ (shiftWidth_pos μ ht (by exact_mod_cast ha₀ : (0:ℚ)<a))) (sub_pos.mpr hlt)
  have h₂ : 0 < τ*τ := by positivity
  have h₃ := hv.sloped hz hh hu hs
  by_cases ht' : free v μ z h a
  · have hr := (shiftedRetained ht' hz hμ hh hl hu ha hl' h₃ hn₁).trans hxy
    exact le_add_of_le_of_nonneg ((one_le_div h₁).mpr hr) (div_nonneg hy h₂.le)
  let F := (parts h).filter (fun f => 0 < lift v μ z f)
  have ha' : ∃ f ∈ F, a < copies h f := by
    unfold free at ht'
    push Not at ht'
    obtain ⟨f,hf,hg,hb⟩ := ht'
    exact ⟨f,mem_filter.mpr ⟨hf,hg⟩,hb⟩
  obtain ⟨g,hg,hb⟩ := ha'
  obtain ⟨f,hf,hmax⟩ := exists_max_image F (copies h) ⟨g,hg⟩
  have hb' := hb.trans_le (hmax g hg)
  obtain ⟨hf,hg⟩ := mem_filter.mp hf
  have hfree : free v μ z h (copies h f) := fun j hj pos =>
    hmax j (mem_filter.mpr ⟨hj,pos⟩)
  have hd' : coeffDer δ f≠0 := by
    intro hd₀
    have he' : f.eval z≠0 := by
      obtain ⟨r,hr⟩ := (good hh hf).2.2
      intro he₀
      exact he (by rw [hr,Polynomial.eval_mul,he₀,zero_mul])
    exact hg.not_ge (hv.no_gain hz' hμ (good hh hf).1.ne_zero he' (hm f hf hd₀ hb'))
  have hm' := (moving_gain_capped (a:=⌈τ⌉₊) hd hz hc hμ hu hh hf hl hg hd' hn₂).trans hyx
  have hcast : τ ≤ (⌈τ⌉₊:ℚ) := Nat.le_ceil _
  rw [Nat.cast_min] at hm'
  by_cases ht'' : (copies h f:ℚ)≤τ
  · rw [min_eq_right (ht''.trans hcast)] at hm'
    have hr := (shiftedRetained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
    have hq := width_ratio hμ (show 0<(a:ℚ) by exact_mod_cast ha₀)
      (by exact_mod_cast hb'.le : (a:ℚ) ≤ copies h f) ht''
    have hz₂ : (τ*τ-(copies h f:ℚ)*copies h f)/(τ*τ) ≤ x/(μ*shiftWidth μ τ a*(τ-a)) := by
      rw [div_le_div_iff₀ h₂ h₁]
      exact hq.trans (mul_le_mul_of_nonneg_right hr h₂.le)
    refine le_trans ?_ (add_le_add hz₂ (div_le_div_of_nonneg_right hm' h₂.le))
    rw [← add_div,sub_add_cancel,div_self h₂.ne']
  have hh' := le_of_not_ge ht''
  exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le) ((one_le_div h₂).mpr
    ((mul_le_mul (le_min hcast hh') hh' ht.le (ht.le.trans (le_min hcast hh'))).trans hm'))

end Aster71.Gauge
end
end FacetToll

section FacetDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

def sharpened (l k : ℕ) (μ τ M N : ℚ) :=
  (l:ℚ)+2*l*M/(μ*shiftWidth μ τ k*(τ-k))+(2*l*M+(⌈τ⌉₊:ℚ)*l*N)/(τ*τ)

variable {d₀ : Derivation ℤ E E}

theorem Setting.facet [CharP Φ 2130706433]
    (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (hf : Fractions φ.toRingHom) (hd : Follows φ H d₀ δ)
    (hi : Function.Injective ζ) (hz : ∀ z,d₀ (ζ z)=0)
    (ha : ∀ z∈I₀,Aligned d₀ (j₀ z) 3) (hs : b₀-1≤s) (ht : u₀-3+1≤t)
    (hh : h≠0) (hp : h∈Banner.roof φ l a b n) (hl : l<2130706433)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hguard : Guarded E δ h k)
    (hslant : ∀ z∈I₀,slanted φ (j₀ z) μ τ (algebraMap E Φ (ζ z)) h) :
    (I₀.card:ℚ) ≤ sharpened l k μ τ (ticket B₀ l₀ b₀ u₀ A₀ a b) (ticket B₀ l₀ b₀ u₀ A₀ s t) := by
  have hcap := main_cap hb.scene.standard hp
  have hlen := (Banner.mem_palette.mp hp).1
  let I := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))≠0
  let J₀ := I₀.filter fun z => h.eval (algebraMap E Φ (ζ z))=0
  have hsI : I ⊆ I₀ := filter_subset ..
  have ht₀ : J₀.card ≤ l := by
    have hg := (algebraMap E Φ).injective.comp hi
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
      (fun z hz => (mem_filter.mp hz).2)).trans hlen
  have hsplit : J₀.card + I.card = I₀.card :=
    card_filter_add_card_filter_not (s:=I₀) _
  have hg := hd.growth hb.scene.standard hb.model.law hs ht hcap
  have he := collision_ne hh (hlen.trans_lt hl) l
  have he' := moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
  have hx := hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
    (collision_space E hh hlen) he hsI
  have hy := hb.sumPlus (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
    (moving_space E hh δ l ⌈τ⌉₊) he' hsI
  rw [charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
  rw [charge_add,charge_mul,charge_mul] at hy
  push_cast at hy
  let L := collision h l
  let R := moving δ h l ⌈τ⌉₊
  let x := fun z => max 0 ((v₀ z).val L)
  let y := fun z => max 0 ((v₀ z).val R)
  have h₁ : (∑ z∈I,x z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b := by
    unfold ticket x L
    linarith only [hx]
  have h₂ : (∑ z∈I,y z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
      (⌈τ⌉₊:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t := by
    unfold ticket y R
    linarith only [hy]
  have h₃ : ∀ z ∈ I, 1 ≤ x z/(μ*shiftWidth μ τ k*(τ-k)) + y z/(τ*τ) := by
    intro z hI
    obtain ⟨hZ,hne⟩ := mem_filter.mp hI
    have hv := hb.points z hZ
    have hh₀ := hb.scene.orders z hZ
    rw [thick_one,aeval_eq_eval] at hh₀
    exact hv.facet (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
      (hv.constant _) (isAlgebraic_algebraMap _) hμ hh (hv.roof hh hp) hlen hne
      hguard hk.le hτ (hslant z hZ) (x z) (y z)
      (le_max_left ..) (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ hk
  have h₄ := sum_le_sum h₃
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
  have hpτ := lt_of_le_of_lt (Nat.cast_nonneg _) hk
  have hW := shiftWidth_pos μ hpτ (by exact_mod_cast hk₀ : (0:ℚ)<k)
  rw [←hsplit,Nat.cast_add,sharpened,add_assoc]
  refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
  exact div_le_div_of_nonneg_right h₂ (by positivity)

end Aster71.Deck
end
end FacetDeck
