import ProximityPrize.SubmissionLower.JointToll
import ProximityPrize.SubmissionLower.DiscreteLoss
import ProximityPrize.SubmissionLower.JointDeck
set_option linter.all false

set_option autoImplicit false

section FacetToll
set_option autoImplicit false
set_option Elab.async true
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

theorem Local.facet (hv : Local v φ.toRingHom u) (hd : Steady v δ) (hc : δ z=0)
    (hz : Holds v z 0) (hz' : IsAlgebraic E z) (hμ : 0<μ) (hh : h≠0)
    (hu : 0≤score v 0 h) (hl : h.natDegree≤l) (he : h.eval z≠0)
    (hm : Guarded E δ h a) (ha : (a:ℚ)≤τ) (hl' : τ≤l) (hs : slanted φ u μ τ z h) :
    ∀ (x y : ℚ), 0 ≤ x → 0 ≤ y →
      v.val (collision h l) ≤ x → v.val (moving δ h l (a+1)) ≤ y →
      collision h l ≠ 0 → moving δ h l (a+1) ≠ 0 →
      0<a → (a:ℚ) < τ → 1 ≤ x/(μ*shiftWidth μ τ a*(τ-a)) + y/((a+1:ℚ)*τ) := by
  intro x y hx hy hxy hyx hn₁ hn₂ ha₀ hlt
  have ht := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
  have h₁ := mul_pos (mul_pos hμ (shiftWidth_pos μ ht (by exact_mod_cast ha₀ : (0:ℚ)<a))) (sub_pos.mpr hlt)
  have h₂ : 0 < (a+1:ℚ)*τ := by positivity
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
  have hm' := (moving_gain_exact hd hz hc hμ hu hh hf hl hg
    (show a+1≤copies h f from hb') hd' hn₂).trans hyx
  rw [Nat.cast_add,Nat.cast_one] at hm'
  have hz₁ : (copies h f:ℚ)/τ ≤ y/((a+1:ℚ)*τ) := by
    rw [le_div_iff₀ h₂]
    field_simp
    linarith only [hm']
  by_cases ht'' : (copies h f:ℚ)≤τ
  · have hc' := (shiftedRetained hfree hz hμ hh hl hu ht'' hl' h₃ hn₁).trans hxy
    have hz₂ : (τ-copies h f)/τ ≤ x/(μ*shiftWidth μ τ a*(τ-a)) := by
      rw [le_div_iff₀ h₁]
      have hq : shiftWidth μ τ a*(τ-a) ≤ shiftWidth μ τ (copies h f)*τ :=
        mul_le_mul (shiftWidth_mono _ _ (by exact_mod_cast hb'.le : (a:ℚ) ≤ copies h f))
          (by linarith only [Nat.cast_nonneg (α:=ℚ) a]) (sub_nonneg.mpr ha)
          ((shiftWidth_pos μ ht (by exact_mod_cast (lt_trans ha₀ hb') : (0:ℚ)<copies h f)).le)
      calc
        _ = μ*(τ-copies h f)*(shiftWidth μ τ a*(τ-a))/τ := by field_simp
        _ ≤ μ*(τ-copies h f)*(shiftWidth μ τ (copies h f)*τ)/τ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq
            (mul_nonneg hμ.le (sub_nonneg.mpr ht''))) ht.le
        _ = μ*shiftWidth μ τ (copies h f)*(τ-copies h f) := by field_simp
        _ ≤ x := hc'
    refine le_trans ?_ (add_le_add hz₂ hz₁)
    rw [← add_div,sub_add_cancel,div_self ht.ne']
  exact le_add_of_nonneg_of_le (div_nonneg hx h₁.le)
    (le_trans ((one_le_div ht).mpr (le_of_not_ge ht'')) hz₁)

end Aster71.Gauge
end
end FacetToll

section FacetDeck
set_option autoImplicit false
set_option Elab.async true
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
  (l:ℚ)+2*l*M/(μ*shiftWidth μ τ k*(τ-k))+(2*l*M+(k+1:ℚ)*l*N)/((k+1:ℚ)*τ)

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
  have he' := moving_ne hh (hlen.trans_lt hl) hlen δ (k+1)
  have hx := hb.sumPlus ((asymptotic_spread hf hh hcap).pow (2*l))
    (collision_space E hh hlen) he hsI
  have hy := hb.sumPlus (moving_cost hf hh hlen (k+1) hcap hg)
    (moving_space E hh δ l (k+1)) he' hsI
  rw [charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
  rw [charge_add,charge_mul,charge_mul] at hy
  push_cast at hy
  let L := collision h l
  let R := moving δ h l (k+1)
  let x := fun z => max 0 ((v₀ z).val L)
  let y := fun z => max 0 ((v₀ z).val R)
  have h₁ : (∑ z∈I,x z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b := by
    unfold ticket x L
    linarith only [hx]
  have h₂ : (∑ z∈I,y z) ≤ 2*l*ticket B₀ l₀ b₀ u₀ A₀ a b +
      (k+1:ℚ)*l*ticket B₀ l₀ b₀ u₀ A₀ s t := by
    unfold ticket y R
    linarith only [hy]
  have h₃ : ∀ z ∈ I, 1 ≤ x z/(μ*shiftWidth μ τ k*(τ-k)) + y z/((k+1:ℚ)*τ) := by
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
