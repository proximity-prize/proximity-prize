import ProximityPrize.SubmissionLower.Arc027
import ProximityPrize.SubmissionLower.BendStrip
import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.CroppedPages
import ProximityPrize.SubmissionLower.FourthCompare
set_option linter.all false
set_option Elab.async false

section AgMerge_Facet
set_option autoImplicit false

section Facet
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {f g h : Polynomial Φ} {a b c j k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {q₀ q₁ μ α β τ : ℚ}

-- A fixed row break at one keeps the two lowest terms of the diagonal resultant.
theorem rampResult (hf : Prices v μ f m q₀ α) (hg : Prices v μ g n q₁ β)
    (hμ : 0≤μ) (c : ℕ)
    (hc : τ≤stairs (c+β) (m+n)-stairs c m-stairs (β-(α-c)) n) :
    Holds v (resultant f g m n) (n*q₀+m*q₁+μ*τ) := by
  let R := fun i:Fin (m+n) => μ*ramp (c+β) i
  let D : Fin (m+n) → ℚ := fun j:Fin (m+n) => j.addCases
    (fun u:Fin m => q₁-μ*ramp c u) (fun u:Fin n => q₀-μ*ramp (β-(α-c)) u)
  have h (i j : Fin (m+n)) : Holds v (sylvester f g m n i j) (R i+D j) := by
    unfold sylvester R D
    rw [Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left,Fin.addCases_left]
      split
      next hj => rw [add_comm (c:ℚ) β];exact hg.column hμ c hj.1
      exact Holds.zero _ _
    | right j =>
      rw [Fin.addCases_right,Fin.addCases_right]
      split
      next hj =>
        rw [show (c:ℚ)+β=α+(β-(α-c)) by ring]
        exact hf.column hμ _ hj.1
      exact Holds.zero _ _
  refine (det_rows _ R D h).mono ?_
  unfold R D
  rw [row_total,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,col_total]
  linarith only [mul_le_mul_of_nonneg_left hc hμ]


theorem pulse_extra (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0)
    (hL : 1 ≤ lift v μ z f) :
    Holds v (pulse f f)
      (f.natDegree*score v 0 f+f.natDegree*score v 0 f+μ*(2*(lift v μ z f-1))) := by
  have h₁ := price_shift hz hμ hf
  have h₂ := h₁.derivative_form hμ
  rw [max_eq_right (sub_nonneg.mpr hL)] at h₂
  rw [pulse,←resultant_shift f (partner_degree f f) z,partner,ite_eq_left rfl,taylor_derivative]
  refine rampResult h₁ h₂ hμ.le 1 ?_
  have hn : 1 ≤ f.natDegree := by exact_mod_cast hL.trans h₁.high
  have hc := stairs_mono (lift v μ z f) (Nat.add_le_add hn hn)
  have he : stairs 0 f.natDegree=0 := by
    simpa [stairs] using (stairs_end (m:=0) (Nat.zero_le f.natDegree)).symm
  have hOne : stairs 1 f.natDegree=1 := by
    have h := (stairs_end hn).symm
    norm_num [stairs,sum_range_succ,ramp] at h
    exact h
  norm_num only [hOne,Nat.cast_one,sub_self,he,show (1:ℚ)+(lift v μ z f-1)=lift v μ z f by ring]
  norm_num [stairs,sum_range_succ,ramp,max_eq_right h₁.low,
    max_eq_right (sub_nonneg.mpr hL)] at hc ⊢
  linarith only [hc]

theorem pulse_plain (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0) :
    Holds v (pulse f f) (f.natDegree*score v 0 f+f.natDegree*score v 0 f) := by
  have h₁ := price_shift hz hμ hf
  rw [pulse,←resultant_shift f (partner_degree f f) z,partner,ite_eq_left rfl,taylor_derivative]
  refine (resultant_price h₁ (h₁.derivative_form hμ) hμ.le).mono ?_
  exact le_add_of_nonneg_right (mul_nonneg hμ.le (mul_nonneg h₁.low (le_max_left ..)))

-- The upper bound on what the diagonal can subtract is superadditive.
def taxCap (q x : ℚ) := min (x^2) (q^2+(x-q)^2)

theorem tax_add {q x y : ℚ} (_hq : 0≤q) (hx : 0≤x) (hy : 0≤y) :
    taxCap q x+taxCap q y≤taxCap q (x+y) := by
  unfold taxCap
  apply le_min
  · exact (add_le_add (min_le_left ..) (min_le_left ..)).trans
      (by nlinarith only [mul_nonneg hx hy])
  rcases le_total q x with h|h
  · exact (add_le_add (min_le_right ..) (min_le_left ..)).trans
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) hy])
  rcases le_total q y with h'|h'
  · exact (add_le_add (min_le_left ..) (min_le_right ..)).trans
      (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr h')])
  exact (add_le_add (min_le_left ..) (min_le_left ..)).trans
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')])

theorem tax_sum {ι : Type} (I : Finset ι) (w : ι → ℚ) (q : ℚ) (hq : 0≤q)
    (hw : ∀ i ∈ I,0≤w i) :
    ∑ i ∈ I,taxCap q (w i) ≤ taxCap q (∑ i ∈ I,w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [taxCap,sq_nonneg]
  | @insert i I hi ih =>
    have ht : ∀ j ∈ I,0≤w j := fun j hj => hw _ (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi]
    exact (add_le_add le_rfl (ih ht)).trans
      (tax_add hq (hw _ (mem_insert_self ..)) (sum_nonneg ht))

end Aster71.Gauge
end
end Facet

section FacetPrice
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Gauge
open Pool
open Finset Polynomial Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {f g h : Polynomial Φ} {a b c j k l m n : ℕ} {z : Φ}
variable {v : Scale Φ} {q₀ q₁ μ α β τ : ℚ}


-- Keep the ordinary product of pairwise resultants, but strengthen its diagonal.
theorem diagonalLift (hz : Holds v z 0) (hμ : 0<μ) (hf : f≠0)
    (hc : 0 < lift v μ z f → m≤a) :
    Holds v (pulse f f^(m*m))
      (((m*m:ℕ):ℚ)*price v μ z f f+μ*((m:ℚ)*(m*lift v μ z f)-taxCap a (m*lift v μ z f))) := by
  let x := (m:ℚ)*lift v μ z f
  have ha : (0:ℚ)≤a := Nat.cast_nonneg _
  have hl := lift_nonneg hz hμ hf
  have hn := Nat.cast_nonneg (α:=ℚ) m
  rcases le_total x (a:ℚ) with h|h
  · have hc' : taxCap a x=x^2 := min_eq_left (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)])
    refine ((pulse_plain hz hμ hf).pow (m*m)).mono ?_
    rw [show taxCap a (m*lift v μ z f)=_ from hc',price,ite_eq_left rfl]
    unfold x
    push_cast
    exact le_of_eq (by ring)
  rcases hl.eq_or_lt with h₀|h₀
  · refine ((pulse_price hz hμ hf hf).pow (m*m)).mono ?_
    rw [←h₀,mul_zero,mul_zero,taxCap]
    simp
  have hm : (m:ℚ)≤a := by exact_mod_cast hc h₀
  have hc' : taxCap a x=(a:ℚ)^2+(x-a)^2 :=
    min_eq_right (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)])
  rcases le_total ((a:ℚ)+m) x with hx|hx
  · refine ((pulse_price hz hμ hf hf).pow (m*m)).mono (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr ?_)))
    rw [show taxCap a (m*lift v μ z f)=_ from hc']
    change (m:ℚ)*x≤_
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx),
      mul_nonneg ha (sub_nonneg.mpr hm)]
  by_cases he : m=0
  · subst m
    refine ((pulse_price hz hμ hf hf).pow (0*0)).mono ?_
    simp [taxCap]
  have hL : 1≤lift v μ z f := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<m by positivity)
    rw [mul_one]
    exact hm.trans h
  refine ((pulse_extra hz hμ hf hL).pow (m*m)).mono ?_
  rw [show taxCap a (m*lift v μ z f)=_ from hc',price,ite_eq_left rfl]
  have hd := mul_nonneg hμ.le (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hx))
  unfold x at hd ⊢
  push_cast
  linarith only [hd]

theorem compressed (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) :
    Holds v (collision h l)
      (2*l*score v 0 h+μ*(2*a*(lift v μ z h-a))) := by
  let wgt := fun f => (copies h f:ℚ)*lift v μ z f
  let adjFee := fun f => μ*(copies h f*wgt f-taxCap a (wgt f))
  have hp : Holds v (cluster h)
      (∑ f∈parts h,∑ g∈parts h,(((copies h f*copies h g:ℕ):ℚ)*price v μ z f g+
        (if g=f then adjFee f else 0))) := by
    unfold cluster
    refine Holds.prod fun f hf => Holds.prod fun g hg => ?_
    by_cases he : g=f
    · subst g
      rw [ite_eq_left rfl]
      exact diagonalLift hz hμ (good hh hf).1.ne_zero (ht f hf)
    rw [ite_eq_right he,add_zero]
    exact (pulse_price hz hμ (good hh hf).1.ne_zero (good hh hg).1.ne_zero).pow _
  have hdiag (f) (hf : f ∈ parts h) :
      (∑ g∈parts h,if g=f then adjFee f else 0)=adjFee f := by rw [sum_ite_eq',ite_eq_left hf]
  simp only [sum_add_distrib] at hp
  rw [sum_congr rfl hdiag,total_price _ _ _ hh] at hp
  refine (((Holds.self v h.leadingCoeff).pow (2*l)).mul hp).mono ?_
  have hx : (∑ f∈parts h,wgt f)=lift v μ z h := (lift_sum v μ z hh).symm
  have hd := tax_sum (parts h) wgt a (Nat.cast_nonneg _)
    (fun f hf => mul_nonneg (Nat.cast_nonneg _) (lift_nonneg hz hμ (good hh hf).1.ne_zero))
  rw [hx] at hd
  have h₁ := mul_le_mul_of_nonneg_left (hd.trans (min_le_right ..)) hμ.le
  have h₂ := mul_le_mul_of_nonpos_right (show (h.natDegree:ℚ)≤l by exact_mod_cast hl)
    (total_nonpos v hh)
  unfold adjFee wgt
  unfold wgt at h₁
  rw [←mul_sum,sum_sub_distrib]
  push_cast
  linarith only [h₁,h₂]

theorem strongRetained (ht : free v μ z h a) (hz : Holds v z 0) (hμ : 0<μ) (hh : h≠0)
    (hl : h.natDegree≤l) (hu : 0≤score v 0 h) (ha : (a:ℚ)≤τ) (hl' : τ≤l)
    (hs : μ*τ≤score v μ (taylor z h)) :
    Holds v (collision h l) (μ*(2*a)*(τ-a)) := by
  refine (compressed ht hz hμ hh hl).mono ?_
  have hw : μ*τ≤score v 0 h+μ*lift v μ z h := by rw [gain_eq hμ,gain,add_sub_cancel];exact hs
  have h₁ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℚ) a)
  have h₂ := mul_le_mul_of_nonneg_right (ha.trans hl') hu
  linarith only [h₁,h₂]

end Aster71.Gauge
end
end FacetPrice
end AgMerge_Facet

section AgMerge_BendGuard
set_option autoImplicit false
/- AsterPlaneGuard71 -/
section
/-! Guard the aggregate resultant argument with the weighted degree of the last two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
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

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

theorem last_capLin (hp : h∈Banner.roofLin φ l a b (n+1)) :
    cloud E h≤sheet φ Banner.scaleLin Banner.scaleLin n n := by
  refine cloud_le.mpr fun i => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 i
  have hv : WeightCap Banner.scaleLin n P := fun x hx =>
    Nat.le_of_lt_succ (Banner.strip_memLin.mp (Banner.tail_memLin.mp hP x hx)).2.2
  exact ⟨P,hv,hv,he⟩

theorem mixed_widthLin (hn : pderiv 2 (pderiv 3 H)≠0) : 3≤Banner.widthLin H := by
  have hi := mem_vars_iff_degreeOf_ne_zero.mpr (degree_if_partial hn)
  obtain ⟨ν,hν,h⟩ := (mem_vars_iff_mem_support 2).mp hi
  have hh : ν+Finsupp.single 3 1∈H.support := by
    rw [MvPolynomial.mem_support_iff] at hν ⊢
    rw [coeff_pderiv] at hν
    exact left_ne_zero_of_mul hν
  have ht : Banner.tailLin (ν+Finsupp.single 3 1)≤Banner.widthLin H :=
    Koala73.Loom.highest Banner.scaleLin H _ hh
  rw [Banner.tail_eqLin] at ht
  simp [Finsupp.single_apply] at ht
  have := Finsupp.mem_support_iff.mp h
  omega


theorem bend_full (hr : h ∈ Banner.roofLin φ r a b (n+1)) :
    h ∈ Banner.roof φ r a b (b+1) := by
  refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hr
  intro F hF
  refine Banner.tail_mem.mpr fun x hx => ?_
  obtain ⟨h1,h2,_⟩ := Banner.strip_memLin.mp (Banner.tail_memLin.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw [Banner.tail_eq]
  rw [Contact.ord_eq] at h2
  omega

theorem guardLin [CharP Φ p] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hv : H.totalDegree<p) (ht : H.totalDegree*a<p)
    (hm : Multiplicity φ δ l) (hu : Banner.widthLin H*n < 2*l*(k+1))
    (hh : h≠0) (hr : h∈Banner.roofLin φ r a b (n+1)) : Guarded E δ h k := by
  intro f hf he hk i
  have hz : δ (f.coeff i)=0 := by rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
  refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf (bend_full hr) i) (copies_pos hf) ht ?_ hz
  by_contra hx
  obtain ⟨u,hi⟩ := hm _ hz hx
  have hc : Cut φ 2 Banner.scaleLin (Banner.widthLin H) :=
    make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp le_rfl)
      ((hp H).mpr (dvd_refl _)) hn
  have hw := hc.width_bound hφ (ribbon_factor hφ hh hf (last_capLin hr) i) (trans_block hx hi)
  change l*copies h f*(1*2)≤_ at hw
  rw [show l*copies h f*(1*2)=2*l*copies h f by ring] at hw
  exact hu.not_ge ((Nat.mul_le_mul_left (2*l) hk).trans hw)

end Aster71.Plane
end
end
end AgMerge_BendGuard

section AgMerge_FacetToll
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
end AgMerge_FacetToll

section AgMerge_LinearGraph
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial Coord E →+* F} {δ : Derivation ℤ F F} {M : Motion E Coord}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}


open Aster71.Clipped

theorem kept3 (h : WeightCap tag 0 Q) : active Q 2 := by
  have he : tag=mask 2 := by funext j;fin_cases j <;> rfl
  rw [he] at h
  exact kept_iff.mp h

theorem linear_constant (h : WeightCap tag 1 Q) (hd : pderiv 3 Q = 0) : active Q 2 := by
  intro i hi
  by_contra hn
  have h₃ : i=3 := by fin_cases i <;> first | rfl | contradiction
  subst i
  obtain ⟨x,hx,hx'⟩ := coord_term hi
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := h _ hx
  rw [tag_eq,Finsupp.add_apply,Finsupp.single_eq_same] at he
  have ht : y 3 = 0 := by omega
  apply mem_support_iff.mp hx
  have hc := congrArg (fun f : MvPolynomial Coord E => f.coeff y) hd
  simp [coeff_pderiv,ht] at hc
  exact hc

theorem split_linear (h : endWeight Q ≤ 1) :
    active (pderiv 3 Q) 2 ∧ active (Q-pderiv 3 Q*MvPolynomial.X 3) 2 := by
  have hQ : WeightCap tag 1 Q := Finset.sup_le_iff.mp h
  have hA : WeightCap tag 0 (pderiv 3 Q) := hQ.pd 3
  have ha := kept3 hA
  refine ⟨ha,linear_constant (hQ.sub (hA.mul (WeightCap.var 3))) ?_⟩
  rw [map_sub,pderiv_mul,ha.silent (by decide)]
  simp

theorem graph_decompC (h : Law Q 3 b (v+2)) (hv : 0 < v) (ht : endWeight Q ≤ 1) (hm : pderiv 2 (pderiv 3 Q)=0)
    (hs : v ≤ s) (hb : b ≤ s+1) :
    ∃ G : Graph E,G.law = Q ∧ G.Bounded s v := by
  let A := pderiv 3 Q
  let C₀ := Q-A*MvPolynomial.X 3
  have hi : WeightCap Fin.val (v-1) A := by
    have h' := h.index.pd 3
    change WeightCap Fin.val (v+2-3) A at h'
    exact h'.mono (by omega)
  have hA : active A 2 := (split_linear ht).1
  have hA' : active (pderiv 2 A) 0 := by
    unfold A
    rw [hm]
    exact kept_iff.mp WeightCap.zero
  have he : WeightCap Fin.val (v+2) C₀ :=
    h.index.sub ((hi.mul (WeightCap.var 3)).mono (show v-1+3 ≤ v+2 by omega))
  have hd : active C₀ 2 := (split_linear ht).2
  have ho : A.totalDegree ≤ s :=
    total_of_cap (((WeightCap.of_total h.ordinary).pd 3).mono (show b-1 ≤ s by omega))
  have hc : C₀.totalDegree ≤ s+1 :=
    total_of_cap (((WeightCap.of_total h.ordinary).mono hb).sub
      ((WeightCap.of_total ho).mul (WeightCap.var 3)))
  let G : Graph E := ⟨A,C₀,hA,hd,hA'⟩
  exact ⟨G,add_sub_cancel _ _,hv,hs,ho,hc,hi,he⟩

end Aster71
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Census.Model
open MvPolynomial
variable {a₀ c₀ : ℚ}

theorem graph_countC [CharP E 2130706433]
    (hm : Model B₀ R y (v₀+2))
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hsc : B₀.Scene R T j₀ (fun _ => 1) a₀ c₀)
    (hs : s ≤ 17) (hv : 0 < v₀) (hv' : v₀ ≤ 4) (ht : Clipped.endWeight R ≤ 1) (hmix : pderiv 2 (pderiv 3 R)=0) (hy : y ≤ s+1) (hw : v₀ ≤ s)
    (hd : pderiv 3 R ≠ 0) (hshort : ShortEq k R)
    (h₁ : firstCost s v₀ ≤ e) :
    (T.card:ℚ) ≤ 564400000000000*e + a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)) := by
  obtain ⟨G,rfl,hb⟩ := graph_decompC hm.law hv ht hmix hw hy
  let p := fun z => eval (j₀ z) (pderiv 3 G.law) = 0
  have hh : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.law = 0 := by
    intro z hz
    simpa only [thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
  have ha : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.A ≠ 0 := by
    intro z hz
    rw [←G.pd_law]
    exact (mem_filter.mp hz).2
  have hh' : G.a ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e := by
    rw [G.pd_law] at hmix
    exact fun h _ => (h hmix).elim
  have hg := Graph.regular_count hp (hj.sub (filter_subset _ _) le_rfl)
    hr hb (hs.trans (by decide)) hv' hh ha hshort h₁ hh'
  have hc := hm.derivative_bound hsc hd
  rw [←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
  exact add_le_add hg hc

end Census.Model

end Aster71
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E

namespace Full
variable (h : Full f y H b u T)
include h
theorem graph_countC (g : Concrete k f y) (hF : ShortEq k H) (hu : u = v+2)
    (hs : m ≤ 17) (hv : 0 < v) (hv' : v ≤ 4) (ht : Clipped.endWeight H ≤ 1) (hmix : pderiv 2 (pderiv 3 H)=0) (hy : b ≤ m+1) (hw : v ≤ m)
    (h₁ : firstCost m v ≤ A) :
    (T.card:ℚ) ≤ 564400000000000*A + discard b u := by
  subst u
  obtain ⟨B,l,hg⟩ := origin_gauge h.low h.small
  rw [discard,←hg.convert]
  exact (h.model hg.toRoom).graph_countC g.properties (g.jets_at h.inside)
    g.rates (h.unit g.toSetup hg) hs hv hv' ht hmix hy hw h.derivative hF h₁

end Full

end Aster71.Layers

namespace Aster71.Tests
open Layers Raw Census

theorem sixth_cost {b : ℕ} (hl : 2≤b) (hu : b≤15) :
    564400000000000*firstCost (↑(max 4 (b-1):ℕ)) 4 + discard b 6 ≤ income b 6 := by
  have h : 564400000000000*180*(6*(max 4 (b-1))*4^2)+fee b 6 b 6 ≤
      720*income b 6+564400000000000*180*(3*4^3) := by
    interval_cases b <;> decide +kernel
  have hh := graph_cleared h
  push_cast at hh
  unfold firstCost
  norm_num
  exact hh

end Aster71.Tests
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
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

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {G : Graph E}

theorem linear_axis (hp : Banner.principal φ H) (ht : Clipped.endWeight H ≤ 1)
    (hn : φ (pderiv 3 H) ≠ 0) : axis φ 3 ∈ roofField φ := by
  have hh := (hp H).mpr (dvd_refl _)
  have he : axis φ 3 = -φ (H-pderiv 3 H*MvPolynomial.X 3)/φ (pderiv 3 H) := by
    rw [eq_div_iff hn,axis,map_sub,map_mul,hh,zero_sub,neg_neg,mul_comm]
  rw [he]
  exact div_mem (neg_mem (floor_le (floor_active φ (split_linear ht).2)))
    (floor_le (floor_active φ (split_linear ht).1))

theorem linear_all (hp : Banner.principal φ H) (htop : Clipped.endWeight H ≤ 1) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) (z : Φ) : z∈roofField φ := by
  have hi (i : Coord) : axis φ i∈roofField φ := by
    by_cases h : i=3
    · subst i
      exact linear_axis hp htop hn
    exact floor_le (floor_axis φ (by omega))
  have hv (P : MvPolynomial Coord E) : φ P∈roofField φ := by
    induction P using MvPolynomial.induction_on with
    | C e => exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
    | add P Q hP hQ => rw [map_add];exact add_mem hP hQ
    | mul_X P i hP => rw [map_mul];exact mul_mem hP (hi i)
  obtain ⟨P,Q,hq,he⟩ := hφ z
  exact ((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)

theorem linear_multiplicity (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) (hd : Follows φ H d₀ δ) (htop : Clipped.endWeight H ≤ 1)
    (hm : pderiv 2 (pderiv 3 H)≠0) : Multiplicity φ δ 2 := by
  obtain ⟨D,hD,hf⟩ := has_flow hd hn
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hn) 2
  refine double (fun z hz ht h => ?_)
  have hh := polynomial_motion hx ht h (linear_all hp htop hφ hn z) hD.polynomial (hf z hz)
  rw [hD.next 2 (by decide)] at hh
  exact proper_pole hp hm hh


end Aster71.Plane
end
end
end AgMerge_LinearGraph

section AgMerge_Slateord5_17
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! For a linear highest derivative, one separant is sufficient for the full implicit motion. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
open Deck
open Gauge
open Pool
open Finset Module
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

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

theorem linearSixCurve (hj : JetData family ξ u₀ d₀ J I₀ 3 n) (hm : Law H 3 b 6)
    (htop : Clipped.endWeight H ≤ 1)
    (hs : Speeds B₁ l s 4) (hb : b-1≤s) (hh : ∀ z∈I₀,eval (J z) H=0)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) (hr : r₁.Valid basis.d)
    (hn : 2*r₁.beta≤n) (hl : l≤r₁.c) :
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 ((r₁.c:ℚ)/l) := by
  have hv : active (pderiv 3 H) 2 := (split_linear htop).1
  have hx := fun z hz => simple_regular (hj.aligned z hz) (hh z hz) (he z hz) (hv.silent (by decide))
  have h₁ : (simple H d₀).Small B₁.S s := by
    rw [hs.first]
    exact simple_small (WeightCap.of_total hm.ordinary) (after_one 3) hb hs.ordinary
  have h₂ : (simple H d₀).Small B₁.T 4 := by
    rw [hs.second]
    exact simple_small hm.index (after_index 3) (by decide) (by decide)
  have hc := (simple H d₀).onCurve hx hj.init hj.constant hj.unit hj.char hj.fresh
    hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
  refine hc.all hr hn hl ?_
  simpa only [Motion.flow,simple,eval_X] using hj.values

end Aster71.Coast
end
end
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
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

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem linearSixSurface (hm : Model B₁ H b 6)
    (htop : Clipped.endWeight H ≤ 1) (g : Concrete k₀ family J)
    (hx : Tile B₁ s 4) (hb : b-1≤s)
    (ht : I₀⊆family.labels) (hh : ∀ z∈I₀,eval (J z) H=0)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 1 (117300/(6:ℚ)) ∧
    RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _ => 1) 2 (117300^2/(6:ℚ)^2) := by
  have h₁ := g.rates.bounds.2.2.2.1
  have h₂ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := Coast.linearSixCurve (g.jets.sub ht (le_refl 3)) hm.law htop hx.speed hb hh he g.rates
    (by omega) (by omega)
  have hy : (g.rate.c:ℚ)+1≤117300 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hy' : (g.rate.c:ℚ)≤117300 := by linarith
  constructor
  · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
  refine (hc.surface (by omega) hx.speed.pos).mono ?_
  rw [div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_two]
  exact mul_le_mul hy' hy (by positivity) (by positivity)

theorem linearSixScene (h : Full family J H b 6 I₀) (g : Concrete k₀ family J)
    (htop : Clipped.endWeight H ≤ 1) (hx : Tile B₁ s 4) (hb : b-1≤s)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) ((117300:ℚ)^2/(6:ℚ)^2) (117300/(6:ℚ)) := by
  have h₁ : ∀ z∈I₀,H∈thick (J z) 1 := fun z hz => by
    rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
  have h₂ : 0<∑ _z∈I₀,(1:ℕ) := by simpa using card_pos.mpr h.nonempty
  obtain ⟨ha,hb⟩ := linearSixSurface (h.model hx.toRoom) htop g hx hb h.inside h.vanishes he
  exact ⟨h.prime,hx.toStandard,h₁,h₂,hb,ha,by positivity,by positivity⟩

end Aster71.Swell
end
end
end AgMerge_Slateord5_17

section AgMerge_LinearMotion
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast

theorem simple_global (h : pderiv 3 (pderiv 3 R)=0) (d : Derivation ℤ E E) :
    Normal d (simple R d) := by
  change Implicit.delta d (after 3) R 3 (pderiv 3 R) = pderiv 3 R * dr d 1 (after 3) (pderiv 3 R)
  rw [Implicit.delta_formula,h,mul_zero,sub_zero]

theorem simple_parallel (d : Derivation ℤ E E) (R : MvPolynomial Coord E)
    (I : Ideal (MvPolynomial Coord E)) : Parallel d I (simple R d) (scalarMotion d R) := by
  intro F
  rw [sub_eq_zero.mpr (show _ = _ from ?_)]
  · exact I.zero_mem
  simp only [simple,scalarMotion,Implicit.motion,Motion.differential,dr_apply,mul_sum,mul_add,mul_assoc]

structure Sleek (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₂ : (scalarMotion d Q).Small B.T 7
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

variable {P₀ : Ideal (MvPolynomial Coord E)} {j : K → Coord → E} {basis : f.Basis} {v₂ : ℕ} {B₁ : Box Coord}
  {U : MvPolynomial Coord E}

theorem Sleek.reconstruct (h : Sleek P₀ T basis ι u d j n r B₁ l s v₂ U)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ r.surface) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P₀ = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d U) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P₀ h.heavy.prime
  have hD : φ (scalarMotion d U).D ≠ 0 := by
    have h₀ : φ (pderiv 3 U) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (r.surface:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

theorem simple_scale_price (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 49584 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    60000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (49584:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (540000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*49584*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 540000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem Sleek.closed (h : Sleek D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 4 ≤ v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*7*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) (by decide) h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=60000000*v₀*L) (by
      norm_num [Nat.factorial]
      have hx : (4:ℚ)*L≤v₀*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
      linarith)
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply simple_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Aster71
end
end AgMerge_LinearMotion

section AgMerge_LinearRates
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast

variable {steps extra price : ℕ}

theorem reserveSimple (hr : r.Valid b.d) (hb : b₀≤28) (hs : s≤54) :
    ∃ extra steps, ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps ∧
      63000 ≤ r.surface+extra := by
  obtain ⟨extra,steps,h⟩ := reserve_fresh hr hb hs
  by_cases hh : 63000 ≤ r.surface+extra
  · exact ⟨extra,steps,h,hh⟩
  have hc : r.c+1 ≤ 117300 := hr.bounds.2.2.2.2.1
  have he : r.surface + (63000-r.surface) = 63000 := by omega
  refine ⟨63000-r.surface,steps,⟨?_,?_,h.size,h.positive,h.tangent⟩,he.ge⟩
  · rw [he]
    exact (Nat.mul_le_mul_right _ hc).trans (by unfold freshRate;split_ifs <;> decide)
  · exact h.room.trans (Nat.mul_le_mul_left _ (by omega))

theorem Heavy.simpleFresh [CharP E 2130706433]
    (spec : ReserveFresh r b.d b₀ s price extra steps)
    (h : Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j₀ T 3 n)
    (hm : ∀ z ∈ T,(simple R d).Regular d (j₀ z))
    (hcost : 63000 ≤ r.surface+extra)
    (hs : Speeds B₀ l s v₀) (h₁ : (simple R d).Small B₀.S s)
    (h₂ : (simple R d).Small B₀.T v₀)
    (hv : 4 ≤ v₀) (hs' : v₀ ≤ s) (hmax : s ≤ 54)
    (hR : R ∈ D) (hq : Prime R) (hdeg : R.totalDegree ≤ b₀) (hbnd : b₀ ≤ 28)
    (hsep : pderiv 3 R ∉ D)
    (hf : (simple R d).check d b ι u n r.x ∉ Ideal.span {R}) :
    Tangent ((simple R d).differential d) D ∧ (simple R d).check d b ι u n r.x ∈ D := by
  let M₀ := simple R d
  let Q := M₀.check d b ι u n r.x
  obtain ⟨hb,hx,_,_,_,ht,_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ Q (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hw : 18740 < r.x := by omega
  have he := spec.room
  generalize hδ : (18740:ℕ) = δ₁ at hw he
  have hc := Motion.controlled h₁ h₂ hm
  have hQ : Still (M₀.differential d) D steps Q := h.still hfee
    (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) hc.deriv
  refine ⟨?_,hQ 0 spec.positive⟩
  have hzero : Tangent (M₀.differential d) (Ideal.span {R}) :=
    Tangent.principal (by
      change Implicit.delta d (after 3) R 3 R ∈ Ideal.span {R}
      rw [Implicit.delta_Q]; exact Ideal.zero_mem _)
  have hT := hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
    (Ideal.mem_span_singleton_self R)
  by_cases hl : affineDegree D ≤ 83000
  · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
      (p:=2130706433) (by decide) (by omega) ?_
    intro F hF hF'
    have hh : F.totalDegree ≤ 83000 := by exact_mod_cast hF'.trans hl
    have ht' : Tariff B₀ s v₀ F 62250 := by
      constructor
      · rw [hs.first]
        exact (WeightCap.of_total hh).mono (by omega)
      rw [hs.second]
      exact (weight_ordinary (k:=3) (fun i => by omega) _).mono (by omega)
    exact h.still ht' (t:=1) (by decide) (by omega)
      (fun z hz => thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
  apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
  have hd : Q.totalDegree ≤ (37236*37236+2*37236)*s := by
    have ht' := hfee.first
    rw [hs.first] at ht'
    have ha := hr.bounds.2.2.1
    have hw' : r.wt b.d ≤ 37236*37236+2*37236 :=
      (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
    exact (total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
  have hq' : (R.totalDegree:ℚ)*Q.totalDegree ≤ steps*83000 := by
    exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
  change (R.totalDegree:ℚ)*Q.totalDegree < _
  exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))

end Aster71
end
end AgMerge_LinearRates

section AgMerge_LinearFresh
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

open MvPolynomial
variable {b₀ w₀ : ℕ}

open Coast

theorem JetData.simple_surface [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 60000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ 6 s 4)
    (hdeg : Law R 3 b₀ 6) (htop : Clipped.endWeight R ≤ 1) (hmax : b₀ ≤ 28)
    (hb₀ : b₀-1 ≤ s) (hs' : 4 ≤ s) (hmax' : s ≤ 54) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((freshRate b₀ s:ℚ)^2/(6:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hW : (scalarMotion d R).Small Fin.val 7 := hdeg.second (by decide)
  have hf := h.ambientFresh hb hr ⟨ht,Or.inl (by decide)⟩ hq (hdeg.ordinary.trans hmax)
    hR hv ha hW (by decide) (Or.inl (by decide))
  have h₁ : (simple R d).Small B₀.S s := by
    rw [hs.first]
    exact simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
  have h₂ : (simple R d).Small B₀.T 4 := by
    rw [hs.second]
    exact simple_small hdeg.index (after_index 3) (by decide) (by decide)
  have h₃ : pderiv 3 (pderiv 3 R) = 0 := (split_linear htop).1.silent (by decide)
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := linearSixCurve h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
  obtain ⟨extra,steps,spec,hcost⟩ := reserveSimple hr hmax hmax'
  refine RateCap.mono ?_ (spec.money (l:=6))
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s 4 6 ((r.c+1:ℚ)/6) (r.surface+extra) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hb' : b.d ≤ r.x := by have := hr.bounds; omega
  have hcomp (P : Ideal (MvPolynomial Coord E)) (hp : P.IsPrime) (hu : pderiv 3 R ∉ P)
      (htan : Tangent ((simple R d).differential d) P) :
      (simple R d).check d b ι (ν Polynomial.X) n r.x ∈ P ↔
      (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ P :=
    (simple_parallel d R P).check hp le_rfl hu (hp.mul_notMem hu hu) htan
      (simple_global h₃ d) (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
  have hzero : Tangent ((simple R d).differential d) (Ideal.span {R}) :=
    Tangent.principal (by
      change Implicit.delta d (after 3) R 3 R ∈ Ideal.span {R}
      rw [Implicit.delta_Q]; exact Ideal.zero_mem _)
  have haux := mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
    (fun hx => hsep (hD hx)) hzero).mp hf
  have hr' := fun z hz => simple_regular (h.aligned z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
  obtain ⟨htan,hsing⟩ := hH.simpleFresh spec hr (by omega) (h.sub hu (le_refl 3))
    hr' hcost hs h₁ h₂ (by decide) hs' hmax' hD' hq hdeg.ordinary hmax hsep haux
  have hI : Sleek D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 4 R :=
    ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
      by rw [hs.second]; exact hW,(simple_parallel d R D).tangent hp le_rfl hsep htan,
      (hcomp _ hp hsep htan).mp hsing⟩
  exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper (by decide) (by decide)
    (by decide) hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))

end Aster71
end
end AgMerge_LinearFresh

set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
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

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


def linearSize (b : ℕ) := max 5 (b-1)

def linearGross (b u a w : ℕ) : ℕ :=
  (rate b u)^2*4*((6*u*a+6*w*b)*4+12*u*w*linearSize b-11*u*w*4)

def LinearPermit (b u a w z : ℕ) :=
  u=6 ∧ linearGross b u a w ≤ gross b u z 0 ∧
    linearGross b u (b-1) (u-2) ≤ gross b u (b-1) (u-2)

instance {z : ℕ} : Decidable (LinearPermit b u₁ a w z) := by unfold LinearPermit;infer_instance

theorem linearPrice {s t : ℕ} (hp : core b u₁) (hx : Tile B₁ (linearSize b) 4)
    (hg : linearGross b u₁ a w ≤ gross b u₁ s t) :
    ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w ≤ price b u₁ s t := by
  have h : 11*u₁*w*4 ≤ (6*u₁*a+6*w*b)*4+12*u₁*w*linearSize b := by
    have hv : 4≤linearSize b := by unfold linearSize;omega
    refine (Nat.mul_le_mul_left _ hv).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hx' : (linearGross b u₁ a w:ℚ) = 36*ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w := by
    unfold linearGross
    rw [Nat.cast_mul,Nat.cast_sub h]
    unfold ticket Aster71.Layers.charge
    rw [hx.x,hx.y]
    unfold Census.mixed
    push_cast
    ring
  have hy := gross_identity (bounds hp).2.2.2.2.2.1.le s t
  have hh : (linearGross b u₁ a w:ℚ) ≤ gross b u₁ s t := by exact_mod_cast hg
  linarith only [hx',hy,hh]

theorem linearRegular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hR : ShortEq k₀ H)
    (hu : u₁=6) (htop : Clipped.endWeight H ≤ 1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (linearSize b) 4 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117300/6) := by
  subst u₁
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩ := tile (by decide : 0 < 4) (show 4 < linearSize b by unfold linearSize;omega)
  have hb : b ≤ 28 := (bounds hp).2.1
  have hn : linearSize b ≤ 54 := by unfold linearSize;omega
  have hv : 4 ≤ linearSize b := by unfold linearSize;omega
  have hj := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have hz := hj.simple_surface g.properties g.rates ht.1 hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb (le_max_right ..) hv hn
  have hrate : freshRate b (linearSize b) ≤ rate b 6 := by
    unfold rate horizontal linearSize freshRate
    split_ifs <;> omega
  have hcost : ((freshRate b (linearSize b):ℚ)^2/(6:ℚ)^2) ≤ (rate b 6:ℚ)^2/(6:ℚ)^2 := by
    gcongr
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((rate b 6:ℚ)^2/(6:ℚ)^2)
      (117300/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearSixSurface (hh.model hB.toRoom) htop g hB (le_max_right ..) hh.inside hh.vanishes he).1,
      by have : 0<rate b 6 := by unfold rate freshRate;split_ifs <;> decide
         positivity,by positivity⟩
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b 6:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

end Aster71.Swell
end
end
