-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky048
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRulingVisible -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {d w h : ℕ} {J : Ideal JetRing}
variable {g : Decoders} {s : K} {t Γ : Finset K} {f : JetRing}
theorem first_partial (hf : f ∈ J) {y : Fin 3 → Ω} (hy : y ∈ zeroLocus Ω J)
    (hv : visible f y) : ∃ i, partials f i ∈ J ∧ partials f (i+1) ∉ J := by
  by_contra! hn
  have he (i : ℕ) : partials f i ∈ J := by
    induction i with
    | zero => exact hf
    | succ i ih => exact hn i ih
  obtain ⟨i,hi⟩ := hv
  exact hi (hy _ (he i))
theorem visible_curve (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 1) (hm : f ∈ J)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hv : ∀ z ∈ Γ, visible f (jets g s z)) :
    mass (jets g s) Γ 1 J ≤ 65612 * mixed J [stage d w] := by
  let U := Γ.filter fun z => jets g s z ∈ zeroLocus Ω J
  have hu : U ⊆ Γ := filter_subset _ _
  have hu' (z : K) (hz : z ∈ U) : jets g s z ∈ zeroLocus Ω J := (mem_filter.mp hz).2
  rw [mass_filter]
  change mass _ U _ _ ≤ _
  have hd' : ProperList [stage d w] := by simpa [ProperList] using stage_good d w
  rcases U.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,mass,sum_empty]
    exact mul_nonneg (by norm_num) (mixed_nonneg hd' hn.le)
  obtain ⟨i,hi,hi'⟩ := first_partial hm (hu' z hz) (hv z (hu hz))
  let p z := aeval (jets g s z) (partials f (i+1)) = 0
  let V := U.filter p
  let W := U.filter fun z => ¬p z
  have h₀ : V ⊆ U := filter_subset _ _
  have h₁ : W ⊆ U := filter_subset _ _
  have h₂ : mass (jets g s) V 1 J ≤ mixed J [stage d w] :=
    mass_curve hp hn (jets_inj hg (h₀.trans (hu.trans hs))) (stage_good d w)
      (partials_mem hf hq (i+1)) hi' (fun _ hz => (mem_filter.mp hz).2)
  obtain ⟨F,hF,hb⟩ := partials_raw hf hq i
  have h₃ : mass (jets g s) W 1 J ≤ 65611 * mixed J [stage d w] := by
    refine jet_mass hw hd hb hp hn hg hh (h₁.trans (hu.trans hs)) ?_ ?_
    · intro z hz
      rw [hF,partials_eval];exact hu' z (h₁ hz) _ hi
    intro z hz
    rw [hF,partials_from,partials_eval];exact (mem_filter.mp hz).2
  rw [mass_subdivide J _ U 1 p]
  change mass (jets g s) V 1 J + mass (jets g s) W 1 J ≤ _
  linarith only [h₂,h₃]
theorem visible_singular (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 2) (hm : f ∈ J)
    (hu : pderiv 2 f ∉ J) (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hv : ∀ z ∈ Γ, visible f (jets g s z))
    (he : ∀ z ∈ Γ, aeval (jets g s z) (pderiv 2 f) = 0) :
    (Γ.card:ℚ) ≤ 65612 / 4 * mixed J [stage d w,stage d w] := by
  obtain ⟨L,hL⟩ := proper_cut (n:=1) hp hu hn
  have hl : ProperList [stage d w] := by simpa [ProperList] using stage_good d w
  have hc : ∀ I ∈ L, mass (jets g s) Γ 1 I ≤ 65612 * mixed I [stage d w] := by
    intro I hi
    obtain ⟨hi',hj,_,hd'⟩ := hL.has I hi
    exact visible_curve hw hd hf hq hi' hd' (hj hm) hg hh hs hv
  obtain ⟨H₁,he₁,hb₁⟩ := partials_raw hf hq 1
  have h₁ := bound_raw.mp hb₁
  rw [he₁,fromJet_mem] at h₁
  have ha := box_good Atlas71.Physical.threeSlots Ω d w (fun _ => 0)
  have hi : (boxSpace Atlas71.Physical.threeSlots Ω d w (fun _ => 0))^4 ≤ stage d w := by
    unfold stage tile
    rw [show 2*(2*d) = 4*d by omega,show 2*(2*w) = 4*w by omega]
    intro u h
    exact box_pow Atlas71.Physical.threeSlots h
  have hu' := mixed_mono hl hn.le (ha.pow 4) (stage_good d w) hi
  rw [mixed_pow hl hn.le ha 4,Nat.cast_ofNat] at hu'
  have ht := mass_cut hL hl rfl ha h₁ hc (by norm_num)
    (fun z hz => thick_one.mpr (he z hz))
  rw [Nat.cast_one,one_mul] at ht
  linarith only [hu',ht,mass_card hp hn hz]
end Iris71.Geo.Ruling
end
end

/- IrisRulingInvisible -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {f : JetRing} {y : Fin 3 → Ω} {a b : Ω}
theorem ridge_degree (a b : Ω) (f : JetRing) :
    (ridgeEval a b f).natDegree ≤ f.totalDegree := by
  apply le_trans _ (degreeOf_le_totalDegree f 2)
  conv => lhs; rw [as_sum f,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [ridgeEval,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
  change (Polynomial.C _ * (Polynomial.C a ^ m 0 * Polynomial.C b ^ m 1 *
    Polynomial.X ^ m 2)).natDegree ≤ _
  rw [←map_pow,←map_pow,←map_mul]
  refine (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans ?_)
  rw [Polynomial.natDegree_X_pow]
  exact degreeOf_le_iff.mp le_rfl _ hm
theorem ridge_at (y : Fin 3 → Ω) (f : JetRing) :
    Polynomial.aeval (y 2) (ridgeEval (y 0) (y 1) f) = aeval y f := by
  have hh : (Polynomial.aeval (y 2)).comp (ridgeEval (y 0) (y 1)) = aeval y := by
    ext i
    rw [AlgHom.comp_apply,ridgeEval,aeval_X,aeval_X]
    fin_cases i <;> simp
  exact DFunLike.congr_fun hh _
theorem invisible_zero (hn : ¬ visible f y) (hd : f.totalDegree < p7000) :
    ridgeEval (y 0) (y 1) f = 0 := by
  suffices ∀ i, ridgeEval (y 0) (y 1) (partials f i) = 0 from this 0
  intro i
  have hu : ∀ j, aeval y (partials f j) = 0 := not_exists_not.mp hn
  have hd' (j : ℕ) : (partials f j).totalDegree ≤ f.totalDegree := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [partials]
      by_cases h : pderiv 2 (partials f j) = 0
      · rw [h,totalDegree_zero];exact Nat.zero_le _
      exact (partial_smaller h).le.trans ih
  induction hi : (ridgeEval (y 0) (y 1) (partials f i)).natDegree using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    let p := ridgeEval (y 0) (y 1) (partials f i)
    have hp : p.natDegree = n := hi
    by_cases he : n = 0
    · have h₀ := (ridge_at y (partials f i)).trans (hu i)
      rw [Polynomial.eq_C_of_natDegree_eq_zero (hi.trans he),Polynomial.aeval_C] at h₀
      rw [Polynomial.eq_C_of_natDegree_eq_zero (hi.trans he),show (ridgeEval (y 0) (y 1) (partials f i)).coeff 0 = 0 from h₀,map_zero]
    have hh := Polynomial.natDegree_derivative_lt (hp.trans_ne he)
    have hz : p.derivative = 0 := by
      rw [show p.derivative = ridgeEval (y 0) (y 1) (partials f (i+1)) from
        (ridge_deriv ..).symm]
      exact ih _ (by rw [partials,ridge_deriv];exact hh.trans_eq hp) _ rfl
    have hs : n < p7000 := hp.symm.trans_lt ((ridge_degree ..).trans_lt ((hd' i).trans_lt hd))
    have hc := Polynomial.coeff_derivative p (n-1)
    rw [hz,Polynomial.coeff_zero,←Nat.cast_succ,Nat.succ_eq_add_one,show n-1+1=n by omega] at hc
    rw [←hp,Polynomial.coeff_natDegree] at hc
    exact Polynomial.leadingCoeff_eq_zero.mp
      ((mul_eq_zero.mp hc.symm).resolve_right (nat_ne (by omega) (hp.trans_lt hs)))
end Iris71.Geo.Ruling
end
end

/- IrisRulingVertical -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {f : JetRing} {y : Fin 3 → Ω} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {h : ℕ}
local notation "v" => MvPolynomial.X
local notation "std" => standard (Fin 3) Ω
def vertical (y : Fin 3 → Ω) := RingHom.ker (ridgeEval (y 0) (y 1))
theorem vertical_prime (y : Fin 3 → Ω) : (vertical y).IsPrime := RingHom.ker_isPrime _
theorem vertical_pos (y : Fin 3 → Ω) : 0 < dim (vertical y) := by
  let q (c : Ω) : Fin 3 → Ω := ![y 0,y 1,c]
  have hi : Function.Injective q := fun _ _ h => congrFun h 2
  have hs : Set.range q ⊆ zeroLocus Ω (vertical y) := by
    rintro _ ⟨c,rfl⟩ f hf
    rw [←ridge_at]
    change Polynomial.aeval c (ridgeEval (y 0) (y 1) f) = 0
    rw [show ridgeEval (y 0) (y 1) f = 0 from hf,map_zero]
  exact Nat.pos_of_ne_zero (fun he => (Set.infinite_range_of_injective hi).mono hs
    ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero _).mpr he))
theorem vertical_anchor {z : Fin 3 → Ω} (h : vertical y = vertical z) : y 0 = z 0 := by
  have hh : v 0 - C (y 0) ∈ vertical y := by
    rw [vertical,RingHom.mem_ker,ridgeEval,map_sub,aeval_X,aeval_C];exact sub_self _
  rw [h,vertical,RingHom.mem_ker,ridgeEval,map_sub,aeval_X,aeval_C] at hh
  exact Polynomial.C_injective (sub_eq_zero.mp hh).symm
theorem vertical_member (hp : J.IsPrime) (hn : dim J = 2) (he : J = Ideal.span {f})
    (hu : pderiv 2 f ∉ J) (hd : f.totalDegree < p7000) (hv : ¬visible f y)
    {L : List (Ideal JetRing)} (hl : Divisor J (pderiv 2 f) 1 L) : vertical y ∈ L := by
  have hz := invisible_zero hv hd
  have h₀ : J ≤ vertical y := by
    rw [he];exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
  have h₁ : pderiv 2 f ∈ vertical y := by
    rw [vertical,RingHom.mem_ker,ridge_deriv,hz,map_zero]
  have h₂ := dim_strict hp (lt_of_le_not_ge h₀ (fun h => hu (h h₁))) (vertical_prime y).ne_top
  have h₃ := vertical_pos y
  exact hl.full _ (vertical_prime y) h₀ h₁ (by omega)
theorem invisible_count (hp : J.IsPrime) (hn : dim J = 2) (he : J = Ideal.span {f})
    (hu : pderiv 2 f ∉ J) (hd : f.totalDegree < p7000)
    (hg : Geo.Packet g s t h) (hs : Γ ⊆ t) (hv : ∀ z ∈ Γ, ¬visible f (jets g s z)) :
    (Γ.card:ℚ) ≤ (f.totalDegree:ℚ)^2 := by
  obtain ⟨L,hl⟩ := proper_cut (n:=1) hp hu hn
  have hi : Γ.card ≤ L.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun z => vertical (jets g s z))
    · exact fun z hz => List.mem_toFinset.mpr (vertical_member hp hn he hu hd (hv z hz) hl)
    obtain ⟨r,A,B,F,a,q,_⟩ := hg
    intro z hz z' hz' h
    exact q.inj (hs hz) (hs hz') (embed_injective (vertical_anchor h))
  have hv' : ProperList [std] := by simpa [ProperList] using standard_good (Fin 3) Ω
  have hs' : (L.length:ℚ) ≤ (L.map (fun I => mixed I [std])).sum := by
    have hh := hl.has
    clear hi hl
    induction L with
    | nil => simp
    | cons I L ih =>
      obtain ⟨hI,_,_,hd'⟩ := hh I (List.mem_cons_self ..)
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      linarith only [jet_line_pos hI hd',ih (fun _ hi => hh _ (List.mem_cons_of_mem _ hi))]
  have hm : pderiv 2 f ∈ std^f.totalDegree := by
    rw [standard_pow,mem_restrictTotalDegree]
    exact (partial_smaller (fun h => hu (h.symm ▸ J.zero_mem))).le
  have ht := hl.globals [std] _ hv' rfl ((standard_good ..).pow _) hm
  have hf : f ≠ 0 := fun h => hu (by rw [h,map_zero];exact J.zero_mem)
  have h₁ := ordinary_deg J
  rw [deg,hn,List.replicate_succ,List.replicate_succ,List.replicate_zero,he,
    affineDegree_span_singleton hf] at h₁
  rw [mixed_pow hv' hn.le (standard_good ..),he,h₁,←sq] at ht
  exact le_trans (by exact_mod_cast (hi.trans L.toFinset_card_le)) (hs'.trans ht)
end Iris71.Geo.Ruling
end
end

/- IrisRulingSingular -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
theorem singular_price (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 2)
    (he : J = Ideal.span {f}) (hu : pderiv 2 f ∉ J) (hc : f.totalDegree < p7000)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (h₀ : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) = 0) :
    (Γ.card:ℚ) ≤ 65612 / 4 * mixed J [stage d w,stage d w] + (f.totalDegree:ℚ)^2 := by
  let p z := visible f (jets g s z)
  let U := Γ.filter p
  let W := Γ.filter fun z => ¬p z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  have hF : f ∈ J := by rw [he];exact Ideal.mem_span_singleton_self _
  have hu' : ∀ z ∈ U, aeval (jets g s z) (pderiv 2 f) = 0 := by
    intro z hz
    have hm := h₀ z (hU hz)
    rw [hf,show pderiv 2 (fromJet f) = fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
      partials_eval] at hm
    exact hm
  have h₁ := visible_singular hw hd hf hq hp hn hF hu hg hh (hU.trans hs)
    (fun z h => hz z (hU h)) (fun z h => (mem_filter.mp h).2) hu'
  have h₂ := invisible_count hp hn he hu hc hg (hW.trans hs) (fun z h => (mem_filter.mp h).2)
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  exact_mod_cast (card_filter_add_card_filter_not p).symm
end Iris71.Geo.Ruling
end
end

/- IrisRulingVolume -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
open scoped Classical
variable {d w : ℕ} {f : JetRing}
local notation "botJ" => (⊥ : Ideal JetRing)
local notation "zeroS" => (fun _ : Fin 0 => (0:ℕ))
theorem stage_box (d w : ℕ) : stage d w = boxSpace threeSlots Ω (4*d) (2*(2*w)) zeroS := by
  rw [stage,tile,show 2*(2*d) = 4*d by omega]
theorem stage_ample (hw : 1 ≤ w) (hd : w ≤ d) : Ample (stage d w) := by
  rw [stage_box]
  exact ample_coords (box_one threeSlots)
    (box_X threeSlots (fun i => Fin.elim0 i) (by omega) (by omega))
theorem stage_volume (hw : 1 ≤ w) (hd : w ≤ d) :
    mixed botJ [stage d w,stage d w,stage d w] = 96*(w:ℚ)^2*(2*d-w)/2 := by
  have hx : dim botJ ≤ 3 := by simp
  have hh := pure_symbol botJ (stage_good d w) (stage_ample hw hd) hx
  have hv := (VolumeLaw.box (D:=4*d) (m:=2*w) zeroS (fun i => Fin.elim0 i)
    (by omega) (by omega)).lead
  simp only [Fintype.card_fin,Nat.add_zero,Finset.univ_eq_empty,prod_empty,mul_one] at hv
  have he : (fun i => col botJ ((stage d w)^i)) =
      fun i : ℕ => (((i*(2*w)+1)^2 * (i*(4*d-2*w)+1) : ℕ) : ℤ) := by
    funext i
    have := ((stage_good d w).pow i).2
    rw [col_bot,stage_box,boxSpace_rank threeSlots Ω (m:=2*w) (by omega)]
    simp
  rw [he] at hh
  change (symbol botJ (List.replicate 3 (stage d w)):ℚ) = _
  rw [← hv.unique hh,Int.cast_natCast]
  norm_num [Nat.cast_sub (show 2*w ≤ 4*d by omega),Nat.factorial]
  ring
theorem stage_cut (hw : 1 ≤ w) (hd : w ≤ d) (hf : f ≠ 0)
    (he : f ∈ boxSpace threeSlots Ω d w zeroS) :
    mixed (Ideal.span {f}) [stage d w,stage d w] ≤ 12*(w:ℚ)^2*(2*d-w) := by
  have hx : dim botJ ≤ 2+1 := by simp
  have hd' : 2*(2*w) ≤ 4*d := by omega
  have hs := box_sharp threeSlots hd' zeroS hf
  rw [←stage_box] at hs
  have hq := hs.symbol (stage_ample hw hd) (stage_good d w) (envelope_good threeSlots f) hx
  have hu : (envelope threeSlots f)^4 ≤ stage d w := by
    rw [stage_box,show 2*(2*w) = 4*w by omega]
    intro u h
    exact box_pow threeSlots (pow_le_pow_left' (envelope_le threeSlots he) 4 h)
  have hl := ProperList.replicate (stage_good d w) 2
  have hm := mixed_mono hl hx ((envelope_good threeSlots f).pow 4) (stage_good d w) hu
  rw [mixed_pow hl hx (envelope_good threeSlots f) 4] at hm
  have ha := stage_volume hw hd
  change mixed botJ (List.replicate 3 (stage d w)) = _ at ha
  change _ ≤ mixed botJ (List.replicate 3 (stage d w)) at hm
  rw [ha,mixed,hq] at hm
  change (symbol (Ideal.span {f}) (List.replicate 2 (stage d w)):ℚ) ≤ _
  norm_num only [Nat.cast_ofNat] at hm
  linarith only [hm]
end Iris71.Geo.Ruling
end
end

/- IrisRulingBalance -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open _root_.Twice.Atlas71.Physical (threeSlots)
open Iris71.Link Iris71.Plane
open scoped Classical
variable {d w i j : ℕ} {f : JetRing} {P : Ideal R} {x y I : ℚ}
theorem stage_arithmetic (h : Index x y) (hi : Link.jet θ x y ≤ I) :
    12*y^2*(2*max x y-y) ≤ 16*I^3/V^2 := by
  have hv := V_pos
  have ha := h.jet_nn Dual.slope
  have hr : 16*Link.jet θ x y^3/V^2 ≤ 16*I^3/V^2 := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hi _) (by norm_num)) (sq_nonneg _)
  apply le_trans _ hr
  rcases le_total x y with he|he
  · rw [max_eq_right he]
    have hh := h.jet_ge Dual.slope
    have hn := mul_nonneg Dual.slope.ap.le h.pos
    have hm := pow_le_pow_left₀ hn hh 3
    have hp := pow_nonneg h.pos 3
    norm_num [V,θ,a] at hm ⊢
    linarith only [hm,hp]
  · rw [max_eq_left he]
    have hn := h.pos
    have hx := add_nonneg (div_nonneg (sub_nonneg.mpr h.cap)
      (show 0 ≤ 2-θ by norm_num [θ])) (div_nonneg (mul_nonneg (show (0:ℚ) ≤ 8 by norm_num) hn) θ_pos.le)
    have hu := mul_nonneg (sq_nonneg ((2*x-y)/(2-θ) - y/θ)) hx
    norm_num [V,θ,Link.jet,c,a] at hu ⊢
    linarith only [hu]
def depth (f : JetRing) := wt (idxF threeSlots) f
theorem depth_limit (f : JetRing) : depth f ≤ 2*f.totalDegree := by
  rw [←jet_width f,planeX,jet_weight]
  apply Finset.sup_le
  intro m hm
  have hh : m 0 + m 1 + m 2 ≤ wt (jetF threeSlots) f := Finset.le_sup (f:=jetF threeSlots) hm
  change m 1 + 2*m 2 ≤ _
  omega
theorem depth_live (h : 0 < degreeOf 2 f) : 1 ≤ depth f := by
  rw [degreeOf_eq_sup] at h
  obtain hu|hu := f.support.eq_empty_or_nonempty
  · simp [hu] at h
  obtain ⟨m,hm,he⟩ := f.support.exists_mem_eq_sup hu (fun m => m 2)
  rw [he] at h
  have hx : m 1 + 2*m 2 ≤ depth f := Finset.le_sup (f:=idxF threeSlots) hm
  omega
theorem depth_index (f : JetRing) : Index f.totalDegree (depth f) :=
  ⟨by positivity,by exact_mod_cast depth_limit f⟩
theorem depth_mem (f : JetRing) : f ∈ boxSpace threeSlots Ω
    (max f.totalDegree (depth f)) (depth f) (fun _ => 0) := by
  rw [box_mem,←jet_weight,←show wt (jetF slots) (fromJet f) = _ from jet_width f]
  exact ⟨le_max_left ..,le_rfl,fun i => Fin.elim0 i⟩
theorem depth_fee (f : JetRing) :
    staticFee slots (fromJet f) = Link.jet θ f.totalDegree (depth f) := by
  rw [staticFee,area_formula,jet_index_weight,←jet_width f,planeX]
  norm_num [depth,Link.jet,θ,c,a]
  ring
theorem depth_le (q : JetLaw P f i j) (hi : 0 < degreeI P) :
    Link.jet θ f.totalDegree (depth f) ≤ degreeI P := by
  have hp : 0 < i := by
    by_contra! hb
    rw [q.degreeI_eq,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
    exact lt_irrefl _ hi
  rw [q.degreeI_eq,depth_fee]
  exact le_mul_of_one_le_left ((depth_index f).jet_nn Dual.slope) (by exact_mod_cast hp)
theorem depth_stage (q : JetLaw P f i j) (hi : 0 < degreeI P) (hw : 1 ≤ depth f) :
    mixed (jetIdeal P) [stage (max f.totalDegree (depth f)) (depth f),
      stage (max f.totalDegree (depth f)) (depth f)] ≤ 16*degreeI P^3/V^2 := by
  rw [q.equation]
  apply (stage_cut hw (le_max_right ..) (by intro h;apply q.prime.ne_zero;rw [h,fromJet,map_zero]) (depth_mem f)).trans
  rw [Nat.cast_max]
  exact stage_arithmetic (depth_index f) (depth_le q hi)
end Iris71.Geo.Ruling
end
end

/- IrisRulingPair -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height
open scoped Classical
variable {P : Ideal R} {D E : System} {d w : ℕ} {a : Fin 2 → ℕ} {axis : Bool}
local notation "U" => axisU
local notation "M" => frame 2 2
def pair (P : Ideal R) (D E : System) := mixed P [D,E,S]
theorem pair_flip (hd : dim P = 3) (hD : Good D) (hE : Good E) :
    pair P D E = pair P E D := three_swap hd hD hE S_good
theorem pair_nn (hd : dim P = 3) (hD : Good D) (hE : Good E) :
    0 ≤ pair P D E := mixed_nonneg (((proper1 S_good).cons hE).cons hD) hd.le
theorem pair_zero (hp : Parent P axis) (Q : R) :
    pair P (varied Ω Q) (varied Ω Q) = 0 := by
  let π : MvPolynomial (Fin 2) Ω →ₐ[Ω] R := aeval ![Q,MvPolynomial.X 3]
  let L i := varied Ω (MvPolynomial.X i : MvPolynomial (Fin 2) Ω)
  have hL (i) : Good (L i) := varied_good _
  have hv (i) : carry π (L i) = varied Ω (![Q,MvPolynomial.X 3] i) := by
    unfold carry L varied
    rw [Submodule.map_span]
    simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one]
    rw [show π (MvPolynomial.X i) = _ from aeval_X ![Q,MvPolynomial.X 3] i]
  have ht : dim (P.comap π) ≤ 2 := by
    apply (dim_anti (bot_le : ⊥ ≤ P.comap π)).trans
    rw [dim_zero_ideal,Fintype.card_fin]
  have he := projection_drop hp.prime π [L 0,L 0,L 1]
    (((show ProperList [L 1] by simpa [ProperList] using hL 1).cons (hL 0)).cons (hL 0))
    hp.size.le (by simp;omega)
  simp only [List.map_cons,List.map_nil,hv] at he
  rw [pair,S_varied]
  exact he
theorem pair_seed (hp : Parent P axis) (hE : Good E) :
    pair P S E = 0 := by
  have hh := graph_seed hp.prime hp.size (seed_first hp.seeds) hE
  rw [graphArea,add_eq_right] at hh
  rw [pair_flip hp.size S_good hE,pair]
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num [p7000])
theorem pair_other (hd : dim P = 3) (hE : Good E) :
    pair P T E = mixed P [E,S,T] := rotate3 hd.le T_good hE S_good
theorem tile_box (d w : ℕ) (a : Fin 2 → ℕ) : tile slots d w a 2 =
    frame (2*d) (w*2) * S^(2*a 0) * T^(2*a 1) := by
  rw [tile,frame,S,T,seeds_pow,seeds_pow,← box_seed_add,← box_seed_add,mul_comm 2 w]
  congr 1
  funext i;fin_cases i
  · change 2*a 0 = 0+2*a 0*1+2*a 1*0
    ring
  · change 2*a 1 = 0+2*a 0*0+2*a 1*1
    ring
theorem pair_tile (hp : Parent P axis) (hE : Good E) (hw : w ≤ d) (a : Fin 2 → ℕ) :
    pair P (tile slots d w a 2) E =
    2*((d:ℚ)-w)*pair P U E + w*pair P M E + 2*a 1*pair P T E := by
  have h := (proper1 S_good).cons hE
  have hd : w*2 ≤ 2*d := by omega
  have hz := pair_seed hp hE
  unfold pair at *
  rw [tile_box,mixed_mul h hp.size.le ((frame_good ..).mul (S_good.pow _)) (T_good.pow _),
    mixed_mul h hp.size.le (frame_good ..) (S_good.pow _),mixed_pow h hp.size.le S_good,
    mixed_pow h hp.size.le T_good,jet_mixed_gen h hp.size.le _ _ hd,hz,Nat.cast_sub hd]
  push_cast
  ring
theorem pair_jet (hd : dim P = 3) (hE : Good E) :
    pair P «Y» E = 59128*pair P U E+14448*pair P M E :=
  jet_mixed ((proper1 S_good).cons hE) hd.le
theorem pair_order (hd : dim P = 3) (hE : Good E) : 2*pair P U E ≤ pair P M E := by
  have h := (proper1 S_good).cons hE
  exact (mul_le_mul_of_nonneg_left (mixed_mono h hd.le axisU_good (frame_good 1 1)
    (axisU_in.trans (frame_order le_rfl (by decide)))) (by norm_num)).trans (jet_index h hd.le)
end Iris71.Geo.Ruling
end
end

/- IrisRulingCross -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height
open scoped Classical
variable {P : Ideal R} {D E : System} {x y d w : ℕ} {a : Fin 2 → ℕ} {axis : Bool} {F : R}
variable {k l : ℚ}
theorem tile_major (hp : Parent P axis) (hE : Good E) (hw : w ≤ d)
    (hu : (d:ℚ) ≤ k) (hv : (w:ℚ) ≤ θ*k) (a : Fin 2 → ℕ) :
    pair P (tile slots d w a 2) E ≤
    2*k/88024*pair P «Y» E + 2*a 1*pair P T E := by
  rw [pair_tile hp hE hw,pair_jet hp.size hE]
  have h₁ := mul_le_mul_of_nonneg_right hu (pair_nn hp.size axisU_good hE)
  have h₂ := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (pair_order hp.size hE))
  unfold θ at h₂
  linarith only [h₁,h₂]
theorem tile_cross (hp : Parent P axis) (hw : w ≤ d)
    (hu : (d:ℚ) ≤ k) (hv : (w:ℚ) ≤ θ*k)
    (hy : y ≤ x) (h₁ : (x:ℚ) ≤ l) (h₂ : (y:ℚ) ≤ θ*l) (a : Fin 2 → ℕ) :
    mixed P [tile slots d w a 2,S,tile slots x y ![1,1] 2] ≤
      4*k*l*degreeI P + 4*(k + a 1*l)*degreeG P := by
  have hD : Good (tile slots d w a 2) := box_good ..
  have hE : Good (tile slots x y ![1,1] 2) := box_good ..
  rw [three_swap hp.size hD S_good hE,rotate3 hp.size.le S_good hD hE]
  have hk := (Nat.cast_nonneg _).trans hu
  apply (tile_major hp hE hw hu hv a).trans
  rw [pair_flip hp.size jet_good hE,pair_flip hp.size T_good hE]
  have hA := tile_major hp jet_good hy h₁ h₂ ![1,1]
  have hB := tile_major hp T_good hy h₁ h₂ ![1,1]
  rw [pair_other hp.size jet_good] at hA
  rw [pair_flip hp.size jet_good T_good,pair_other hp.size jet_good,
    show pair P T T = 0 by rw [T_varied];exact pair_zero hp _] at hB
  apply (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
    (mul_le_mul_of_nonneg_left hB (by positivity))).trans
  simp only [pair,degreeI,degreeG,Matrix.cons_val_one,Matrix.cons_val_zero,Nat.cast_one]
  exact le_of_eq (by ring)
end Iris71.Geo.Ruling
end
end

/- IrisRulingShape -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height
open scoped Classical
variable {P : Ideal R} {D E : System} {d w : ℕ} {a : Fin 2 → ℕ} {axis : Bool} {F : R}
local notation "U" => axisU
local notation "M" => frame 2 2
def changeX (P : Ideal R) := pair P M U
def changeY (P : Ideal R) := pair P M M/2 - changeX P
theorem changeX_nn (hd : dim P = 3) : 0 ≤ changeX P :=
  pair_nn hd (frame_good ..) axisU_good
theorem changeY_nn (hd : dim P = 3) : 0 ≤ changeY P := by
  have h := pair_order hd (frame_good 2 2)
  rw [pair_flip hd axisU_good (frame_good ..)] at h
  unfold changeY changeX
  linarith only [h]
theorem changeX_bound (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) : 2*(planeB F:ℚ) ≤ changeX P := by
  have h := jet_index ((proper1 S_good).cons axisU_good) hp.size.le
  rw [three_swap hp.size (frame_good 1 1) axisU_good S_good,
    (plane_widths hp.prime hp.size hv).1,q.first] at h
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (show (1:ℚ) ≤ d by exact_mod_cast q.pos)) (by norm_num)).trans h
theorem changeI (hp : Parent P axis) :
    degreeI P = Link.c θ * changeY P + Plane.a θ * changeX P := by
  change pair P «Y» «Y» / 88024^2 = _
  rw [pair_jet hp.size jet_good,pair_flip hp.size axisU_good jet_good,
    pair_flip hp.size (frame_good 2 2) jet_good,pair_jet hp.size axisU_good,
    pair_jet hp.size (frame_good 2 2),pair_flip hp.size axisU_good (frame_good 2 2),
    show pair P U U = 0 from pair_zero hp _]
  unfold changeY changeX
  norm_num [Link.c,Plane.a,θ]
  ring
theorem pair_diagonal (hp : Parent P axis) (hw : w ≤ d) (a : Fin 2 → ℕ) :
    mixed P [S,tile slots d w a 2,tile slots d w a 2] / 4 =
    (w:ℚ)^2/2*changeY P + ((d:ℚ)*w-(w:ℚ)^2/2)*changeX P +
    2*a 1*(w*depthM P + ((d:ℚ)-w)*depthN P) := by
  have hD : Good (tile slots d w a 2) := box_good ..
  rw [rotate3 hp.size.le S_good hD hD]
  change pair P _ _ / 4 = _
  rw [pair_tile hp hD hw,pair_flip hp.size axisU_good hD,
    pair_flip hp.size (frame_good 2 2) hD,pair_flip hp.size T_good hD,
    pair_tile hp axisU_good hw,pair_tile hp (frame_good 2 2) hw,pair_tile hp T_good hw,
    pair_flip hp.size axisU_good (frame_good 2 2),pair_flip hp.size axisU_good T_good,
    pair_flip hp.size (frame_good 2 2) T_good,
    show pair P U U = 0 from pair_zero hp _,
    show pair P T T = 0 by rw [T_varied];exact pair_zero hp _,
    pair_other hp.size axisU_good,pair_other hp.size (frame_good 2 2)]
  unfold depthM depthN changeY changeX
  ring
end Iris71.Geo.Ruling
end
end

/- IrisRulingDiagonal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height Iris71.Plane
open scoped Classical
variable {P : Ideal R} {d : ℕ} {axis : Bool} {F : R} {x y b m n g x₁ y₁ : ℚ}
theorem diagonal_increase (hy : 0 ≤ y) (hx : y ≤ x) (hm : x ≤ m) (hn : y ≤ n)
    (ho : n ≤ m) (hb : 2*b ≤ x₁) (hX : 0 ≤ x₁) (hY : 0 ≤ y₁) :
    y^2/2*y₁ + (x*y-y^2/2)*x₁ + 2*b*(y*m+(x-y)*n) ≤ n^2/2*y₁ + 3*(m*n-n^2/2)*x₁ := by
  have hp := hy.trans hn
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hn 2) hY
  have he : x*y-y^2/2 ≤ m*n-n^2/2 := by
    linarith only [mul_le_mul_of_nonneg_right hm hy,
      mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ho),sq_nonneg (n-y)]
  have hu : y*m+(x-y)*n ≤ 2*m*n-n^2 := by
    linarith only [mul_le_mul_of_nonneg_right hm hp,
      mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ho)]
  have h₂ := mul_le_mul hb hu (add_nonneg (mul_nonneg hy (hp.trans ho))
    (mul_nonneg (sub_nonneg.mpr hx) hp)) hX
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right he hX]
theorem diagonal_payment (hn : 0 ≤ n) (ho : n ≤ m) (hg : fee θ m n = g)
    (hX : 0 ≤ x₁) (hY : 0 ≤ y₁) :
    n^2/2*y₁ + 3*(m*n-n^2/2)*x₁ ≤
      3/4 * (Link.c θ*y₁ + a θ*x₁) * (g/a θ)^2 := by
  have hs := area_square θ m n
  rw [hg,Plane.area] at hs
  have hl := Dual.slope.le_fee ho
  rw [hg] at hl
  have hn' : n^2/2 ≤ 3/4*Link.c θ*(g/a θ)^2 := by
    have hh := pow_le_pow_left₀ hn hl 2
    norm_num [Link.c,θ,a]
    linarith only [hh,sq_nonneg g]
  have hm : 3*(m*n-n^2/2) ≤ 3/4*a θ*(g/a θ)^2 := by
    norm_num [a,θ] at hs ⊢
    linarith only [hs]
  linarith only [mul_le_mul_of_nonneg_right hn' hY,mul_le_mul_of_nonneg_right hm hX]
theorem diagonal (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) :
    mixed P [S,tile slots (planeX F) (planeY F) (pins F) 2,
      tile slots (planeX F) (planeY F) (pins F) 2] / 4 ≤
      3/4 * degreeI P * (degreeG P/a θ)^2 := by
  rw [pair_diagonal hp q.xy,changeI hp]
  have hx := changeX_nn hp.size
  have hy := changeY_nn hp.size
  have hn := depth_height q
  have ho := depth_order hp.size
  apply (diagonal_increase (Nat.cast_nonneg _) (Nat.cast_le.mpr q.xy)
    (depth_width hp.size q) hn ho (changeX_bound hp hv q) hx hy).trans
  exact diagonal_payment ((Nat.cast_nonneg _).trans hn) ho (graph_fee hp.size) hx hy
end Iris71.Geo.Ruling
end
end

/- IrisRulingLimits -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height Iris71.Plane
open scoped Classical
variable {P : Ideal R} {i j d : ℕ} {F : R} {f : JetRing} {axis : Bool}
def extent (f : JetRing) := max f.totalDegree (depth f)
theorem static_caps (q : JetLaw P f i j) (hi : 0 < degreeI P) :
    ((2*extent f:ℕ):ℚ) ≤ 2*degreeI P/Link.c θ ∧
    ((2*depth f:ℕ):ℚ) ≤ θ*(2*degreeI P/Link.c θ) := by
  have hs := jet_size q hi
  have hw := ((depth_index f).jet_ge Dual.slope).trans (depth_le q hi)
  unfold extent
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat]
  have hc : (depth f:ℚ) ≤ degreeI P/Link.c θ := by
    norm_num [θ,a,Link.c] at hw ⊢
    linarith only [hw,hi]
  have hn := max_le hs hc
  refine ⟨by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left hn (by norm_num),?_⟩
  norm_num [θ,a,Link.c] at hw ⊢
  linarith only [hw,hi]
theorem plane_caps (hd : dim P = 3) (p : PlaneLaw P F d) :
    (planeX F:ℚ) ≤ degreeG P/θ ∧ (planeY F:ℚ) ≤ θ*(degreeG P/θ) := by
  have h := p.fee_le hd
  have hu := Dual.slope.le_fee (Nat.cast_le.mpr p.xy : (planeY F:ℚ) ≤ planeX F)
  rw [mul_div_cancel₀ _ θ_pos.ne']
  refine ⟨(le_div_iff₀ θ_pos).mpr ?_,hu.trans h⟩
  unfold Plane.fee at h
  linarith only [h,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
theorem plane_base (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) : 2*a θ*planeB F ≤ degreeI P := by
  have hl := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (planeB F))
    (show (1:ℚ) ≤ d by exact_mod_cast p.pos)
  apply (mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) Dual.slope.ap.le)).trans
  rw [show 2*a θ = 2*θ-θ^2 by unfold a;ring]
  exact p.lowerI hp.prime hp.size hv
theorem ruling_cross (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (q : JetLaw P f i j) (hi : 0 < degreeI P) :
    mixed P [tile slots (planeX F) (planeY F) (pins F) 2,S,
      tile slots (2*extent f) (2*depth f) ![1,1] 2] ≤
      8*degreeG P*degreeI P^2*(1/(θ*Link.c θ)+1/(2*a θ*Link.c θ))+
      4*degreeG P^2/θ := by
  obtain ⟨h₁,h₂⟩ := plane_caps hp.size p
  obtain ⟨h₃,h₄⟩ := static_caps q hi
  have h₅ : 2*depth f ≤ 2*extent f := Nat.mul_le_mul_left _ (le_max_right ..)
  apply (tile_cross hp p.xy h₁ h₂ h₅ h₃ h₄ (pins F)).trans
  have hb := plane_base hp hv p
  have hg : 0 ≤ degreeG P := ((Nat.cast_nonneg _).trans
    (Dual.slope.le_fee (Nat.cast_le.mpr p.xy))).trans (p.fee_le hp.size)
  have hh := mul_le_mul_of_nonneg_right hb (mul_nonneg hi.le hg)
  rw [show pins F 1 = planeB F from rfl]
  norm_num [a,Link.c,θ] at hh ⊢
  linarith only [hh]
end Iris71.Geo.Ruling
end
end

/- IrisRulingBill -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height Iris71.Plane Iris71.Link
open scoped Classical
variable {P : Ideal R} {i j d : ℕ} {F : R} {f : JetRing} {axis : Bool}
variable {g u : ℚ}
def graphPrice (g u : ℚ) :=
  inflate * (681/1000*(89/10)*Census.p*u*(g/a θ)^2 +
    400520*(u^3/V^2+u^2*g*(1/(θ*V)+1/(2*a θ*c θ))))
theorem comparison (_hg : 0 ≤ g) (hu : 1/2 ≤ u) :
    65611^2*(4*(3/4*u*(g/a θ)^2)) +
    65611/2*(8*g*u^2*(1/(θ*c θ)+1/(2*a θ*c θ))+4*g^2/θ) +
    65612/4*(16*u^3/V^2) ≤ graphPrice g u := by
  have hi := (show (0:ℚ) ≤ 1/2 by norm_num).trans hu
  have h₁ := mul_le_mul_of_nonneg_right hu (sq_nonneg g)
  have h₂ := mul_nonneg hi (sq_nonneg (u-g))
  have h₃ := mul_nonneg hi (sq_nonneg g)
  have h₄ := pow_nonneg hi 3
  norm_num [graphPrice,inflate,Census.p,a,c,V,θ]
  linarith only [h₁,h₂,h₃,h₄,sq_nonneg g]
theorem graph_price_limit (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (q : JetLaw P f i j) (hb : 1 ≤ planeB F) (hw : 1 ≤ depth f) :
    Core P (2*extent f) (2*depth f) (planeX F) (planeY F) (pins F) +
      65612/4 * mixed (jetIdeal P) [stage (extent f) (depth f),stage (extent f) (depth f)] ≤
      graphPrice (degreeG P) (degreeI P) := by
  have h₀ := plane_base hp hv p
  have hu : 1/2 ≤ degreeI P := by
    have hl : (1:ℚ) ≤ planeB F := by exact_mod_cast hb
    norm_num [a,θ] at h₀
    linarith only [hl,h₀]
  have hi : 0 < degreeI P := lt_of_lt_of_le (by norm_num) hu
  have hg : 0 ≤ degreeG P := ((Nat.cast_nonneg _).trans
    (Dual.slope.le_fee (Nat.cast_le.mpr p.xy))).trans (p.fee_le hp.size)
  have hD := diagonal hp hv p
  have hC := ruling_cross hp hv p q hi
  have hS := depth_stage q hi hw
  unfold Core extent
  unfold extent at hC
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    ((div_le_iff₀' (show (0:ℚ) < 4 by norm_num)).mp hD) (by norm_num))
    (mul_le_mul_of_nonneg_left hC (by norm_num)))
    (mul_le_mul_of_nonneg_left hS (by norm_num))).trans (comparison hg hu)
end Iris71.Geo.Ruling
end
end

/- IrisRulingDescent -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Flow Iris71.Dual
open scoped Classical
variable {P : Ideal R} {i j d : ℕ} {F : R} {f : JetRing} {H A : Raw}
theorem scalar_jet (q : JetLaw P f i j) {u : Ω} (hu : u ≠ 0) :
    JetLaw P (C u*f) i j := by
  refine ⟨?_,?_,q.first,q.second⟩
  · rw [map_mul,fromJet,rename_C]
    exact (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime q.prime
  rw [q.equation,Ideal.span_singleton_eq_span_singleton]
  exact associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)
theorem graph_jet_exists (hp : Parent P false) (p : Graph P H) :
    ∃ f i j A, JetLaw P f i j ∧ includeRaw A = fromJet f := by
  obtain ⟨f,i,j,q⟩ := jet_law hp
  obtain ⟨A,l⟩ := choose_lift q.prime.ne_zero
  have hm := p.contract q.mem l
  have hs (i : Fin 5) (h : degreeOf i (fromJet f) = 0) :
      degreeOf i (includeRaw A) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    exact fun m h' => degreeOf_le_iff.mp h.le m (l.small h')
  have hh := (q.test hp ⟨hs _ (fixed_jet f).1,hs _ (fixed_jet f).2⟩).mp hm
  obtain ⟨u,hu,he⟩ := l.proportional hh
  exact ⟨_,_,_,A,scalar_jet q hu,by rw [map_mul,fromJet,rename_C];exact he⟩
theorem static_bound (he : includeRaw A = fromJet f) : Bound A (extent f) (depth f) ![0,0] := by
  rw [bound_raw,he,fromJet_mem]
  exact depth_mem f
theorem static_live (q : JetLaw P f i j) (hi : 0 < degreeI P) (hl : degreeI P ≤ 19000) :
    f.totalDegree < p7000 := by
  have hh := jet_size q hi
  apply Nat.cast_lt (α:=ℚ) |>.mp
  exact hh.trans_lt ((div_le_div_of_nonneg_right hl (Link.c_pos Dual.slope).le).trans_lt
    (by norm_num [θ,Link.c,p7000]))
theorem static_reads (q : JetLaw P f i j) (he : includeRaw A = fromJet f)
    (hw : 1 ≤ depth f) (hu : pderiv 2 f ∉ jetIdeal P) :
    BaseReading A P (2*extent f) (2*depth f) := by
  have hx := implicit_speed (static_bound he) hw (show depth f ≤ extent f from le_max_right ..)
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hx
  refine ⟨hx,by rw [he];exact q.mem,?_⟩
  rw [show includeRaw (pderiv 2 A) = pderiv 2 (includeRaw A) by rw [includeRaw,pderiv_map],
    he,show pderiv 2 (fromJet f) = fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f]
  exact hu
end Iris71.Geo.Ruling
end
end

/- IrisRulingCount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {P : Ideal R} {F : R} {Γ t : Finset K} {g : Decoders} {s : K}
variable {d w j h : ℕ} {H : Raw} {c : Phase}
theorem graph_count (hp : Parent P false) (hd : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F j) (hy : 1 ≤ planeY F) (hb : 1 ≤ planeB F)
    (p : Graph P H) (l : Lift F H) (hi : 0 < degreeI P) (hl : degreeI P ≤ 19000)
    (hg : Geo.Packet g s t h) (ht : Tuning c h)
    (hs : Γ ⊆ t) (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ graphPrice (degreeG P) (degreeI P) +
      (Flow.curveLoss (degreeG P) + (degreeI P/Link.c θ)^2) := by
  obtain ⟨f,i,k,A,r,he⟩ := graph_jet_exists hp p
  have hx := last_positive r q hb
  have hw := depth_live hx
  have hc := static_live r hi hl
  have hu := (static_partial r hx hc).1
  have ha := static_reads r he hw hu
  let test z := aeval (point g s z) (pderiv 2 (includeRaw A)) = 0
  let U := Γ.filter test
  let V := Γ.filter (fun z => ¬test z)
  have hU : U ⊆ Γ := filter_subset _ _
  have hV : V ⊆ Γ := filter_subset _ _
  have hn : ∀ z ∈ U, jets g s z ∈ zeroLocus Ω (jetIdeal P) := by
    intro z h m hm
    rw [←partials_eval]
    exact hz z (hU h) _ hm
  have h₁ := singular_price (J:=jetIdeal P) hw (show depth f ≤ extent f from le_max_right ..) he (static_bound he)
    (hp.prime.comap fromJet) (show dim (jetIdeal P) = 2 from hp.jets)
    r.equation hu hc hg ht.high (hU.trans hs) hn (fun _ h => (mem_filter.mp h).2)
  have h₂ := regular_graph hp hd q hy hb p l ha hg ht (hV.trans hs)
    (fun _ h => hz _ (hV h)) (fun _ h => (mem_filter.mp h).2)
  have h₃ := graph_price_limit hp hd q r hb hw
  have h₄ := pow_le_pow_left₀ (Nat.cast_nonneg _) (jet_size r hi) 2
  have h₅ := pow_le_pow_left₀ (Nat.cast_nonneg _) (plane_caps hp.size q).1 2
  have h₆ : (Γ.card:ℚ) = U.card + (V.card:ℚ) := by
    exact_mod_cast (card_filter_add_card_filter_not test).symm
  rw [Flow.curveLoss]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,sq_nonneg (planeX F:ℚ)]
end Iris71.Geo.Ruling
end
end

/- IrisRulingHigh -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
structure InGraph (P : Ideal R) (F : R) (H : Raw) : Prop where
  lift : Lift F H
  graph : Graph P H
  proportional : F ∣ includeRaw H
theorem PlaneLaw.branch (p : PlaneLaw P F d) (hp : P.IsPrime) (hl : planeY F < p7000) :
    ParentProbe P F ∨ ∃ H, InGraph P F H := by
  by_cases hy : 0 < planeY F
  · obtain ⟨H,l⟩ := choose_lift p.prime.ne_zero
    have hb := l.fits p.free
    by_cases hd : F ∣ includeRaw H
    · obtain ⟨hw,hn⟩ := l.regular hy hl p.free hd
      by_cases hz : includeRaw (move H) ∈ P
      · exact .inr ⟨H,l,graph_of_plane hp p l hy hl hd hz,hd⟩
      exact .inl (fun _ => ⟨_,_,_,
        ⟨hb.polar p.xy hy,fun _ hm => hn ((p.test _ hw).mp hm),H,l,.inr rfl⟩,hz⟩)
    have hw := (raw_var 2 H).trans hb.free
    exact .inl (fun _ => ⟨_,_,_,
      ⟨hb.direct p.xy hy,fun hm => (hd ((p.test _ hw).mp hm)).elim,H,l,.inl rfl⟩,
      fun hm => hd ((p.test _ hw).mp hm)⟩)
  exact .inl fun h => (hy h).elim
theorem Host.graph_high (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hb : 1 ≤ planeB F)
    (hy : 1 ≤ planeY F) (hf : Classified .full P) (u : InGraph P F H) :
    Outcome c A₀ P z := by
  have h₁ := Ruling.graph_count q.parent hv p hy hb u.graph u.lift (q.active_height hv p hb)
    q.direct_limit.1 q.packet q.tuning q.sample q.labels
  have hi : degreeI P = z.I := q.linkedI
  rw [q.linkedG,hi] at h₁
  have hh : GraphBill z := by
    change z.N*Census.scale ≤ graphPrice z.G z.I
    linarith only [hd,h₁,debit_le q.charged]
  have hu := q.refresh .full
  have hm := q.linked_min p (hy.trans p.xy)
  have hp : 0 < z.G := lt_of_lt_of_le (by norm_num [val,unit,Certificate.rat]) hm
  refine ⟨.full,hf,.linked hu.charged hm (hu.alloc.link_graph hu.frame hu.charged hp rfl hh ?_)⟩
  intro i hi ht
  obtain ⟨J,Γ',b,he⟩ := hu.linked_panel hv i hi ht
  rw [he]
  exact b.invariant p ((u.lift.fits p.free).polar p.xy hy) u.graph.law u.graph.live
theorem Host.active_high (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (hb : 1 ≤ planeB F)
    (hw : 2 ≤ planeY F ∨ (1 ≤ planeY F ∧ 6 ≤ planeX F) ∨ 11 ≤ planeX F) :
    Outcome c A₀ P z := by
  by_cases hy : 0 < planeY F
  · rcases p.branch q.parent.prime ((p.xy.trans (q.direct_width p)).trans_lt (by decide)) with h|⟨H,u⟩
    · exact q.direct_high hd hv p hb hw h
    exact q.graph_high hd hv p hb hy (p.full hw) u
  exact q.direct_high hd hv p hb hw (fun h => (hy h).elim)
end Iris71.Geo
end
end

/- IrisPinAggregate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset _root_.Twice.Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {L : List (Ideal R)} {l r : List System} {D : System} {k M : ℚ}
theorem list_split (L : List (Ideal R)) (l r : List System) (k : ℚ) :
    (L.map (fun J => k*mixed J l + mixed J r)).sum =
    k*(L.map (fun J => mixed J l)).sum + (L.map (fun J => mixed J r)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,ih]
    ring
theorem slice_list (hp : P.IsPrime) (hd : dim P = i+1) (hF : F ∉ P) (hL : Divisor P F i L)
    (hD : Good D) (hf : F ∈ D) (hl : ProperList l) (hl' : l.length = i)
    (hr : ProperList r) (hr' : r.length = i) (hk : 0 ≤ k) (hM : mixed P (D::l) ≤ M)
    (hz : ∀ z ∈ Γ, x z ∈ zeroLocus Ω P) (he : ∀ z ∈ Γ, aeval (x z) F = 0)
    (hh : ∀ J ∈ L, J.IsPrime → dim J = i → mixed J l ≤ M →
      ∀ Λ : Finset K, Λ ⊆ Γ → (∀ z ∈ Λ, x z ∈ zeroLocus Ω J) →
      (Λ.card:ℚ) ≤ k*mixed J l + mixed J r) :
    (Γ.card:ℚ) ≤ k*mixed P (D::l) + mixed P (D::r) := by
  have h₁ := hL.globals _ _ hl hl' hD hf
  have h₂ := hL.globals _ _ hr hr' hD hf
  let part := fun J : Ideal R => Γ.filter fun z => x z ∈ zeroLocus Ω J
  have hc (z) (h : z ∈ Γ) : ∃ J ∈ L, z ∈ part J := by
    let e := MvPolynomial.aeval (R:=Ω) (x z)
    obtain ⟨J,hJ,hu⟩ := div_hit hL hp hd hF (RingHom.ker_isPrime e)
      (fun _ h' => hz _ h _ h') (he _ h)
    exact ⟨J,hJ,mem_filter.mpr ⟨h,fun _ h' => hu h'⟩⟩
  have hu := list_count (price:=fun J => k*mixed J l + mixed J r) hc
    (by norm_num : (0:ℚ) ≤ 1) (by
    intro J hj
    obtain ⟨hp',_,_,hd'⟩ := hL.has J hj
    have hm : mixed J l ≤ M := (list_bound (f:=fun J => mixed J l) hj (by
      intro W hw
      exact mixed_nonneg hl ((hL.has W hw).2.2.2.trans hl'.symm).le)).trans (h₁.trans hM)
    rw [one_mul]
    exact hh J hj hp' hd' hm (part J) (filter_subset ..) (fun _ h => (mem_filter.mp h).2))
  rw [one_mul,list_split] at hu
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hk) h₂)
end Iris71.Geo.Pin
end
end

/- IrisPinKernel -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling
open scoped Classical
variable {σ : Raw →+* Ω} {Q : Raw}
def frozen (a : Fin 5 → BaseField) : Raw →ₐ[BaseField] Polynomial BaseField :=
  aeval (fun i => if i = 4 then Polynomial.X else Polynomial.C (a i))
def returnT : Polynomial BaseField →ₐ[BaseField] Raw :=
  Polynomial.aeval (MvPolynomial.X 4)
def plug (a : Fin 5 → BaseField) : Raw →ₐ[BaseField] Raw := returnT.comp (frozen a)
def Leibniz (D : Raw → Raw) : Prop :=
  (∀ f g, D (f+g) = D f+D g) ∧ (∀ f g, D (f*g) = D f*g+f*D g)
theorem root_transfer (a : Fin 5 → BaseField) (D E : Raw → Raw)
    (hd : Leibniz D) (he : Leibniz E)
    (hπ : ∀ f, σ (plug a f) = σ f)
    (hD : ∀ f, σ (D (plug a f)) = σ (D f))
    (hE : ∀ f, σ (E (plug a f)) = σ (E f))
    (h : σ Q = 0) (h₁ : σ (D Q) = 0) (h₂ : σ (E Q) ≠ 0) :
    ∀ f, σ f = 0 → σ (D f) = 0 := by
  let I := RingHom.ker (σ.comp returnT.toRingHom)
  let G := Submodule.IsPrincipal.generator I
  have hi : Ideal.span {G} = I := Ideal.span_singleton_generator I
  have hg : σ (returnT G) = 0 := show G ∈ I by rw [←hi];exact Ideal.mem_span_singleton_self _
  have hm (f : Raw) (hf : σ f = 0) : ∃ k, plug a f = returnT G*k := by
    have hu : frozen a f ∈ I := (hπ f).trans hf
    rw [←hi,Ideal.mem_span_singleton] at hu
    obtain ⟨z,hz⟩ := hu
    exact ⟨returnT z,by rw [plug,AlgHom.comp_apply,hz,map_mul]⟩
  obtain ⟨k,hk⟩ := hm Q h
  rw [←hD Q,hk,hd.2,map_add,map_mul,map_mul,hg,zero_mul,add_zero] at h₁
  rw [←hE Q,hk,he.2,map_add,map_mul,map_mul,hg,zero_mul,add_zero] at h₂
  have hc := (mul_eq_zero.mp h₁).resolve_right (right_ne_zero_of_mul h₂)
  intro f hf
  obtain ⟨v,hv⟩ := hm f hf
  rw [←hD f,hv,hd.2,map_add,map_mul,map_mul,hg,hc,zero_mul,zero_mul,add_zero]
theorem plug_const (a : Fin 5 → BaseField) (b : BaseField) : plug a (C b) = C b :=
  (plug a).commutes b
theorem plug_var (a : Fin 5 → BaseField) (i : Fin 5) :
    plug a (MvPolynomial.X i) = if i = 4 then MvPolynomial.X i else C (a i) := by
  rw [plug,AlgHom.comp_apply,frozen,aeval_X]
  split_ifs with h
  · rw [returnT,Polynomial.aeval_X,h]
  exact returnT.commutes _
theorem plug_preserves (a : Fin 5 → BaseField) {D : Raw → Raw}
    (hd : Leibniz D)
    (h₀ : ∀ i, i ≠ 4 → σ (C (a i)) = σ (MvPolynomial.X i))
    (h₁ : ∀ i, i ≠ 4 → σ (D (C (a i))) = σ (D (MvPolynomial.X i))) :
    ∀ f, σ (plug a f) = σ f ∧ σ (D (plug a f)) = σ (D f) := by
  have ht (i : Fin 5) : σ (plug a (MvPolynomial.X i)) = σ (MvPolynomial.X i) ∧
      σ (D (plug a (MvPolynomial.X i))) = σ (D (MvPolynomial.X i)) := by
    rw [plug_var]
    split_ifs with h
    · exact ⟨rfl,rfl⟩
    exact ⟨h₀ i h,h₁ i h⟩
  intro f
  induction f using MvPolynomial.induction_on with
  | C b => rw [plug_const];exact ⟨rfl,rfl⟩
  | add f g hf hg => simp only [map_add,hd.1,hf.1,hg.1,hf.2,hg.2,and_self]
  | mul_X f i hf => simp only [map_mul,hd.2,map_add,hf.1,hf.2,(ht i).1,(ht i).2,and_self]
end Iris71.Geo.Pin
end
end

/- IrisPinDerivative -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling
open scoped Classical
variable {x : Fin 5 → Ω} {a : Fin 5 → BaseField} {H : Raw}
local notation "ι" => algebraMap BaseField Ω
local notation "v" => MvPolynomial.X
def read (x : Fin 5 → Ω) : Raw →+* Ω := (eval x).comp includeRaw
def diff (a : Fin 5 → BaseField) (f : Raw) : Raw :=
  move f + C (dX (a 2))*pderiv 2 f
theorem read_C (x : Fin 5 → Ω) (b : BaseField) : read x (C b) = ι b := by
  rw [read,RingHom.comp_apply,includeRaw,map_C,eval_C]
theorem read_X (x : Fin 5 → Ω) (i : Fin 5) : read x (v i) = x i := by
  rw [read,RingHom.comp_apply,includeRaw,map_X,eval_X]
theorem diff_C (a : Fin 5 → BaseField) (b : BaseField) : diff a (C b) = C (dX b) := by
  simp only [diff,move,drift,Flow.slope,pderivX_C,pderiv_C,mul_zero,add_zero]
theorem diff_rule (a : Fin 5 → BaseField) : Leibniz (diff a) := by
  constructor
  · intro f g
    simp only [diff,move,drift,Flow.slope,pderivX_add,map_add]
    ring
  intro f g
  simp only [diff,move_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem last_rule : Leibniz (pderiv 4 : Raw → Raw) := by
  refine ⟨fun _ _ => map_add ..,?_⟩
  intro f g
  simp only [Derivation.leibniz,smul_eq_mul]
  ring
structure Input (x : Fin 5 → Ω) (a : Fin 5 → BaseField) : Prop where
  lift : ∀ i, i ≠ 4 → ι (a i) = x i
  zero : dX (a 0) = a 1
  one : dX (a 1) = 2*a 2
  three : dX (a 3) = 0
theorem Input.compatible (u : Input x a) (i : Fin 5) (h : i ≠ 4) :
    read x (diff a (C (a i))) = read x (diff a (v i)) := by
  rw [diff_C,read_C]
  have h₁ := u.lift 1 (by decide)
  have h₂ := u.lift 2 (by decide)
  fin_cases i <;> norm_num [diff,move,Flow.slope,drift,pderivX_X,pderiv_X,
    u.zero,u.one,u.three,read_C,read_X,h₁,h₂] at *
  rw [map_ofNat,map_ofNat,mul_comm]
theorem Input.stable (u : Input x a) (hw : degreeOf 2 H = 0)
    (hf : read x H = 0) (hm : read x (move H) = 0) (hl : read x (pderiv 4 H) ≠ 0) :
    ∀ f, read x f = 0 → read x ((activeMotor H).turn f) = 0 := by
  have hc (i : Fin 5) (h : i ≠ 4) : read x (C (a i)) = read x (v i) := by
    rw [read_C,read_X,u.lift i h]
  have h₀ := plug_preserves a (diff_rule a) hc u.compatible
  have h₁ := plug_preserves a last_rule hc (by
    intro i hi
    rw [pderiv_C,pderiv_X_of_ne hi])
  have hh : read x (diff a H) = 0 := by
    have ht : pderiv 2 H = 0 := pderiv_eq_zero_of_notMem_vars
      (fun h => mem_vars_iff_degreeOf_ne_zero.mp h hw)
    rw [diff,ht,mul_zero,add_zero,hm]
  have hs := root_transfer a _ _ (diff_rule a) last_rule
    (fun f => (h₀ f).1) (fun f => (h₀ f).2) (fun f => (h₁ f).2) hf hh hl
  have he := hs _ hm
  rw [diff,active_slope hw,map_add,map_mul] at he
  intro f h
  have hj := hs f h
  rw [diff,map_add,map_mul] at hj
  simp only [Motor.turn,activeMotor,map_sub,map_mul]
  linear_combination read x (Flow.slope H)*hj - read x (pderiv 2 f)*he
end Iris71.Geo.Pin
end
end

/- IrisPinMotor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable {x : Fin 5 → Ω} {a : Fin 5 → BaseField} {H : Raw} {M : Motor}
variable {y : Polynomial L} {i : ℕ} {g : Decoders} {s z : K}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
theorem turn_C (M : Motor) (u : BaseField) : M.turn (C u) = M.B * C (dX u) := by
  simp only [Motor.turn,move,drift,Flow.slope,pderivX_C,pderiv_C,mul_zero,add_zero,sub_zero]
theorem sample (hx : x 0 = j (ι y)) (hr : M.Regular)
    (hs : ∀ f, read x f = 0 → read x (M.turn f) = 0) (hi : i ≤ 136504) :
    read x (M.num i) = read x M.B ^ i * j (ι (Polynomial.hasseDeriv i y)) := by
  induction i with
  | zero => rw [Motor.num,read_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    have hv := ih (by omega)
    have he := hs (M.num i-M.B^i*C (ι (Polynomial.hasseDeriv i y)))
      (by rw [map_sub,map_mul,map_pow,read_C,hv,sub_self])
    rw [M.turn_sub,M.turn_mul,M.turn_pow,show M.turn M.B = _ from hr,
      turn_C,Motor.hasse_step,map_sub,sub_eq_zero] at he
    rw [Motor.num,map_mul,read_C,map_sub,he]
    simp only [map_mul,map_add,map_pow,read_C,hv]
    have hv' : j (↑(i+1:ℕ):BaseField) ≠ 0 := fun h => Motor.succ_ne hi ((j).injective (h.trans (map_zero _).symm))
    apply mul_left_cancel₀ hv'
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ (Motor.succ_ne hi),map_one,one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ,map_add,map_one,map_natCast]
      ring
end Iris71.Geo.Pin
end
end

/- IrisPinSample -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable {x : Fin 5 → Ω} {a : Fin 5 → BaseField} {H : Raw} {M : Motor}
variable {y : Polynomial L} {i : ℕ} {g : Decoders} {s z : K}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
def origin (g : Decoders) (z : K) (u : BaseField) : Fin 5 → BaseField :=
  ![ι (liftPoly (g z)),ι (liftPoly (g z)).derivative,ι (Polynomial.hasseDeriv 2 (liftPoly (g z))),u,0]
def lifted (g : Decoders) (_s z : K) (u : BaseField) (b : Ω) :=
  ![j (origin g z u 0),j (origin g z u 1),j (origin g z u 2),j u,b]
theorem lift_input {u : BaseField} (hu : dX u = 0) (g : Decoders) (s z : K) (b : Ω) :
    Input (lifted g s z u b) (origin g z u) := by
  refine ⟨?_,dX_algebraMap (liftPoly (g z)),?_,hu⟩
  · intro i hi
    fin_cases i <;> first | contradiction | rfl
  change dX (ι (liftPoly (g z)).derivative) =
    2 * ι (Polynomial.hasseDeriv 2 (liftPoly (g z)))
  rw [dX_algebraMap,←two_mul_hasse2,map_mul,map_ofNat]
theorem lift_sample {u : BaseField} {b : Ω} {P : Ideal R}
    (p : Graph P H) (hu : dX u = 0)
    (hz : lifted g s z u b ∈ zeroLocus Ω P)
    (ht : read (lifted g s z u b) (pderiv 4 H) ≠ 0) (hi : i ≤ 136504) :
    eval (lifted g s z u b) (includeRaw ((activeMotor H).num i)) =
      eval (lifted g s z u b) (includeRaw (activeMotor H).B) ^ i *
      embed (Polynomial.hasseDeriv i (g z)) := by
  have hh (A : Raw) (h : includeRaw A ∈ P) : read (lifted g s z u b) A = 0 :=
    by rw [read,RingHom.comp_apply,←aeval_eq_eval];exact hz _ h
  have hs := (lift_input hu g s z b).stable p.free (hh _ p.main) (hh _ p.law) ht
  have hr := sample (x:=lifted g s z u b) (y:=liftPoly (g z)) rfl (active_regular p.free) hs hi
  rw [liftPoly,Polynomial.hasseDeriv_map] at hr
  exact hr
end Iris71.Geo.Pin
end
end
end Twice
