import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import ProximityPrize.SubmissionLower.Arc024
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import ProximityPrize.SubmissionLower.Scalar023
set_option Elab.async false
set_option linter.all false
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71

section

noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

def flip : MvPolynomial Coord (Polynomial k) →+* Polynomial (MvPolynomial Coord k) :=
  eval₂Hom (Polynomial.mapRingHom MvPolynomial.C) (fun i => Polynomial.C (MvPolynomial.X i))

theorem flip_C (p : Polynomial k) :
    flip (MvPolynomial.C p) = Polynomial.map MvPolynomial.C p :=
  eval₂Hom_C ..

theorem flip_X (i : Coord) :
    flip (MvPolynomial.X i : MvPolynomial Coord (Polynomial k)) =
      Polynomial.C (MvPolynomial.X i) :=
  by rw [flip,MvPolynomial.eval₂Hom_X']

theorem flip_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    ((flip F).coeff n).coeff a = (F.coeff a).coeff n := by
  induction F using MvPolynomial.induction_on generalizing a with
  | C p =>
    rw [flip_C,Polynomial.coeff_map,coeff_C,coeff_C]
    split <;> simp
  | add F G ih ih' =>
    rw [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,ih,ih',MvPolynomial.coeff_add,Polynomial.coeff_add]
  | mul_X F i ih =>
    rw [map_mul,flip_X,Polynomial.coeff_mul_C,coeff_mul_X',coeff_mul_X']
    split <;> simp [ih]

def wide : MvPolynomial Coord (Polynomial k) →+* MvPolynomial (Option Coord) k :=
  (optionEquivLeft k Coord).symm.toRingEquiv.toRingHom.comp flip

theorem wide_coeff (F : MvPolynomial Coord (Polynomial k)) (n : ℕ) (a : Coord →₀ ℕ) :
    (wide F).coeff (a.optionElim n) = (F.coeff a).coeff n := by
  rw [←optionEquivLeft_coeff_coeff,←flip_coeff]
  change (((optionEquivLeft k Coord) ((optionEquivLeft k Coord).symm (flip F))).coeff n).coeff a = _
  rw [AlgEquiv.apply_symm_apply]

theorem wide_ne (h : F ≠ 0) : wide F ≠ 0 := by
  intro he
  apply h
  ext a n
  rw [←wide_coeff,he]
  simp

def weight (d : ℕ) (i : Option Coord) := i.elim 1 (fun _ => d)

theorem weight_eq (d n : ℕ) (a : Coord →₀ ℕ) :
    Finsupp.weight (weight d) (a.optionElim n) = n + d*a.degree := by
  rw [Finsupp.weight_eq_sum,Fintype.sum_option,Finsupp.degree_eq_weight_one,
    Finsupp.weight_eq_sum]
  simp only [weight,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some,
    Option.elim_none,Option.elim_some,smul_eq_mul,mul_one,mul_sum]
  exact congrArg (n+·) (sum_congr rfl (fun i _ => Nat.mul_comm ..))

end Scalar7109.Raw
end
end

section

section

noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

def altitude (d : ℕ) (F : MvPolynomial Coord (Polynomial k)) :=
  weightedTotalDegree (weight d) (wide F)

theorem altitude_iff :
    altitude d F ≤ m ↔ Height d m F := by
  rw [altitude,cap_equiv]
  constructor
  · intro h a ha
    have hp : F.coeff a ≠ 0 := mem_support_iff.mp ha
    have hi : a.optionElim (F.coeff a).natDegree ∈ (wide F).support := by
      rw [mem_support_iff,wide_coeff,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp
    simpa only [weight_eq] using h _ hi
  intro h a ha
  have hx := mem_support_iff.mp ha
  conv at hx => lhs;rw [←Finsupp.optionElim_some a,wide_coeff]
  have hn : F.coeff a.some ≠ 0 := by
    intro hz
    exact hx (by rw [hz,Polynomial.coeff_zero])
  have hn' := h _ (mem_support_iff.mpr hn)
  rw [←Finsupp.optionElim_some a,weight_eq]
  exact (Nat.add_le_add_right (Polynomial.le_natDegree_of_ne_zero hx) _).trans hn'

theorem ceiling (d : ℕ) (F : MvPolynomial Coord (Polynomial k)) :
    Height d (altitude d F) F :=
  altitude_iff.mp le_rfl

theorem altitude_mul (hF : F ≠ 0) (hG : G ≠ 0) (d : ℕ) :
    altitude d (F*G) = altitude d F + altitude d G := by
  unfold altitude
  rw [map_mul,weight_mul _ (wide_ne hF) (wide_ne hG)]

theorem altitude_mono (hd : d ≤ n) (F : MvPolynomial Coord (Polynomial k)) :
    altitude d F ≤ altitude n F := by
  apply altitude_iff.mpr
  intro i hi
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _).trans (ceiling n F i hi)

theorem altitude_degree (d : ℕ) (hF : F ≠ 0) :
    d*F.totalDegree ≤ altitude d F := by
  obtain ⟨i,hi,he⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hF)
    (fun x => x.sum fun _ a => a)
  rw [totalDegree,he]
  have h₀ := ceiling d F i hi
  exact (Nat.le_add_left _ _).trans h₀

theorem altitude_factors (d : ℕ) (hF : F ≠ 0) (hH : H ∣ F) :
    altitude d H ≤ altitude d F := by
  obtain ⟨G,rfl⟩ := hH
  rw [altitude_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF)]
  exact Nat.le_add_right ..

end Scalar7109.Raw
end
end

section

noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

theorem index_mul (hf : F ≠ 0) (hg : G ≠ 0) : index (F*G) = index F+index G := by
  let L := FractionRing (Polynomial k)
  rw [←base_index (E:=L),map_mul,idx,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (base_index F) (base_index G)

theorem index_le_degree (F : MvPolynomial Coord (Polynomial k)) :
    index F ≤ 3*F.totalDegree := by
  let L := FractionRing (Polynomial k)
  rw [←base_index (E:=L),←base_degree (E:=L) F]
  exact idx_le _

theorem degree_factor (hr : R ≠ 0) (h : H ∣ R) : H.totalDegree ≤ R.totalDegree := by
  obtain ⟨G,rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
  exact Nat.le_add_right ..

theorem index_factor (hr : R ≠ 0) (h : H ∣ R) : index H ≤ index R := by
  obtain ⟨G,rfl⟩ := h
  rw [index_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)]
  exact Nat.le_add_right ..

def band (i : Coord) : ℕ := if i.val < 2 then 3 else 2

theorem band_eq (x : Coord →₀ ℕ) :
    Finsupp.weight band x + x 2 + x 3 = 3*x.degree := by
  rw [Aster71.Contact.deg_eq]
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_succ,smul_eq_mul,band]
  <;> omega

def bandMax (H : MvPolynomial Coord (Polynomial k)) := weightedTotalDegree band H

theorem band_mul (hf : F ≠ 0) (hg : G ≠ 0) : bandMax (F*G) = bandMax F + bandMax G := by
  let L := FractionRing (Polynomial k)
  let φ := MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) L)
  have he (T : MvPolynomial Coord (Polynomial k)) : weightedTotalDegree band (φ T) = bandMax T := by
    unfold bandMax weightedTotalDegree φ
    rw [base_support]
  rw [←he,map_mul,weight_mul _ (base_ne hf) (base_ne hg)]
  exact congrArg₂ Nat.add (he F) (he G)

theorem band_restrict (hr : R ≠ 0) (hb : bandMax R ≤ 282) (h : D*H ∣ R)
    (hd : 9 ≤ D.totalDegree) (hw : index D ≤ 4) (hu : H.totalDegree=86)
    (h3 : 3 ∉ (toE H).vars) : 2 ∈ (toE H).vars := by
  by_contra h2
  obtain ⟨Q,rfl⟩ := h
  have hm := left_ne_zero_of_mul hr
  have hn := left_ne_zero_of_mul hm
  have hp := right_ne_zero_of_mul hm
  rw [band_mul hm (right_ne_zero_of_mul hr),band_mul hn hp] at hb
  obtain ⟨x,hx,hxd⟩ := D.support.exists_mem_eq_sup (support_nonempty.mpr hn) Finsupp.degree
  obtain ⟨y,hy,hyd⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hp) Finsupp.degree
  change D.totalDegree = x.degree at hxd
  change H.totalDegree = y.degree at hyd
  have hi : Aster71.Contact.ord x ≤ 4 :=
    (show Aster71.Contact.ord x ≤ index D from
      Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hw
  rw [Aster71.Contact.ord_eq] at hi
  have hy' : y ∈ (toE H).support := by rw [base_support];exact hy
  have ht (j : Coord) (hj : j ∉ (toE H).vars) : y j = 0 := by
    by_contra hh
    exact hj ((mem_vars_iff_mem_support j).mpr ⟨y,hy',Finsupp.mem_support_iff.mpr hh⟩)
  have hx' : Finsupp.weight band x ≤ bandMax D := Finset.le_sup (f:=Finsupp.weight band) hx
  have hy'' : Finsupp.weight band y ≤ bandMax H := Finset.le_sup (f:=Finsupp.weight band) hy
  have := band_eq x
  have hb' := band_eq y
  have hn2 := ht 2 h2
  have hn3 := ht 3 h3
  omega

structure Seed (f : Family) (y : K → Coord → E)
    (R : MvPolynomial Coord (Polynomial k)) : Prop where
  ne : R ≠ 0
  degree : R.totalDegree ≤ 95
  banded : bandMax R ≤ 282
  order : index R ≤ 38
  height : altitude 131071 R < 70*178334
  vanishes : ∀ z ∈ f.labels,eval (y z) (toE R) = 0
  count : 24720000000000000 = f.labels.card

structure Atom (R H : MvPolynomial Coord (Polynomial k)) : Prop where
  prime : Prime H
  divides : H ∣ R
  positive : 0 < index H

namespace Atom
variable (h : Atom R H)
include h

theorem degree_pos : 0 < H.totalDegree := by
  have := index_le_degree H
  have := h.positive
  omega

theorem typeCap : TypeCap (toE H) H.totalDegree (index H) :=
  ⟨local_prime h.prime h.degree_pos,base_degree _,base_index _⟩

theorem short_height (hr : Seed f y R) : altitude 131071 H < 70*178334 :=
  (altitude_factors _ hr.ne h.divides).trans_lt hr.height

theorem box (hr : Seed f y R) : PolyBox k (70*178334) (toE H) :=
  polyBox_map (altitude_iff.mp (h.short_height hr).le)

theorem degree (hr : Seed f y R) : H.totalDegree ≤ 95 :=
  (degree_factor hr.ne h.divides).trans hr.degree

theorem bound (hr : Seed f y R) : index H ≤ 38 :=
  (index_factor hr.ne h.divides).trans hr.order

theorem short (hr : Seed f y R) : ShortEq k (toE H) :=
  (h.box hr).short (by decide) (((base_degree H).le.trans (h.degree hr)).trans (by decide))

theorem native : Aster71.Raw.Atom R H := ⟨h.prime,h.divides,h.positive⟩

end Atom
end Scalar7109.Raw
end
end
end

namespace Scalar7109.Contact
export Aster71.Contact (
  Shape Form ord ord_eq deg_eq entries entry box
  mem_box box_mono full_box localX lineX lineX_ne lead unitJet
  contact tube tube_C tube_X transfer transfer_eq closed channel
  channel_ker loss shifted cost card_shifted Image project project_zero
  col selected selected_bound col_mem line_hom lead_hom raw_hom raw_mem
  inner_smul raw_succ raw_multiple shifted_multiple mono_eq mono_mem rangeAt upper
  upper_dim Tape pack pack_coeff pack_out pack_inj seriesSpace tape_dim
  series_dim series_mem physical columns physical_dim phys_mem phys_le physical_iff
  cut_dim pi_dim simultaneous accepts vault mem_vault vault_zero vault_bound
  pick loop loop_eq rows rows_eq Stable box_caps var_box
  const_box mul_box coeff_box dilation dilated dilation_stable ord_sum dilation_mono
  dilation_coeff delta recover var_down delta_stable recover_stable defect moves
  tick state state_add state_mul state_moves six_unit Scales scales_exist
  delta_recover recover_delta shear carries shear_dilation scaled_dvd line_coeff scaled_coeff
  clear_index drop_scaled cancel_line line_prime misses_line contact_clear contact_bound rest
  series_box series_zero normalized normal_box normal_dvd pair_unique Paired register
  register_apply paired_dim high_lower Balanced columnList project_smaller loss_inc liftColumn
  column_inj colForm colForm_add project_rows carry_eq lift_relation Precision precision_exists
  same_rank cut_by cut_domain shadow modTest shadow_le channel_zero modTest_zero
  shadow_dim modTest_bound partial_tube_var partial_tube partial_local partial_drop arc arc_eq
  perturb perturb_moves perturb_pass solve_step undo_arc point arc_map arrange
  inverse TiltBound state_deg perturb_height perturb_total packet_dvd packet_zero perturb_zero
  order_of_perturb order_at read_degree partial_height read_field read_zero read_order roots_bound
  sum_shortfall sum_adjust regular_sum multiple multiple_dim factor_physical quotient_pick congruent
  limitAt read_congruent regular_vanish Meter Gain)
end Scalar7109.Contact

namespace Scalar7109.Biv
export Aster71.Biv (
  stack rows_eq_stack to_sheet cost_series asNat asNat_eq costFast cost_fast
  prefix_le sheet_transfer sizeBox degBox derBox poleBox size_sheet deg_sheet
  der_sheet deg_tally choose_tally pole_tally massFast degFast derFast poleFast
  mass_fast deg_fast der_fast pole_fast linear_lower linear_exact linear_fast)
end Scalar7109.Biv

namespace Scalar7109.Biv
theorem primary_cost : Contact.cost 7619 3284 3284 5645 = 9319634408498572 := by
  rewrite [cost_fast (by decide)]
  decide +kernel

theorem reserve_cost : Contact.cost 148213 63000 63000 110383 = 25301482121723087055195 := by
  rewrite [cost_fast (by decide)]
  decide +kernel

end Scalar7109.Biv

section

noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def locus (y : K → Coord → E) (T : Finset K) (F : MvPolynomial Coord (Polynomial k)) :=
  T.filter fun z => eval (y z) (toE F) = 0

theorem locus_mul (y : K → Coord → E) (T : Finset K)
    (F G : MvPolynomial Coord (Polynomial k)) :
    locus y T (F*G) = locus y T F ∪ locus y T G := by
  ext z
  simp only [locus,mem_filter,mem_union,map_mul,mul_eq_zero,and_or_left]

theorem locus_unit (hu : IsUnit F) (y : K → Coord → E) (T : Finset K) :
    locus y T F = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  exact ((hu.map toE).map (eval (y z))).ne_zero (mem_filter.mp hz).2

theorem locus_zero (h : Prime H) (hu : index H = 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K)) :
    (locus y T H).card ≤ H.totalDegree := by
  rcases Nat.eq_zero_or_pos H.totalDegree with hz|hb
  · have he := totalDegree_eq_zero_iff_eq_C.mp hz
    have hx : H.coeff 0 ≠ 0 := by
      intro hn
      exact h.ne_zero (by rw [he,hn,map_zero])
    have hq : (ν (H.coeff 0)) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr hx
    have hm : locus y T H = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have ht := (mem_filter.mp hz).2
      rw [he,map_C,eval_C] at ht
      exact hq ht
    simp [hm]
  have ht : TypeCap (toE H) H.totalDegree (index H) :=
    ⟨local_prime h hb,base_degree _,base_index _⟩
  exact ht.single hu (hj.mono (show locus y T H ⊆ T from filter_subset _ _))
    (fun z hz => (mem_filter.mp hz).2)

theorem spread (W : Trial) (hr : R ≠ 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (h : ∀ H, Atom R H → (locus y T H).card ≤ W.price (index H)) :
    (locus y T R).card ≤ R.totalDegree + W.price (index R) := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hr rfl)
  | h₂ F hF => simp [locus_unit hF]
  | h₃ F H hF hp ih =>
    have h₀ : (locus y T H).card ≤ H.totalDegree + W.price (index H) := by
      rcases Nat.eq_zero_or_pos (index H) with he|he
      · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
      exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
    have h₁ := ih hF (fun G hG =>
      h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
    rw [locus_mul,totalDegree_mul_of_isDomain hp.ne_zero hF,
      index_mul hp.ne_zero hF,W.price_add]
    exact (card_union_le ..).trans (by omega)

end Scalar7109.Raw
end
end

section

noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def rest (f : Family) (y : K → Coord → E) (D : MvPolynomial Coord (Polynomial k)) :=
  f.labels.filter fun x => eval (y x) (toE D) ≠ 0

def sites (f : Family) (y : K → Coord → E) (D H : MvPolynomial Coord (Polynomial k)) :=
  locus y (rest f y D) H

def hits (f : Family) (y : K → Coord → E) (H : MvPolynomial Coord (Polynomial k)) :=
  locus y f.labels H

theorem site_mem {z : K} :
    z ∈ sites f y D H ↔ (z ∈ f.labels ∧ eval (y z) (toE D) ≠ 0) ∧
      eval (y z) (toE H) = 0 := by
  simp only [sites,locus,rest,mem_filter]

theorem sites_subset (f : Family) (y : K → Coord → E)
    (D H : MvPolynomial Coord (Polynomial k)) :
    sites f y D H ⊆ hits f y H := by
  intro z hz
  obtain ⟨⟨hz,_⟩,hz'⟩ := site_mem.mp hz
  exact mem_filter.mpr ⟨hz,hz'⟩

theorem sites_one (f : Family) (y : K → Coord → E) (H : MvPolynomial Coord (Polynomial k)) :
    sites f y 1 H = hits f y H := by
  simp [sites,rest,hits]

theorem sum_rest (f : Family) (y : K → Coord → E) (D : MvPolynomial Coord (Polynomial k)) :
    (hits f y D).card + (rest f y D).card = f.labels.card :=
  (card_filter_add_card_filter_not (fun z => eval (y z) (toE D) = 0))

structure Reserve (f : Family) (y : K → Coord → E)
    (R D : MvPolynomial Coord (Polynomial k)) (W : Trial) : Prop where
  divides : D ∣ R
  prior : Prior (toE D) f.labels y 148213 63000 W.r W.t W.z

structure Excess (f : Family) (y : K → Coord → E)
    (R D H : MvPolynomial Coord (Polynomial k)) (W : Trial) : Prop extends Atom R H where
  joint : D*H ∣ R
  large : W.price (index H) < (sites f y D H).card

theorem Seed.search (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : 95 + W.price (38-index D) < (rest f y D).card) :
    ∃ H, Excess f y R D H W := by
  obtain ⟨F,rfl⟩ := hd
  have hn := h.ne
  have ht := right_ne_zero_of_mul hn
  have hx : locus y (rest f y D) F = rest f y D := by
    refine filter_true_of_mem fun z hz => ?_
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    have he := h.vanishes z hz
    rw [map_mul,map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have hb := (degree_factor hn (dvd_mul_left F D)).trans h.degree
  have hi := h.order
  rw [index_mul (left_ne_zero_of_mul hn) ht] at hi
  have hu := W.price_mono (show index F ≤ 38-index D by omega)
  by_contra! hh
  have ht' : ∀ H,Atom F H → (locus y (rest f y D) H).card ≤ W.price (index H) := by
    intro H hH
    apply le_of_not_gt
    intro he
    exact hh H ⟨⟨hH.prime,hH.divides.trans (dvd_mul_left ..),hH.positive⟩,
      mul_dvd_mul_left _ hH.divides,he⟩
  have hm := spread (T:=rest f y D) W ht (g.jets.values.mono (filter_subset _ _)) ht'
  rw [hx] at hm
  exact hl.not_ge (hm.trans (Nat.add_le_add hb hu))

end Scalar7109.Raw
end
end

section

noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def Offset (b u n z : ℕ) :=
  slice b u 148213 63000 < ((z:ℚ)+1)*((n:ℚ)-discard b u)

structure Rich (f : Family) (y : K → Coord → E) (R H : MvPolynomial Coord (Polynomial k))
    (n : ℕ) : Prop extends Atom R H where
  full : Full f y (toE H) H.totalDegree (index H) (hits f y H)
  large : n < (hits f y H).card

namespace Excess
variable (h : Excess f y R D H W)
include h

theorem incidence :
    Incidence f y (toE H) H.totalDegree (index H) (sites f y D H) :=
  ⟨h.typeCap,fun _ hx => (site_mem.mp hx).1.1,
    card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h.large),fun _ hx => (site_mem.mp hx).2⟩

theorem coprime : IsRelPrime (toE D) (toE H) :=
  h.incidence.coprime (fun _ hx => (site_mem.mp hx).1.2)

theorem focus (g : Concrete k f y) (hr : Seed f y R) (hw : W.Checked)
    (hd : Reserve f y R D W) :
    Rich f y R H (W.price (index H)) ∧ H.totalDegree ≤ W.limit (index H) := by
  have hx := (degree_factor hr.ne h.joint).trans hr.degree
  have ht := (index_factor hr.ne h.joint).trans hr.order
  have hn := ne_zero_of_dvd_ne_zero hr.ne hd.divides
  rw [totalDegree_mul_of_isDomain hn h.prime.ne_zero] at hx
  rw [index_mul hn h.prime.ne_zero] at ht
  have hb := hd.prior.degree
  have hu := hd.prior.index
  rw [base_degree] at hb
  rw [base_index] at hu
  have guard : W.r=9 → index H=34 → H.totalDegree=86 → 3 ∉ (toE H).vars → 2 ∈ (toE H).vars := by
    intro hr₀ hu₀ he h3
    exact band_restrict hr.ne hr.banded h.joint (by omega) (by omega) he h3
  obtain ⟨hf,_,hl⟩ := hw.focus g h.incidence hd.prior
    (fun _ hx => (site_mem.mp hx).1.2) h.positive (by omega) (by omega)
    (h.toAtom.box hr) (by decide) h.large.le guard
  have he := sites_subset f y D H
  exact ⟨⟨h.toAtom,⟨⟨h.typeCap,filter_subset _ _,hf.nonempty.mono he,
    fun _ hz => (mem_filter.mp hz).2⟩,hf.active,hf.small⟩,
    h.large.trans_le (card_le_card he)⟩,hl⟩

end Excess

namespace Rich
variable (h : Rich f y R H n)
include h

theorem prior (g : Setup f y) {z : ℕ} (ho : Offset H.totalDegree (index H) n z) :
    Prior (toE H) f.labels y 148213 63000 H.totalDegree (index H) z := by
  apply h.full.prior g
  exact lt_of_lt_of_le ho (mul_le_mul_of_nonneg_left
    (sub_le_sub (Nat.cast_le.mpr h.large.le) le_rfl) (by positivity))

theorem reserve (g : Setup f y) (hb : W.r ≤ H.totalDegree) (hu : W.t ≤ index H)
    (ho : Offset H.totalDegree (index H) n W.z) : Reserve f y R H W :=
  ⟨h.divides,(h.prior g ho).narrow le_rfl le_rfl hb hu le_rfl⟩

end Rich
end Scalar7109.Raw
end
end

section

noncomputable section
namespace Scalar7109.Raw
open Aster71.Census
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Aster71.Layers (Prior)
open Scalar7109.Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

def target : ℕ := 24720000000000000

theorem Seed.retry (h : Seed f y R) (g : Setup f y) (hd : D ∣ R)
    (hl : (hits f y D).card + 95 + W.price (38-index D) < target) :
    ∃ H, Excess f y R D H W := by
  apply h.search g hd
  have he := sum_rest f y D
  rw [← h.count] at he
  unfold target at hl
  omega

theorem Reserve.one (f : Family) (y : K → Coord → E)
    (R : MvPolynomial Coord (Polynomial k)) (h₁ : W.r = 0) (h₂ : W.t = 0) :
    Reserve f y R 1 W := by
  refine ⟨one_dvd _,?_⟩
  rw [map_one,h₁,h₂]
  exact Prior.none ..

theorem Excess.reserve {V : Trial}
    (h : Excess f y R D H W)
    (g : Setup f y) (hD : Rich f y R D n) (hH : Rich f y R H m)
    (hb : V.r ≤ D.totalDegree + H.totalDegree) (hu : V.t ≤ index D + index H)
    (ho : Offset D.totalDegree (index D) n V.z)
    (he : Offset H.totalDegree (index H) m V.z) :
    Reserve f y R (D*H) V := by
  refine ⟨h.joint,?_⟩
  rw [map_mul]
  exact ((hD.prior g ho).two (hH.prior g he) h.coprime).narrow le_rfl le_rfl hb hu le_rfl

theorem Seed.retry_two {V : Trial}
    (hr : Seed f y R) (g : Setup f y)
    (h : Excess f y R D H W) (hD : Rich f y R D n)
    (hl : (hits f y D).card ≤ i) (hh : (hits f y H).card ≤ j)
    (he : i+j+95+V.price (38-index D-index H) < target) :
    ∃ G,Excess f y R (D*H) G V := by
  apply hr.retry g h.joint
  rw [hits,locus_mul,index_mul hD.prime.ne_zero h.prime.ne_zero,←Nat.sub_sub]
  have hb := (card_union_le (hits f y D) (hits f y H)).trans (Nat.add_le_add hl hh)
  unfold hits at hb
  omega

end Scalar7109.Raw
end
end
