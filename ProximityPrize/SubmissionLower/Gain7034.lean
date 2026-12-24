import ProximityPrize.SubmissionLower.PoleTax7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4 hasseZ4_zero σB σB_jetPoint_fixed)
open Koala7000.Cascade26A (prime_not_dvd_hasse pow_dvd_of_forall_hasseZ4_dvd exactClass4)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
open scoped Pointwise

open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt
  otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add
  hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2 physical2
  evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedEligible)
open Koala7000.Anchor25Q (localVal t_pow_dvd_forward2Gen_iff IsPrimitiveX IsOnePole toPoly4 ofPoly4
  isOnePole_ofPoly4 toPoly4_ofPoly4 ofPoly4_toPoly4 gauss_lemma_onePole)
open scoped Polynomial

open Koala7000.Anchor25Q (toPoly5 coeff_toPoly5 coeff_toPoly4 toPoly5_ne_zero)

open Koala7000.Plucker (triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank)

open Koala6979.Solve09.Order2Peel (seedSlice2 jetCoeff_seedSlice2)
open Koala7000.TriNodeRank (LocalTri localTrunc coeff_localTrunc localCenter localShear localOrdContact
  triOrdContact_finrank_eq)
open Koala7000.Anchor25Q (localJetToSource localCenter_comp localCenter_zero localCenter_preserves_triSupport
  fwdLocal fwdToShear shearToFwd shearToFwd_fwdToShear fwdToShear_comp_fwdLocal localTrunc_eq_zero_iff
  fwdLocal_range_finrank_eq)

open Koala7000.Anchor25Q (finite_localTri)

open Koala7000.Plucker (evalAt2_natDegree_lt_of_triWeighted)


def plain (s c : ℕ) (l : ℤ) := (s : ℤ)*178818 - c*l

def gain (x y : Box) (s c g : ℕ) (h l : ℤ) : ℤ :=
  let z := y-x
  let W := plain s c l
  mass y (131071-h) W - mass z (131071-h) (W-l+2*h) -
    h * (edge y * per y g - edge z * per z ((g : ℤ)-dep x))

def fitsWidth (x y : Box) (s c g : ℕ) (h l : ℤ) : Prop :=
  (131071+h)*(y-x).d + l ≤ plain s c l + 2*h*((g : ℤ)-dep x)

def width (s c g h l : ℕ) := s*178818-c*l+2*h*g
def coWidth (s c g h l n : ℕ) := width s c g h l+2*h-l-n

lemma balance (x y : Box) (s c g : ℕ) (h l n : ℤ) :
    let W := plain s c l + 2*h*g
    mass y (131071+h) W - mass (y-x) (131071+h) (W+2*h-l-n) -
      (h*surplus x y g+n*area (y-x)*R (y-x)) = gain x y s c g h l := by
  simp only [mass,surplus,per,gain]
  ring

lemma width_le {x y : Box} {s c g h l n : ℕ}
    (hw : fitsWidth x y s c g h l) (hv : n ≤ 2*h*dep x)
    (hs : c*l < s*178818) :
    (131071+h)*(y-x).d + l+n ≤ width s c g h l := by
  have hk : ((131071 : ℤ)+h)*(y-x).d + l+n ≤ plain s c l+2*h*g := by
    unfold fitsWidth at hw
    have hb : (n : ℤ) ≤ 2*h*(dep x : ℤ) := by exact_mod_cast hv
    linarith only [hw,hb]
  unfold plain at hk
  apply Int.ofNat_le.mp
  rw [width,Nat.cast_add (_ - _),Nat.cast_sub hs.le]
  push_cast
  exact hk

lemma budget_ok {x y : Box} {s c g h l : ℕ} (D : PoleData h) (P : Source2) (w : I → L)
    (hxy : x ≤ y) (hg : dep y ≤ g) (hs : c*l < s*178818)
    (hw : fitsWidth x y s c g h l)
    (hgain : (∑ j, taxO x y s c (valO x P w j)) < gain x y s c g h l) :
    let n := ∑ u ∈ holes D, valP x P D u
    (131071+h)*(y-x).d ≤ coWidth s c g h l n ∧
    mass (y-x) (131071+h) (coWidth s c g h l n) + totalTax x y D s c g (valO x P w) (valP x P D) <
      mass y (131071+h) (width s c g h l) := by
  intro n
  have hv : n ≤ 2*h*dep x := by
    calc
      _ ≤ ∑ u ∈ holes D, mult D u*dep x := sum_le_sum fun _ hu => valP_cap _ _ hu
      _ = _ := by rw [←sum_mul,mult_total]
  have hu := width_le hw hv hs
  have he : (width s c g h l : ℤ) = plain s c l+2*h*g := by
    rw [width,Nat.cast_add,Nat.cast_sub hs.le,plain]
    push_cast;ring
  have hf : (coWidth s c g h l n : ℤ) = (width s c g h l : ℤ)+2*h-l-n := by
    rw [coWidth,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast;ring
  constructor
  · rw [coWidth];omega
  rw [hf,he,totalTax]
  have ht := poles_total hxy hg D P
  have hi := balance x y s c g h l n
  dsimp only at hi
  dsimp only [n] at hi ⊢
  linarith only [hgain,hi,ht]

lemma hit_order {s c l : ℕ} {v : I → ℕ} {S : Finset I}
    (hS : 178818 ≤ S.card) (hv : ∑ i ∈ S, v i ≤ l) :
    s*178818-c*l ≤ ∑ i ∈ S, (s-c*v i) := by
  apply Nat.sub_le_iff_le_add.mpr
  calc
    _ ≤ s*S.card := Nat.mul_le_mul_left _ hS
    _ = ∑ _i ∈ S, s := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ S, (s-c*v i+c*v i) := sum_le_sum fun i _ => by omega
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _



structure Usable (x y : Box) (s c g h l : ℕ) (v : I → ℕ) : Prop where
  box_le : x ≤ y
  enough : dep y ≤ g
  positive : c*l < s*178818
  fits : fitsWidth x y s c g h l
  profitable : (∑ j, taxO x y s c (v j)) < gain x y s c g h l

structure Mark {h : ℕ} (D : PoleData h) (w : I → L) (z : K) (S : Polynomial K)
    (A : Finset I) : Prop where
  residues : MarkResidues D z S
  degree : (liftPoly S).natDegree ≤ 131071+h
  size : 178818 ≤ A.card
  hit : ∀ j ∈ A, (liftPoly S).eval (nodeL j) = w j

theorem contact_partner {h s c g l : ℕ} {D : PoleData h} (hd : separated D)
    {x y : Box} {P : Source2} (hp : Prim P) (hx : box (toBase P) = x) (w : I → L)
    (hu : Usable x y s c g h l (valO x P w))
    (hl : l + (∑ u ∈ holes D, valP x P D u) ≤ ht (131071+h) P + 2*h) :
    ∃ Q ∈ Rect y, ¬ toBase P ∣ toBase Q ∧
      ∀ z S A, Mark D w z S A → evalAt2 P z S = 0 → ∑ j ∈ A, valO x P w j ≤ l → evalAt2 Q z S = 0 := by
  have hpx : P ∈ Rect x := rect_iff.mpr ⟨hp.1,hx.le⟩
  obtain ⟨U,hU,hOrd⟩ := ord_charges hu.box_le hp hpx w s c
  obtain ⟨V,hV,hPol⟩ := pole_charges hu.box_le hp hpx D hu.enough
  obtain ⟨hle,hprice⟩ := budget_ok D P w hu.box_le hu.enough hu.positive hu.fits hu.profitable
  have hw : width s c g h l ≤ coWidth s c g h l (∑ u ∈ holes D, valP x P D u) + ht (131071+h) P := by
    unfold coWidth;omega
  obtain ⟨Q,hQ,⟨hq,hq'⟩,hne⟩ := partner hp hx (by omega) hw hle (hU.inter hV) hprice
  refine ⟨Q,weighted_rect hQ,hne,?_⟩
  intro z S A hm hz hv
  by_contra hn
  have hpos : 0 < width s c g h l := by
    have := hu.positive
    unfold width;omega
  have hdeg := evalAt2_natDegree_lt_of_triWeighted (by omega) hpos hQ z S hm.degree
  have ht := total_order hd hn A (v := fun j => s-c*valO x P w j) (r := fun u => mult D u*g)
    (fun j hj => hOrd Q hq j z S (hm.hit _ hj) hz)
    (fun u h => hPol Q hq' u h z S hm.residues hz)
  rw [←sum_mul,mult_total] at ht
  have hc := hit_order (s := s) (c := c) hm.size hv
  rw [width] at hdeg
  omega


end
end Koala7034
