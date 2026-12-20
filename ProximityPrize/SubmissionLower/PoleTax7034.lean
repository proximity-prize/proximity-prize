import ProximityPrize.SubmissionLower.Contacts7034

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


def rim (x : Box) (i : Fin 2) : ℤ := if i = 0 then x.b+1 else x.a+1
def edge (x : Box) : ℤ := ((x.a : ℤ)+x.b+2)*dep x
def per (x : Box) (g : ℤ) := g*R x-Dsum x

lemma rim_pos (x : Box) (i : Fin 2) : 0 ≤ rim x i := by
  unfold rim;split <;> positivity

lemma width_area (x : Box) (i : Fin 2) :
    (area (widen x (seedI i)) : ℤ) = area x + rim x i * dep x := by
  fin_cases i <;> simp [area,widen,sw,axis,seedI,rim,dep] <;> ring

lemma widen_sub {x y : Box} (hxy : x ≤ y) (w : Idx2) :
    widen y w - widen x w = widen (y-x) w := by
  rw [Box.le_iff] at hxy
  have hd : (y.d-x.d)+(y.r-x.r) = y.d+y.r-(x.d+x.r) := by omega
  have he (i : Fin 2) : (x.d+x.r)*w i ≤ (y.d+y.r)*w i :=
    Nat.mul_le_mul_right _ (Nat.add_le_add hxy.1 hxy.2.1)
  simp only [Box.sub_eq,widen,sw,axis,Box.add_eq,Box.smul_eq,mul_zero,add_zero,hd,Nat.sub_mul]
  have := he 0
  have := he 1
  congr 1 <;> omega

lemma dep_sub {x y : Box} (hxy : x ≤ y) : dep (y-x) + dep x = dep y := by
  simp only [Box.le_iff,Box.sub_eq,dep] at hxy ⊢;omega

lemma sum_degree_bound (x : Box) : Dsum x ≤ x.d * R x := by
  rw [Dsum,←sum_deg_triSupportFinset,R,←card_triSupportFinset]
  simpa [Nat.mul_comm] using
    (sum_le_sum (s := triSupportFinset x.d x.r x.r 0) (f := fun m => m 0 + m 1 + m 2)
      (g := fun _ => x.d) fun m hm => (mem_triSupportFinset.mp hm).1)

lemma bill_int (x : Box) (e n : ℕ) (hn : e*x.d+x.r ≤ n) :
    (bill x e n : ℤ) = (area x : ℤ)*((n : ℤ)*R x - e*Dsum x) := by
  have ht : e*Dsum x ≤ n*R x := by
    apply (Nat.mul_le_mul_left _ (sum_degree_bound x)).trans
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold R Dsum at ht ⊢
  rw [bill_polar x e n hn,polarRank,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_mul]

lemma bill_width (x : Box) (i : Fin 2) (e n : ℕ) (hn : e*x.d+x.r ≤ n) :
    (bill (widen x (seedI i)) e n : ℤ) =
    ((area x : ℤ)+rim x i*dep x)*((n : ℤ)*R x - e*Dsum x) := by
  rw [bill_int _ _ _ (by simpa only [widen_d,widen_r] using hn),width_area]
  simp only [R,Dsum,widen_d,widen_r]

def residuePrice (x y : Box) (g : ℕ) (i : Fin 2) : ℤ :=
  let z := y-x
  ((area y : ℤ)+rim y i*dep y)*per y g - (area z : ℤ)*per z g -
    rim z i*dep z*per z ((g : ℤ)-dep x)

lemma polar_bound {x y : Box} (hxy : x ≤ y) {g e v : ℕ}
    (hg : dep y ≤ g) (he : 1 ≤ e) (hv : v ≤ e*dep x) (i : Fin 2) :
    pay (widen x (seedI i)) (widen y (seedI i)) e (e*g) v ≤
      (e : ℤ)*residuePrice x y g i + v*(area (y-x) : ℤ)*R (y-x) := by
  have hm (b : Box) : e*b.d+b.r ≤ e*dep b := by
    rw [dep,mul_add];exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ he) _
  have h0 := (hm y).trans (Nat.mul_le_mul_left _ hg)
  have h1 : e*dep (y-x) + e*dep x ≤ e*g := by
    rw [←mul_add,dep_sub hxy];exact Nat.mul_le_mul_left _ hg
  have h2 : e*(y-x).d+(y-x).r ≤ e*g-v := by have := hm (y-x);omega
  rw [pay,widen_sub hxy,bill_width _ _ _ _ h0,bill_width _ _ _ _ h2,
    Nat.cast_sub (by omega),Nat.cast_mul]
  have hc : (0 : ℤ) ≤ (e : ℤ)*dep x - v := sub_nonneg.mpr (by exact_mod_cast hv)
  have hw := mul_nonneg (mul_nonneg (mul_nonneg (rim_pos (y-x) i) (Int.natCast_nonneg (dep (y-x))))
    (Int.natCast_nonneg (R (y-x)))) hc
  dsimp only [residuePrice,per]
  linarith only [hw]

def surplus (x y : Box) (g : ℕ) : ℤ :=
  2 * ((area y : ℤ)*per y g - (area (y-x) : ℤ)*per (y-x) g) +
  edge y * per y g - edge (y-x)*per (y-x) ((g : ℤ)-dep x)

lemma residue_sum (x y : Box) (g : ℕ) :
    residuePrice x y g 0 + residuePrice x y g 1 = surplus x y g := by
  simp [residuePrice,rim,surplus,edge];ring

lemma poles_total {h : ℕ} {x y : Box} (hxy : x ≤ y) {g : ℕ}
    (hg : dep y ≤ g) (D : PoleData h) (P : Source2) :
    (∑ u ∈ holes D, taxP x y D g (valP x P D) u) ≤
      (h : ℤ)*surplus x y g + (∑ u ∈ holes D, valP x P D u : ℕ)*(area (y-x) : ℤ)*R (y-x) := by
  calc
    _ ≤ ∑ u ∈ holes D, ((mult D u : ℤ)*residuePrice x y g u.1 +
          (valP x P D u : ℤ)*area (y-x)*R (y-x)) :=
        sum_le_sum fun u hu => polar_bound hxy hg (mult_pos hu) (valP_cap _ _ hu) u.1
    _ = _ := by rw [sum_add_distrib,mult_fn D (residuePrice x y g),residue_sum,←sum_mul,←sum_mul,Nat.cast_sum]


end
end Koala7034
