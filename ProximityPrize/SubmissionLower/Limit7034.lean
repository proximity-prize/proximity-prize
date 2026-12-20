import ProximityPrize.SubmissionLower.AtRoot7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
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


open Koala7000.Anchor25Q (clearedInvJet clearedInvJet_comp_forward2Gen)

lemma pre_rt (α : L) : pre (rt α) = MvPolynomial.C (line α) := by
  simp [pre,rt,lin,line,twoSeed]

lemma prim_not_dvd {P : Source2} (hp : Prim P) (α : L) : ¬rt α ∣ P := by
  intro hd
  apply hp.2.2 _ (Polynomial.irreducible_X_sub_C α)
  rw [monoX,toPoly4_ofPoly4]
  simpa only [pre_rt,line] using _root_.map_dvd pre hd

lemma lin_field (α : L) :
    (lin α).map (algebraMap SeedPoly SeedField) =
      Polynomial.X - Polynomial.C (algebraMap L SeedField α) := by
  rw [lin,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  exact congrArg (fun c : SeedField => Polynomial.X - Polynomial.C c)
    (IsScalarTower.algebraMap_apply L SeedPoly SeedField α).symm

def extendS : Source2 →+* RawSource2 :=
  MvPolynomial.map (Polynomial.mapRingHom (algebraMap SeedPoly SeedField))

lemma reflect_root {α : L} {Q : Source2} (hd : extendS (rt α) ∣ extendS Q) :
    rt α ∣ Q := by
  apply (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mpr
  intro m
  rw [rt,extendS,MvPolynomial.map_C] at hd
  have hm := (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp hd m
  rw [MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,lin_field,
    Polynomial.dvd_iff_isRoot,Polynomial.IsRoot] at hm
  rw [lin,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot]
  apply IsFractionRing.injective SeedPoly SeedField
  rw [map_zero (algebraMap SeedPoly SeedField),← hm,Polynomial.eval_map,
    show (algebraMap L SeedField) α = (algebraMap SeedPoly SeedField) (MvPolynomial.C α) from
      (IsScalarTower.algebraMap_apply L SeedPoly SeedField α).symm,
    Polynomial.eval₂_at_apply]

lemma extend_shear {Q : Source2} {x : Box} (hq : Q ∈ Rect x) (α : L) (e : ℕ) :
    extendS (shear α e Q) = forward2Gen (line α ^ e) 0 Q := by
  rw [rebuild x hq,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [shear,map_mul,map_pow,tw_y,tw_z,tw_C,map_add,map_zero,add_zero]
  simp only [extendS,yr,zr,MvPolynomial.map_C,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
    ← Polynomial.derivative_map,Polynomial.map_pow,lin_field]
  simp [forward2Gen,line]



lemma root_limit {Q : Source2} {x : Box} (hq : Q ∈ Rect x) (α : L) (e : ℕ)
    (hv : rt α ^ (e*x.d+x.r+1) ∣ shear α e Q) :
    rt α ∣ Q := by
  let t : Polynomial SeedField := Polynomial.X - Polynomial.C (algebraMap L SeedField α)
  let F := forward2Gen (line α ^ e) (0 : Polynomial SeedField) Q
  let n := e*x.d+x.r
  have hbd : ∀ m ∈ Q.support, grade2 m ≤ x.d ∧ jetOrder2 m ≤ x.r := by
    intro m hm
    obtain ⟨h0,h1,h2⟩ := supp_rect hq hm
    simp [grade2,jetOrder2,h0,h1,h2]
  have hid : clearedInvJet (algebraMap L SeedField α) e x.d x.r 0 F =
      MvPolynomial.C (t ^ n) * extendS Q :=
    clearedInvJet_comp_forward2Gen α e x.d x.r 0 Q hbd
  have ht : extendS (rt α) = MvPolynomial.C t := by
    rw [extendS,rt,MvPolynomial.map_C,Polynomial.coe_mapRingHom,lin_field]
  have hf : MvPolynomial.C (t ^ (n+1)) ∣ F := by
    rw [map_pow,←ht,show F = _ from (extend_shear hq α e).symm,← map_pow]
    exact _root_.map_dvd extendS hv
  have hdiv : MvPolynomial.C (t ^ (n+1)) ∣ MvPolynomial.C (t^n) * extendS Q := by
    rw [←hid]
    unfold clearedInvJet
    refine Finset.dvd_sum fun m _ => ?_
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (_root_.map_dvd MvPolynomial.C
      ((MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp hf m)) _
  rw [pow_succ,map_mul] at hdiv
  apply reflect_root
  rw [ht]
  exact (mul_dvd_mul_iff_left (MvPolynomial.C_ne_zero.mpr
    (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)))).mp hdiv

def order (x : Box) (α : L) (e : ℕ) (Q : Source2) : ℕ :=
  Nat.findGreatest (fun n => rt α ^ n ∣ shear α e Q) (e*x.d+x.r)

lemma order_le (x : Box) (α : L) (e : ℕ) (Q : Source2) :
    order x α e Q ≤ e*x.d+x.r := Nat.findGreatest_le _

lemma order_dvd (x : Box) (α : L) (e : ℕ) (Q : Source2) :
    rt α ^ order x α e Q ∣ shear α e Q := by
  unfold order
  exact Nat.findGreatest_spec (P := fun n => rt α ^ n ∣ shear α e Q) (Nat.zero_le _) (by rw [pow_zero];exact one_dvd _)

lemma order_strict {x : Box} {α : L} {e : ℕ} {Q : Source2}
    (hq : Q ∈ Rect x) (ht : ¬ rt α ∣ Q) :
    ¬rt α ^ (order x α e Q + 1) ∣ shear α e Q := by
  intro hd
  by_cases h : order x α e Q + 1 ≤ e*x.d+x.r
  · have hle : order x α e Q + 1 ≤ order x α e Q := Nat.le_findGreatest h hd
    omega
  exact ht (root_limit hq α e ((pow_dvd_pow _ (by omega)).trans hd))

lemma encode_primitive {x : Box} {α : L} {l b : PA} {P : Source2} (hp : Prim P)
    (hx : P ∈ Rect x) (hl : ¬ lin α ∣ l) : ¬ rt α ∣ encode x l b P := by
  intro h
  have hd := _root_.map_dvd (tw l b) h
  rw [rt,tw_C,tw_encode l b hx] at hd
  rcases (rt_prime α).dvd_or_dvd hd with h1 | h1
  · apply hl
    have hm := (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp
      ((rt_prime α).dvd_of_dvd_pow h1) 0
    simpa using hm
  · exact prim_not_dvd hp α h1


end
end Koala7034
