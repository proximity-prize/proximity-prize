import ProximityPrize.SubmissionLower.MiddleRates6990
import ProximityPrize.SubmissionLower.NativeAffineShave6978

/- Absolute mark costs for the second-window packet. Adapted from
   gunjoh001's Apache-2.0 Affine81 and WideShrink, submission
   8991a39f-a753-47cb-aeb3-6ecbe7f1583e. The five affine exclusions
   are recorded in the campaign math_7_common receipt. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.MiddleOverhead6990
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (Seeds Jet Equation atX jetAt graphEval)
open K1_14_1 (CRTLift PoleData)
open K1_14_3 (SeedCover Surface)
open K1_14_2_2_2_1 (jetDegree seedDegree seedDegree_le jetDegree_C)
open Lower6960.Far6978RescueGeometry (Model Family word label_injective)
open Lower6960.HelperSource (cutoffCount)
open Research6966
open Research6969.PhysicalWindow (Cover covered)
open Gate6990 (Check90 cover90 request90)
open WideData (Ext)
open WideRows6990 (Rows Initial shape movingShape fixedPrice fixed_count6990)
open scoped Classical

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt}

def contentMarks (ini : Initial R) : Finset K :=
  R.marks.filter (fun z => graphEval (M.label z) ini.content = 0)

def seedMarks (ini : Initial R) : Finset K :=
  R.marks.filter (fun z => ini.seed.Covers (M.label z))

def ordinateMarks (ini : Initial R) : Finset K :=
  R.marks.filter (fun z => atX (F.scalar z) ∈ ini.ordinates)

theorem content_count (ini : Initial R) : (contentMarks ini).card ≤ 4419085144116 := by
  let C : SeedCover := ⟨ini.content,ini.content_ne,∅⟩
  have bound := K1_14_3.seed_count (T := contentMarks ini) (label_injective M).injOn C
    (ini.content_cap.trans_lt (by decide)) (fun _ hz => Or.inl (mem_filter.mp hz).2)
  exact (by simpa only [C,card_empty,Nat.add_zero] using bound :
    (contentMarks ini).card ≤ (p+1)*ini.content.totalDegree).trans
      (Nat.mul_le_mul_left _ ini.content_cap)

theorem seed_count (ini : Initial R) : (seedMarks ini).card ≤ 2647247210067688 := by
  have bound := K1_14_3.seed_count (T := seedMarks ini) (label_injective M).injOn ini.seed
    (ini.seed_cap.trans_lt (by decide +kernel)) (fun _ h => (mem_filter.mp h).2)
  exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ini.seed_cap) ini.seed_points)

theorem ordinate_count (ini : Initial R) : (ordinateMarks ini).card ≤ 20926 := by
  apply (card_le_card_of_injOn (fun z => atX (F.scalar z)) (fun _ hz => (mem_filter.mp hz).2) ?_).trans
    ini.ordinate_cap
  intro z hz w hw eq
  exact R.family.distinct (mem_filter.mp hz).1 (mem_filter.mp hw).1 (K1_14_3.scalar_atX_injective eq)

private theorem guard_free (i : Ext) : P1_7_4.ODEGuard (shape i).B (shape i).J := by
  rcases i with i | i <;> fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩

private theorem guard_moving (i : Fin 25) :
    P1_7_4.ODEGuard (movingShape (.inl i)).B (movingShape (.inl i)).J := by
  fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩

private def fixedMovingIndices : Finset (Fin 25) :=
  {0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 15, 19, 20, 22, 23}

private def fixedRepresentative : Fin 25 → Fin 25 :=
  ![0,1,2,3,2,2,6,7,8,9,10,8,12,12,12,15,12,12,12,19,20,20,22,23,23]

private theorem fixedRepresentative_mem (i : Fin 25) :
    fixedRepresentative i ∈ fixedMovingIndices := by
  fin_cases i <;> decide

private theorem fixedRepresentative_eq (R : Rows F Crt) (i : Fin 25) :
    (R.fixedMoving i).equation = (R.fixedMoving (fixedRepresentative i)).equation := by
  fin_cases i <;> rfl

private def slim (R : Rows F Crt) : Finset K :=
  (univ : Finset Ext).biUnion (fun i => R.fixedMarksOf (R.fixedFree i).equation) ∪
  fixedMovingIndices.biUnion (fun i => R.fixedMarksOf (R.fixedMoving i).equation)

theorem fixed_count (R : Rows F Crt) (hi : M.overhead.toNat ≤ 2619) :
    R.fixedMarks.card ≤ 137813967707258 := by
  have sub : R.fixedMarks ⊆ slim R := by
    intro z mem
    rcases mem_union.mp mem with free | mov
    · exact mem_union_left _ free
    · obtain ⟨i,_,hz⟩ := mem_biUnion.mp mov
      apply mem_union_right _
      refine mem_biUnion.mpr ⟨fixedRepresentative i, fixedRepresentative_mem i, ?_⟩
      rw [← fixedRepresentative_eq R i]
      exact hz
  have free (i : Ext) : (R.fixedMarksOf (R.fixedFree i).equation).card ≤
      fixedPrice (shape i).B (shape i).J :=
    fixed_count6990 R.family hi (guard_free i) _ (R.fixedFree i).equation_caps
      (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have move (i : Fin 25) : (R.fixedMarksOf (R.fixedMoving i).equation).card ≤
      fixedPrice (movingShape (.inl i)).B (movingShape (.inl i)).J :=
    fixed_count6990 R.family hi (guard_moving i) _ (R.fixedMoving i).equation_caps
      (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have a := card_biUnion_le.trans (sum_le_sum (fun i (_ : i ∈ (univ : Finset Ext)) => free i))
  have b := card_biUnion_le.trans
    (sum_le_sum (fun i (_ : i ∈ fixedMovingIndices) => move i))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add a b).trans (by decide +kernel)))

def affineCap : Fin 5 → ℕ := ![72,72,72,74,70]
private def lower : Fin 5 → ℕ := ![1738,1849,2404,5015,13891]
private def upper : Fin 5 → ℕ := ![18996,21247,26256,59257,81298]
private def ends : Fin 5 → List ℕ :=
  ![[2390,2391,2392,2393,2396,2408,2450,2570,2619],[2390,2391,2392,2393,2396,2408,2450,2570,2619],[2390,2391,2392,2393,2396,2408,2450,2570,2619],[2390,2391,2392,2393,2396,2408,2450,2570,2619],[2390,2391,2392,2393,2396,2408,2450,2570,2619]]
private abbrev bank := WideHelper6990.bank
private abbrev reserve := WideHelper6990.reserve
private abbrev request (k : Fin 5) := request90 (bank k) (reserve k) 1 1 (affineCap k+1)

private theorem affine_cert (k : Fin 5) :
    Cover (Check90 (request k) (lower k) (upper k)) 2619 2390 (ends k) := by
  fin_cases k <;> apply cover90 <;> decide +kernel

private theorem affine_axes (k : Fin 5) :
    lower k ≤ upper k ∧ upper k ≤ (bank k).shape.U ∧
      upper k ≤ Oct86.side (bank k).shape.U := by
  fin_cases k <;> decide +kernel

theorem affine_cap (R : Rows F Crt) (k : Fin 5) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (linear : jetDegree (R.exception k) = 1) :
    seedDegree (R.exception k) ≤ affineCap k := by
  let G := R.exception k
  change jetDegree G = 1 at linear
  rcases (R.slot k).kind with unit | common
  · change G = 1 at unit
    have one : jetDegree G = 0 := by
      rw [unit]
      simpa only [Polynomial.C_1,Polynomial.natDegree_one] using jetDegree_C (1 : Equation)
    exact False.elim (by omega)
  rcases common with ⟨irr,slope,uses,div⟩
  have linearSlope : G.natDegree = 1 :=
    (WideHelper6990.common_caps k Crt (word M) lo hi irr uses slope div).1
  have small : (bank k).shape.U < p := by fin_cases k <;> decide
  have narrow : (bank k).shape.J < 131071 - 2619 := by fin_cases k <;> decide
  have fit := WideHelper6990.legal_width k lo hi
  have nz : 0 < cutoffCount (bank k).shape 179526 M.overhead.toNat (reserve k) :=
    (Nat.zero_le _).trans_lt fit
  obtain ⟨l,h,lh,hh,rh,cell⟩ := covered (affine_cert k) lo hi
  have axes := affine_axes k
  have margin := Gate6990.positive (request k) (lower k) (upper k) (by omega) lh hh
    (narrow.trans_le (Nat.sub_le_sub_left rh _)) (show 0 < 1 by decide) cell
  let model : HelperPhysicalModel.Model Crt G :=
    Classical.choice (HelperPhysicalModel.exists_model Crt irr slope)
  have w := HelperWeightCap.weight_lower model irr.ne_zero (131071-M.overhead.toNat) (by omega)
  rw [linear,linearSlope,mul_one] at w
  have weight : 128451 ≤
      RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) model.raw := by
    omega
  by_contra! big
  have good := WideHelper6990.bank_ok k
  apply Gate6990.contradiction (request k) _ _ axes.1 axes.2.1 (by omega) (by omega) Crt (word M)
    model irr.ne_zero big (show 1 ≤ jetDegree G from linear.ge) slope weight good.moment.2 nz fit.le
    good.nodes.le good.moment.1 margin
  intro ax W hW
  exact RectangularHelperShift.common_power (by omega) hW Crt (word M) (bank k).shape
    (Oct86.byAxis ax (lower k) (upper k)) irr slope uses small
    (fun P mem => div P (Oct86.sub_axis Crt (word M) ax axes.1 axes.2.2 mem))

def affineFee (k : Fin 5) : ℕ :=
  Koala6978.NativeAffineShave.tightAffineFee 179526 133690 (affineCap k)

theorem affine_total : (∑ k : Fin 5, affineFee k) = 12658765108047689 := by decide +kernel

theorem affine_count (k : Fin 5) (R : Rows F Crt) (lo : 2390 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 2619) (linear : jetDegree (R.exception k) = 1) :
    (Γ.filter (fun z => jetAt (R.exception k) (M.label z) (F.scalar z) = 0)).card ≤ affineFee k := by
  rcases R.common_caps k lo hi with unit | ⟨irr,_,slope,_,_,_⟩
  · simp [unit,jetAt]
  let G := R.exception k
  let T := Γ.filter (fun z => jetAt G (M.label z) (F.scalar z) = 0)
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  obtain ⟨graph,N,gp,eq,deg⟩ := Research6969.HelperGraph.of_prime irr.prime slope
  let ev (z : K) := eval₂RingHom (eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z)))
    (atX (F.scalar z).derivative)
  let q (z : K) : Surface := ⟨RingHom.ker (ev z),RingHom.ker_isPrime _⟩
  have own : NativeAffineRows.Owned F T (T.image q) N := by
    intro z hz
    refine ⟨q z,mem_image.mpr ⟨z,hz,rfl⟩,?_,fun _ h => h⟩
    rw [eq]
    exact (mem_filter.mp hz).2
  have cap j i : (N.poly.coeff j).coeff i ∈ MvPolynomial.restrictWeightAtMost (fun _ => 1) (affineCap k) := by
    rw [eq]
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro m hm
    rw [← Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hm).trans
      ((seedDegree_le G (affineCap k)).mp (affine_cap R k lo hi linear) j i)
  exact Koala6978.NativeAffineShave.price_floor_tight F (filter_subset _ _) N gp
    (deg.trans linear) (affineCap k) cap (by fin_cases k <;> decide) 133690
    (by omega) (by decide) (by decide) (by decide) own

#print axioms content_count
#print axioms seed_count
#print axioms fixed_count
#print axioms affine_cap
#print axioms affine_count

end
end Koala6978.Band78A1.MiddleOverhead6990
