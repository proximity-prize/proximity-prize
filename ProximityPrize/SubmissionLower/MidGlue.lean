import ProximityPrize.SubmissionLower.Seal10Price
import ProximityPrize.SubmissionLower.Seal10Rows
import ProximityPrize.SubmissionLower.Seal10Control
import ProximityPrize.SubmissionLower.Port79_01
import ProximityPrize.SubmissionLower.Link80Marked
import ProximityPrize.SubmissionLower.Port80_31
import ProximityPrize.SubmissionLower.Port80_32
import ProximityPrize.SubmissionLower.Port80_34

/-! Middle window for 179526 agreements and heights 2600 through 3017.
Below degree 36 the ledger retains the actual projected degree. At degree
36 and above, the exterior allowance depends on the owning graph. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Join04
noncomputable section
open Polynomial Finset
open K1 (I K p)
open K1_14 (Equation Jet Shape FX L jetAt graphEval atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open K1_14_3 (SeedField Surface Parent ProjectedProduct)
open Research6966 Research6969
open Koala6978.NativeAffineShave (tightAffineFee price_floor_tight)
open scoped Polynomial Classical BigOperators Differential

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34163 u del}
  {Γ T:Finset K} {G:Jet}

section Tariff
open K1_14 (liftPoly Seeds)
open Near6969FactorPrice (rate rate_mono)
/-- Cost of a separable primitive ordinate, including the bad determinant fibres. -/
def mark (e v:ℕ):ℕ:=
  if e = 0 then 0 else
    (rate (max 3 e) + (2*e-1)) * ((p+1)*v) + (max 3 e-1)*e

def Roots (F:P1.FamilyAt 179526 M Γ) (T:Finset K) (f:Equation):Prop:=
  ∀ x ∈ T,(f.map (graphEval (M.label x))).eval (atX (F.scalar x)) = 0

/-- Pass from the actual degree in the joint tariff to the degree allotted
to this factor. Only positive degrees incur the determinant charge. -/
theorem mark_dominates {d e v:ℕ} (h:d ≤ e) :
    JointMarked.price d v ≤ mark e v:=by
  by_cases zero:d = 0
  · rw [JointMarked.price,if_pos zero]
    exact Nat.zero_le _
  have positive:e ≠ 0:=by omega
  have levels:max 3 d ≤ max 3 e:=max_le_max le_rfl h
  have rates:rate (max 3 d) ≤ rate (max 3 e):=rate_mono levels
  have first:rate (max 3 d) + 2*d - 1 ≤ rate (max 3 e) + (2*e-1):=by omega
  have second:p*v ≤ (p+1)*v:=Nat.mul_le_mul_right v (Nat.le_succ p)
  rw [JointMarked.price,if_neg zero,mark,if_neg positive]
  exact Nat.add_le_add (Nat.mul_le_mul first second)
    (Nat.mul_le_mul (Nat.sub_le_sub_right levels 1) h)

/-- Separability is required of the projection over the generic seed field.
The determinant lemma pays for every point at which it can be lost. -/
theorem roots_price (F:P1.FamilyAt 179526 M Γ) (sub:T ⊆ Γ)
    (hi:M.overhead.toNat ≤ 3017) {f:Equation} {e v:ℕ}
    (prim:f.IsPrimitive) (sep: (f.map (algebraMap Seeds SeedField)).Separable)
    (deg:f.natDegree ≤ e) (legal:e < 64) (width:K1_14_4.seedDegree f ≤ v)
    (small: (2*e-1)*v < p) (roots:Roots F T f):T.card ≤ mark e v:=by
  have bound: (2*f.natDegree-1)*v < p:=
    (Nat.mul_le_mul_right v (show 2*f.natDegree-1 ≤ 2*e-1 by omega)).trans_lt small
  exact (JointMarked.owned_count80 F sub hi f prim sep (deg.trans_lt legal)
    width bound roots).trans (mark_dominates deg)

theorem roots_of_incident (F:P1.FamilyAt 179526 M Γ) {S:Finset Surface}
    {f:Equation} (proj:JointProjection.Product S f)
    (hits: ∀ x ∈ T,∃ q ∈ S,Part34.Incident F q x):Roots F T f:=by
  intro x hx
  obtain ⟨q,hq,h⟩:=hits x hx
  rw [eval_map]
  simpa only [jetAt,eval₂_C,coe_eval₂RingHom] using h _ (proj.vanishes hq)

/-- Up to grade 35 the cost per degree never exceeds the grade 35 cost
per degree, even with the artificial floor of three for lines. -/
private theorem linear_price {e v V:ℕ} (grade:e ≤ 35) (width:v ≤ V) :
    35 * mark e v ≤ e * mark 35 V:=by
  by_cases h:e = 0
  · simp [h,mark]
  have ratio:35 * (rate (max 3 e) + (2*e-1)) ≤ e * (rate (max 3 35) + (2*35-1)):=
    (by decide +kernel: ∀ i:Fin 36,i.val ≠ 0 →
      35 * (rate (max 3 i.val) + (2*i.val-1)) ≤
        i.val * (rate (max 3 35) + (2*35-1))) ⟨e,by omega⟩ h
  simp only [mark,ite_eq_right h,ite_eq_right (by decide: (35:ℕ) ≠ 0)]
  rw [mul_add,mul_add e,← mul_assoc 35,← mul_assoc e]
  apply Nat.add_le_add (Nat.mul_le_mul ratio (Nat.mul_le_mul_left _ width))
  calc
    _ ≤ 35 * ((max 3 35 - 1)*e):=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (max_le_max le_rfl grade) _))
    _ = _:=by ac_rfl

end Tariff

section Grid
open Lower6960.HelperSource (cutoffCount WidthGuard)
open K1_14 (triangle)
open Part29 (middle withSeeds Surplus avoidLoss layerLoss fullVolume)

def Supply (a x U r:ℕ):Prop:=
  ∀ h:ℕ,2600 ≤ h → h ≤ 3017 →
    let t:=withSeeds middle U
    WidthGuard t 179526 h r ∧
      Surplus t h (cutoffCount t.shape 179526 h r) a 1 x

set_option maxHeartbeats 18000000 in
private theorem s2a:Supply 2 49 25000 40:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*40; omega,
    Part29.certified (withSeeds middle 25000) 40 2 1 49 20625 [2623,2699,2937,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s2b:Supply 2 69 25000 69:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*69; omega,
    Part29.certified (withSeeds middle 25000) 69 2 1 69 20625 [2633,2740,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s3a:Supply 3 37 25000 25:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*25; omega,
    Part29.certified (withSeeds middle 25000) 25 3 1 37 20625 [2600,2603,2612,2640,2727,2998,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s3b:Supply 3 42 27000 34:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*34; omega,
    Part29.certified (withSeeds middle 27000) 34 3 1 42 22950 [2614,2661,2808,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s3c:Supply 3 51 27000 51:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*51; omega,
    Part29.certified (withSeeds middle 27000) 51 3 1 51 22275 [2606,2627,2693,2899,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s3d:Supply 3 63 28000 67:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*67; omega,
    Part29.certified (withSeeds middle 28000) 67 3 1 63 23100 [2618,2677,2862,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s3e:Supply 3 103 29000 103:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*103; omega,
    Part29.certified (withSeeds middle 29000) 103 3 1 103 23200 [2624,2702,2947,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s4a:Supply 4 31 32500 26:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*26; omega,
    Part29.certified (withSeeds middle 32500) 26 4 1 31 26812 [2600,2603,2612,2640,2727,2998,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s4b:Supply 4 35 29000 32:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*32; omega,
    Part29.certified (withSeeds middle 29000) 32 4 1 35 23925 [2600,2603,2612,2640,2727,2998,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s4c:Supply 4 41 24500 41:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*41; omega,
    Part29.certified (withSeeds middle 24500) 41 4 1 41 19600 [2600,2604,2616,2653,2768,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s4d:Supply 4 48 30000 53:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*53; omega,
    Part29.certified (withSeeds middle 30000) 53 4 1 48 24750 [2607,2632,2710,2953,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s4e:Supply 4 54 27000 60:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*60; omega,
    Part29.certified (withSeeds middle 27000) 60 4 1 54 22275 [2622,2694,2920,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s4f:Supply 4 59 28000 67:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*67; omega,
    Part29.certified (withSeeds middle 28000) 67 4 1 59 23100 [2618,2678,2866,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s4g:Supply 4 62 27000 70:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*70; omega,
    Part29.certified (withSeeds middle 27000) 70 4 1 62 22275 [2623,2698,2934,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s4h:Supply 4 64 27000 72:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*72; omega,
    Part29.certified (withSeeds middle 27000) 72 4 1 64 22275 [2626,2711,2978,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s4i:Supply 4 65 31000 75:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*75; omega,
    Part29.certified (withSeeds middle 31000) 75 4 1 65 25575 [2608,2636,2723,2995,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
set_option maxHeartbeats 18000000 in
private theorem s4j:Supply 4 105 30000 107:=by
  intro h lo hi
  exact ⟨by change 2921 * (131071-h) < 2103 * 179526 - 2*h*107; omega,
    Part29.certified (withSeeds middle 30000) 107 4 1 105 24000 [2621,2690,2907,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

variable {D:PoleData M.overhead.toNat}
  {R:Pade.Row SeedField} {S:Finset Surface} {H:Equation}

private theorem nativePrime (N:PadeNativeQuotient.Native R) (gp:R.primitive) :
    Prime N.poly:=by
  let _:=UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
  let _:=UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  letI:UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  exact (NativeWitnessBank.irreducible N gp).prime

/-- Input shared by all intervals. Crucially the projection belongs to
the very same parents that passed the subshape tests. -/
structure Owner (F:P1.FamilyAt 179526 M Γ) (T:Finset K) (Crt:CRTLift D)
    (S:Finset Surface) (N:PadeNativeQuotient.Native R) (H:Equation):Prop where
  low:2600 ≤ M.overhead.toNat
  high:M.overhead.toNat ≤ 3017
  sub:T ⊆ Γ
  gp:R.primitive
  geo: ∀ q ∈ S,Parent q
  pass: ∀ q ∈ S,TerminalBanks.Pass Crt (Part29.word M) 179526 middle.shape q
  wit:NativeWitnessBank.witnessed N S H
  many:36 - Part44.allowance R.graphDegree ≤ H.natDegree
  roots:Roots F T H
  law: ∀ x ∈ T,jetAt N.poly (M.label x) (F.scalar x) = 0

variable {F:P1.FamilyAt 179526 M Γ} {Crt:CRTLift D} {N:PadeNativeQuotient.Native R}

def gCap (a r:ℕ):= (2921 + (a-1)*644)/(r+1)
def vCap (y U r:ℕ):= (U + 644*y)/(r+1)

theorem Owner.bounds (t:Owner F T Crt S N H)
    {a x y U r:ℕ} (deg:R.graphDegree = a) (supply:Supply a x U r)
    (guards:0 < x ∧ U ≤ 352000 ∧ r+1 < p)
    (low:x ≤ seedDegree N.poly) (high:seedDegree N.poly ≤ y) :
    H.natDegree ≤ gCap a r ∧ K1_14_4.seedDegree H ≤ vCap y U r:=by
  obtain ⟨wide,margin⟩:=supply _ t.low t.high
  have hi:=t.high
  have pos:0 < M.overhead.toNat:=lt_of_lt_of_le (by decide:0 < 2600) t.low
  have small:U < p:=guards.2.1.trans_lt (by decide)
  obtain ⟨g,v⟩:=Part29.owner_caps Crt (Part29.word M) (withSeeds middle U)
    (Part29.withSeeds_ok Part29.middle_ok U) pos (by change 644 ≤ 2921; decide)
    (by change 644 < 131071-M.overhead.toNat; omega) wide small guards.2.2 guards.1
    margin N t.gp deg.ge low t.wit (E:=middle.shape) ⟨by change 0 < 2103; decide,le_rfl,le_rfl,guards.2.1⟩ t.geo t.pass
  rw [deg] at g
  constructor
  · apply (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr
    rw [mul_comm]
    exact g
  · apply (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr
    rw [mul_comm]
    exact v.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 644 high) U)

def eqPrice (a y g v:ℕ):ℕ:=
  (2*a-1)*((p+1)*y) + (g*y^2 + 2*v*(a-1)*y)*(2*262144*134088)^2/179526^2

private theorem Owner.equation (t:Owner F T Crt S N H)
    {a x U r:ℕ} (deg:R.graphDegree = a) (supply:Supply a x U r) (y:ℕ)
    (low:x ≤ seedDegree N.poly) (high:seedDegree N.poly ≤ y)
    (ok: (0 < x ∧ U ≤ 352000 ∧ r+1 < p) ∧ 2 ≤ a ∧ 0 < y ∧ (2*a-1)*y < p ∧
      eqPrice a y (gCap a r) (vCap y U r) ≤ 97864259893556838) :
    T.card ≤ 97864259893556838:=by
  have ⟨g,v⟩:=t.bounds deg supply ok.1 low high
  obtain ⟨_,ha,hy,small,cost⟩:=ok
  refine (Part37.projected_card_le F t.sub t.high ha hy small (nativePrime N t.gp)
    (NativeGraphMarks.slope_degree N t.gp) ((HelperWeightCap.native_degree N t.gp).trans deg)
    high t.law t.wit.1.primitive.ne_zero g ((K1_14_4.seedDegree_le_iff H _).mp v) ?_).trans cost
  intro x hx
  have he:=t.roots x hx
  rw [eval_map] at he
  exact he

private theorem Owner.marked (t:Owner F T Crt S N H)
    {a x U r:ℕ} (deg:R.graphDegree = a) (supply:Supply a x U r) (y:ℕ)
    (low:x ≤ seedDegree N.poly) (high:seedDegree N.poly ≤ y)
    (ok: (0 < x ∧ U ≤ 352000 ∧ r+1 < p) ∧ gCap a r < 64 ∧
      (2*gCap a r-1)*vCap y U r < p ∧
      mark (gCap a r) (vCap y U r) ≤ 97864259893556838) :
    T.card ≤ 97864259893556838:=by
  have ⟨g,v⟩:=t.bounds deg supply ok.1 low high
  exact (roots_price F t.sub t.high t.wit.1.primitive t.wit.1.separable g
    ok.2.1 v ok.2.2.1 t.roots).trans ok.2.2.2

private theorem Owner.small (t:Owner F T Crt S N H)
    {a:ℕ} (deg:R.graphDegree = a) (y:ℕ) (high:seedDegree N.poly ≤ y)
    (ok:2 ≤ a ∧ a ≤ 7 ∧ 1 ≤ y ∧ y ≤ 55 ∧
      Part37.o2Price a y ≤ 97864259893556838) :
    T.card ≤ 97864259893556838:=by
  obtain ⟨ha,hb,hy,hz,cost⟩:=ok
  exact (small_graph F t.sub t.low t.high ha hb hy hz (nativePrime N t.gp)
    (NativeGraphMarks.slope_degree N t.gp) ((HelperWeightCap.native_degree N t.gp).trans deg)
    high t.law).trans cost

private theorem Owner.affine (t:Owner F T Crt S N H) (deg:R.graphDegree = 1) :
    T.card ≤ 12705700012479301:=by
  have many:=t.many
  rw [deg] at many
  have bound:= (Part29.middle_tail_1 t.low t.high).exclude Part29.middle_ok
    (lt_of_lt_of_le (by decide:0 < 2600) t.low) N t.gp deg t.wit many t.geo t.pass
  exact (affine_graph F t.sub t.high (by decide:159 < p) (nativePrime N t.gp)
    (NativeGraphMarks.slope_degree N t.gp) ((HelperWeightCap.native_degree N t.gp).trans deg)
    (Nat.le_of_lt_succ bound) t.law).trans (by decide)

private theorem Owner.quadratic (t:Owner F T Crt S N H) (deg:R.graphDegree = 2) :
    T.card ≤ 97864259893556838:=by
  have many:=t.many
  rw [deg] at many
  have tail:= (Part29.middle_tail_2 t.low t.high).exclude Part29.middle_ok
    (lt_of_lt_of_le (by decide:0 < 2600) t.low) N t.gp deg t.wit many t.geo t.pass
  by_cases h:seedDegree N.poly ≤ 48
  · exact t.small deg 48 h (by decide)
  by_cases c0:seedDegree N.poly ≤ 68
  · exact t.equation deg s2a 68 (by omega) c0 (by decide)
  exact t.marked deg s2b 160 (by omega) (by omega) (by decide)

private theorem Owner.cubic (t:Owner F T Crt S N H) (deg:R.graphDegree = 3) :
    T.card ≤ 97864259893556838:=by
  have many:=t.many
  rw [deg] at many
  have tail:= (Part29.middle_tail_3 t.low t.high).exclude Part29.middle_ok
    (lt_of_lt_of_le (by decide:0 < 2600) t.low) N t.gp deg t.wit many t.geo t.pass
  by_cases h:seedDegree N.poly ≤ 36
  · exact t.small deg 36 h (by decide)
  by_cases c0:seedDegree N.poly ≤ 41
  · exact t.equation deg s3a 41 (by omega) c0 (by decide)
  by_cases c1:seedDegree N.poly ≤ 50
  · exact t.equation deg s3b 50 (by omega) c1 (by decide)
  by_cases c2:seedDegree N.poly ≤ 62
  · exact t.equation deg s3c 62 (by omega) c2 (by decide)
  by_cases c3:seedDegree N.poly ≤ 102
  · exact t.marked deg s3d 102 (by omega) c3 (by decide)
  exact t.marked deg s3e 175 (by omega) (by omega) (by decide)

private theorem Owner.quartic (t:Owner F T Crt S N H) (deg:R.graphDegree = 4) :
    T.card ≤ 97864259893556838:=by
  have many:=t.many
  rw [deg] at many
  have tail:= (Part29.middle_tail_4 t.low t.high).exclude Part29.middle_ok
    (lt_of_lt_of_le (by decide:0 < 2600) t.low) N t.gp deg t.wit many t.geo t.pass
  by_cases h:seedDegree N.poly ≤ 30
  · exact t.small deg 30 h (by decide)
  by_cases c0:seedDegree N.poly ≤ 34
  · exact t.equation deg s4a 34 (by omega) c0 (by decide)
  by_cases c1:seedDegree N.poly ≤ 40
  · exact t.equation deg s4b 40 (by omega) c1 (by decide)
  by_cases c2:seedDegree N.poly ≤ 47
  · exact t.equation deg s4c 47 (by omega) c2 (by decide)
  by_cases c3:seedDegree N.poly ≤ 53
  · exact t.equation deg s4d 53 (by omega) c3 (by decide)
  by_cases c4:seedDegree N.poly ≤ 58
  · exact t.equation deg s4e 58 (by omega) c4 (by decide)
  by_cases c5:seedDegree N.poly ≤ 61
  · exact t.equation deg s4f 61 (by omega) c5 (by decide)
  by_cases c6:seedDegree N.poly ≤ 63
  · exact t.equation deg s4g 63 (by omega) c6 (by decide)
  by_cases c7:seedDegree N.poly ≤ 64
  · exact t.equation deg s4h 64 (by omega) c7 (by decide)
  by_cases c8:seedDegree N.poly ≤ 104
  · exact t.marked deg s4i 104 (by omega) c8 (by decide)
  exact t.marked deg s4j 210 (by omega) (by omega) (by decide)

theorem Owner.nonlinear (t:Owner F T Crt S N H)
    (lo:2 ≤ R.graphDegree) (hi:R.graphDegree ≤ 4):T.card ≤ 97864259893556838:=by
  rcases (by omega:R.graphDegree = 2 ∨ R.graphDegree = 3 ∨ R.graphDegree = 4) with a|a|a
  · exact t.quadratic a
  · exact t.cubic a
  · exact t.quartic a

end Grid

section Projection

open NativeGraphExceptional (den rhs)
open JointProjection (Product)
variable {S:Finset Surface} {f H J:Equation} {R:Pade.Row SeedField}

/-- Convert the witnessed partition to Part34 without choosing another
projection, so its order-divisibility property is available for pricing. -/
private theorem partition_split (full:ProjectedProduct S f)
    (N:PadeNativeQuotient.Native R) (gp:R.primitive)
    (onP:NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H)
    (offP:Product (NearBook.outside N.poly S) J)
    (miss:J.natDegree ≤ Part44.allowance R.graphDegree)
    (grade:f.natDegree ≤ H.natDegree + J.natDegree) :
    Part34.Split S (den N) (rhs N) f H J (Part44.allowance R.graphDegree):=by
  have eq:Part34.graph (den N) (rhs N) = N.poly:=NativeProjectedWitness.graph_eq N gp
  have main:Product (NearBook.owning N.poly S) H:=Or.inl onP.1
  refine ⟨?_,?_,main.divides ?_,offP.divides ?_,Part34.divides full ?_,miss,grade⟩
  · unfold Part34.owners
    rw [eq]
    exact onP.1
  · unfold Part34.others
    rw [eq]
    exact offP
  · intro q hq
    exact full.vanishes q (mem_filter.mp hq).1
  · intro q hq
    exact full.vanishes q (mem_filter.mp hq).1
  · intro q hq
    rw [map_mul]
    by_cases h:N.poly ∈ q.asIdeal
    · exact q.asIdeal.mul_mem_right _ (main.vanishes (mem_filter.mpr ⟨hq,h⟩))
    · exact q.asIdeal.mul_mem_left _ (offP.vanishes (mem_filter.mpr ⟨hq,h⟩))

def graphFee (v:ℕ):=
  max (12705700012479301 + mark 9 v) (97864259893556838 + mark 6 v)

/-- The affine case allows nine exterior ordinates. The nonlinear
case allows at most six. -/
theorem large_projection (F:P1.FamilyAt 179526 M Γ)
    (lo:2600 ≤ M.overhead.toNat) (hi:M.overhead.toNat ≤ 3017)
    {D:PoleData M.overhead.toNat} (Crt:CRTLift D)
    (sub:T ⊆ Γ) (geo: ∀ q ∈ S,Parent q)
    (pass: ∀ q ∈ S,TerminalBanks.Pass Crt (Part29.word M) 179526 Part44.terminal q)
    (hits: ∀ x ∈ T,∃ q ∈ S,Part34.Incident F q x)
    (proj:Product S f) (large:36 ≤ f.natDegree)
    {v:ℕ} (width:K1_14_4.seedDegree f ≤ v) (small:17*v < p) :
    T.card ≤ graphFee v:=by
  have full:ProjectedProduct S f:=by
    rcases proj with pf | ⟨_,eq⟩
    · exact pf
    · rw [eq,natDegree_one] at large
      omega
  obtain ⟨G,gp,one,four,control⟩:=Part44.projected_control lo hi Crt (Part29.word M)
    geo pass full large
  have cost:=Part44.total_cost one four
  obtain ⟨N⟩:=PadeNativeQuotient.exists_native gp
  obtain ⟨H,J,witness,out,miss,grade⟩:=NearTerminal.partition geo full
    (G.graphDegree + Part44.allowance G.graphDegree) (by omega) N gp control
  have miss' :J.natDegree ≤ Part44.allowance G.graphDegree:=by omega
  have sp:=partition_split full N gp witness out miss' grade
  obtain ⟨yes,no,route⟩:=Part34.route F sp hits
  have owner:Owner F yes Crt (NearBook.owning N.poly S) N H:=by
    refine ⟨lo,hi,route.onSub.trans sub,gp,fun q hq => geo q (mem_filter.mp hq).1,
      fun q hq => pass q (mem_filter.mp hq).1,witness,by omega,?_,?_⟩
    · intro x hx
      rw [eval_map]
      exact route.roots x hx
    · intro x hx
      obtain ⟨q,_,mem,onQ⟩:=route.owned x hx
      rw [← NativeProjectedWitness.graph_eq N gp]
      exact onQ _ mem
  have outProd:Product (NearBook.outside N.poly S) J:=out
  have offSeed:= (JointProjection.remainder proj sp.offDvd).2.trans width
  have roots:Roots F no J:=by
    intro x hx
    rw [eval_map]
    exact route.offRoots x hx
  rw [← route.count]
  by_cases line:G.graphDegree = 1
  · have cap:J.natDegree ≤ 9:=by rw [line] at miss'; exact miss'
    exact (Nat.add_le_add (owner.affine line)
      (roots_price F (route.offSub.trans sub) hi outProd.primitive outProd.separable cap
        (by decide) offSeed small roots)).trans (le_max_left ..)
  · have cap:J.natDegree ≤ 6:=by
      unfold Part44.allowance at miss'
      split_ifs at miss' <;> omega
    have guard: (2*6-1)*v < p:= (Nat.mul_le_mul_right v (by decide:2*6-1 ≤ 17)).trans_lt small
    exact (Nat.add_le_add (owner.nonlinear (by omega) four)
      (roots_price F (route.offSub.trans sub) hi outProd.primitive outProd.separable cap
        (by decide) offSeed guard roots)).trans (le_max_right ..)

private theorem roots_product {F:P1.FamilyAt 179526 M Γ}
    (root:Roots F T (H*J)) :
    ∃ «Y» «Z» :Finset K,«Y» ⊆ T ∧ «Z» ⊆ T ∧ T.card = «Y».card + «Z».card ∧
      Roots F «Y» H ∧ Roots F «Z» J:=by
  let ok:=fun x => (H.map (graphEval (M.label x))).eval (atX (F.scalar x)) = 0
  refine ⟨T.filter ok,T.filter (fun x => ¬ok x),filter_subset _ _,filter_subset _ _,
    (T.card_filter_add_card_filter_not ok).symm,fun x hx => (mem_filter.mp hx).2,?_⟩
  intro x hx
  have h:=root x (mem_filter.mp hx).1
  rw [Polynomial.map_mul,eval_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (mem_filter.mp hx).2

/-- Linear bound for a factor of the joint projected product. The
coefficient of its degree is uniform across all origin groups. -/
private theorem short_price (F:P1.FamilyAt 179526 M Γ)
    (hi:M.overhead.toNat ≤ 3017) (sub:T ⊆ Γ)
    (prim:f.IsPrimitive) (sep: (f.map (algebraMap K1_14.Seeds SeedField)).Separable)
    (deg:f.natDegree ≤ 35) {V:ℕ} (width:K1_14_4.seedDegree f ≤ V)
    (small:69*V < p) (root:Roots F T f) :
    35*T.card ≤ f.natDegree * mark 35 V:=by
  have det: (2*f.natDegree-1)*V < p:=
    (Nat.mul_le_mul_right V (by omega:2*f.natDegree-1 ≤ 69)).trans_lt small
  have count:=roots_price F sub hi prim sep le_rfl (by omega) width det root
  exact (Nat.mul_le_mul_left 35 count).trans (linear_price deg le_rfl)

/-- The regular, late-exceptional and early-rescue projections can share
generic roots. Successive quotients charge each distinct root once. -/
theorem short_projection (F:P1.FamilyAt 179526 M Γ)
    (hi:M.overhead.toNat ≤ 3017) (sub:T ⊆ Γ)
    {«X» «Y» «Z» :Finset Surface} {a b c d:Equation}
    (pX:Product «X» a) (pY:Product «Y» b) (pZ:Product «Z» c)
    (pXY:Product («X» ∪ «Y») d) (proj:Product («X» ∪ «Y» ∪ «Z») f)
    (short:f.natDegree < 36) (root:Roots F T f)
    {V:ℕ} (wa:K1_14_4.seedDegree a ≤ V) (wb:K1_14_4.seedDegree b ≤ V)
    (wc:K1_14_4.seedDegree c ≤ V) (small:69*V < p) :
    35*T.card ≤ f.natDegree * mark 35 V:=by
  obtain ⟨j,dj,jb,_,ej,sj⟩:=JointProjection.exclusive pX pY pXY
  obtain ⟨k,fk,kc,_,ek,sk⟩:=JointProjection.exclusive pXY pZ proj
  have ⟨pj,wj⟩:=JointProjection.remainder pY jb
  have ⟨pk,wk⟩:=JointProjection.remainder pZ kc
  rw [fk] at root
  obtain ⟨R,U,rs,us,total,rd,rk⟩:=roots_product root
  rw [dj] at rd
  obtain ⟨B,C',bs,cs,mid,ra,rj⟩:=roots_product rd
  have left:=short_price F hi (bs.trans (rs.trans sub)) pX.primitive pX.separable
    (by omega) wa small ra
  have center:=short_price F hi (cs.trans (rs.trans sub)) pj sj (by omega) (wj.trans wb) small rj
  have right:=short_price F hi (us.trans sub) pk sk (by omega) (wk.trans wc) small rk
  calc
    35*T.card = 35*B.card + 35*C'.card + 35*U.card:=by
      rw [total,mid,Nat.mul_add,Nat.mul_add]
    _ ≤ a.natDegree * mark 35 V + j.natDegree * mark 35 V + k.natDegree * mark 35 V:=
      Nat.add_le_add (Nat.add_le_add left center) right
    _ = f.natDegree * mark 35 V:=by
      rw [← Nat.add_mul,← Nat.add_mul,ej,ek]

end Projection

section Terminal
open JointProjection (Product)
open Part32 (Ready Paid origins)
open K1_14_2_2 (mass)
open K1_14_1 (evaluated)
variable {D:PoleData M.overhead.toNat} {Crt:CRTLift D}
  {«X» «Y» «Z» :Finset Surface} {paid:Finset K}

abbrev ReadyAt (M:P1.ModelAt 34163 u del) {D:PoleData M.overhead.toNat}
    (Crt:CRTLift D) («X» :Finset Surface):Prop:=
  Ready (evaluated Crt (Part29.word M)) Part32.middle «X»

private theorem measure {f:Equation} (ok:ReadyAt M Crt «X») (proj:Product «X» f) :
    f.natDegree ≤ mass (origins «X») 0 ∧ K1_14_4.seedDegree f ≤ mass (origins «X») 1:=by
  obtain ⟨act,origin,_⟩:=ok.measures_input (show «X» ⊆ «X» from Subset.rfl)
  exact JointProjection.measures proj (origins «X») act origin

private theorem union_seed {a b f:Equation} (l:Product «X» a) (r:Product «Y» b)
    (pair:Product («X» ∪ «Y») f) :
    K1_14_4.seedDegree f ≤ K1_14_4.seedDegree a + K1_14_4.seedDegree b:=by
  obtain ⟨q,eq,div,nz,_,_⟩:=JointProjection.exclusive l r pair
  rw [eq,K1_14_4.seedDegree_mul l.primitive.ne_zero nz]
  exact Nat.add_le_add_left (JointProjection.remainder r div).2 _

/-- All groups use the same CRT chart. The short branch retains the
degree against the axis-0 mass of the union and uses the largest individual
axis-1 bound. The exterior graph branch uses the sum of the widths. -/
theorem terminal_count (F:P1.FamilyAt 179526 M Γ)
    (lo:2600 ≤ M.overhead.toNat) (hi:M.overhead.toNat ≤ 3017)
    (Crt:CRTLift D) (sub:T ⊆ Γ)
    (ready:ReadyAt M Crt («X» ∪ «Y» ∪ «Z»))
    (hits: ∀ x ∈ T,∃ q ∈ «X» ∪ «Y» ∪ «Z»,Part34.Incident F q x)
    {V v:ℕ} (wx:mass (origins «X») 1 ≤ V) (wy:mass (origins «Y») 1 ≤ V)
    (wz:mass (origins «Z») 1 ≤ V)
    (total:mass (origins «X») 1 + mass (origins «Y») 1 + mass (origins «Z») 1 ≤ v)
    (small:69*V < p) (tame:17*v < p) :
    (∃ e:ℕ,e ≤ 35 ∧ e ≤ mass (origins («X» ∪ «Y» ∪ «Z»)) 0 ∧
        35*T.card ≤ e * mark 35 V) ∨ T.card ≤ graphFee v:=by
  have xy:ReadyAt M Crt («X» ∪ «Y»):=ready.restrict subset_union_left
  have px:ReadyAt M Crt «X» :=xy.restrict subset_union_left
  have py:ReadyAt M Crt «Y» :=xy.restrict subset_union_right
  have pz:ReadyAt M Crt «Z» :=ready.restrict subset_union_right
  obtain ⟨a,pa⟩:=JointProjection.exists_product «X» px.geo
  obtain ⟨b,pb⟩:=JointProjection.exists_product «Y» py.geo
  obtain ⟨c,pc⟩:=JointProjection.exists_product «Z» pz.geo
  obtain ⟨d,pd⟩:=JointProjection.exists_product («X» ∪ «Y») xy.geo
  obtain ⟨f,pf⟩:=JointProjection.exists_product («X» ∪ «Y» ∪ «Z») ready.geo
  have sa:= (measure px pa).2
  have sb:= (measure py pb).2
  have sc:= (measure pz pc).2
  rcases lt_or_ge f.natDegree 36 with short | large
  · exact Or.inl ⟨f.natDegree,by omega,(measure ready pf).1,
      short_projection F hi sub pa pb pc pd pf short (roots_of_incident F pf hits)
        (sa.trans wx) (sb.trans wy) (sc.trans wz) small⟩
  · have seed:= (union_seed pd pc pf).trans (Nat.add_le_add
      ((union_seed pa pb pd).trans (Nat.add_le_add sa sb)) sc)
    exact Or.inr (large_projection F lo hi Crt sub ready.geo ready.pass hits pf large
      (seed.trans total) tame)

end Terminal

section Accounting
open Part32 (Box Pool Paid Covered Priced marks origins carry extra price)
open K1_14_2 (Ambient toJet jetMarkHom UsesSeed)
open K1_14_2_2 (RowCaps Active dual Fits mass mass_mono fits_mono dot weight)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (rowCaps_iff)
open K1_14_1 (evaluated)
open P1_7 (Bank debit)
open K1_14 (triangle)
open Part29 (Chart word Surplus fullVolume)
open Lower6960.HelperSource (WidthGuard cutoffCount)
open Lower6960.DifferentialContact (Native)

variable {F:P1.FamilyAt 179526 M Γ} {Δ:Finset K} {c:Chart F}

def sum4 (a b:Box):ℕ:=a 0*b 0 + a 1*b 1 + a 2*b 2 + a 3*b 3
theorem dot_eq (a b:Box):dot a b = sum4 a b:=by
  simp only [dot,sum4,Fin.sum_univ_four,Nat.add_assoc]

/-- The Taylor estimates are checked after clearing all denominators. -/
abbrev CutCheck (s:Shape) (cap:Box) (α β:ℕ):Prop:=
  sum4 (weight s 0) cap ≤ α ∧ α < p ∧ p+1 ≤ α*81 ∧
    ∀ i:Fin 80,(p+1-α*(i.val+1))*Part32.unitCost Part32.middle (i.val+1) ≤
      (p+1)*Part32.scale Part32.middle*β

theorem cut_checked {A:Pool} {cap:Box} {s:Shape} {α β:ℕ}
    (fit:Fits A cap) (h:CutCheck s cap α β) :
    Priced Part32.middle s A (price s α β):=by
  refine Part32.priced_box fit (α:=α) (β:=β) (by rw [dot_eq]; exact h.1)
    ⟨h.2.1,h.2.2.1,?_⟩ (fun _ => le_rfl)
  intro g pos le
  have u:=h.2.2.2 ⟨g-1,by omega⟩
  change (p+1-α*(g-1+1))*Part32.unitCost Part32.middle (g-1+1) ≤ _ at u
  rwa [Nat.sub_add_cancel pos] at u

structure Book where
  cap:Box
  old:Box
  bill:ℕ

/-- Numerical test for changing the credit vector and reducing a cap.
The increase always uses the previous cap. -/
abbrev Reprice (a b:Book) (fee:Box):Prop:=
  (∀ k,b.old k ≤ carry a.old fee k) ∧ a.bill + sum4 (extra a.old fee) a.cap ≤ b.bill

structure Credit (F:P1.FamilyAt 179526 M Γ) (Δ:Finset K) (a:Book)
    (A:Pool):Prop where
  live: ∀ J ∈ A,Part31.Genuine J
  fit:Fits A a.cap
  balance: ∃ paid:Finset K,Covered F Δ paid A ∧ paid.card + dot a.old (mass A) ≤ a.bill

theorem Credit.advance {A B:Pool} {a b:Book} {s:Shape} {fee:Box}
    (h:Credit F Δ a A) (hi:M.overhead.toNat ≤ 3017) (dom:Δ ⊆ Γ)
    (sub:B ⊆ A) (fit:Fits B b.cap) (sl:s.J ≤ s.B)
    (cost:Priced Part32.middle s A fee) (check:Reprice a b fee)
    (cuts: ∀ J ∈ A \ B,∃ Q:Jet,RowCaps Q s ∧ toJet Q ∉ J ∧
      ∀ x ∈ marks F Δ J,jetAt Q (M.label x) (F.scalar x) = 0) :
    Credit F Δ b B:=by
  have loss:=Part32.cut_bill (F:=F) («X» :=A) («Y» :=B)
    (w:=Part32.middle) (by change 131071+M.overhead.toNat ≤ 134088; omega)
    dom (fun J m => (h.live J m).1) sl cost cuts
  obtain ⟨paid,cover,bal⟩:=h.balance
  obtain ⟨next,cov,_,bound⟩:=Part32.pay_step cover sub h.fit a.old loss
  refine ⟨fun J m => h.live J (sub m),fit,next,cov,?_⟩
  have cheaper:dot b.old (mass B) ≤ dot (carry a.old fee) (mass B):=
    sum_le_sum fun i _ => Nat.mul_le_mul_right _ (check.1 i)
  exact (Nat.add_le_add le_rfl cheaper).trans (bound.trans
    ((Nat.add_le_add bal le_rfl).trans (by rw [dot_eq]; exact check.2)))

/-- Obtain the parents of the re-priced group directly from the ambient
survivor test. Each group has the same pole data and the same word. -/
theorem Credit.parents {A:Pool} {a:Book} {fee:Box} {n:ℕ}
    (h:Credit F Δ a A) (c:Chart F) (hi:M.overhead.toNat ≤ 3017) (dom:Δ ⊆ Γ)
    (cost:Priced Part32.middle Part32.middle.env A fee)
    (guard:a.bill + sum4 (extra a.old fee) a.cap ≤ n) :
    ∃ (next:Finset K) (S:Finset Surface),
      Paid F (evaluated c.crt (word M)) Part32.middle Δ next S ∧
      origins S = Part32.keep (evaluated c.crt (word M)) Part32.middle A ∧
      Fits (origins S) a.cap ∧ next.card ≤ n:=by
  obtain ⟨paid,cover,bal⟩:=h.balance
  have height:131071 + M.overhead.toNat ≤ Part32.middle.deg:=by
    change 131071 + M.overhead.toNat ≤ 134088
    omega
  have active: ∀ J ∈ A,Active J ∧ dual J:=
    fun J m => ⟨(h.live J m).1,(h.live J m).2.1⟩
  obtain ⟨next,S,done,eq,fit,_,bill⟩:=
    Part32.terminal (F:=F) Part32.middle c.crt c.regular c.residues height dom
      active cover h.fit a.old cost
  refine ⟨next,S,done,eq,fit,?_⟩
  rw [dot_eq (extra a.old fee) a.cap] at bill
  exact (Nat.le_add_right _ _).trans (bill.trans ((Nat.add_le_add bal le_rfl).trans guard))

def fixedRate (cap:Box):Box:=
  ![1,4+391595*(cap 2+2),max (p+1) (cap 2+4+391595*(cap 1+3)),1]

def FixedEstimate (F:P1.FamilyAt 179526 M Γ):Prop:=
  ∀ cap:Box,(∀ i,cap i ≤ 15000000) → Part31.FixedCosts F cap (fixedRate cap)

def graphShape (a v:ℕ):Shape:= ⟨0,a,1,v⟩

structure Band (G:Jet) (a low high:ℕ):Prop where
  prime:Prime G
  slope:G.natDegree = 1
  grade:jetDegree G = a
  pos:1 ≤ a
  min:1 ≤ low
  seed:low ≤ seedDegree G
  max:seedDegree G ≤ high

theorem Band.cap {a x y:ℕ} (g:Band G a x y):RowCaps G (graphShape a y):=
  (rowCaps_iff ..).mpr ⟨g.grade.le,g.slope.le,g.max⟩

structure Avoid (a x:ℕ) (b:Bank) (r:ℕ):Prop where
  ok:P3_7_1.BankOK b
  legal:b.shape.U < p ∧ r < p ∧ b.shape.J ≤ b.shape.B
  margin: ∀ h:ℕ,2600 ≤ h → h ≤ 3017 →
    b.shape.J < 131071-h ∧ WidthGuard b 179526 h r ∧
    Surplus b h (cutoffCount b.shape 179526 h r) a 1 x

theorem Avoid.row {a x y r:ℕ} {b:Bank} (h:Avoid a x b r)
    (c:Chart F) (lo:2600 ≤ M.overhead.toNat) (hi:M.overhead.toNat ≤ 3017)
    (g:Band G a x y) :
    ∃ Q:Jet,(¬G ∣ Q) ∧ RowCaps Q b.shape ∧ ∀ z ∈ Γ,AtMark F z (r+1) Q:=by
  have uses:UsesSeed G:=by
    by_contra no
    unfold UsesSeed at no
    push Not at no
    have zero:= (seedDegree_le G 0).mpr no
    have:=g.min.trans g.seed
    omega
  obtain ⟨narrow,wide,margin⟩:=h.margin _ lo hi
  obtain ⟨Q,_,avoid,cap,order⟩:=c.avoiding_contact b h.ok le_rfl (by omega)
    h.legal.2.2 narrow wide h.legal.1 (by decide:0 < 1) margin g.prime.irreducible
    uses g.grade.ge g.slope.ge g.seed
  exact ⟨Q,avoid,cap,order⟩

def RescueState (F:P1.FamilyAt 179526 M Γ) (Δ:Finset K) (G:Jet) (u:Book):Prop:=
  ∃ A:Pool,Credit F Δ u A ∧ ∀ J ∈ A,toJet G ∈ J

def startBook (s t:Shape):Book:=
  let cap:=pairCap s t
  ⟨cap,fixedRate cap,sum4 (fixedRate cap) cap⟩

structure Context (c:Chart F) (Δ:Finset K) (G:Jet):Prop where
  lo:2600 ≤ M.overhead.toNat
  hi:M.overhead.toNat ≤ 3017
  sub:Δ ⊆ Γ
  zero: ∀ z ∈ Δ,jetAt G (M.label z) (F.scalar z) = 0
  fixed:FixedEstimate F

variable {a x y:ℕ}

theorem Context.start (d:Context c Δ G) (g:Band G a x y)
    {b:Bank} (h:Avoid a x b 0)
    (small: ∀ i,pairCap (graphShape a y) b.shape i ≤ 15000000) :
    RescueState F Δ G (startBook (graphShape a y) b.shape):=by
  obtain ⟨Q,avoid,cap,order⟩:=h.row c d.lo d.hi g
  have cost:=d.fixed _ small
  obtain ⟨A,paid,components,_,fit,live,bal,cover⟩:=
    Part31.proper_introduction (P1_7_4_1.irreducible_cut g.prime.irreducible avoid)
      g.pos h.legal.2.2 g.cap cap (fun i => (small i).trans_lt (by decide)) cost
  refine ⟨A,⟨live,fit,paid,?_,by rw [dot_eq _ (pairCap _ _)] at bal; exact bal⟩,
    fun J m => (components J m).2.2.1⟩
  intro z hz
  have van:=order z (d.sub hz) [] (by simp)
  change toJet Q ∈ RingHom.ker (jetMarkHom (M.label z) (F.scalar z)) at van
  rw [RingHom.mem_ker,K1_14_2.eval_toJet] at van
  exact cover z (d.sub hz) (d.zero z hz) van

theorem Context.shrink (d:Context c Δ G) (g:Band G a x y)
    {u:Book} (st:RescueState F Δ G u) {b:Bank} {r:ℕ} (h:Avoid a x b r)
    (v:Book) (α β:ℕ) (rate:CutCheck b.shape u.cap α β)
    (bill:Reprice u v (price b.shape α β))
    (cap: ∀ k,min (u.cap k) (pairCap (graphShape a y) b.shape k / (r+1)) ≤ v.cap k) :
    RescueState F Δ G v:=by
  obtain ⟨A,credit,mem⟩:=st
  obtain ⟨Q,avoid,shape,order⟩:=h.row c d.lo d.hi g
  obtain ⟨B,sub,_,massB,cuts⟩:=Lower6960.ExceptionalStage.filter g.prime.irreducible
    avoid g.cap shape g.pos h.legal.2.2 A (fun J m =>
      ⟨(credit.live J m).1,(credit.live J m).2.1,mem J m⟩) r h.legal.2.1
  have fit:Fits B v.cap:=by
    intro k
    refine le_trans (le_min (fits_mono sub credit.fit k) ?_) (cap k)
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _),Nat.mul_comm]
    exact massB k
  refine ⟨B,credit.advance d.hi d.sub sub fit h.legal.2.2 (cut_checked credit.fit rate)
    bill ?_,fun J m => mem J (sub m)⟩
  intro J m
  obtain ⟨R,capR,out,zero⟩:=cuts J (mem_sdiff.mp m).1 (mem_sdiff.mp m).2
  exact ⟨R,capR,out,fun z mz => zero _ _ (order z (d.sub (mem_filter.mp mz).1))⟩

open Part31 (PairTest Genuine)
open K1_14_2_2 (FixedPart fixedOn)
open K1_14_2_2R (chainCompatible)
open Lower6960.HelperPrefix (timesShape exceptional_history dual_order_of_tests)
open P1_7_4 (pairedCap cornerBound)

private theorem fold_bound (f:ℕ → ℚ) (l:List ℕ) (u:ℚ) :
    l.foldl (fun v i => min v (f i)) u ≤ u ∧
    ∀ i ∈ l,l.foldl (fun v j => min v (f j)) u ≤ f i:=by
  induction l generalizing u with
  | nil => simp
  | cons j l ih =>
    obtain ⟨le,rest⟩:=ih (min u (f j))
    refine ⟨le.trans (min_le_left ..),?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl | m
    · exact le.trans (min_le_right ..)
    · exact rest _ m

private theorem pair_corner (s t:Shape) (r:ℕ) (i:Fin 4) {w:ℕ} (le:w < r+1) :
    pairedCap s t r true i ≤ cornerBound s t (w+1) (r+1) true i:=
  (fold_bound (fun j => cornerBound s t (j+1) (r+1) true i)
    (List.range (r+1)) (cornerBound s t 1 (r+1) true i)).2 w (List.mem_range.mpr le)

abbrev PairCheck (s t:Shape) (l n x y r:ℕ) (w cap:Box):Prop:=
  s.J ≤ s.B ∧ t.J ≤ t.B ∧ 0 < r ∧ r < p ∧ r+1 ≤ x*l ∧ r+1 ≤ y*n ∧
  x*s.B < p ∧ y*t.B < p ∧ x*s.U < p ∧ y*t.U < p ∧
  ∀ k,w k < r+1 ∧ cornerBound (timesShape x s) (timesShape y t) (w k+1) (r+1) true k <
    (cap k:ℚ)+1

def Clean (A:Pool) (P:Jet) (s:Shape):=
  ∃ e:FixedPart P s,∀ J ∈ A,¬ fixedOn e.equation J

theorem Clean.mono {A B:Pool} {P:Jet} {s:Shape} (h:Clean A P s) (sub:B ⊆ A) :
    Clean B P s:=by
  obtain ⟨e,clean⟩:=h
  exact ⟨e,fun J m => clean J (sub m)⟩

theorem paired_fit {A:Pool} {P Q:Jet} {s t:Shape} {l n x y r:ℕ} {w cap:Box}
    (np:P ≠ 0) (nq:Q ≠ 0) (cp:RowCaps P s) (cq:RowCaps Q t)
    (sep:K1_14_3.NoMovingCommon P Q)
    (geo: ∀ J ∈ A,Genuine J) (pe:Clean A P s) (qe:Clean A Q t)
    (pass: ∀ J ∈ A,PairTest P Q l n J)
    (check:PairCheck s t l n x y r w cap):Fits A cap:=by
  obtain ⟨js,jt,pos,small,hx,hy,xb,yb,xu,yu,corners⟩:=check
  obtain ⟨E,pf⟩:=pe
  obtain ⟨D,qf⟩:=qe
  have fit:=Part31.pair_mass np nq cp cq js jt sep E D geo
    (fun J m => ⟨pf J m,qf J m⟩) pass x y r pos small hx hy xb yb xu yu
  intro k
  have le: (mass A k:ℚ) < (cap k:ℚ)+1:=
    ((fit k).trans (pair_corner _ _ _ k (corners k).1)).trans_lt (corners k).2
  exact Nat.le_of_lt_succ (by exact_mod_cast le)

def initial:Book:= ⟨![3356,44296,467840,2371500],![878879006700,83313633373,16919525564,246095495],60325295189128043⟩

structure Chain (s:Selection F) (b:Book) (A:Pool):Prop where
  credit:Credit F (off F s.early) b A
  cheap: ∀ i:Fin 9,2 ≤ i.val → Clean A (s.P i) (shapeMF i)
  helper:Clean A s.H mh.shape
  last:Clean A s.R (shapeMF 8)
  lastHelper:Clean A s.L' ml.shape
  ready: ∀ J ∈ A,Native J 6 s.H

theorem Chain.step {s:Selection F} {u:Book} {A:Pool} (h:Chain s u A)
    (hi:M.overhead.toNat ≤ 3017) (i:Fin 9) (v:Book) (x y r:ℕ)
    (w cap:Box) (α β:ℕ)
    (idx:2 ≤ i.val) (pos:1 ≤ (shapeMF i).J)
    (pair:PairCheck (shapeMF i) mh.shape (reserveMF i+1) 6 x y r w cap)
    (clip: ∀ k,min (u.cap k) (cap k) ≤ v.cap k)
    (rate:CutCheck (shapeMF i) u.cap α β)
    (reprice:Reprice u v (price (shapeMF i) α β)) :
    ∃ B:Pool,Chain s v B ∧ ∀ J ∈ B,Native J (reserveMF i+1) (s.P i):=by
  let B:=A.filter (PairTest (s.P i) s.H (reserveMF i+1) 6)
  have sub:B ⊆ A:=filter_subset _ _
  have pass: ∀ J ∈ B,PairTest (s.P i) s.H (reserveMF i+1) 6 J:=
    fun _ m => (mem_filter.mp m).2
  have new:=paired_fit (s.pn i) s.hn (s.pc i) s.hc (s.no_early i)
    (fun J m => h.credit.live J (sub m)) ((h.cheap i idx).mono sub) (h.helper.mono sub)
    pass pair
  have fit:Fits B v.cap:=
    fun k => (le_min (fits_mono sub h.credit.fit k) (new k)).trans (clip k)
  refine ⟨B,⟨?_,fun j hj => (h.cheap j hj).mono sub,h.helper.mono sub,h.last.mono sub,
    h.lastHelper.mono sub,fun J m => h.ready J (sub m)⟩,fun J m => (pass J m).1⟩
  refine h.credit.advance hi (off_sub ..) sub fit pair.1 (cut_checked h.credit.fit rate)
    reprice ?_
  intro J m
  exact Part31.pair_failure (F:=Part31.restrictFamily F (off_sub F s.early))
    (A:=A) (P:=s.P i) (Q:=s.H) (l:=reserveMF i+1) (n:=6)
    (fun z hz => s.contact z hz i) (fun z hz => s.h_contact z (off_sub F s.early hz))
    (s.pc i) (s.pn i) pos (Or.inr h.ready) J m

/-- After the eight early pairs, the late cut is charged on the same
cap. The regular and exceptional caps are applied after that charge. -/
def beforeLate:Book:= ⟨![629,9430,73345,416764],![2330361465560,294324020799,47071951809,2543410284],67006081841606764⟩
def afterLate:Book:= ⟨![629,9430,73345,416764],![3937187125800,364839602781,50555004051,2543410284],68937201586677474⟩

set_option maxHeartbeats 12000000 in
theorem through_eight {s:Selection F} {A:Pool} (h:Chain s initial A)
    (hi:M.overhead.toNat ≤ 3017) :
    ∃ B:Pool,Chain s beforeLate B ∧ ∀ J ∈ B,Native J 165 (s.P 8):=by
  obtain ⟨A2,h2,_⟩:=h.step hi 2 ⟨![2046,26536,273441,1391512],![878879006700,83313633373,16919525564,246683353],60326689294375043⟩
    3 2 11 ![0,0,4,4] ![2046,26536,273441,1391512] 75000000 5362677
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨A3,h3,_⟩:=h2.step hi 3 ⟨![1328,17421,163083,820202],![878879006700,83313633373,16919525564,321760893],60431160592215523⟩
    3 4 23 ![0,0,7,7] ![1328,17421,163083,820202] 75000000 5362677
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨A4,h4,_⟩:=h3.step hi 4 ⟨![1066,13733,123292,575677],![878879006700,83313633373,16919525564,461190614],60545521128239165⟩
    2 5 29 ![0,0,9,8] ![1066,13733,123292,575677] 75000000 5362677
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨A5,h5,_⟩:=h4.step hi 5 ⟨![736,12679,108204,575677],![878879006700,83313633373,16919525564,520180111],60579480024903634⟩
    6 25 149 ![5,5,44,44] ![736,12679,108204,829352] 75000000 5362677
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨A6,h6,_⟩:=h5.step hi 6 ⟨![736,10952,87021,416764],![878879006700,83313633373,16919525564,949194639],60826453821339090⟩
    3 20 119 ![4,4,32,29] ![841,10952,87021,416764] 75000000 5362677
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨A7,h7,_⟩:=h6.step hi 7 ⟨![629,9753,76531,416764],![1320000017600,180033116342,23925017919,1710695424],63137381726222173⟩
    1 16 95 ![3,3,25,24] ![629,9753,76531,505185] 75000000 5362677
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact h7.step hi 8 beforeLate
    2 55 329 ![11,11,85,79] ![637,9430,73345,458329] 86054706 4649740
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem late_rate:CutCheck ml.shape beforeLate.cap 92422232 4318528:=by decide +kernel
private theorem late_reprice:Reprice beforeLate afterLate (price ml.shape 92422232 4318528):=by decide +kernel
def regCap:Box:= ![304,4759,43259,271200]
private theorem late_pair:PairCheck (shapeMF 8) ml.shape 165 55 1 3 164
    ![10,10,55,51] regCap:=by decide +kernel
private theorem reg_rate:CutCheck Part32.middle.env regCap 145703039 2660515:=by decide +kernel
def regFee:=price Part32.middle.env 145703039 2660515
def excCap (a:ℕ):Box:=fun i =>
  pairCap (graphShape a (mlMax a)) mh.shape i / 6
def jointCap (a:ℕ):Box:=fun i => min (afterLate.cap i) (regCap i + excCap a i)
theorem joint_check {a:ℕ} (lo:1 ≤ a) (hi:a ≤ 7) :
    excCap a 1 ≤ 3384 ∧ ∃ α β:ℕ,CutCheck Part32.middle.env (excCap a) α β ∧
      afterLate.bill + sum4 (extra afterLate.old (fun k =>
        max (regFee k) (price Part32.middle.env α β k))) (jointCap a) ≤ 102479604049789523:=by
  interval_cases a
  · exact ⟨by decide,145703039,2660515,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide,145703039,2660515,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide,145703039,2660515,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide,145703039,2660515,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide,145703039,2660515,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide,145703039,2660515,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide,145703039,2660515,by decide +kernel,by decide +kernel⟩

def lateGroup (s:Selection F) (A:Pool):=
  A.filter fun J => s.k ≠ 0 ∧ toJet s.late ∈ J

theorem Chain.late_cap {s:Selection F} {A:Pool} (h:Chain s beforeLate A) :
    ∃ a,1 ≤ a ∧ a ≤ 7 ∧ Fits (lateGroup s A) (excCap a):=by
  let «Y» :=lateGroup s A
  by_cases live: «Y».Nonempty
  · obtain ⟨J,hj⟩:=live
    obtain ⟨m,kn,mem⟩:=mem_filter.mp hj
    rcases s.late_kind with one | ⟨pr,slope,lo,hi,pos,width⟩
    · rw [one,map_one] at mem
      exact False.elim ((h.credit.live J m).1.prime.one_notMem mem)
    let a:=jetDegree s.late
    have cp:RowCaps s.late (graphShape a (mlMax a)):=
      (rowCaps_iff ..).mpr ⟨le_rfl,slope.le,width⟩
    have factor:s.late ∣ s.P 8:=by
      rw [s.split]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ kn) _
    have avoid: ¬s.late ∣ s.H:=by
      intro bad
      obtain ⟨f,eq⟩:=s.no_early 8 s.late pr.irreducible factor bad (by omega)
      have zero:seedDegree s.late ≤ 0:=by
        apply (seedDegree_le _ _).mpr
        intro j i
        rw [← eq]
        simp [K1_14_3.fixedEmbedding,coe_mapRingHom,coeff_map]
      omega
    have cop:IsRelPrime (toJet s.late) (toJet s.H):=by
      open K1_14_2_2_2_3 in
        rw [← jetEquiv_apply,← jetEquiv_apply]
        apply ((MulEquiv.irreducible_iff jetEquiv).mpr pr.irreducible).isRelPrime_iff_not_dvd.mpr
        rwa [map_dvd_iff]
    refine ⟨a,lo,hi,?_⟩
    intro i
    apply (Nat.le_div_iff_mul_le (by decide:0 < 6)).mpr
    rw [Nat.mul_comm]
    refine exceptional_history s.late s.H (graphShape a (mlMax a)) mh.shape «Y»
      6 (by decide) i pr.ne_zero s.hn cop lo (by decide)
      (Lower6960.PrefixRows.power_caps pr.ne_zero cp _) s.hc ?_
    intro I mI
    have ⟨orig,_,has⟩:=mem_filter.mp mI
    obtain ⟨act,du,_⟩:=h.credit.live I orig
    exact ⟨act,du,has,dual_order_of_tests act du s.H 5 (by decide)
      (fun w len => h.ready I orig w (Nat.lt_succ_of_le len))⟩
  · have none:lateGroup s A = ∅ :=not_nonempty_iff_eq_empty.mp live
    refine ⟨1,le_rfl,by decide,?_⟩
    rw [none]
    intro k
    simp [mass]

theorem Chain.late_split {s:Selection F} {A:Pool} (h:Chain s beforeLate A)
    (hi:M.overhead.toNat ≤ 3017) (last: ∀ J ∈ A,Native J 165 (s.P 8)) :
    ∃ («X» «Y» :Pool) (a:ℕ),1 ≤ a ∧ a ≤ 7 ∧ Fits «X» regCap ∧ Fits «Y» (excCap a) ∧
      Credit F (off F s.early) ⟨jointCap a,afterLate.old,afterLate.bill⟩ («X» ∪ «Y»):=by
  let «Y» :=lateGroup s A
  let «X» := (A \ «Y»).filter (PairTest s.R s.L' 165 55)
  have ys: «Y» ⊆ A:=filter_subset _ _
  have xs: «X» ⊆ A:= (filter_subset ..).trans sdiff_subset
  have sub: «X» ∪ «Y» ⊆ A:=union_subset xs ys
  have tests: ∀ J ∈ «X»,PairTest s.R s.L' 165 55 J:=fun _ m => (mem_filter.mp m).2
  have reg:Fits «X» regCap:=paired_fit s.rn s.ln s.rc s.lc s.no_late
    (fun J m => h.credit.live J (xs m)) (h.last.mono xs) (h.lastHelper.mono xs) tests late_pair
  obtain ⟨a,lo,le,exc⟩:=h.late_cap
  have fit:Fits («X» ∪ «Y») (jointCap a):=by
    intro i
    refine le_min (fits_mono sub h.credit.fit i) ?_
    have eq:mass («X» ∪ «Y») i + mass («X» ∩ «Y») i = mass «X» i + mass «Y» i:=
      sum_union_inter (f:=fun J => K1_14_2_2.sectionDegree J i) (s₁:= «X») (s₂:= «Y»)
    exact (Nat.le_add_right _ _).trans (eq.le.trans (Nat.add_le_add (reg i) (exc i)))
  refine ⟨«X»,«Y»,a,lo,le,reg,exc,?_⟩
  have charged:Credit F (off F s.early) afterLate («X» ∪ «Y»):=by
    refine h.credit.advance hi (off_sub ..) sub (fits_mono sub h.credit.fit)
      (by decide:ml.shape.J ≤ ml.shape.B) (cut_checked h.credit.fit late_rate) late_reprice ?_
    intro J m
    obtain ⟨orig,absent⟩:=mem_sdiff.mp m
    have outside:J ∉ «Y» :=fun bad => absent (mem_union_right _ bad)
    have pr:= (h.credit.live J orig).1.prime
    have regular:Native J 165 s.R:=by
      have top:=last J orig
      rw [s.split] at top
      refine Lower6960.DifferentialContact.native_strip pr _ ?_ top
      rw [map_pow]
      intro bad
      by_cases zero:s.k = 0
      · rw [zero,pow_zero] at bad
        exact pr.one_notMem bad
      exact outside (mem_filter.mpr ⟨orig,zero,pr.mem_of_pow_mem _ bad⟩)
    by_cases helper:Native J 55 s.L'
    · have fail: ¬chainCompatible s.R s.L' J:=by
        intro compat
        exact absent (mem_union_left _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨orig,outside⟩,regular,helper,compat⟩))
      unfold chainCompatible at fail
      push Not at fail
      obtain ⟨f,_,_,_,div,mem,g,q,clear,proper⟩:=fail
      refine ⟨K1_14_3R.chainCutter g,
        K1_14_3R.chainCutter_caps_of_dvd s.ln s.lc (by decide) div clear,proper,?_⟩
      intro z hz
      apply K1_14_3R.chainCutter_zero clear
      have hz' :=RingHom.mem_ker.mp ((mem_filter.mp hz).2 mem)
      simpa only [K1_14_2.eval_toJet,jetAt,eval₂_C,coe_eval₂RingHom,K1_14.atMark] using hz'
    · obtain ⟨P,cap,out,z⟩:=Lower6960.PrefixStage.failed_contact (r:=54) s.lc helper
      exact ⟨P,cap,out,fun x hx => z _ _ (s.l_contact x (off_sub _ _ (mem_filter.mp hx).1))⟩
  exact ⟨charged.live,fit,charged.balance⟩

def Introduction (F:P1.FamilyAt 179526 M Γ):Prop:=
  ∀ s:Selection F,∃ A:Pool,Chain s initial A

end Accounting

section Fixed
open K1 (node)
open ProximityPrize.Benchmark
open K1_13 (Row extend embed)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14_2 (ODE fixedAt)
open K1_14_2_2 (ODECaps)
open K1_14_2_5 (clear_equation factor_cover)
open K1_14_3_6 (power totalCap topCap)
open P1_7_3 (persistentNodes hits_persistent)
open P1_7_4_3 (short_cut)
open Part32 (Box)
variable {F:P1.FamilyAt 179526 M Γ}

/-- The cap uses only distinctness. No change of agreement on a subset
is needed for the capped intersection. -/
private theorem fixed_section {w:I → K} {T:Finset K} {s:K → (Polynomial K)} {a v:ℕ}
    (distinct:Set.InjOn s (T:Set K)) (f:Row 2) (hf:Irreducible f) (hfpos:0 < f.degreeOf 1)
    (hreg: ∀ γ ∈ T,RegularAt 1 f (extend (s γ))) (ha:0 < a) (hv:0 < v)
    (i:I) (hmiss: ∃ γ ∈ T,(s γ).eval (node i) ≠ w i)
    (cut:MvPolynomial (Fin 2) CenterField)
    (hcut:cut ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 a v)
    (heval: ∀ γ ∈ T,MvPolynomial.aeval (marked (extend (s γ))) cut = 0 ↔
      (s γ).eval (node i) = w i) :
    (T.filter fun γ => (s γ).eval (node i) = w i).card ≤
      MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) a v:=by
  classical
  let x (γ:K):=marked (extend (s γ))
  have hx:Set.InjOn x (T:Set K):=fun _ ha _ hb heq =>
    distinct ha hb (Polynomial.map_injective _ embed.injective (marked_injective heq))
  have hroot (γ:K) (hγ:γ ∈ T):MvPolynomial.aeval (x γ) (plane f) = 0:=by
    dsimp only [x]
    rw [aeval_plane,(hreg γ hγ).1,map_zero]
  have hproper:cut ∉ Ideal.span {plane f}:=by
    obtain ⟨η,hη,hbad⟩:=hmiss
    intro hmem
    obtain ⟨q,hq⟩:=Ideal.mem_span_singleton.mp hmem
    exact hbad ((heval η hη).mp (by rw [hq,map_mul,hroot η hη,zero_mul]))
  let hits:=T.filter fun γ => (s γ).eval (node i) = w i
  have hplane:plane f ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      f.totalDegree (f.degreeOf 1):=by
    intro m hm
    have hm' :=MvPolynomial.support_map_subset toCenter f hm
    exact ⟨MvPolynomial.le_totalDegree hm',MvPolynomial.monomial_le_degreeOf 1 hm'⟩
  have hc:=capped_cut_card ha hv (plane_ne_zero hf.ne_zero) (plane_prime hf hfpos)
    hplane hcut hproper (hits.image x) (by
      intro z hz
      obtain ⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨hγT,hγi⟩:=Finset.mem_filter.mp hγ
      exact ⟨hroot γ hγT,(heval γ hγT).mpr hγi⟩)
  rwa [Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hc

private theorem fixed_sites (F:P1.FamilyAt 179526 M Γ) {U:Finset K} (sub:U ⊆ Γ)
    (b:ℕ) (per: ∀ i:I,(∃ γ ∈ U,(F.scalar γ).eval (P1.node i) ≠ M.word i) →
      (U.filter fun γ => (F.scalar γ).eval (P1.node i) = M.word i).card ≤ b) :
    (179526 - (persistentNodes M.word U F.scalar).card) * U.card ≤
      (262144 - (persistentNodes M.word U F.scalar).card) * b:=by
  let sites:=persistentNodes M.word U F.scalar
  let B:Finset I:=univ \ sites
  let hits (γ:K):=B.filter fun i => (F.scalar γ).eval (P1.node i) = M.word i
  let votes (i:I):=U.filter fun γ => (F.scalar γ).eval (P1.node i) = M.word i
  have need (γ:K) (m:γ ∈ U):179526 - sites.card ≤ (hits γ).card:=by
    let a:=F.mark γ (sub m)
    have cover:a.bad.support.card ≤ (a.bad.support \ sites).card + sites.card:=
      card_le_card_sdiff_add_card
    have many:=Nat.sub_le_of_le_add (a.bad.agreement.trans cover)
    refine many.trans (card_le_card ?_)
    intro i mi
    obtain ⟨x,y⟩:=mem_sdiff.mp mi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i,y⟩,a.scalar_hits i x⟩
  have cap (i:I) (m:i ∈ B): (votes i).card ≤ b:=by
    apply per i
    by_contra! common
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,common⟩)
  have size:B.card = 262144 - sites.card:=by
    unfold B
    rw [card_sdiff_of_subset (subset_univ sites),card_univ,IRSProfile.card_index]
  calc
    _ = ∑ _γ ∈ U,(179526-sites.card):=by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ γ ∈ U,(hits γ).card:=sum_le_sum need
    _ = ∑ i ∈ B,(votes i).card:=by
      simp only [hits,votes,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _i ∈ B,b:=sum_le_sum cap
    _ = _:=by rw [sum_const,smul_eq_mul,size]

private theorem fixed_ratio {z:ℕ} (hz:z ≤ 134088) :
    (262144-z) * (2*max 1 (134088-z)) ≤ (179526-z)*391595:=by
  by_cases eq:z = 134088
  · subst z
    decide
  rw [max_eq_right (by omega:1 ≤ 134088-z)]
  have comp: (134088-z)*179526 ≤ 134088*(179526-z):=by
    rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_comm 134088 z]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left z (by decide)) _
  refine Nat.le_of_mul_le_mul_right ?_ (by decide:0 < 179526)
  calc
    _ = ((262144-z)*2)*((134088-z)*179526):=by ring
    _ ≤ (262144*2)*(134088*(179526-z)):=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) comp
    _ = (179526-z)*(262144*2*134088):=by ring
    _ ≤ (179526-z)*(391595*179526):=Nat.mul_le_mul_left _ (by decide)
    _ = _:=by ring

private theorem mixed_charge {u j b k t:ℕ} (fit:j ≤ u) (bk:1 ≤ b) (kp:1 ≤ k)
    (ht:1 ≤ t) :
    MvPolynomial.cappedDegreeMixedVolume u j (totalCap t b) (topCap t b k) ≤
      2*t*((u-j)*k + j*b):=by
  have powerBound:power t ≤ 2*t:=Nat.sub_le _ _
  have ht' :totalCap t b ≤ 2*t*b:=by
    calc
      _ ≤ 2*t + 2*t*(b-1):=Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ powerBound)
      _ = 2*t*((b-1)+1):=by ring
      _ = _:=by rw [Nat.sub_add_cancel bk]
  have hk:topCap t b k ≤ 2*t*k:=by
    calc
      _ ≤ power t*(k-1)+t:=min_le_right _ _
      _ ≤ 2*t*(k-1)+2*t:=Nat.add_le_add (Nat.mul_le_mul_right _ powerBound) (by omega)
      _ = 2*t*((k-1)+1):=by ring
      _ = _:=by rw [Nat.sub_add_cancel kp]
  rw [MvPolynomial.cappedDegreeMixedVolume_eq fit
    (show topCap t b k ≤ totalCap t b from min_le_left _ _)]
  calc
    _ ≤ (u-j)*(2*t*k) + j*(2*t*b):=Nat.add_le_add
      (Nat.mul_le_mul_left _ hk) (Nat.mul_le_mul_left _ ht')
    _ = _:=by ring

private theorem fixed_regular (F:P1.FamilyAt 179526 M Γ)
    (hi:M.overhead.toNat ≤ 3017) (sub:T ⊆ Γ) {b j:ℕ} (hb:1 ≤ b)
    (f:Row 2) (irr:Irreducible f) (pos:0 < f.degreeOf 1)
    (bf:f.totalDegree ≤ b) (jf:f.degreeOf 1 ≤ j)
    (reg: ∀ x ∈ T,RegularAt 1 f (extend (F.scalar x))) :
    T.card ≤ 391595*((f.totalDegree-f.degreeOf 1)*j + f.degreeOf 1*b) + 1:=by
  by_cases small:T.card ≤ 1
  · exact small.trans (Nat.le_add_left ..)
  have deg (z:K) (hz:z ∈ T): (F.scalar z).natDegree ≤ 134088:=
    (Part29.scalar_degree F z (sub hz)).trans (by omega)
  let sites:=persistentNodes M.word T F.scalar
  let t:=max 1 (134088-sites.card)
  have dist:Set.InjOn F.scalar (T:Set K):=F.distinct.mono sub
  have hz:sites.card ≤ 134088:=by
    obtain ⟨x,hx,y,hy,ne⟩:=one_lt_card.mp (lt_of_not_ge small)
    have nz:F.scalar x - F.scalar y ≠ 0:=sub_ne_zero.mpr fun e => ne (dist hx hy e)
    refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective
      (F.scalar x - F.scalar y) nz sites ?_).trans
      ((natDegree_sub_le _ _).trans (max_le (deg x hx) (deg y hy)))
    intro i m
    rw [eval_sub,hits_persistent hx m,hits_persistent hy m,sub_self]
  have hj:1 ≤ j:=pos.trans_le jf
  have tp:1 ≤ t:=le_max_left _ _
  have room:134088 ≤ sites.card+t:=by
    have:134088-sites.card ≤ t:=le_max_right _ _
    omega
  have tm:t ≤ 134088:=max_le (by decide) (Nat.sub_le _ _)
  have tot:0 < totalCap t b:=by simp [totalCap]
  have top:0 < topCap t b j:=lt_min tot (tp.trans (Nat.le_add_left _ _))
  have cnt:=fixed_sites F sub
    (MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) (totalCap t b) (topCap t b j))
    (by
      intro i miss
      obtain ⟨cut,hc,he⟩:=short_cut f (by decide:134088 < p) tm hj bf jf sites room M.word i
      exact fixed_section dist f irr pos reg tot top i miss cut hc
        (fun z m => he _ (deg z m) (reg z m) (fun _ h => hits_persistent m h)))
  refine le_trans ?_ (Nat.le_add_right _ 1)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.sub_pos_of_lt (hz.trans_lt (by decide:134088 < 179526)))
  refine cnt.trans ?_
  calc
    _ ≤ (262144-sites.card)*(2*t*((f.totalDegree-f.degreeOf 1)*j + f.degreeOf 1*b)):=
      Nat.mul_le_mul_left _ (mixed_charge (f.degreeOf_le_totalDegree 1) hb hj tp)
    _ = ((262144-sites.card)*(2*t))*((f.totalDegree-f.degreeOf 1)*j + f.degreeOf 1*b):=by ring
    _ ≤ ((179526-sites.card)*391595)*((f.totalDegree-f.degreeOf 1)*j + f.degreeOf 1*b):=
      Nat.mul_le_mul_right _ (fixed_ratio hz)
    _ = _:=by ring

private theorem ode_total (F:P1.FamilyAt 179526 M Γ)
    (hi:M.overhead.toNat ≤ 3017) (sub:T ⊆ Γ) {B J:ℕ} (low:2 ≤ B) (sm:B < p) (jb:J ≤ B)
    (G:ODE) (hG:ODECaps G B J) (hroot: ∀ γ ∈ T,fixedAt G (F.scalar γ) = 0) :
    T.card ≤ B * (B-1) + (391595*(B*J + J*(B-J)) + B):=by
  let s:=F.scalar
  have distinct:Set.InjOn s (T:Set K):=F.distinct.mono sub
  obtain ⟨q,hq,hb,hj,hsolve⟩:=clear_equation G hG.1 hG.2.1 hG.2.2
  obtain ⟨A,R,hA,hAb,hAj,hR,hRd,hcover⟩:=
    factor_cover q hq low sm hb hj
  let ordinary:=T.filter fun γ => R.eval (extend (s γ)) = 0
  let reg (g:Row 2):=T.filter fun γ => RegularAt 1 g (extend (s γ))
  have hord:ordinary.card ≤ B * (B - 1):=by
    let v (γ:K):=extend (s γ)
    have hinj:Set.InjOn v (ordinary:Set K):=fun _ ha _ hb he =>
      distinct (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb)
        (Polynomial.map_injective embed embed.injective he)
    have hcard: (ordinary.image v).card ≤ R.natDegree:=by
      apply Polynomial.card_le_degree_of_subset_roots
      intro z hz
      obtain ⟨γ,hγ,rfl⟩:=Finset.mem_image.mp hz
      exact (Polynomial.mem_roots hR).mpr (Finset.mem_filter.mp hγ).2
    rw [Finset.card_image_of_injOn hinj] at hcard
    exact hcard.trans hRd
  have htotal:T.card ≤ ordinary.card + ∑ g ∈ A,(reg g).card:=by
    have hsub:T ⊆ ordinary ∪ A.biUnion reg:=by
      intro γ hγ
      rcases hcover _ (hsolve _ (hroot γ hγ)) with hr | ⟨g,ha,hr⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ,hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨g,ha,Finset.mem_filter.mpr ⟨hγ,hr⟩⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hnum:A.card ≤ B:=by
    calc
      A.card = ∑ _ ∈ A,1:=by simp
      _ ≤ ∑ g ∈ A,g.totalDegree:=Finset.sum_le_sum fun g hg =>
        (hA g hg).2.trans_le (g.degreeOf_le_totalDegree 1)
      _ ≤ B:=hAb
  refine htotal.trans (Nat.add_le_add hord ?_)
  calc
    _ ≤ ∑ g ∈ A,(391595*(g.totalDegree*J + g.degreeOf 1*(B-J)) + 1):=by
      refine sum_le_sum ?_
      intro g hg
      have identity: (g.totalDegree-g.degreeOf 1)*J + g.degreeOf 1*B =
          g.totalDegree*J + g.degreeOf 1*(B-J):=by
        have e₁:=congrArg (fun n => n*J) (Nat.sub_add_cancel (g.degreeOf_le_totalDegree 1))
        have e₂:=congrArg (fun n => g.degreeOf 1*n) (Nat.sub_add_cancel jb)
        simp only [Nat.add_mul,Nat.mul_add] at e₁ e₂
        omega
      rw [← identity]
      exact fixed_regular (T:=reg g) F hi ((filter_subset ..).trans sub) (by omega:1 ≤ B)
        g (hA g hg).1 (hA g hg).2
        ((single_le_sum (fun f _ => Nat.zero_le f.totalDegree) hg).trans hAb)
        ((single_le_sum (fun f _ => Nat.zero_le (f.degreeOf 1)) hg).trans hAj)
        (fun γ hγ => (mem_filter.mp hγ).2)
    _ = 391595*((∑ g ∈ A,g.totalDegree)*J + (∑ g ∈ A,g.degreeOf 1)*(B-J)) + A.card:=by
      rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_mul,← sum_mul]
      simp
    _ ≤ _:=Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_right _ hAb) (Nat.mul_le_mul_right _ hAj))) hnum

private theorem constant_ode {G:ODE} {j:ℕ} (caps:ODECaps G 0 j)
    (S:Polynomial K):fixedAt G S ≠ 0:=by
  have top: (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0:=by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr caps.1)
  have size:=caps.2.2 _ _ top
  have deg:G.natDegree = 0:=by omega
  have d: (G.coeff 0).natDegree = 0:=by
    rw [← deg,coeff_natDegree]
    omega
  have e:G = C (C ((G.coeff 0).coeff 0)):=
    (eq_C_of_natDegree_eq_zero deg).trans (congrArg C (eq_C_of_natDegree_eq_zero d))
  have ne: (G.coeff 0).coeff 0 ≠ 0:=by
    intro zero
    rw [zero,map_zero,map_zero] at e
    exact caps.1 e
  unfold fixedAt
  rw [e,eval₂_C,coe_evalRingHom,eval_C]
  exact ne

def odeFee (b j:ℕ):= (b+1)*b + (391595*((b+1)*j + j*((b+1)-j)) + (b+1))

theorem ode_fee (F:P1.FamilyAt 179526 M Γ) (hi:M.overhead.toNat ≤ 3017)
    {b j:ℕ} (pos:1 ≤ b) (sm:b+1 < p) (G:ODE) (caps:ODECaps G b j) :
    (Γ.filter fun γ => fixedAt G (F.scalar γ) = 0).card ≤ odeFee b (min j (b+1)):=by
  have top: (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree ≠ 0:=by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr caps.1)
  have size:=caps.2.2 _ _ top
  have lifted:ODECaps G (b+1) (min j (b+1)):=
    ⟨caps.1,le_min caps.2.1 (by omega),fun x y h => (caps.2.2 x y h).trans (Nat.le_succ _)⟩
  exact ode_total (T:=Γ.filter fun γ => fixedAt G (F.scalar γ) = 0) F hi
    (filter_subset ..) (by omega) sm (min_le_right ..)
    G lifted (fun _ m => (mem_filter.mp m).2)

theorem costs_of (F:P1.FamilyAt 179526 M Γ) (hi:M.overhead.toNat ≤ 3017)
    {cap v:Box} (sm:cap 2 + 1 < p)
    (base:1 ≤ v 0 ∧ p+1 ≤ v 2 ∧ 1 ≤ v 3)
    (price: ∀ b j,1 ≤ b → b ≤ cap 2 → j ≤ cap 1 → j ≤ b+1 →
      odeFee b j ≤ v 1*j + v 2*b):Part31.FixedCosts F cap v:=by
  refine ⟨base.1,base.2.1,base.2.2,?_⟩
  intro b j hb hj G caps
  by_cases z:b = 0
  · subst b
    have none: (Γ.filter fun γ => fixedAt G (F.scalar γ) = 0) = ∅ :=by
      ext x
      simp [constant_ode caps]
    rw [none,card_empty]
    exact Nat.zero_le _
  exact (ode_fee F hi (by omega) (by omega) G caps).trans
    ((price b _ (by omega) hb ((min_le_left ..).trans hj) (min_le_right ..)).trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left ..)) le_rfl))

private theorem fixed_polynomial {b j:ℕ} (pos:1 ≤ b) :
    odeFee b j ≤ (4 + 391595*(b+2))*j + (b+4+391595*(j+3))*b:=by
  unfold odeFee
  nlinarith only [pos,Nat.mul_le_mul_left j (Nat.sub_le (b+1) j),Nat.zero_le j]
private theorem rate_data (x y z:ℕ) :
    let v:Box:= ![1,x,max z y,1]
    (1 ≤ v 0 ∧ z ≤ v 2 ∧ 1 ≤ v 3) ∧ x ≤ v 1 ∧ y ≤ v 2:=
  ⟨⟨Nat.le_refl 1,le_max_left z y,Nat.le_refl 1⟩,Nat.le_refl x,le_max_right z y⟩

private theorem rate_bounds (cap:Box) :
    (1 ≤ fixedRate cap 0 ∧ p+1 ≤ fixedRate cap 2 ∧ 1 ≤ fixedRate cap 3) ∧
    4 + 391595*(cap 2+2) ≤ fixedRate cap 1 ∧
    cap 2+4+391595*(cap 1+3) ≤ fixedRate cap 2:=
  rate_data (4 + 391595*(cap 2+2)) (cap 2+4+391595*(cap 1+3)) (p+1)

private theorem rate_mono {b j B J:ℕ} (hb:b ≤ B) (hj:j ≤ J) :
    4 + 391595*(b+2) ≤ 4 + 391595*(B+2) ∧
    b+4+391595*(j+3) ≤ B+4+391595*(J+3):=
  ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hb 2)) _,
    Nat.add_le_add (Nat.add_le_add_right hb 4)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hj 3))⟩

theorem fixed_estimate (F:P1.FamilyAt 179526 M Γ) (hi:M.overhead.toNat ≤ 3017) :
    FixedEstimate F:=by
  intro cap small
  have sm:cap 2 + 1 < p:=Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (small 2) 1) (by decide)
  obtain ⟨base,one,two⟩:=rate_bounds cap
  refine costs_of (v:=fixedRate cap) F hi sm base ?_
  intro b j pos hb hj _
  obtain ⟨r,t⟩:=rate_mono hb hj
  exact (fixed_polynomial (j:=j) pos).trans
    (Nat.add_le_add (Nat.mul_le_mul_right j (r.trans one)) (Nat.mul_le_mul_right b (t.trans two)))

abbrev Sharp (C v:Box):Prop:=
  1 ≤ v 0 ∧ p+1 ≤ v 2 ∧ 1 ≤ v 3 ∧ 0 < C 2 ∧ C 2+1 < p ∧ 5*C 1 ≤ 3*C 2 ∧
  313276*C 2 + 783190 ≤ v 1 ∧
  (C 2+4)*C 2 + 469914*C 2*C 1 ≤ v 2*C 2 + 391595*C 1*C 1

private theorem sharp_poly {B J v w b j:ℕ} (bp:0 < B) (lim:5*J ≤ 3*B)
    (vp:313276*B+783190 ≤ v)
    (wp: (B+4)*B + 469914*B*J ≤ w*B + 391595*J*J)
    (pos:1 ≤ b) (bb:b ≤ B) (jj:j ≤ J) (fit:j ≤ b+1) :
    odeFee b j ≤ v*j+w*b:=by
  have id:j*((b+1)-j) + j*j = j*(b+1):=by
    rw [← Nat.mul_add,Nat.sub_add_cancel fit]
  have t:391595*(J+j) ≤ 469914*B:=by omega
  have n:469914*B*j + 391595*J*J ≤ 469914*B*J + 391595*j*j:=by
    have inc:=Nat.mul_le_mul_left (J-j) t
    have add:=Nat.sub_add_cancel jj
    have lhs:=congrArg (fun z => z * (391595*(J+j))) add
    have rhs:=congrArg (fun z => z * (469914*B)) add
    linarith only [inc,lhs,rhs]
  have c:=Nat.mul_le_mul_right (B*j) vp
  have d:=Nat.mul_le_mul_right b wp
  have e:=Nat.mul_le_mul_right (313276*B*j+391595*j*j+B*b) bb
  have f:=Nat.mul_le_mul_left B (show 2*b+1 ≤ 4*b by omega)
  refine Nat.le_of_mul_le_mul_left ?_ bp
  unfold odeFee
  linarith only [Nat.mul_le_mul_right b n,c,d,e,f,congrArg (fun z => B*z) id]

theorem sharp_fixed (F:P1.FamilyAt 179526 M Γ) (hi:M.overhead.toNat ≤ 3017)
    {cap v:Box} (q:Sharp cap v):Part31.FixedCosts F cap v:=by
  obtain ⟨a,b,c,d,e,f,g,h⟩:=q
  exact costs_of F hi e ⟨a,b,c⟩ (fun _ _ => sharp_poly d f g h)

end Fixed

end
end Koala6980.Join04
