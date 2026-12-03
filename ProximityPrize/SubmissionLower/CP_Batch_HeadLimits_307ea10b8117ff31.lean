import ProximityPrize.SubmissionLower.CP_Batch_CubicHelperFree_1e15e2c3575bdc46
import ProximityPrize.SubmissionLower.CP_CubicPowerRules

/- Transported from Checkpoint.HeadLimits. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace Checkpoint.HeadLimits
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (Jet L shapeSum)
open K1_14_1 (PoleData CRTLift centerEval)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (rectDebit area rectComplete)
open Research6966
open HelperAvoidance (debitAt rectSlots power)
open LightRows (head box A top nodes pole)
open Lower6960.PrefixRows (Common)

private def a (i : Fin 11) : ℕ := ![2,1,2,3,3,8,3,4,5,6,7] i
private def b (i : Fin 11) : ℕ := ![1,1,2,2,3,1,1,1,1,1,1] i
private def u (i : Fin 11) : ℕ := ![81,87,13,2,1,1,73,65,53,38,18] i
private def weight (i : Fin 11) : ℕ := ![257485,128742,257484,386226,386226,1029936,386228,514971,643714,772457,901200] i
private def ends (i : Fin 11) : List ℕ := ![[2303,2328],[2300,2320,2328],[2298,2312,2328],
  [2295,2298,2308,2328],[2328],[2328],[2295,2298,2308,2328],[2304,2328],
  [2298,2312,2328],[2301,2325,2328],[2299,2316,2328]] i
private def slots (i : Fin 11) (k : ℕ) := PowerBox.balanced (box 0+box 1+2-k*u i)

private theorem slot_cap (i : Fin 11) {f : Jet} (lower : u i≤seedDegree f) (k : ℕ) :
    rectSlots box (PadeNativeQuotient.axis f) k≤slots i k := by
  unfold rectSlots
  split
  · rename_i fits
    have first := fits 0
    have second := fits 1
    have sum := Nat.mul_le_mul_left k (lower.trans (PowerBox.seed_sum f))
    rw [Nat.mul_add] at sum
    unfold slots
    apply PowerBox.balanced_le
    change box 0-k*PadeNativeQuotient.axis f 0+1+(box 1-k*PadeNativeQuotient.axis f 1+1)≤_
    omega
  · exact Nat.zero_le _

private def Positive (i : Fin 11) (l r : ℕ) : Prop :=
  area box*nodes+r*(box 0+box 1+2)*pole+
    HelperWindowIntervals.bound head A 10 l r (a i) (b i) (weight i) 143 (slots i) <
    area box*HelperWindowPrefix.volume (top r) head.B head.J (131071-l)
private instance (i : Fin 11) (l r : ℕ) : Decidable (Positive i l r) := by unfold Positive; infer_instance
private def Cover (i : Fin 11) (l : ℕ) : List ℕ→Prop
  | [] => l=2329
  | r::t => l≤r ∧ r≤2328 ∧ Positive i l r ∧ Cover i (r+1) t
private instance (i : Fin 11) (l : ℕ) (xs : List ℕ) : Decidable (Cover i l xs) := by
  induction xs generalizing l with
  | nil => change Decidable (l=2329); infer_instance
  | cons r t ih =>
    change Decidable (l≤r ∧ r≤2328 ∧ Positive i l r ∧ Cover i (r+1) t)
    letI := ih (r+1)
    infer_instance
private theorem select_interval (i : Fin 11) {xs : List ℕ} {l h : ℕ}
    (ok : Cover i l xs) (lo : l≤h) (hi : h≤2328) :
    ∃ x y, x≤h ∧ h≤y ∧ y≤2328 ∧ Positive i x y := by
  induction xs generalizing l with
  | nil => change l=2329 at ok; omega
  | cons r t ih =>
    obtain ⟨_,safe,now,later⟩ := ok
    by_cases stop : h≤r
    · exact ⟨l,r,lo,stop,safe,now⟩
    · exact ih later (by omega)
private theorem checked (i : Fin 11) : Cover i 2295 (ends i) := by fin_cases i <;> decide +kernel

private theorem exclude {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) (i : Fin 11) {f : Jet} (F : HelperPhysicalModel.Model crt f)
    (nz : f≠0) (ord : a i≤jetDegree f) (sl : b i≤f.natDegree) (sd : u i≤seedDegree f)
    (phys : weight i≤RawPhysicalDegree.weight (131071-h) (131071-h-1) F.raw)
    (forced : ∀ W<top h, ∀ P∈rectComplete crt word head W box, f^power (top h) h W∣centerEval P) : False := by
  have ⟨l,r,lh,hr,last,cert⟩ := select_interval i (checked i) lo hi
  have bs : 0<b i := by fin_cases i <;> decide
  have cut := HelperWindowIntervals.positive head A 10 l r h (a i) (b i) (weight i) 143
    (area box) (box 0+box 1+2) nodes pole (slots i) (by omega) lh hr (by change 143<131071-r; omega)
    (fun k hk=>Or.inr (Or.inr (by change 143<k*b i; exact hk.trans_le (Nat.le_mul_of_pos_right k bs)))) cert
  have small : ∀ W, debitAt head h (top h) W (a i) (b i) (weight i) (rectSlots box (PadeNativeQuotient.axis f))≤
      debitAt head h (top h) W (a i) (b i) (weight i) (slots i) :=
    fun W=>Nat.mul_le_mul_left _ (slot_cap i sd _)
  apply HelperAvoidance.rect_contradiction (by omega) (by omega) crt word head box
    (PadeNativeQuotient.axis f) F nz ord sl phys (fun _=>le_rfl) (by decide) (by decide)
    (by unfold top HelperWindowIntervals.cutoff head A; dsimp; omega)
    (by unfold top HelperWindowIntervals.cutoff head A; dsimp; omega)
    LightRows.rank_nodes.le LightRows.rank_poles _ forced
  exact (Nat.add_le_add_left (sum_le_sum (fun W _=>small W)) _).trans_lt cut

/-- At the actual rectangular head every slope-linear quadratic common
factor fits the native 80-seed tariff, without selection on a larger space. -/
theorem quadratic_seed {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) {G : Jet} (q : Common (LightRows.space crt word) G)
    (one : G.natDegree=1) (two : 2≤jetDegree G) : seedDegree G≤80 := by
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt q.1 q.2.1
  have w := HelperWeightCap.weight_lower phys q.1.ne_zero (131071-h) (by omega)
  rw [one] at w
  have bound := (Nat.mul_le_mul_left (131071-h) two).trans w
  by_contra! high
  apply exclude crt word lo hi 0 phys q.1.ne_zero two (by change 1≤G.natDegree; omega) high
    (by change 257485≤_; omega)
  intro W hw P member
  exact RectangularHelperShift.common_power (by omega) hw crt word head box q.1 q.2.1 q.2.2.1
    (by decide) q.2.2.2 P member

#print axioms quadratic_seed

theorem affine_seed {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) {G : Jet} (q : Common (LightRows.space crt word) G)
    (one : G.natDegree=1) (order : jetDegree G=1) : seedDegree G≤86 := by
  obtain ⟨phys⟩ := HelperPhysicalModel.exists_model crt q.1 q.2.1
  have w := HelperWeightCap.weight_lower phys q.1.ne_zero (131071-h) (by omega)
  rw [one,order] at w
  by_contra! high
  apply exclude crt word lo hi 1 phys q.1.ne_zero order.ge one.ge high
    (by change 128742≤_; omega)
  intro W hw P member
  exact RectangularHelperShift.common_power (by omega) hw crt word head box q.1 q.2.1 q.2.2.1
    (by decide) q.2.2.2 P member

private theorem slope_le {G : Jet} (nz : G≠0) : G.natDegree≤jetDegree G := by
  have cf : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree≠0 := by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have := (K1_14_2_2_2_1.jetDegree_le G _).mp le_rfl _ _ cf
  omega

private theorem seed_pos {V : Submodule K1_14.FX Jet} {G : Jet} (g : Common V G) :
    0<seedDegree G := by
  obtain ⟨j,k,large⟩ := g.2.2.1
  exact large.trans_le ((K1_14_2_2_2_1.seedDegree_le G _).mp le_rfl j k)

private theorem large_product {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) {J : Jet} (M : HelperPhysicalModel.Model crt J) (nz : J≠0)
    (ord : 3≤jetDegree J) (sl : 2≤J.natDegree) (sd : 2≤seedDegree J)
    (force : ∀ W<top h,∀ P∈rectComplete crt word head W box,J^power (top h) h W∣centerEval P) : False := by
  have raw := HelperWeightCap.weight_lower M nz (131071-h) (by omega)
  have coeff := slope_le nz
  have eq : (131071-h-1)*jetDegree J+jetDegree J=(131071-h)*jetDegree J := by
    rw [←Nat.succ_mul,show (131071-h-1).succ=131071-h by omega]
  have lower := Nat.mul_le_mul_left (131071-h-1) ord
  exact exclude crt word lo hi 3 M nz ord sl sd (by change 386226≤_; omega) force

private theorem common_power {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (hp : 0<h) {G : Jet} (g : Common (LightRows.space crt word) G) {W : ℕ} (hw : W<top h)
    {P} (mem : P∈rectComplete crt word head W box) : G^power (top h) h W∣centerEval P :=
  RectangularHelperShift.common_power hp hw crt word head box g.1 g.2.1 g.2.2.1
    (by decide) g.2.2.2 P mem

/-- Two distinct common factors on these rows must both be affine in the
ordinate and of slope degree one. Together their seed degrees cost at most twelve. -/
theorem pair {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) {G H : Jet}
    (g : Common (LightRows.space crt word) G) (q : Common (LightRows.space crt word) H)
    (cop : IsRelPrime G H) :
    G.natDegree=1 ∧ H.natDegree=1 ∧ jetDegree G=1 ∧ jetDegree H=1 ∧ seedDegree G+seedDegree H≤12 := by
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model crt g.1 g.2.1
  obtain ⟨N⟩ := HelperPhysicalModel.exists_model crt q.1 q.2.1
  have nz := mul_ne_zero g.1.ne_zero q.1.ne_zero
  have y := K1_14_2_2_2_1.jetDegree_mul g.1.ne_zero q.1.ne_zero
  have v := K1_14_2_2_2_1.seedDegree_mul g.1.ne_zero q.1.ne_zero
  have d := natDegree_mul g.1.ne_zero q.1.ne_zero
  have p := g.2.1
  have s := q.2.1
  have l := slope_le g.1.ne_zero
  have r := slope_le q.1.ne_zero
  have sg := seed_pos g
  have sh := seed_pos q
  have force W (hw : W<top h) P (mem : P∈rectComplete crt word head W box) :=
    Lower6960.HelperPrefix.product_power cop (common_power crt word (by omega) g hw mem) (common_power crt word (by omega) q hw mem)
  have tiny : jetDegree (G*H)≤2 := by
    by_contra! no
    exact large_product crt word lo hi (M.mul N) nz no (by omega) (by omega) force
  have seed : seedDegree (G*H)≤12 := by
    by_contra! no
    have raw := HelperWeightCap.weight_lower (M.mul N) nz (131071-h) (by omega)
    have w := Nat.mul_le_mul_left (131071-h) (show 2≤jetDegree (G*H) by omega)
    exact exclude crt word lo hi 2 (M.mul N) nz (by change 2≤_; omega) (by change 2≤_; omega) no
      (by change 257484≤_; omega) force
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem no_third {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) {G H J : Jet}
    (g : Common (LightRows.space crt word) G) (q : Common (LightRows.space crt word) H)
    (j : Common (LightRows.space crt word) J) (cop : IsRelPrime G H)
    (left : IsRelPrime G J) (right : IsRelPrime H J) : False := by
  classical
  letI : UniqueFactorizationMonoid K1_14.Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  letI : UniqueFactorizationMonoid K1_14.Equation := Polynomial.uniqueFactorizationMonoid (D:=K1_14.Seeds)
  letI : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=K1_14.Equation)
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model crt g.1 g.2.1
  obtain ⟨N⟩ := HelperPhysicalModel.exists_model crt q.1 q.2.1
  obtain ⟨U⟩ := HelperPhysicalModel.exists_model crt j.1 j.2.1
  have nz := mul_ne_zero g.1.ne_zero q.1.ne_zero
  have live := mul_ne_zero nz j.1.ne_zero
  have d : 3≤((G*H)*J).natDegree := by
    rw [natDegree_mul nz j.1.ne_zero,natDegree_mul g.1.ne_zero q.1.ne_zero]
    have := g.2.1; have := q.2.1; have := j.2.1; omega
  have v : 2≤seedDegree ((G*H)*J) := by
    rw [K1_14_2_2_2_1.seedDegree_mul nz j.1.ne_zero,K1_14_2_2_2_1.seedDegree_mul g.1.ne_zero q.1.ne_zero]
    have := seed_pos g; have := seed_pos q; omega
  apply large_product crt word lo hi ((M.mul N).mul U) live (d.trans (slope_le live)) (by omega) v
  intro W hw Q mem
  apply Lower6960.HelperPrefix.product_power (IsRelPrime.mul_left_iff.mpr ⟨left,right⟩)
  · exact Lower6960.HelperPrefix.product_power cop (common_power crt word (by omega) g hw mem) (common_power crt word (by omega) q hw mem)
  · exact common_power crt word (by omega) j hw mem

/-- The individual degree limits on each nonlinear single-prime alternative. -/
theorem limits {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2295≤h) (hi : h≤2328) {G : Jet} (g : Common (LightRows.space crt word) G) :
    G.natDegree≤2 ∧ jetDegree G≤7 ∧
      (G.natDegree=2 → seedDegree G≤12 ∧ (3≤jetDegree G → seedDegree G≤1)) ∧
      (G.natDegree=1 →
        (3≤jetDegree G → seedDegree G≤72) ∧ (4≤jetDegree G → seedDegree G≤64) ∧
        (5≤jetDegree G → seedDegree G≤52) ∧ (6≤jetDegree G → seedDegree G≤37) ∧
        (7≤jetDegree G → seedDegree G≤17)) := by
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model crt g.1 g.2.1
  have sl := slope_le g.1.ne_zero
  have raw := HelperWeightCap.weight_lower M g.1.ne_zero (131071-h) (by omega)
  have expand : (131071-h-1)*jetDegree G+jetDegree G=(131071-h)*jetDegree G := by
    rw [←Nat.succ_mul,show (131071-h-1).succ=131071-h by omega]
  have sd := seed_pos g
  have pos := g.2.1
  have excluded (i : Fin 11) (y : a i≤jetDegree G) (s : b i≤G.natDegree) (v : u i≤seedDegree G)
      (w : weight i≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw) : False :=
    exclude crt word lo hi i M g.1.ne_zero y s v w
      (fun _ hw _ mem=>common_power crt word (by omega) g hw mem)
  have generic (d : ℕ) (bound : d≤jetDegree G) :
      (131071-2328-1)*d≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
    have := Nat.mul_le_mul (show 131071-2328-1≤131071-h-1 by omega) bound
    omega
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! high
    have count : 3≤G.natDegree := by omega
    exact excluded 4 (count.trans sl) count sd (generic 3 (count.trans sl))
  · by_contra! high
    exact excluded 5 high pos sd (generic 8 high)
  · intro two
    refine ⟨?_,?_⟩
    · by_contra! high
      have lower : 2≤jetDegree G := two.ge.trans sl
      exact excluded 2 lower two.ge high (generic 2 lower)
    · intro lower
      by_contra! high
      exact excluded 3 lower two.ge high (generic 3 lower)
  · intro one
    have bound (i : Fin 11) (bs : b i=1) (wt : weight i=(131071-2328)*a i-1)
        (grade : a i≤jetDegree G) : seedDegree G<u i := by
      by_contra! high
      have f := Nat.mul_le_mul (show 131071-2328≤131071-h by omega) grade
      exact excluded i grade (bs ▸ one.ge) high (by rw [wt]; omega)
    exact ⟨fun h=>Nat.le_of_lt_succ (bound 6 rfl rfl h), fun h=>Nat.le_of_lt_succ (bound 7 rfl rfl h),
      fun h=>Nat.le_of_lt_succ (bound 8 rfl rfl h), fun h=>Nat.le_of_lt_succ (bound 9 rfl rfl h),
      fun h=>Nat.le_of_lt_succ (bound 10 rfl rfl h)⟩

#print axioms limits

#print axioms pair
#print axioms no_third
end
end Checkpoint.HeadLimits

end PackedOriginalSource

/- Transported from Checkpoint.NeckLimits. -/
section PackedOriginalSource



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace Checkpoint.NeckLimits
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (Jet L shapeSum)
open K1_14_1 (PoleData CRTLift centerEval)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (rectDebit area rectComplete)
open Research6966
open HelperAvoidance (debitAt rectSlots power)
open LightRows (head box A top nodes pole)
open Lower6960.PrefixRows (Common)

private def a (i : Fin 6) : ℕ := ![2, 8, 1, 3, 4, 5] i
private def b (i : Fin 6) : ℕ := ![2, 1, 1, 1, 1, 1] i
private def u (i : Fin 6) : ℕ := ![1, 1, 81, 66, 57, 45] i
private def weight (i : Fin 6) : ℕ := ![257474, 1029896, 128737, 386213, 514951, 643689] i
private def slots (i : Fin 6) (k : ℕ) := PowerBox.balanced (box 0+box 1+2-k*u i)

private theorem slot_cap (i : Fin 6) {f : Jet} (lower : u i≤seedDegree f) (k : ℕ) :
    rectSlots box (PadeNativeQuotient.axis f) k≤slots i k := by
  unfold rectSlots
  split
  · rename_i fits
    have first := fits 0
    have second := fits 1
    have sum := Nat.mul_le_mul_left k (lower.trans (PowerBox.seed_sum f))
    rw [Nat.mul_add] at sum
    unfold slots
    apply PowerBox.balanced_le
    change box 0-k*PadeNativeQuotient.axis f 0+1+(box 1-k*PadeNativeQuotient.axis f 1+1)≤_
    omega
  · exact Nat.zero_le _

private def Positive (i : Fin 6) (l r : ℕ) : Prop :=
  area box*nodes+r*(box 0+box 1+2)*pole+
    HelperWindowIntervals.bound head A 10 l r (a i) (b i) (weight i) 143 (slots i) <
    area box*HelperWindowPrefix.volume (top r) head.B head.J (131071-l)
private instance (i : Fin 6) (l r : ℕ) : Decidable (Positive i l r) := by unfold Positive; infer_instance
private theorem checked (i : Fin 6) : Positive i 2329 2333 := by fin_cases i <;> decide +kernel

private theorem exclude {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2329≤h) (hi : h≤2333) (i : Fin 6) {f : Jet} (F : HelperPhysicalModel.Model crt f)
    (nz : f≠0) (ord : a i≤jetDegree f) (sl : b i≤f.natDegree) (sd : u i≤seedDegree f)
    (phys : weight i≤RawPhysicalDegree.weight (131071-h) (131071-h-1) F.raw)
    (forced : ∀ W<top h, ∀ P∈rectComplete crt word head W box, f^power (top h) h W∣centerEval P) : False := by
  have cert := checked i
  have bs : 0<b i := by fin_cases i <;> decide
  have cut := HelperWindowIntervals.positive head A 10 2329 2333 h (a i) (b i) (weight i) 143
    (area box) (box 0+box 1+2) nodes pole (slots i) (by omega) lo hi (by decide)
    (fun k hk=>Or.inr (Or.inr (by change 143<k*b i; exact hk.trans_le (Nat.le_mul_of_pos_right k bs)))) cert
  have small : ∀ W, debitAt head h (top h) W (a i) (b i) (weight i) (rectSlots box (PadeNativeQuotient.axis f))≤
      debitAt head h (top h) W (a i) (b i) (weight i) (slots i) :=
    fun W=>Nat.mul_le_mul_left _ (slot_cap i sd _)
  apply HelperAvoidance.rect_contradiction (by omega) (by omega) crt word head box
    (PadeNativeQuotient.axis f) F nz ord sl phys (fun _=>le_rfl) (by decide) (by decide)
    (by unfold top HelperWindowIntervals.cutoff head A; dsimp; omega)
    (by unfold top HelperWindowIntervals.cutoff head A; dsimp; omega)
    LightRows.rank_nodes.le LightRows.rank_poles _ forced
  exact (Nat.add_le_add_left (sum_le_sum (fun W _=>small W)) _).trans_lt cut

private theorem slope_le {G : Jet} (nz : G≠0) : G.natDegree≤jetDegree G := by
  have cf : (G.coeff G.natDegree).coeff G.leadingCoeff.natDegree≠0 := by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have := (K1_14_2_2_2_1.jetDegree_le G _).mp le_rfl _ _ cf
  omega

private theorem seed_pos {V : Submodule K1_14.FX Jet} {G : Jet} (g : Common V G) :
    0<seedDegree G := by
  obtain ⟨j,k,large⟩ := g.2.2.1
  exact large.trans_le ((K1_14_2_2_2_1.seedDegree_le G _).mp le_rfl j k)

/-- At these five heights any actual common helper is slope-linear. The width bounds
come from single intervals evaluated at the promoted source dimensions. -/
theorem limits {h : ℕ} {D : PoleData h} (crt : CRTLift D) (word : I→L)
    (lo : 2329≤h) (hi : h≤2333) {G : Jet} (g : Common (LightRows.space crt word) G) :
    G.natDegree=1 ∧ jetDegree G≤7 ∧ seedDegree G≤80 ∧
    (3≤jetDegree G → seedDegree G≤65) ∧ (4≤jetDegree G → seedDegree G≤56) ∧
    (5≤jetDegree G → seedDegree G≤44) := by
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model crt g.1 g.2.1
  have sl := slope_le g.1.ne_zero
  have sd := seed_pos g
  have pos := g.2.1
  have raw := HelperWeightCap.weight_lower M g.1.ne_zero (131071-h) (by omega)
  have expand : (131071-h-1)*jetDegree G+jetDegree G=(131071-h)*jetDegree G := by
    rw [←Nat.succ_mul,show (131071-h-1).succ=131071-h by omega]
  have forbid (i : Fin 6) (ord : a i≤jetDegree G) (s : b i≤G.natDegree) (v : u i≤seedDegree G)
      (w : weight i≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw) : False :=
    exclude crt word lo hi i M g.1.ne_zero ord s v w
      (fun W hw P mem=>RectangularHelperShift.common_power (by omega) hw crt word head box
        g.1 g.2.1 g.2.2.1 (by decide) g.2.2.2 P mem)
  have crude (d : ℕ) (en : d≤jetDegree G) :
      128737*d≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw := by
    have := Nat.mul_le_mul (show 128737≤131071-h-1 by omega) en
    omega
  have one : G.natDegree=1 := by
    by_contra hn
    have atLeast : 2≤G.natDegree := by omega
    exact forbid 0 (atLeast.trans sl) atLeast sd (crude 2 (atLeast.trans sl))
  have deg : jetDegree G≤7 := by
    by_contra! big
    exact forbid 1 big pos sd (crude 8 big)
  have price (i : Fin 6) (hs : b i=1) (hw : weight i=128738*a i-1) (grade : a i≤jetDegree G) :
      seedDegree G<u i := by
    by_contra! high
    have lb := Nat.mul_le_mul (show 128738≤131071-h by omega) grade
    exact forbid i grade (hs ▸ one.ge) high (by rw [hw]; omega)
  exact ⟨one,deg,Nat.le_of_lt_succ (price 2 rfl rfl (one.ge.trans sl)),
    fun h=>Nat.le_of_lt_succ (price 3 rfl rfl h),fun h=>Nat.le_of_lt_succ (price 4 rfl rfl h),
    fun h=>Nat.le_of_lt_succ (price 5 rfl rfl h)⟩

#print axioms limits
end
end Checkpoint.NeckLimits

end PackedOriginalSource
