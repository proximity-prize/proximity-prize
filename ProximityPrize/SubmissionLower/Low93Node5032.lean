import ProximityPrize.SubmissionLower.Fast075
import ProximityPrize.SubmissionLower.Fast076

/-!
Multiplicity-5032 node-rank bounds and multiplicity-independent restoration lemma
for the 69.93 low window (`1..2411`, `A = 179,506`, `H = 34,203`), leaving shared
modules `Fast050`, `Fast074`, `Fast075`, `Fast076`, and `FrontBranch3` untouched.

Provenance & Credits:
- Multiplicity-5032 grade totals (`10861223999654`, `10861479166272`) and 250-wide
  middle window values adapted from `gunjoh001`'s Apache-2.0 submission
  `c11d6c77-7fbc-45c1-8195-5d4181863d49` (commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6).
- Multiplicity-independent restoration helper adapted from `K1_13_4_3_2` in `Fast075.lean`.
-/

set_option autoImplicit false
set_option Elab.async false

namespace Low93Node5032

section Grades5032
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_2 Finset
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem totalAt_add_5032 (s a b : ℕ) :
    K1_13_4_2_2_5.totalAt 5032 s (a + b) =
      K1_13_4_2_2_5.totalAt 5032 s a + K1_13_4_2_2_5.totalAt 5032 (s + a) b := by
  induction b with
  | zero => simp [K1_13_4_2_2_5.totalAt]
  | succ b ih =>
    change K1_13_4_2_2_5.totalAt 5032 s (a + b) + K1_13_4_2_2_5.offsetTotalAt 5032 (s + (a + b)) =
      K1_13_4_2_2_5.totalAt 5032 s a +
        (K1_13_4_2_2_5.totalAt 5032 (s + a) b + K1_13_4_2_2_5.offsetTotalAt 5032 (s + a + b))
    rw [ih, Nat.add_assoc s a b, add_assoc]

private theorem win0  : K1_13_4_2_2_5.totalAt 5032 0    250 = 95081113000  := by decide +kernel
private theorem win1  : K1_13_4_2_2_5.totalAt 5032 250  250 = 270227925500 := by decide +kernel
private theorem win2  : K1_13_4_2_2_5.totalAt 5032 500  250 = 423409305575 := by decide +kernel
private theorem win3  : K1_13_4_2_2_5.totalAt 5032 750  250 = 537897297797 := by decide +kernel
private theorem win4  : K1_13_4_2_2_5.totalAt 5032 1000 250 = 594520138900 := by decide +kernel
private theorem win5  : K1_13_4_2_2_5.totalAt 5032 1250 250 = 604398793250 := by decide +kernel
private theorem win6  : K1_13_4_2_2_5.totalAt 5032 1500 250 = 578295246375 := by decide +kernel
private theorem win7  : K1_13_4_2_2_5.totalAt 5032 1750 250 = 525041308875 := by decide +kernel
private theorem win8  : K1_13_4_2_2_5.totalAt 5032 2000 250 = 453426043250 := by decide +kernel
private theorem win9  : K1_13_4_2_2_5.totalAt 5032 2250 250 = 372373871400 := by decide +kernel
private theorem win10 : K1_13_4_2_2_5.totalAt 5032 2500 250 = 289580483784 := by decide +kernel
private theorem win11 : K1_13_4_2_2_5.totalAt 5032 2750 250 = 210363244500 := by decide +kernel
private theorem win12 : K1_13_4_2_2_5.totalAt 5032 3000 250 = 145557432000 := by decide +kernel
private theorem win13 : K1_13_4_2_2_5.totalAt 5032 3250 250 = 95665682000  := by decide +kernel
private theorem win14 : K1_13_4_2_2_5.totalAt 5032 3500 250 = 58734869500  := by decide +kernel
private theorem win15 : K1_13_4_2_2_5.totalAt 5032 3750 250 = 32811869500  := by decide +kernel
private theorem win16 : K1_13_4_2_2_5.totalAt 5032 4000 250 = 15943557000  := by decide +kernel
private theorem win17 : K1_13_4_2_2_5.totalAt 5032 4250 250 = 6176807000   := by decide +kernel
private theorem win18 : K1_13_4_2_2_5.totalAt 5032 4500 250 = 1558494500   := by decide +kernel
private theorem win19 : K1_13_4_2_2_5.totalAt 5032 4750 250 = 135494500    := by decide +kernel
private theorem win20 : K1_13_4_2_2_5.totalAt 5032 5000 32  = 27744        := by decide +kernel

private theorem total5032_windows (s width n : ℕ) :
    K1_13_4_2_2_5.totalAt 5032 s (n * width) =
      ∑ i ∈ Finset.range n, K1_13_4_2_2_5.totalAt 5032 (s + i * width) width := by
  induction n with
  | zero => simp [K1_13_4_2_2_5.totalAt]
  | succ n ih => rw [Nat.succ_mul, totalAt_add_5032, Finset.sum_range_succ, ih]

private theorem total5032_5032 : K1_13_4_2_2_5.totalAt 5032 0 5032 = 5311199005950 := by
  rw [show (5032 : ℕ) = 5000 + 32 by decide, totalAt_add_5032, Nat.zero_add, win20,
    show (5000 : ℕ) = 20 * 250 by decide, total5032_windows 0 250 20]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMul, Nat.zero_add,
    win0, win1, win2, win3, win4, win5, win6, win7, win8, win9,
    win10, win11, win12, win13, win14, win15, win16, win17, win18, win19]
  norm_num

private theorem first5032 :
    ∃ p : ℕ → ℕ → Powers, (∑ j ∈ range 1151, gradeBound p j 5032) ≤ 1062404344032 :=
  K1_13_4_2_2_3.first_grades 5032 (by decide) 1062404344032 (by decide)

private theorem second5032 :
    ∃ p : ℕ → ℕ → Powers, (∑ j ∈ range 1149, gradeBound p (1151 + j) 5032) ≤ 4122899889993 :=
  K1_13_4_2_2_4.second_grades 5032 (by decide) 4122899889993 (by decide +kernel)

private theorem middle5032 :
    ∃ p : ℕ → ℕ → Powers, (∑ j ∈ range 2732, gradeBound p (2300 + j) 5032) ≤ 5311199005950 :=
  K1_13_4_2_2_5.middle_grades 5032 (by decide) 5311199005950 total5032_5032.le

private theorem high5032_first :
    ∃ p : ℕ → ℕ → Powers, (∑ j ∈ range 1758, gradeBound p (5032 + j) 5032) ≤ 364720759679 :=
  K1_13_4_2_2_6.high_grades 5032 1758 364720759679 (by decide) (by decide +kernel)

private theorem high5032_second :
    ∃ p : ℕ → ℕ → Powers, (∑ j ∈ range 1789, gradeBound p (5032 + j) 5032) ≤ 364975926297 :=
  K1_13_4_2_2_6.high_grades 5032 1789 364975926297 (by decide) (by decide +kernel)

private theorem join_grades {m n r s : ℕ}
    (h₁ : ∃ p : ℕ → ℕ → Powers, (∑ j ∈ range m, gradeBound p j 5032) ≤ r)
    (h₂ : ∃ p : ℕ → ℕ → Powers, (∑ j ∈ range n, gradeBound p (m + j) 5032) ≤ s) :
    ∃ p : ℕ → ℕ → Powers, (∑ j ∈ range (m + n), gradeBound p j 5032) ≤ r + s := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  let p : ℕ → ℕ → Powers := fun q => if q < m then p₁ q else p₂ q
  have left : (∑ j ∈ range m, gradeBound p j 5032) = ∑ j ∈ range m, gradeBound p₁ j 5032 := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simp [gradeBound, p, hj']
  have right : (∑ j ∈ range n, gradeBound p (m + j) 5032) =
      ∑ j ∈ range n, gradeBound p₂ (m + j) 5032 := by
    apply sum_congr rfl
    intro j _
    have hj : ¬ m + j < m := by omega
    simp [gradeBound, p, hj]
  refine ⟨p, ?_⟩
  rw [sum_range_add, left, right]
  exact Nat.add_le_add hp₁ hp₂

private structure GradeReceipt (start count budget : ℕ) : Prop where
  bound : ∃ p : ℕ → ℕ → Powers, (∑ j ∈ range count, gradeBound p (start + j) 5032) ≤ budget

private theorem receipt_iff {count budget : ℕ} :
    GradeReceipt 0 count budget ↔
      ∃ p : ℕ → ℕ → Powers, (∑ j ∈ range count, gradeBound p j 5032) ≤ budget := by
  constructor
  · intro h; simpa only [Nat.zero_add] using h.bound
  · intro h; exact ⟨by simpa only [Nat.zero_add] using h⟩

private theorem join_receipts {m n r s count budget : ℕ}
    (left : GradeReceipt 0 m r) (right : GradeReceipt m n s)
    (count_eq : m + n = count) (budget_eq : r + s = budget) :
    GradeReceipt 0 count budget := by
  subst count; subst budget
  exact receipt_iff.mpr (join_grades (receipt_iff.mp left) right.bound)

private theorem base5032 : GradeReceipt 0 5032 10496503239975 := by
  have h0 : GradeReceipt 0 1151 1062404344032 := receipt_iff.mpr first5032
  have h1 : GradeReceipt 1151 1149 4122899889993 := ⟨second5032⟩
  have h2 : GradeReceipt 2300 2732 5311199005950 := ⟨middle5032⟩
  have h01 : GradeReceipt 0 2300 5185304234025 := join_receipts h0 h1 (by decide) (by decide)
  exact join_receipts h01 h2 (by decide) (by decide)

theorem grade5032_first :
    ∃ p : ℕ → ℕ → Powers, (∑ q ∈ range 6790, gradeBound p q 5032) ≤ 10861223999654 :=
  receipt_iff.mp (join_receipts base5032 ⟨high5032_first⟩ (by decide) (by decide))

theorem grade5032_second :
    ∃ p : ℕ → ℕ → Powers, (∑ q ∈ range 6821, gradeBound p q 5032) ≤ 10861479166272 :=
  receipt_iff.mp (join_receipts base5032 ⟨high5032_second⟩ (by decide) (by decide))

def nodeRank5032 : Bank → ℕ
  | .first => 10861223999654
  | .second => 10861479166272

theorem bank_bound5032 (b : Bank) :
    ∃ p : ℕ → ℕ → Powers, (∑ q ∈ range (b.box.b + 1), gradeBound p q 5032) ≤ nodeRank5032 b := by
  cases b
  · exact grade5032_first
  · exact grade5032_second

theorem cappedRange_le_nodeRank5032 (b : Bank) :
    Module.finrank Geom (cappedRange b.box.b 5032) ≤ nodeRank5032 b := by
  obtain ⟨p, hp⟩ := bank_bound5032 b
  apply (cappedRange_le_sum (m := 5032) b.box.b (fun q k => blockBound q (offset k) (p q k) 5032) ?_).trans hp
  intro q hq k hk
  have hB : b.box.b + 1 ≤ 6821 := by cases b <;> decide
  exact (rank_originBlock_le_plane q k 5032).trans
    (plane_rank_le (m := 5032) K1_13_4_2_2_1.proof (K1_13_4_2_2_2.proof 5032) (hq.trans_le hB) hk (p q k))

end Grades5032

section Source5032Def
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2
open scoped Polynomial

def Source5032 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (a : Shape) (t : ℕ) (F : PhysicalRow) : Prop :=
  Caps a F ∧ TrueCut P.H.natDegree (t + (a.b + a.j) * P.H.natDegree) F ∧
    PhysicalContact w F 5032 ∧
    (MvPolynomial.C (liftX P.H)) ^ (a.b + a.j) ∣ restore P L F

end
end Source5032Def

section Restore5032
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_3
open scoped Polynomial BigOperators
private def restoreVars {R : Type*} [CommRing R] (z : R) (H res : (Polynomial R)) :
    SeedVar → MvPolynomial (Fin 3) (Polynomial R) :=
  fun i => i.elim (MvPolynomial.C (Polynomial.C z)) (fun j =>
    MvPolynomial.C (Polynomial.hasseDeriv j.val res) +
      ∑ k : Fin 3, if k.val ≤ j.val then
        MvPolynomial.C (Polynomial.hasseDeriv (j.val - k.val) H) * MvPolynomial.X k
      else 0)
private def restoreWith {R : Type*} [CommRing R] (f : Geom →+* R)
    (z : R) (H res : (Polynomial R)) : PhysicalRow →+* MvPolynomial (Fin 3) (Polynomial R) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom f))
    (restoreVars z H res)
private theorem map_restoreWith {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (f : Geom →+* R) (z : R) (H res : (Polynomial R)) (F : PhysicalRow) :
    MvPolynomial.map (Polynomial.mapRingHom g) (restoreWith f z H res F) =
      restoreWith (g.comp f) (g z) (H.map g) (res.map g) F := by
  have he : (MvPolynomial.map (Polynomial.mapRingHom g)).comp (restoreWith f z H res) =
      restoreWith (g.comp f) (g z) (H.map g) (res.map g) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [restoreWith, Polynomial.map_map]
    · intro i
      cases i <;> simp [restoreWith, restoreVars, Polynomial.hasseDeriv_map, apply_ite]
  exact DFunLike.congr_fun he F
private theorem restoreAt_eq (H res : (Polynomial Geom)) (z : Geom) (F : PhysicalRow) :
    restoreAt H res z F = restoreWith (RingHom.id Geom) z H res F := by
  have he : (restoreJets H res).comp (atSeed (Polynomial.C z)) =
      restoreWith (RingHom.id Geom) z H res := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [restoreWith, atSeed, restoreJets]
    · intro i
      cases i <;> simp [restoreWith, restoreVars, atSeed, restoreJets, jet]
  exact DFunLike.congr_fun he F
private abbrev LocalSeed (d : (Polynomial Geom)) := Localization.Away d
private abbrev seedMap (d : (Polynomial Geom)) : (Polynomial Geom) →+* LocalSeed d := algebraMap _ _
private def seedLift {S : Type*} [Field S] {d : (Polynomial Geom)} (g : (Polynomial Geom) →+* S)
    (hg : g d ≠ 0) : LocalSeed d →+* S :=
  IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hg)
@[simp] private theorem seedLift_comp {S : Type*} [Field S] {d : (Polynomial Geom)}
    (g : (Polynomial Geom) →+* S) (hg : g d ≠ 0) :
    (seedLift g hg).comp (seedMap d) = g :=
  IsLocalization.Away.lift_comp d _
@[simp] private theorem seedLift_apply {S : Type*} [Field S] {d : (Polynomial Geom)}
    (g : (Polynomial Geom) →+* S) (hg : g d ≠ 0) (a : (Polynomial Geom)) :
    seedLift g hg (seedMap d a) = g a :=
  IsLocalization.Away.lift_eq d _ a
private theorem seedLift_injective {S : Type*} [Field S] {d : (Polynomial Geom)}
    (g : (Polynomial Geom) →+* S) (hg : g d ≠ 0) (hi : Function.Injective g) :
    Function.Injective (seedLift g hg) := by
  have hd : d ≠ 0 := fun h => hg (by simp [h])
  have ha : Function.Injective (seedMap d) :=
    IsLocalization.injective (LocalSeed d) (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  unfold seedLift IsLocalization.Away.lift
  exact (IsLocalization.lift_injective_iff _).mpr fun x y => ha.eq_iff.trans hi.eq_iff.symm
private def localResidue (n : (Polynomial (Polynomial Geom))) (d : (Polynomial Geom)) : (Polynomial (LocalSeed d)) :=
  Polynomial.C (IsLocalization.Away.invSelf d) * n.map (seedMap d)
private theorem map_localResidue {S : Type*} [Field S] {d : (Polynomial Geom)}
    (g : (Polynomial Geom) →+* S) (hg : g d ≠ 0) (n : (Polynomial (Polynomial Geom))) :
    (localResidue n d).map (seedLift g hg) = Polynomial.C ((g d)⁻¹) * n.map g := by
  have h := congrArg (seedLift g hg) (IsLocalization.Away.mul_invSelf (S := LocalSeed d) d)
  change seedLift g hg (seedMap d d * IsLocalization.Away.invSelf d) = seedLift g hg 1 at h
  rw [map_mul, map_one, seedLift_apply] at h
  simp [localResidue, Polynomial.map_map, eq_inv_of_mul_eq_one_right h]
private theorem specialized_dvd {Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    (r : ℕ) (F : PhysicalRow) (z : Geom) (hz : L.denominator.eval z ≠ 0)
    (hF : (MvPolynomial.C (liftX P.H)) ^ r ∣ restore P L F) :
    MvPolynomial.C (P.H ^ r) ∣
      restoreAt P.H (residueAt L.numerator L.denominator z) z F := by
  let d := L.denominator
  let f := (seedMap d).comp (Polynomial.C : Geom →+* (Polynomial Geom))
  let HH := P.H.map f
  let D := HH ^ r
  let A := restoreWith f (seedMap d Polynomial.X) HH (localResidue L.numerator d) F
  let gf : (Polynomial Geom) →+* GenericSeed := algebraMap _ _
  let ev := Polynomial.evalRingHom z
  let hg : gf d ≠ 0 := by
    intro h
    have hd : d = 0 :=
      (IsFractionRing.injective (Polynomial Geom) GenericSeed) (h.trans (map_zero _).symm)
    apply hz
    change d.eval z = 0
    simp [hd]
  let he : ev d ≠ 0 := hz
  let g := seedLift gf hg
  let e := seedLift ev he
  have hgf : g.comp f = algebraMap Geom GenericSeed := by
    dsimp only [g, f]
    rw [← RingHom.comp_assoc, seedLift_comp]
    exact (IsScalarTower.algebraMap_eq Geom (Polynomial Geom) GenericSeed).symm
  have hef : e.comp f = RingHom.id Geom := by
    dsimp only [e, f]
    rw [← RingHom.comp_assoc, seedLift_comp]
    apply RingHom.ext
    intro c
    change (Polynomial.C c).eval z = c
    simp
  have hgH : HH.map g = liftX P.H := by
    dsimp only [HH]
    rw [Polynomial.map_map, hgf, K1_13_4.liftX]
  have heH : HH.map e = P.H := by
    dsimp only [HH]
    rw [Polynomial.map_map, hef, Polynomial.map_id]
  have hgA : MvPolynomial.map (Polynomial.mapRingHom g) A = restore P L F := by
    dsimp only [A]
    rw [map_restoreWith, hgf, hgH]
    dsimp only [g]
    rw [seedLift_apply, map_localResidue]
    rfl
  have heA : MvPolynomial.map (Polynomial.mapRingHom e) A =
      restoreAt P.H (residueAt L.numerator d z) z F := by
    dsimp only [A]
    rw [map_restoreWith, hef, heH]
    dsimp only [e]
    rw [seedLift_apply, map_localResidue, restoreAt_eq]
    simp [ev, residueAt]
  have hD : D.Monic := ((P.monic.map f).pow r)
  have hgD : D.map g = (liftX P.H) ^ r := by
    dsimp only [D]
    rw [Polynomial.map_pow, hgH]
  have heD : D.map e = P.H ^ r := by
    dsimp only [D]
    rw [Polynomial.map_pow, heH]
  have hdvd : MvPolynomial.C D ∣ A := by
    apply (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro m
    have hm := (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp
      (show MvPolynomial.C (D.map g) ∣
          MvPolynomial.map (Polynomial.mapRingHom g) A by
        rw [hgA, hgD, map_pow]
        exact hF) m
    rw [MvPolynomial.coeff_map] at hm
    apply (Polynomial.modByMonic_eq_zero_iff_dvd hD).mp
    apply Polynomial.map_injective g (seedLift_injective gf hg (IsFractionRing.injective _ _))
    rw [Polynomial.map_modByMonic g hD, Polynomial.map_zero]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hD.map g)).mpr hm
  have h := map_dvd (MvPolynomial.map (Polynomial.mapRingHom e)) hdvd
  rw [MvPolynomial.map_C, heA] at h
  change MvPolynomial.C (D.map e) ∣ _ at h
  rwa [heD] at h
private def rawWeight (i : Fin 3) : ℕ := 131071 - i.val
private def trueWeight (h : ℕ) (i : SeedVar) : ℕ :=
  i.elim 0 (fun j => 131071 + h - j.val)
private theorem weight_eq_sum {σ : Type*} (m : σ →₀ ℕ) (w : σ → ℕ) :
    m.weight w = m.sum (fun i e => w i * e) := by
  rw [Finsupp.weight_apply]
  congr 1
  funext i e
  exact Nat.mul_comm _ _
private theorem restore_degree {H res : (Polynomial Geom)} (z : Geom) {B : ℕ} {F : PhysicalRow}
    (hres : res.natDegree ≤ H.natDegree) (hF : TrueCut H.natDegree B F) :
    restoreAt H res z F ∈ MvPolynomial.restrictJointDegree rawWeight B := by
  have hf : F ∈ MvPolynomial.restrictJointDegree (trueWeight H.natDegree) B :=
    MvPolynomial.mem_restrictJointDegree.mpr fun m hm => by
      have hw : m.weight (trueWeight H.natDegree) =
          m.sum (fun i e => i.elim 0 (fun j => (131071 + H.natDegree - j.val) * e)) := by
        rw [weight_eq_sum]
        congr 1
        funext i e
        cases i <;> simp [trueWeight]
      rw [hw]
      exact hF m (MvPolynomial.mem_support_iff.mpr hm)
  have hv (i : SeedVar) :
      restoreVars z H res i ∈
        MvPolynomial.restrictJointDegree rawWeight (trueWeight H.natDegree i) := by
    cases i with
    | none =>
      exact MvPolynomial.C_mem_restrictJointDegree _ (by simp)
    | some j =>
      change _ + _ ∈ MvPolynomial.restrictJointDegree rawWeight (131071 + H.natDegree - j.val)
      apply Submodule.add_mem
      · apply MvPolynomial.C_mem_restrictJointDegree
        have hj := j.isLt
        have hd := Polynomial.natDegree_hasseDeriv_le res j.val
        omega
      · apply Submodule.sum_mem
        intro k _
        by_cases hk : k.val ≤ j.val
        · rw [ite_eq_left hk]
          by_cases hd : j.val - k.val ≤ H.natDegree
          · apply MvPolynomial.restrictJointDegree_mono rawWeight _
              (MvPolynomial.mul_mem_restrictJointDegree
                (MvPolynomial.C_mem_restrictJointDegree rawWeight
                  (Polynomial.natDegree_hasseDeriv_le H (j.val - k.val)))
                (MvPolynomial.X_mem_restrictJointDegree rawWeight k le_rfl))
            have hj := j.isLt
            have hk' := k.isLt
            unfold rawWeight
            omega
          · rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ (Nat.lt_of_not_ge hd),
              map_zero, zero_mul]
            exact Submodule.zero_mem _
        · rw [ite_eq_right hk]
          exact Submodule.zero_mem _
  rw [restoreAt_eq, restoreWith]
  have he : (MvPolynomial.C.comp (Polynomial.mapRingHom (RingHom.id Geom))) =
      (MvPolynomial.C : (Polynomial Geom) →+* Row 3) := by
    apply RingHom.ext
    intro p
    change MvPolynomial.C (p.map (RingHom.id Geom)) = MvPolynomial.C p
    rw [Polynomial.map_id]
  rw [he, MvPolynomial.eval₂Hom_C_eq_bind₁]
  exact MvPolynomial.bind₁_mem_restrictJointDegree hv hf

theorem restore_of_source5032 {w Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    {box t F} (hF : Source5032 w P L box t F) {γ} (hγ : γ ∈ Γ) :
    ∃ Q : Row 3, RawCut t Q ∧
      restoreAt P.H (residueAt L.numerator L.denominator (P.z γ)) (P.z γ) F =
        MvPolynomial.C (P.H ^ (box.b + box.j)) * Q := by
  let z := P.z γ
  let res := residueAt L.numerator L.denominator z
  let r := box.b + box.j
  obtain ⟨Q, hQ⟩ := specialized_dvd P L r F z (L.regular γ hγ) hF.2.2.2
  refine ⟨Q, ?_, hQ⟩
  have hres : res.natDegree ≤ P.H.natDegree := by
    unfold res residueAt
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_map_le.trans L.small.le)
  have hbound := restore_degree z hres hF.2.1
  rw [hQ] at hbound
  intro m hm
  have hn : Q.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hp : (P.H ^ r) ≠ 0 := pow_ne_zero _ P.monic.ne_zero
  have hc : (MvPolynomial.C (P.H ^ r) * Q).coeff m ≠ 0 := by
    rw [MvPolynomial.coeff_C_mul]
    exact mul_ne_zero hp hn
  have hb := MvPolynomial.mem_restrictJointDegree.mp hbound m hc
  rw [MvPolynomial.coeff_C_mul, Polynomial.natDegree_mul hp hn, Polynomial.natDegree_pow] at hb
  simp only [weight_eq_sum, rawWeight] at hb
  change _ ≤ t + r * P.H.natDegree at hb
  omega

end
end Restore5032

#print axioms cappedRange_le_nodeRank5032
#print axioms restore_of_source5032

end Low93Node5032
