import ProximityPrize.SubmissionLower.Avoid6990
import ProximityPrize.SubmissionLower.Layer89Data

/-!
Product retention bounds for the opening stages at agreement 179526.
The rank and tail arguments come from gunjoh001's Apache-2.0 public
submission 8991a39f-a753-47cb-aeb3-6ecbe7f1583e. The five auxiliary
banks and probes are the campaign calculation in math_6_strip.txt.
-/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.Retain6990
noncomputable section

open Finset Polynomial Module
open K1 (I p)
open K1_14 (Shape Jet Seeds Equation FX L triangle)
open K1_14_1 (PoleData CRTLift centerEval)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree jetDegree_C seedDegree seedDegree_le)
open K1_14_3_2_1 (ordinary_factor)
open P1_7_4_1 (IntroFactors factorDegree factorDegree_prod factorMass own_J_le_B)
open Layer89 (Point Probe Tail Above grade band Force)
open Research6966
open Research6969.PhysicalWindow (Request Cover covered)
open Oct86 (area3 short byAxis orient rectRankFloor area_axis debit_axis slots_le)
open Gate6990 (Check90 cover90 request90)
open HelperBankRank (cells)
open HelperAvoidance (debitAt triSlots power)
open HelperWindowIntervals (bound cutoff slotLimit)
open KoalaRect (rectEvaluated rectComplete)
open Lower6960.HelperSource (cutoffCount WidthGuard width_at_height)
open Koala6978.Band78A1.Banks (bank_ok_fast)
open scoped Classical Polynomial

private theorem positive (b:Request) (x y:ℕ) {lo hi h:ℕ} (hh:0<h) (low:lo≤h) (high:h≤hi)
    (narrow:b.shape.J<131071-hi) (extend:Tail b) (checked:Check90 b x y lo hi) :
    Gate6990.Margin b x y h := by
  apply HelperWindowIntervals.positive b.shape 179526 b.reserve lo hi h b.jet b.slope b.weight
    (b.limit b.shape.U) _ _ b.bank.nodeRows b.bank.poleMoment _ hh low high narrow _ checked
  intro k hk
  rcases HelperWindowIntervals.triangle_tail b.shape b.jet b.shape.U b.seed k hk with h | h | h
  · left
    unfold triSlots at h
    split at h
    · unfold triangle at h
      have m := Nat.mul_le_mul (Nat.le_add_left 1 (b.shape.U - k*b.seed))
        (Nat.le_add_left 2 (b.shape.U - k*b.seed))
      omega
    · rename_i hn
      simp [short,hn]
  · exact Or.inr (Or.inl h)
  · have hh:b.shape.J < k:=by simpa using h
    rcases extend with slope|bnd|u
    · exact Or.inr (Or.inr (h.trans_le (Nat.mul_le_mul_left k slope)))
    · exact Or.inr (Or.inl (bnd.trans_le (Nat.mul_le_mul_right _ hh.le)))
    · have bad:=u.trans_le (Nat.mul_le_mul_right _ hh.le)
      left
      simp [short,bad.not_ge]

private theorem cells_mono (s:Shape) (h W k:ℕ) {a A b B L L':ℕ} (aa:a≤A) (bb:b≤B) (ll:L≤L') :
    cells s h W k A B L' ⊆cells s h W k a b L := by
  intro t ht
  have ax:=Nat.mul_le_mul_left k aa
  have bx:=Nat.mul_le_mul_left k bb
  have lx:=Nat.mul_le_mul_left k ll
  unfold cells at ht ⊢
  split at ht
  · rename_i room
    rw [ite_eq_left (by omega)]
    obtain ⟨pos,weight⟩:=mem_filter.mp ht
    apply mem_filter.mpr
    constructor
    · simp [PadeRank.positions] at pos ⊢;omega
    · exact weight.trans (Nat.sub_le_sub_left lx W)
  · simp at ht

private theorem width {h N:ℕ} {s:Shape} (nz:0<N) (wide:s.B*(131071-h)≤N) :
    K1_14_1.rawWidthCond h s (N-1) := by
  intro q hq j _
  rw [Nat.sub_add_cancel nz]
  exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))

private theorem contradiction (b:Request) (x y:ℕ) (xy:x≤y) (yu:y≤b.shape.U)
    {h:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {F:Jet} (fn:F≠0)
    (htot:b.seed≤seedDegree F) (aCap:b.jet≤jetDegree F) (bCap:b.slope≤F.natDegree)
    (lCap:b.weight≤(131071-h-1)*jetDegree F)
    (small:b.shape.B<K1.p) (nz:0<cutoff b.shape 179526 h b.reserve) (wide:b.shape.B*(131071-h)≤cutoff b.shape 179526 h b.reserve)
    (num:P1_7_1.nodeRows b.shape≤b.bank.nodeRows)
    (pole:P1_7_1.groupedPoleMoment b.shape.B b.shape.J≤b.bank.poleMoment)
    (pos:Gate6990.Margin b x y h)
    (force:∀ i W,W<cutoff b.shape 179526 h b.reserve→∀ P∈rectComplete Crt word b.shape W (byAxis i x y),
      F^(power (cutoff b.shape 179526 h b.reserve) h W)∣centerEval P) : False := by
  obtain ⟨i,p,q,hpq,hlarge,haxes⟩ :=
    orient b.seed (PadeNativeQuotient.axis F) (htot.trans (Gate6990.seedDegree_le_axis_sum F))
  have box : ∀ z, byAxis i x y z ≤ b.shape.U := by
    intro z; unfold byAxis; split <;> omega
  have floor := rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word b.shape (cutoff b.shape 179526 h b.reserve-1)
    (byAxis i x y) box small (width nz wide) num pole
  rw [Nat.sub_add_cancel nz, area_axis, debit_axis] at floor
  have cost (W:ℕ) (hw:W∈range (cutoff b.shape 179526 h b.reserve)) :
      finrank FX (rectEvaluated Crt word b.shape W (byAxis i x y)) ≤
      debitAt b.shape h (cutoff b.shape 179526 h b.reserve) W b.jet b.slope b.weight (short b.shape.U x y b.seed) := by
    have rank := Layer89.bank_rank hp hl Crt word b.shape (byAxis i x y) fn htot haxes
      (force i W (mem_range.mp hw))
    exact rank.trans (Nat.mul_le_mul (card_le_card (cells_mono b.shape h W _ aCap bCap lCap))
      (slots_le _ _ _ _ _ _ _ _ xy hpq hlarge))
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) pos

theorem excludeRectangle {b : P1_7.Bank} {r x y side a j d first last : ℕ} {ends : List ℕ}
    (cert : Cover (Check90 (request90 b r a j d) x y) last first ends)
    (good : P3_7_1.BankOK b) (xy : x ≤ y) (axes : y ≤ b.shape.U) (ys : y ≤ side)
    (narrow : b.shape.J < 131071 - last) (push : 2 * r ≤ b.shape.B)
    (width : WidthGuard b 179526 first r)
    (tail : Tail (request90 b r a j d)) (startPos : 0 < first) (endLe : last ≤ 131070)
    {h : ℕ} (lo : first ≤ h) (hi : h ≤ last) (weight : 128451 ≤ 131071-h-1)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {G : Jet}
    (nz : G ≠ 0) (force : Force Crt word b.shape (cutoffCount b.shape 179526 h r) side G)
    (above : Above ⟨a,j,d⟩ (grade G)) : False := by
  obtain ⟨l,u,lh,hr,rl,ck⟩ := covered cert lo hi
  have margin := positive (request90 b r a j d) x y (startPos.trans_le lo) lh hr
    (narrow.trans_le (Nat.sub_le_sub_left rl _)) tail ck
  have hw := width_at_height b 179526 first h r lo (by omega) push width
  have limit : 128451 * a ≤ (131071-h-1)*jetDegree G :=
    Nat.mul_le_mul weight above.1
  apply contradiction (request90 b r a j d) x y xy axes (startPos.trans_le lo) (hi.trans endLe)
    Crt word nz above.2.2 above.1 above.2.1 limit good.moment.2
    ((Nat.zero_le _).trans_lt hw) hw.le good.nodes.le good.moment.1 margin
  intro i W hW
  exact force _ (fun z => by
    unfold byAxis
    split
    · exact xy.trans ys
    · exact ys) W hW

theorem exclude {b : P1_7.Bank} {r x a j d : ℕ} {ends : List ℕ}
    (cert : Cover (Check90 (request90 b r a j d) x x) 2619 2391 ends)
    (good : P3_7_1.BankOK b) (axes : x ≤ b.shape.U)
    (narrow : b.shape.J < 131071 - 2619) (push : 2 * r ≤ b.shape.B)
    (width : WidthGuard b 179526 2391 r)
    (tail : Tail (request90 b r a j d)) {h : ℕ} (lo : 2391 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {G : Jet}
    (nz : G ≠ 0) (force : Force Crt word b.shape (cutoffCount b.shape 179526 h r) x G)
    (above : Above ⟨a,j,d⟩ (grade G)) : False :=
  excludeRectangle cert good le_rfl axes le_rfl narrow push width tail (by decide) (by decide)
    lo hi (by omega) Crt word nz force above

def bank : Fin 5 → P1_7.Bank :=
  ![⟨⟨161,223,50,2164⟩,131790536704,72243171⟩,
    ⟨⟨185,257,57,3044⟩,198036684800,125775629⟩,
    ⟨⟨271,376,84,3680⟩,620337561600,573622873⟩,
    ⟨⟨349,484,108,7350⟩,1318247464960,1565802843⟩,
    ⟨⟨455,632,139,13776⟩,2883935272960,4483689134⟩]

def side : Fin 5 → ℕ :=
  ![1530, 2152, 2602, 5197, 9741]

def cap : Fin 5 → Point :=
  ![⟨66,16,523⟩, ⟨26,6,247⟩, ⟨17,4,137⟩, ⟨11,2,132⟩, ⟨9,2,153⟩]

def probe : Fin 5 → Fin 3 → Point :=
  ![![⟨67,0,1⟩, ⟨17,17,1⟩, ⟨1,0,524⟩],
    ![⟨27,0,1⟩, ⟨7,7,1⟩, ⟨1,0,248⟩],
    ![⟨18,0,1⟩, ⟨5,5,1⟩, ⟨1,0,138⟩],
    ![⟨12,0,1⟩, ⟨3,3,1⟩, ⟨1,0,133⟩],
    ![⟨10,0,1⟩, ⟨3,3,1⟩, ⟨1,0,154⟩]]

abbrev Rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L) (i : Fin 5) :=
  band Crt word (bank i).shape (cutoffCount (bank i).shape 179526 h 0) (side i)

theorem bank_ok (i : Fin 5) : P3_7_1.BankOK (bank i) := by
  fin_cases i
  · exact bank_ok_fast 161 223 50 2164 131790536704 72243171 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 185 257 57 3044 198036684800 125775629 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 271 376 84 3680 620337561600 573622873 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 349 484 108 7350 1318247464960 1565802843 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  · exact bank_ok_fast 455 632 139 13776 2883935272960 4483689134 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

theorem stage3_seed2390 {D : PoleData 2390} (Crt : CRTLift D) (word : I → L) {G : Jet}
    (nz : G ≠ 0)
    (force : Force Crt word (bank 3).shape (cutoffCount (bank 3).shape 179526 2390 0) (side 3) G)
    (above : Above ⟨1,0,133⟩ (grade G)) : False := by
  have cert : Cover (Check90 (request90 (bank 3) 0 1 0 133) 3741 5197) 2390 2390 [2390] :=
    cover90 (by decide +kernel)
  exact excludeRectangle cert (bank_ok 3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel) (by decide)
    (by decide) (by decide) le_rfl le_rfl (by decide) Crt word nz force above

theorem stage4_seed2390 {D : PoleData 2390} (Crt : CRTLift D) (word : I → L) {G : Jet}
    (nz : G ≠ 0)
    (force : Force Crt word (bank 4).shape (cutoffCount (bank 4).shape 179526 2390 0) (side 4) G)
    (above : Above ⟨1,0,154⟩ (grade G)) : False := by
  have cert : Cover (Check90 (request90 (bank 4) 0 1 0 154) 7013 7013) 2390 2390 [2390] :=
    cover90 (by decide +kernel)
  exact excludeRectangle cert (bank_ok 4) le_rfl (by decide) (by decide)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel) (by decide)
    (by decide) (by decide) le_rfl le_rfl (by decide) Crt word nz force above

private theorem rule (i : Fin 5) (j : Fin 3) :
    ∃ ends, Cover (Check90
      (request90 (bank i) 0 (probe i j).b (probe i j).j (probe i j).u) (side i) (side i))
      2619 2391 ends := by
  fin_cases i <;> fin_cases j
  · exact ⟨[2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2404,2408,2450,2468,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2404,2408,2450,2468,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2408,2450,2452,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2404,2408,2450,2468,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2408,2450,2452,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2408,2450,2452,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2408,2450,2452,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2408,2409,2450,2473,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2408,2450,2452,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2408,2450,2570,2619], cover90 (by decide +kernel)⟩
  · exact ⟨[2391,2392,2393,2396,2408,2450,2472,2570,2619], cover90 (by decide +kernel)⟩

private def earlyLeft (i : Fin 5) (j : Fin 3) : ℕ :=
  if i = 3 ∧ j = 2 then 3741 else if i = 4 ∧ j = 2 then 7013 else side i

private def earlyRight (i : Fin 5) (j : Fin 3) : ℕ :=
  if i = 4 ∧ j = 2 then 7013 else side i

private theorem early_rule (i : Fin 5) (j : Fin 3) :
    Cover (Check90 (request90 (bank i) 0 (probe i j).b (probe i j).j (probe i j).u)
      (earlyLeft i j) (earlyRight i j)) 2390 2390 [2390] := by
  fin_cases i <;> fin_cases j <;> exact cover90 (by decide +kernel)

private theorem hit {i : Fin 5} {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {G : Jet} (nz : G ≠ 0)
    (force : Force Crt word (bank i).shape (cutoffCount (bank i).shape 179526 h 0) (side i) G)
    (j : Fin 3) (ge : Above (probe i j) (grade G)) : False := by
  by_cases earliest : h = 2390
  · subst h
    exact excludeRectangle (early_rule i j) (bank_ok i)
      (by fin_cases i <;> fin_cases j <;> decide) (by fin_cases i <;> fin_cases j <;> decide)
      (by fin_cases i <;> fin_cases j <;> decide) (by fin_cases i <;> decide) (by simp)
      (by fin_cases i <;> unfold WidthGuard <;> decide +kernel)
      (by fin_cases i <;> fin_cases j <;> decide) (by decide) (by decide)
      le_rfl le_rfl (by decide) Crt word nz force ge
  · obtain ⟨ends,cert⟩ := rule i j
    exact excludeRectangle cert (bank_ok i) le_rfl (by fin_cases i <;> decide) le_rfl
      (by fin_cases i <;> decide) (by simp) (by fin_cases i <;> unfold WidthGuard <;> decide +kernel)
      (by fin_cases i <;> fin_cases j <;> decide) (by decide) (by decide)
      (by omega) hi (by omega) Crt word nz force ge

def Passes {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (i : Fin 5) (T : Finset Jet) : Prop :=
  ∀ f ∈ T, ∀ Q, Rows Crt word i Q → f ∣ Q

/-- All retained factors give one product to which the joint rank tests apply. -/
theorem product_of_passes {i : Fin 5} {h : ℕ} (hh : 0 < h)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {P : Jet} {T : Finset Jet}
    (factors : IntroFactors P T) (all : Passes Crt word i T) (empty : T.Nonempty) :
    ∃ G : Jet, G ≠ 0 ∧ 0 < seedDegree G ∧ factorDegree G = factorMass T ∧
      Force Crt word (bank i).shape (cutoffCount (bank i).shape 179526 h 0) (side i) G := by
  let G := ∏ f ∈ T, f
  have each (f : Jet) (hf : f ∈ T) : f ≠ 0 := (factors.factors f hf).1.ne_zero
  have nz : G ≠ 0 := prod_ne_zero_iff.mpr each
  have fact (j : Fin 3) : factorDegree G j = factorMass T j := by
    exact factorDegree_prod (f := id) each j
  have small : (bank i).shape.U < p := by fin_cases i <;> decide
  have forced : Force Crt word (bank i).shape (cutoffCount (bank i).shape 179526 h 0) (side i) G := by
    let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
    let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D := Seeds)
    let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
    intro U axes W limit Q mem
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_of_isRelPrime
    · intro f hf g hg distinct
      exact (factors.pairwise hf hg distinct).pow
    · intro f hf
      have fs := factors.factors f hf
      exact (Layer89.forced hh small fs.1 fs.2.2.1 (all f hf)) U axes W limit Q mem
  obtain ⟨f,hf⟩ := empty
  have fSeed : 0 < seedDegree f := by
    obtain ⟨j,k,coeff⟩ := (factors.factors f hf).2.2.1
    exact coeff.trans_le ((seedDegree_le ..).mp le_rfl j k)
  have gSeed : 0 < seedDegree G := by
    rw [show seedDegree G = factorDegree G 2 from rfl, fact]
    exact fSeed.trans_le (single_le_sum (fun g _ => Nat.zero_le (factorDegree g 2)) hf)
  exact ⟨G,nz,gSeed,funext fact,forced⟩

/-- A nonempty retained product cannot pass one of the three probes if it
exceeds the corresponding degree, slope or seed limit. -/
theorem common_product {i : Fin 5} {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {P : Jet} {T : Finset Jet}
    (factors : IntroFactors P T) (all : Passes Crt word i T) :
    factorMass T 0 ≤ (cap i).b ∧ factorMass T 1 ≤ (cap i).j ∧ factorMass T 2 ≤ (cap i).u := by
  by_cases empty : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at empty
    subst T
    simp [factorMass]
  obtain ⟨G,nz,gSeed,fact,forced⟩ := product_of_passes (by omega) Crt word factors all empty
  have fJet : 0 < factorMass T 0 := by
    obtain ⟨f,hf⟩ := empty
    have fs := factors.factors f hf
    have pos : 0 < jetDegree f := by
      by_cases sl : 0 < f.natDegree
      · exact sl.trans_le (own_J_le_B fs.1.ne_zero)
      · obtain ⟨eq,_,pos⟩ := ordinary_factor fs.1 (by omega) fs.2.2.2.1
        rw [← eq, jetDegree_C]
        exact pos
    exact pos.trans_le (single_le_sum (fun g _ => Nat.zero_le (factorDegree g 0)) hf)
  have gJet : 0 < jetDegree G := by
    rwa [show jetDegree G = factorDegree G 0 from rfl, fact]
  have gSlope : G.natDegree ≤ jetDegree G := own_J_le_B nz
  rw [← fact]
  change jetDegree G ≤ (cap i).b ∧ G.natDegree ≤ (cap i).j ∧ seedDegree G ≤ (cap i).u
  refine ⟨?_,?_,?_⟩
  · by_contra! tooLarge
    apply hit lo hi Crt word nz forced 0
    fin_cases i <;> simp [Above, probe, cap, grade] at tooLarge ⊢ <;> omega
  · by_contra! tooLarge
    apply hit lo hi Crt word nz forced 1
    fin_cases i <;> simp [Above, probe, cap, grade] at tooLarge ⊢ <;> omega
  · by_contra! tooLarge
    apply hit lo hi Crt word nz forced 2
    fin_cases i <;> simp [Above, probe, cap, grade] at tooLarge ⊢ <;> omega

#print axioms product_of_passes
#print axioms common_product

end
end Koala6978.Band78A1.Retain6990
