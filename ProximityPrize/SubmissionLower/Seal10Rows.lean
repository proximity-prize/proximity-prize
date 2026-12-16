import ProximityPrize.SubmissionLower.Seal10Banks

/-! Nine free rows and simultaneous early and late helpers. -/
set_option autoImplicit false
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
open scoped Polynomial Classical BigOperators Differential

variable {u : P1.Words} {del : Finset I} {M : P1.ModelAt 34163 u del}
  {Γ T : Finset K} {G : Jet}
section Banks
open K1_14 (triangle)
open K1_14_1 (evaluated evaluated_shape)
open K1_14_2 (jetMarkHom)
open Lower6960.DifferentialContact (Native native_strip)
open Lower6960.PrefixRows (Common Prepared prepare)
open Lower6960.HelperSource (WidthGuard cutoffCount)
open Part29 (Chart word fullVolume Surplus avoidLoss layerLoss)
open P1_7 (Bank debit)
open P3_7_1 (BankOK)

def mf : Fin 9 → Bank :=
  ![⟨⟨116,161,35,1212⟩,48791814144,19446600⟩,
    ⟨⟨124,172,38,1360⟩,60131901440,25559185⟩,
    ⟨⟨152,211,46,1596⟩,108977192960,56798152⟩,
    ⟨⟨197,273,60,2124⟩,236711575552,158735849⟩,
    ⟨⟨282,392,86,2996⟩,690049515520,667685452⟩,
    ⟨⟨318,442,97,6680⟩,987797651456,1076914191⟩,
    ⟨⟨583,810,177,6185⟩,6024623292416,12002529191⟩,
    ⟨⟨1052,1461,319,17600⟩,35236977049600,126375954380⟩,
    ⟨⟨1802,2504,547,27080⟩,176908653821952,1088249494952⟩]

def reserveMF : Fin 9 → ℕ := ![0,1,3,7,14,24,39,95,164]
def shapeMF (i : Fin 9) := (mf i).shape
def mh : Bank := ⟨⟨431,598,131,9300⟩,2443237654528,3585597600⟩
def ml : Bank := ⟨⟨1802,2504,547,42600⟩,176908653821952,1088249494952⟩
def mhMax : ℕ → ℕ
  | 1 => 84 | 2 => 78 | 3 => 70 | 4 => 60 | 5 => 48 | 6 => 30 | 7 => 9 | _ => 0
def mlMax:ℕ → ℕ
  | 1 => 84
  | 2 => 78
  | 3 => 70
  | 4 => 61
  | 5 => 50
  | 6 => 33
  | 7 => 9
  | _ => 0

set_option maxHeartbeats 12000000 in
theorem mf_ok (i : Fin 9) : BankOK (mf i) := by
  fin_cases i <;>
    exact P3_7_1.checked _ rfl rfl rfl rfl rfl (by decide) (by decide)
      (by decide +kernel) (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

set_option maxHeartbeats 4000000 in
theorem mh_ok : BankOK mh :=
  P3_7_1.checked mh rfl rfl rfl rfl rfl (by decide) (by decide)
    (by decide +kernel) (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

set_option maxHeartbeats 4000000 in
theorem ml_ok : BankOK ml :=
  P3_7_1.checked ml rfl rfl rfl rfl rfl (by decide) (by decide)
    (by decide +kernel) (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

def Positive (b : Bank) (h r : ℕ) : Prop :=
  b.shape.J ≤ b.shape.B ∧ b.shape.J < 131071-h ∧ WidthGuard b 179526 h r ∧
    Surplus b h (cutoffCount b.shape 179526 h r) (b.shape.B+1) (b.shape.J+1) (b.shape.U+1)

set_option maxHeartbeats 18000000 in
theorem mf_positive {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) (i : Fin 9) :
    Positive (mf i) h (reserveMF i) := by
  fin_cases i
  · exact ⟨by decide, by change 35 < 131071-h; omega, by change 161 * (131071-h) < 116 * 179526 - 2*h*0; omega,
      Part29.certified (mf 0) 0 162 36 1213 856 [2617,2770,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
  · exact ⟨by decide, by change 38 < 131071-h; omega, by change 172 * (131071-h) < 124 * 179526 - 2*h*1; omega,
      Part29.certified (mf 1) 1 173 39 1361 961 [2614,2726,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
  · exact ⟨by decide, by change 46 < 131071-h; omega, by change 211 * (131071-h) < 152 * 179526 - 2*h*3; omega,
      Part29.certified (mf 2) 3 212 47 1597 1128 [2610,2675,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
  · exact ⟨by decide, by change 60 < 131071-h; omega, by change 273 * (131071-h) < 197 * 179526 - 2*h*7; omega,
      Part29.certified (mf 3) 7 274 61 2125 1501 [2606,2640,2805,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
  · exact ⟨by decide, by change 86 < 131071-h; omega, by change 392 * (131071-h) < 282 * 179526 - 2*h*14; omega,
      Part29.certified (mf 4) 14 393 87 2997 2118 [2604,2624,2706,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
  · exact ⟨by decide, by change 97 < 131071-h; omega, by change 442 * (131071-h) < 318 * 179526 - 2*h*24; omega,
      Part29.certified (mf 5) 24 443 98 6681 4722 [2600,2604,2620,2683,2930,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
  · exact ⟨by decide, by change 177 < 131071-h; omega, by change 810 * (131071-h) < 583 * 179526 - 2*h*39; omega,
      Part29.certified (mf 6) 39 811 178 6186 4372 [2601,2608,2632,2715,3002,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
  · exact ⟨by decide, by change 319 < 131071-h; omega, by change 1461 * (131071-h) < 1052 * 179526 - 2*h*95; omega,
      Part29.certified (mf 7) 95 1462 320 17601 12443 [2600,2603,2613,2645,2749,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩
  · exact ⟨by decide, by change 547 < 131071-h; omega, by change 2504 * (131071-h) < 1802 * 179526 - 2*h*164; omega,
      Part29.certified (mf 8) 164 2505 548 27081 19145 [2600,2603,2612,2641,2732,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi⟩

/-- One upper bound on all nine forced-power losses for a given helper. -/
abbrev Guard (s : Shape) (a d v n : ℕ) : Prop :=
  MiscMom.lp (fun i => layerLoss s a d v (i+1)) s.J ≤ n

theorem guard_loss {s : Shape} {a d v n : ℕ} (g : Guard s a d v n) :
    avoidLoss s a d v ≤ n := by
  unfold Guard at g
  rw [MiscMom.lp_eq (fun i => layerLoss s a d v (i+1))
    (fun i => layerLoss s a d v (i+1)) (fun _ => rfl), P1_7_1_3.evaluate_eq] at g
  exact g

structure HelperOK (b : Bank) (h r : ℕ) (width : ℕ → ℕ) : Prop where
  valid : BankOK b
  bound : b.shape.U < p
  fit : b.shape.J ≤ b.shape.B
  narrow : b.shape.J < 131071-h
  wide : WidthGuard b 179526 h r
  two : Surplus b h (cutoffCount b.shape 179526 h r) 2 2 1
  eight : Surplus b h (cutoffCount b.shape 179526 h r) 8 1 1
  tests : ∀ a, 1 ≤ a → a ≤ 7 →
    Surplus b h (cutoffCount b.shape 179526 h r) a 1 (width a + 1)

set_option maxHeartbeats 95000000 in
theorem early_ok {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) : HelperOK mh h 5 mhMax := by
  refine ⟨mh_ok,by decide,by decide,?_,?_,?_,?_,?_⟩
  · exact by change 131 < 131071-h; omega
  · exact by change 598 * (131071-h) < 431 * 179526 - 2*h*5; omega
  · exact Part29.certified (mh) 5 2 2 1 6575 [2602,2613,2653,2799,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
  · exact Part29.certified (mh) 5 8 1 1 6975 [2747,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
  · intro a ha hb
    interval_cases a
    · exact Part29.certified (mh) 5 1 1 85 8370 [2727,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (mh) 5 2 1 79 8370 [2720,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (mh) 5 3 1 71 8370 [2696,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (mh) 5 4 1 61 8370 [2665,2912,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (mh) 5 5 1 49 8137 [2644,2811,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (mh) 5 6 1 31 6975 [2616,2679,2909,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (mh) 5 7 1 10 6575 [2623,2712,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi

set_option maxHeartbeats 95000000 in
theorem late_ok {h : ℕ} (lo : 2600 ≤ h) (hi : h ≤ 3017) : HelperOK ml h 54 mlMax := by
  refine ⟨ml_ok,by decide,by decide,?_,?_,?_,?_,?_⟩
  · exact by change 547 < 131071-h; omega
  · exact by change 2504 * (131071-h) < 1802 * 179526 - 2*h*54; omega
  · exact Part29.certified (ml) 54 2 2 1 30118 [2600,2603,2613,2644,2741,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
  · exact Part29.certified (ml) 54 8 1 1 31950 [2715,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
  · intro a ha hb
    interval_cases a
    · exact Part29.certified (ml) 54 1 1 85 39618 [2605,2624,2684,2873,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (ml) 54 2 1 79 39618 [2608,2637,2728,3015,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (ml) 54 3 1 71 38340 [2600,2603,2613,2644,2742,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (ml) 54 4 1 62 38340 [2600,2603,2612,2641,2732,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (ml) 54 5 1 51 38340 [2606,2628,2698,2918,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (ml) 54 6 1 34 31950 [2606,2628,2697,2914,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi
    · exact Part29.certified (ml) 54 7 1 10 30118 [2605,2624,2684,2872,3017] (by decide) (by decide) (by decide) (Oct86.cover (by decide +kernel)) lo hi

def AtMark (F : P1.FamilyAt 179526 M Γ) (x : K) (n : ℕ) (P : Jet) : Prop :=
  Native (RingHom.ker (jetMarkHom (M.label x) (F.scalar x))) n P

def Except (width : ℕ → ℕ) (G : Jet) : Prop :=
  G = 1 ∨ (Prime G ∧ G.natDegree = 1 ∧ 1 ≤ jetDegree G ∧ jetDegree G ≤ 7 ∧
    1 ≤ seedDegree G ∧ seedDegree G ≤ width (jetDegree G))

theorem jet_prime {Q : Jet} (irr : Irreducible Q) : Prime Q := by
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := Equation)
  let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  letI : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D := Equation)
  exact irr.prime

variable {F : P1.FamilyAt 179526 M Γ}

def rowSpace (c : Chart F) (b : Bank) (r : ℕ) :=
  evaluated c.crt (word M) b.shape (cutoffCount b.shape 179526 M.overhead.toNat r-1)

theorem helper_select (c : Chart F) {ι : Type*} [Fintype ι]
    (P : ι → Jet) (s : ι → Shape)
    (nz : ∀ i, P i ≠ 0) (cap : ∀ i, K1_14_3.RowCaps (P i) (s i))
    (hp : 0 < M.overhead.toNat) {b : Bank} {r : ℕ} {width : ℕ → ℕ}
    (valid : HelperOK b M.overhead.toNat r width) :
    ∃ out : Prepared P s (fun _ => 1) (rowSpace c b r) b.shape,
      Except width out.exception ∧ K1_14_3.RowCaps out.helper b.shape ∧
      (∀ i, K1_14_3.NoMovingCommon (out.free i) out.helper) ∧
      ∀ x ∈ Γ, AtMark F x (r+1) out.helper := by
  let z := cutoffCount b.shape 179526 M.overhead.toNat r
  obtain ⟨Q, mem, ne, _, _⟩ := c.free_row b valid.valid le_rfl hp valid.fit valid.narrow
    valid.wide valid.two
  obtain ⟨out⟩ := prepare P s (fun _ => 1) (rowSpace c b r) b.shape nz cap
    ⟨Q,mem,ne⟩ (fun _ h => evaluated_shape c.crt (word M) h)
    (fun _ _ g f cop => Part29.no_two_common («Z» := z) c.crt (word M) b valid.valid
      hp valid.fit valid.narrow valid.wide valid.bound valid.two cop g f)
  refine ⟨out, ?_, evaluated_shape c.crt (word M) out.helper_mem, ?_, ?_⟩
  · rcases out.kind with one | common
    · exact Or.inl one
    · exact Or.inr ⟨jet_prime common.1, Part29.helper_bounds («Z» := z) c.crt (word M)
        b valid.valid hp valid.fit valid.narrow valid.wide valid.bound width valid.two
        valid.eight valid.tests common⟩
  · intro i
    simpa only [pow_one] using out.no_moving i
  · exact c.native le_rfl out.helper_mem
      (Lower6960.FreeSource.buffered_fit b 179526 _ r valid.wide)

def off (F : P1.FamilyAt 179526 M Γ) (G : Jet) :=
  Γ.filter (fun x => jetAt G (M.label x) (F.scalar x) ≠ 0)

theorem off_sub (F : P1.FamilyAt 179526 M Γ) (G : Jet) : off F G ⊆ Γ :=
  filter_subset ..

/-- The exception of the second helper may already have been absent from
the last free row. In that case the exponent is zero. -/
structure Selection (F : P1.FamilyAt 179526 M Γ) where
  early : Jet
  late : Jet
  early_kind : Except mhMax early
  late_kind : Except mlMax late
  P : Fin 9 → Jet
  H : Jet
  R : Jet
  L' : Jet
  k : ℕ
  split : P 8 = late^k * R
  pn : ∀ i, P i ≠ 0
  hn : H ≠ 0
  rn : R ≠ 0
  ln : L' ≠ 0
  pc : ∀ i, K1_14_3.RowCaps (P i) (shapeMF i)
  hc : K1_14_3.RowCaps H mh.shape
  rc : K1_14_3.RowCaps R (shapeMF 8)
  lc : K1_14_3.RowCaps L' ml.shape
  no_early : ∀ i, K1_14_3.NoMovingCommon (P i) H
  no_late : K1_14_3.NoMovingCommon R L'
  contact : ∀ x ∈ off F early, ∀ i, AtMark F x (reserveMF i+1) (P i)
  h_contact : ∀ x ∈ Γ, AtMark F x 6 H
  l_contact : ∀ x ∈ Γ, AtMark F x 55 L'

theorem select_rows (c : Chart F) (lo : 2600 ≤ M.overhead.toNat)
    (hi : M.overhead.toNat ≤ 3017) : Nonempty (Selection F) := by
  have hp : 0 < M.overhead.toNat := by omega
  have get (i : Fin 9) : ∃ P : Jet, P ≠ 0 ∧ K1_14_3.RowCaps P (shapeMF i) ∧
      ∀ x ∈ Γ, AtMark F x (reserveMF i+1) P := by
    obtain ⟨fit,narrow,wide,margin⟩ := mf_positive lo hi i
    obtain ⟨P,_,pn,pc,h⟩ := c.free_row (mf i) (mf_ok i) le_rfl hp fit narrow wide margin
    exact ⟨P,pn,pc,h⟩
  choose P pn pc order using get
  obtain ⟨e,ek,hc,noe,ho⟩ := helper_select c P shapeMF pn pc hp (early_ok lo hi)
  obtain ⟨l,lk,lc,nol,ol⟩ := helper_select c (fun _ : Unit => e.free 8)
    (fun _ => shapeMF 8) (fun _ => e.free_ne 8) (fun _ => e.free_caps 8)
    hp (late_ok lo hi)
  obtain ⟨k,split⟩ := l.stripped ()
  refine ⟨⟨e.exception,l.exception,ek,lk,e.free,e.helper,l.free (),l.helper,k,split,
    e.free_ne,e.helper_ne,l.free_ne (),l.helper_ne,e.free_caps,hc,l.free_caps (),lc,
    noe,nol (),?_,ho,ol⟩⟩
  intro x hx i
  obtain ⟨inside,reg⟩ := mem_filter.mp hx
  obtain ⟨n,eq⟩ := e.stripped i
  have h := order i x inside
  unfold AtMark at h ⊢
  rw [eq] at h
  refine native_strip (RingHom.ker_isPrime _) _ ?_ h
  rw [map_pow]
  intro trapped
  have bad := (RingHom.ker_isPrime (jetMarkHom (M.label x) (F.scalar x))).mem_of_pow_mem _ trapped
  exact reg (by simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp bad)

#print axioms select_rows
end Banks

end
end Koala6980.Join04
