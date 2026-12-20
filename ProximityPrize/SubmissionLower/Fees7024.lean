import ProximityPrize.SubmissionLower.Offers7039
import ProximityPrize.SubmissionLower.ExtraSection7024
import ProximityPrize.SubmissionLower.PointPairs7024
import ProximityPrize.SubmissionLower.FactorBase7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-! Five-coordinate accounts for an entire collection of factors. -/

namespace Koala7024

open Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open Koala7000.Cascade26A
open Koala7000.StaticDiff (csConst)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair
open Koala7024.Contact
open scoped Classical

abbrev Rate := Fin 5 → ℕ

structure Pricing where
  k : ℕ
  C0 : Cap4
  B0 : ℕ
  g0 : ℕ
  C1 : Cap4
  fl : ℕ
  off : ℕ
  depth : ℕ

def Pricing.B1 (R : Pricing) := 2 * R.fl + 1
def Pricing.g1 (_ : Pricing) : ℕ := 1

def Pricing.rates (R : Pricing) (xCap yCap : Class4) : Rate :=
  pairRatesNat R.k xCap yCap R.C0 R.B0 R.g0 R.C1 R.B1 R.g1

def Pricing.guards (R : Pricing) (xCap yCap : Class4) : Bool :=
  guards39 R.k xCap yCap R.C0 R.B0 R.g0 R.C1 R.off R.fl

def Pricing.static (R : Pricing) (Q : Class4) (i : Fin 5) : ℕ :=
  csConst R.k * (M4 (eAxis i).1 Q.1 Q.1).toNat

def Pricing.earlyMov (R : Pricing) (Q : Class4) (i : Fin 5) : ℕ :=
  (R.rates Q Q i + (R.depth - 1) * (extraCost R.k (eAxis i) Q Q Q).toNat + (R.depth - 1)) / R.depth

def Pricing.early (R : Pricing) (Q : Class4) (i : Fin 5) : ℕ :=
  max (R.static Q i) (R.earlyMov Q i)

def Pricing.crossRate (R : Pricing) (xCap yCap : Class4) (g0 : ℕ) (i : Fin 5) : ℕ :=
  (R.rates xCap yCap i + g0 * (extraCostAsym R.k (eAxis i) yCap xCap yCap).toNat + g0) / (g0 + 1)

def Pricing.combRate (R : Pricing) (Q P0 : Class4) (g0 : ℕ) (i : Fin 5) : ℕ :=
  if i = 4 then R.earlyMov Q 4 else max (R.earlyMov Q i) (R.crossRate Q P0 g0 i)

def fee (r : Rate) (x : Class4) : ℕ :=
  r 0 * x.1.1 + r 1 * x.1.2.1 + r 2 * x.1.2.2.1 + r 3 * x.1.2.2.2 + r 4 * x.2

lemma fee_eq (r : Rate) (x : Class4) : fee r x = ∑ i : Fin 5, r i * coord5 x i := by
  rw [Fin.sum_univ_five]; rfl

lemma fee_cast (r : Rate) (x : Class4) :
    (fee r x : ℚ) = ∑ i : Fin 5, (r i : ℚ) * (coord5 x i : ℚ) := by
  simp [fee_eq]

lemma coord_le {x y : Class4} (h : leClass4 x y) (i : Fin 5) :
    coord5 x i ≤ coord5 y i := by
  fin_cases i
  · exact h.1.1
  · exact h.1.2.1
  · exact h.1.2.2.1
  · exact h.1.2.2.2
  · exact h.2

lemma of_coord_le {x y : Class4} (h : ∀ i, coord5 x i ≤ coord5 y i) : leClass4 x y :=
  ⟨⟨h 0, h 1, h 2, h 3⟩,h 4⟩

lemma coord_add (x y : Class4) (i : Fin 5) :
    coord5 (addClass4 x y) i = coord5 x i + coord5 y i := by fin_cases i <;> rfl

lemma coord_scale (a : ℕ) (x : Class4) (i : Fin 5) :
    coord5 (scaleClass4 a x) i = a * coord5 x i := by fin_cases i <;> rfl

lemma fee_mono {r t : Rate} {x y : Class4} (hr : ∀ i, r i ≤ t i) (hxy : leClass4 x y) :
    fee r x ≤ fee t y := by
  rw [fee_eq,fee_eq]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hr i) (coord_le hxy i)

lemma fee_add (r t : Rate) (x : Class4) :
    fee (fun i => r i + t i) x = fee r x + fee t x := by
  simp only [fee_eq, Nat.add_mul, Finset.sum_add_distrib]

lemma fee_scale (n : ℕ) (r : Rate) (x : Class4) :
    fee (fun i => n * r i) x = n * fee r x := by
  simp only [fee_eq, Nat.mul_assoc, Finset.mul_sum]

lemma earlyMov_le_early (R : Pricing) (Q : Class4) (i : Fin 5) :
    R.earlyMov Q i ≤ R.early Q i := le_max_right _ _

lemma earlyMov_le_combRate (R : Pricing) (Q P0 : Class4) (g0 : ℕ) (i : Fin 5) :
    R.earlyMov Q i ≤ R.combRate Q P0 g0 i := by
  by_cases hi : i = 4
  · simp [Pricing.combRate, hi]
  · simp [Pricing.combRate, hi]

lemma fee_crossRate_le_combRate (R : Pricing) (Q P0 : Class4) (g0 : ℕ)
    {x : Class4} (hx4 : x.2 = 0) :
    fee (R.crossRate Q P0 g0) x ≤ fee (R.combRate Q P0 g0) x := by
  rw [fee_eq, fee_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = 4
  · subst hi
    change R.crossRate Q P0 g0 4 * x.2 ≤ R.combRate Q P0 g0 4 * x.2
    rw [hx4]
    simp
  · refine Nat.mul_le_mul_right _ ?_
    simp only [Pricing.combRate, ite_eq_right hi]
    exact le_max_right _ _

noncomputable section

/-- Total class of a product, with arbitrary multiplicities. -/
def mass (s : Finset Poly4) (m : Poly4 → ℕ) : Class4 :=
  exactClass4 (∏ p ∈ s, p ^ m p)

lemma coord_mass (s : Finset Poly4) (m : Poly4 → ℕ) (hs : ∀ p ∈ s, p ≠ 0) (i : Fin 5) :
    coord5 (mass s m) i = ∑ p ∈ s, m p * coord5 (exactClass4 p) i := by
  calc
    _ = ∑ p ∈ s, coord5 (exactClass4 (p ^ m p)) i := by
      rw [mass,exactClass4_prod s _ (fun p hp => pow_ne_zero _ (hs p hp))]
      fin_cases i <;> rfl
    _ = _ := Finset.sum_congr rfl fun p hp => by
      rw [exactClass4_pow (hs p hp), coord_scale]

lemma fee_mass (s : Finset Poly4) (m : Poly4 → ℕ) (hs : ∀ p ∈ s, p ≠ 0) (r : Rate) :
    fee r (mass s m) = ∑ p ∈ s, m p * fee r (exactClass4 p) := by
  simp only [fee_eq, coord_mass s m hs, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma mass_le {P : Poly4} (A : Factors P) (hne : P ≠ 0) {c : Class4} (hP : HasCap4 P c) :
    leClass4 (mass A.s A.m) c :=
  leClass4_trans (exactClass4_le_of_dvd hne A.repr.dvd) (leClass4_exactClass4_of_hasCap4 hP)

lemma mass_single {s : Finset Poly4} {m : Poly4 → ℕ}
    (hs : ∀ p ∈ s, p ≠ 0) {p : Poly4} (hp : p ∈ s) (hm : 1 ≤ m p) :
    leClass4 (exactClass4 p) (mass s m) :=
  of_coord_le fun i => by
    rw [coord_mass _ _ hs]
    exact (Nat.le_mul_of_pos_left _ hm).trans
      (Finset.single_le_sum (f := fun q => m q * coord5 (exactClass4 q) i) (fun _ _ => Nat.zero_le _) hp)

lemma mass_dvd {P : Poly4} (A : Factors P) {s : Finset Poly4} (hs : s ⊆ A.s)
    {G : Poly4} (hG : G ≠ 0) {xCap : Class4} (hc : HasCap4 G xCap)
    (n : ℕ) (hd : ∀ p ∈ s, p ^ n ∣ G) (i : Fin 5) :
    n * (∑ p ∈ s, coord5 (exactClass4 p) i) ≤ coord5 xCap i := by
  have h := coord_le (leClass4_trans
    (exactClass4_le_of_dvd hG (A.prod_dvd hs (fun _ => n) hd))
    (leClass4_exactClass4_of_hasCap4 hc)) i
  change coord5 (mass s (fun _ => n)) i ≤ _ at h
  rw [coord_mass _ _ (fun p hp => (A.irr _ (hs hp)).ne_zero), ← Finset.mul_sum] at h
  exact h

def Pricing.bill (R : Pricing) (xCap yCap x y : Class4) : ℚ :=
  pairCostQ R.k x y xCap yCap R.C0 R.B0 R.g0 R.C1 R.B1 R.g1

def Pricing.pair (R : Pricing) (Q x y : Class4) : ℚ :=
  R.bill Q Q x y + ((R.depth - 1 : ℕ) : ℚ) * (extraCost R.k x y Q Q : ℚ)

variable {R : Pricing} {Q xCap yCap x y : Class4}

lemma Pricing.valid (h : R.guards xCap yCap = true) :
    1 ≤ R.g0 ∧ 1 ≤ R.g1 ∧ 1 ≤ R.B0 ∧ 1 ≤ R.B1 := by
  simp only [Pricing.guards,guards39,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h,_⟩,_⟩,_⟩ := h
  unfold pairGuardsBool at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,_⟩,hd⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩
  exact ⟨ha,hb,hc,hd⟩

lemma bill_le (h0 : Chamber4 R.C0) (h1 : Chamber4 R.C1)
    (hg : R.guards xCap yCap = true) (hX : Chamber4 xCap.1) (hY : Chamber4 yCap.1)
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hle : leClass4 y yCap) :
    R.bill xCap yCap x y ≤ (fee (R.rates xCap yCap) x : ℚ) := by
  obtain ⟨ha,hb,hc,hd⟩ := Pricing.valid hg
  rw [fee_cast]
  exact (pairCostQ_mono_y hx hy hY hX h0 h1 hle).trans
    (pairCostQ_le_ratesNat hX hY h0 h1 ha hb hc hd)

lemma extra_nonneg (k : ℕ) (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hQ : Chamber4 Q.1) :
    0 ≤ extraCost k x y Q Q := by
  unfold extraCost
  have ha := I4_nonneg hx hy chamber4_J0 chamber4_J0
  have hb := I4_nonneg hx hy chamber4_J0 chamber4_Y0
  have hc := I4_nonneg hx hy chamber4_J0 chamber4_U
  have hd := I4_nonneg (c3 := (Q.1,0)) hx hy chamber4_U hQ
  have he := I4_nonneg hx hy chamber4_J0 hQ
  have hf := I4_nonneg hx hy chamber4_U hQ
  have hh := I4_nonneg (c2 := (scaleCap4 3 Q.1,0)) hx hy (chamber4_scale hQ 3) hQ
  positivity

lemma extra_mono (k : ℕ) (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hQ : Chamber4 Q.1)
    (h : leClass4 y Q) : extraCost k x y Q Q ≤ extraCost k x Q Q Q := by
  have hle : ∀ U V : Class4, Chamber4 U.1 → Chamber4 V.1 → I4 x y U V ≤ I4 x Q U V :=
    fun U V hU hV => I4_mono hx hy hQ hU hU hV (leClass4_refl x) h (leClass4_refl U) (leClass4_refl V)
  unfold extraCost
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (hle _ _ chamber4_J0 chamber4_J0) (hle _ _ chamber4_J0 chamber4_Y0))
    (mul_le_mul_of_nonneg_left (hle _ _ chamber4_J0 chamber4_U) (by positivity)))
    (mul_le_mul_of_nonneg_left (hle _ _ chamber4_U hQ) (by positivity)))
    (hle _ _ chamber4_J0 hQ)) (hle _ _ chamber4_U hQ))
    (mul_le_mul_of_nonneg_left (hle _ _ (chamber4_scale hQ 3) hQ) (by norm_num))

private lemma Iadd (x y z U V : Class4) :
    I4 x (addClass4 y z) U V = I4 x y U V + I4 x z U V := by
  rw [I4_symm01, I4_add_left, I4_symm01 y, I4_symm01 z]

private lemma Iscale (x : Class4) (m : ℕ) (y U V : Class4) :
    I4 x (scaleClass4 m y) U V = (m : ℤ) * I4 x y U V := by
  rw [I4_symm01, I4_scale_left, I4_symm01 y]

lemma pair_add (R : Pricing) (Q x y z : Class4) :
    R.pair Q x (addClass4 y z) = R.pair Q x y + R.pair Q x z := by
  unfold Pricing.pair Pricing.bill pairCostQ extraCost
  simp only [Iadd, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

lemma pair_scale (R : Pricing) (Q x : Class4) (m : ℕ) (y : Class4) :
    R.pair Q x (scaleClass4 m y) = (m : ℚ) * R.pair Q x y := by
  unfold Pricing.pair Pricing.bill pairCostQ extraCost
  simp only [Iscale, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

lemma pair_mass (R : Pricing) (Q x : Class4) (s : Finset Poly4)
    (m : Poly4 → ℕ) (hs : ∀ p ∈ s, p ≠ 0) :
    ∑ p ∈ s, (m p : ℚ) * R.pair Q x (exactClass4 p) = R.pair Q x (mass s m) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,mass,Finset.prod_empty,exactClass4_one]
    exact (show R.pair Q x (scaleClass4 0 zeroClass4) = 0 by rw [pair_scale]; simp).symm
  | insert p s hp ih =>
    have hs' : ∀ q ∈ s, q ≠ 0 := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hpn := hs p (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hp, ih hs']
    unfold mass
    rw [Finset.prod_insert hp, exactClass4_mul (pow_ne_zero _ hpn)
      (Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hs' q hq)), exactClass4_pow hpn, pair_add, pair_scale]

lemma extra_axis (k : ℕ) (x Q : Class4) :
    (extraCost k x Q Q Q : ℚ) ≤ ∑ i : Fin 5, ((extraCost k (eAxis i) Q Q Q).toNat : ℚ) *
      (coord5 x i : ℚ) := by
  have heq : extraCost k x Q Q Q =
      ∑ i : Fin 5, extraCost k (eAxis i) Q Q Q * (coord5 x i : ℤ) := by
    rw [Fin.sum_univ_five]
    unfold extraCost
    simp only [coord5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [I4_decomp_left x Q J0Class4 J0Class4, I4_decomp_left x Q J0Class4 Y0Class4,
      I4_decomp_left x Q J0Class4 UClass4, I4_decomp_left x Q UClass4 (Q.1,0),
      I4_decomp_left x Q J0Class4 Q, I4_decomp_left x Q UClass4 Q,
      I4_decomp_left x Q (scaleCap4 3 Q.1,0) Q]
    ring
  rw [heq]
  push_cast
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast Int.self_le_toNat (extraCost k (eAxis i) Q Q Q)) (Nat.cast_nonneg _)

lemma extra_asym_axis (k : ℕ) (x xCap yCap : Class4) :
    (extraCostAsym k x yCap xCap yCap : ℚ) ≤
      ∑ i : Fin 5, ((extraCostAsym k (eAxis i) yCap xCap yCap).toNat : ℚ) *
        (coord5 x i : ℚ) := by
  have heq : extraCostAsym k x yCap xCap yCap =
      ∑ i : Fin 5, extraCostAsym k (eAxis i) yCap xCap yCap * (coord5 x i : ℤ) := by
    rw [Fin.sum_univ_five]
    unfold extraCostAsym
    simp only [coord5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [I4_decomp_left x yCap J0Class4 J0Class4, I4_decomp_left x yCap J0Class4 Y0Class4,
      I4_decomp_left x yCap J0Class4 UClass4, I4_decomp_left x yCap UClass4 (xCap.1,0),
      I4_decomp_left x yCap J0Class4 yCap, I4_decomp_left x yCap UClass4 yCap,
      I4_decomp_left x yCap (addCap4 xCap.1 (scaleCap4 2 yCap.1),0) yCap]
    ring
  rw [heq]
  push_cast
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast Int.self_le_toNat (extraCostAsym k (eAxis i) yCap xCap yCap))
    (Nat.cast_nonneg _)

lemma depth_fee_mov (hd : 1 ≤ R.depth) (h0 : Chamber4 R.C0) (h1 : Chamber4 R.C1) (hg : R.guards Q Q = true)
    (hQ : Chamber4 Q.1) (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hle : leClass4 y Q) :
    R.pair Q x y ≤ R.depth * (fee (R.earlyMov Q) x : ℚ) := by
  have he : (extraCost R.k x y Q Q : ℚ) ≤ (extraCost R.k x Q Q Q : ℚ) := by
    exact_mod_cast extra_mono R.k hx hy hQ hle
  refine (add_le_add (bill_le h0 h1 hg hQ hQ hx hy hle)
    (mul_le_mul_of_nonneg_left (he.trans (extra_axis _ _ _)) (Nat.cast_nonneg (R.depth - 1)))).trans ?_
  rw [fee_cast, fee_cast, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hi : R.rates Q Q i + (R.depth - 1) * (extraCost R.k (eAxis i) Q Q Q).toNat ≤ R.depth * R.earlyMov Q i := by
    let a := R.rates Q Q i + (R.depth - 1) * (extraCost R.k (eAxis i) Q Q Q).toNat
    have l := Nat.mod_lt (a + (R.depth - 1)) hd
    have eq := Nat.mod_add_div (a + (R.depth - 1)) R.depth
    change a ≤ R.depth * ((a + (R.depth - 1)) / R.depth)
    omega
  exact_mod_cast hi

lemma depth_fee (hd : 1 ≤ R.depth) (h0 : Chamber4 R.C0) (h1 : Chamber4 R.C1) (hg : R.guards Q Q = true)
    (hQ : Chamber4 Q.1) (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hle : leClass4 y Q) :
    R.pair Q x y ≤ R.depth * (fee (R.early Q) x : ℚ) :=
  (depth_fee_mov hd h0 h1 hg hQ hx hy hle).trans
    (mul_le_mul_of_nonneg_left
      (by exact_mod_cast fee_mono (earlyMov_le_early R Q) (leClass4_refl x))
      (Nat.cast_nonneg _))

lemma cross_fee (h0 : Chamber4 R.C0) (h1 : Chamber4 R.C1) (hg : R.guards xCap yCap = true)
    (hX : Chamber4 xCap.1) (hY : Chamber4 yCap.1) (hx : Chamber4 x.1) (g0 : ℕ) :
    R.bill xCap yCap x yCap + (g0 : ℚ) * (extraCostAsym R.k x yCap xCap yCap : ℚ) ≤
      ((g0 + 1 : ℕ) : ℚ) * (fee (R.crossRate xCap yCap g0) x : ℚ) := by
  refine (add_le_add (bill_le h0 h1 hg hX hY hx hY (leClass4_refl yCap))
    (mul_le_mul_of_nonneg_left (extra_asym_axis R.k x xCap yCap) (Nat.cast_nonneg g0))).trans ?_
  rw [fee_cast, fee_cast, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hi : R.rates xCap yCap i + g0 * (extraCostAsym R.k (eAxis i) yCap xCap yCap).toNat ≤
      (g0 + 1) * R.crossRate xCap yCap g0 i := by
    let a := R.rates xCap yCap i + g0 * (extraCostAsym R.k (eAxis i) yCap xCap yCap).toNat
    have l : (a + g0) % (g0 + 1) < g0 + 1 := Nat.mod_lt (a + g0) (by omega)
    have eq := Nat.mod_add_div (a + g0) (g0 + 1)
    change a ≤ (g0 + 1) * ((a + g0) / (g0 + 1))
    omega
  exact_mod_cast hi

end
end Koala7024
