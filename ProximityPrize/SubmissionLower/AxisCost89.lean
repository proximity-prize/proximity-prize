import ProximityPrize.SubmissionLower.AxisFactor89
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
namespace Research6966.AxisWitness89
noncomputable section
open K1 (K I p)
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open Research6969 Lower6960
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.ShaveS2Core
open Koala6978.Band78.PacketS2 (Packet)
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open scoped Polynomial Classical

def dual89 (b : Book) (w t : ℕ) : Prop :=
  b.seedCredit = 1490000000000 ∧ b.ordinateCredit = 5000000000000 ∧
  107*b.seedMass < p ∧ w ≤ 12000 ∧
  b.fee + 9116*b.seedMass + 17933519843228*w + 4400 ≤ t + 165000000000000 ∧
  b.fee + 26078*b.seedMass + 54074562359774*2099 + 5800 ≤ t + 165000000000000

instance (b : Book) (w t : ℕ) : Decidable (dual89 b w t) := by
  unfold dual89; infer_instance

private theorem fixed89 {e n : ℕ} (le : e ≤ n) (hi : n ≤ 54) (a b : ℕ) :
    priceS2 e a b ≤ coeffP n * (a + p * b) + 2900 := by
  unfold priceS2 priceS2Axis
  split
  · omega
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (coeffP_mono le))
  exact (Nat.mul_le_mul (show max 3 e-1 ≤ 53 by omega) (by omega : e≤54)).trans (by decide)

/-- If the main factor has degree at most 44, the complementary degree is
at most 21.  In the remaining case, degree at most 9 costs less than the seed credit. -/
private theorem bill89 {b : Book} {w t : ℕ} (d : dual89 b w t)
    {paid h r x y u v : ℕ}
    (bill : paid + b.ordinateCredit*(h+r) + b.seedCredit*(x+y) ≤ b.fee)
    (sm : x+y ≤ b.seedMass) (lim : u+v ≤ w) (hw : u ≤ x) (rw' : v ≤ y)
    (lo : 33 ≤ h) (hi : h+r ≤ 54)
    (cash : u < 2100) :
    paid + priceS2 h x u + priceS2 r y v ≤ t := by
  obtain ⟨ds,do',_,_,pa,pb⟩ := d
  rw [ds,do'] at bill
  by_cases mid : h ≤ 44
  · have a := fixed89 mid (by decide) x u
    have c := fixed89 (by omega : r≤21) (by decide) y v
    change priceS2 h x u ≤ 17288 * (x + 2130706433 * u) + 2900 at a
    change priceS2 r y v ≤ 3902 * (y + 2130706433 * v) + 2900 at c
    omega
  have a := fixed89 (by omega : h≤54) (by decide) x u
  have c := fixed89 (by omega : r≤9) (by decide) y v
  change priceS2 h x u ≤ 26078 * (x + 2130706433 * u) + 2900 at a
  change priceS2 r y v ≤ 698 * (y + 2130706433 * v) + 2900 at c
  omega

theorem price_pair89 {b : Book} {w t g : ℕ} (d : dual89 b w t) {env : Shape}
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env b.fee b.ordinateCredit b.seedCredit g b.seedMass w)
    (hiH : M.overhead.toNat ≤ 2823) (pr : ProjectedProduct P.parents P.projected)
    (lo : 33 ≤ P.projected.natDegree) (hi : P.projected.natDegree ≤ 54)
    {H R : Equation} (eq : P.projected=H*R) (main : 33 ≤ H.natDegree)
    (cash : axisDegree H 1 < 2100) :
    Γ.card ≤ t := by
  have hp := isPrimitive_of_dvd pr.primitive (show H∣P.projected from ⟨R,eq⟩)
  have rp := isPrimitive_of_dvd pr.primitive (show R∣P.projected from ⟨H,eq.trans (mul_comm ..)⟩)
  have cov := P.bill
  have sc := P.seed_cap
  have cap := P.axis_cap 1
  rw [eq,natDegree_mul hp.ne_zero rp.ne_zero] at lo hi cov
  rw [eq,K1_14_4.seedDegree_mul hp.ne_zero rp.ne_zero] at sc
  rw [K1_14_4.seedDegree_mul hp.ne_zero rp.ne_zero] at cov
  rw [eq,KoalaRect.axisDegree_mul hp.ne_zero rp.ne_zero] at cap
  have due := bill89 d cov sc cap (axisDegree_le_seedDegree H 1) (axisDegree_le_seedDegree R 1) main hi cash
  let rem := Γ \ P.paid
  let ev (z : K) (A : Equation) := (A.map (graphEval (M.label z))).eval (atX (F.scalar z))
  have root (z : K) (hz : z ∈ rem) : ev z H = 0 ∨ ev z R = 0 := by
    obtain ⟨q,hq,hat⟩ := (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
    have h0 := hat (Polynomial.C P.projected) (pr.vanishes q hq)
    have ez : ev z P.projected = 0 := by
      simpa [ev,K1_14.jetAt,Polynomial.eval₂_C,Polynomial.eval_map] using h0
    rw [eq] at ez
    unfold ev at ez
    rw [Polynomial.map_mul,eval_mul,mul_eq_zero] at ez
    exact ez
  have se := pr.separable
  rw [eq,Polynomial.map_mul] at se
  have ct (e a : ℕ) (ed : e ≤ 54) (ad : a ≤ b.seedMass) :
      (2*e-1)*a < p :=
    (Nat.mul_le_mul (by omega : 2*e-1 ≤ 107) ad).trans_lt d.2.2.1
  let S := rem.filter fun z => ev z H = 0
  let T := rem.filter fun z => ¬ ev z H = 0
  have hcnt := owned_count_s2_6978 F
    (show S ⊆ Γ from (filter_subset _ rem).trans sdiff_subset) hiH H hp
    (se.of_dvd (dvd_mul_right ..)) (by omega) le_rfl le_rfl
    (ct _ _ (by omega) (by omega)) (fun z hz => (mem_filter.mp hz).2)
  have rcnt := owned_count_s2_6978 F
    (show T ⊆ Γ from (filter_subset _ rem).trans sdiff_subset) hiH R rp
    (se.of_dvd (dvd_mul_left ..)) (by omega) le_rfl le_rfl
    (ct _ _ (by omega) (by omega))
    (fun z hz => (root z (mem_filter.mp hz).1).resolve_left (mem_filter.mp hz).2)
  have both : S.card + T.card = rem.card := rem.card_filter_add_card_filter_not _
  have sub : Γ.card ≤ rem.card + P.paid.card := card_le_card_sdiff_add_card
  omega

/-- Charge small irreducibles additively. A polynomial of degree 54 can have
three degree-18 factors, so a partition into only two pieces of degree at most 33
would not suffice here. -/
private theorem owned_parts89 {u del} {M : Model u del} {Γ} (F : Family M Γ)
    (hiH : M.overhead.toNat ≤ 2823) (n : ℕ)
    {f : Equation} (pr : f.IsPrimitive) (le : f.natDegree ≤ n)
    (se : (f.map (algebraMap Seeds SeedField)).Separable)
    (ct : 107 * seedDegree f < p)
    (none : ∀ H : Equation, H ∣ f → Irreducible H → H.natDegree ≤ 32)
    {S : Finset K} (sub : S ⊆ Γ)
    (hit : ∀ z ∈ S, (f.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0) :
    S.card ≤ 9116 * (seedDegree f + 2130706433 * axisDegree f 1) + 32 * f.natDegree := by
  induction n generalizing f S with
  | zero =>
    have a := owned_count_s2_6978 F sub hiH f pr se (by omega) le_rfl le_rfl
      ((Nat.mul_le_mul_right _ (by omega : 2 * f.natDegree - 1 ≤ 107)).trans_lt ct) hit
    simp only [priceS2, priceS2Axis, (by omega : f.natDegree = 0), ite_true] at a
    omega
  | succ n ih =>
    by_cases sm : f.natDegree ≤ 32
    · have a := owned_count_s2_6978 F sub hiH f pr se (by omega) le_rfl le_rfl
        ((Nat.mul_le_mul_right _ (by omega : 2 * f.natDegree - 1 ≤ 107)).trans_lt ct) hit
      refine a.trans ?_
      unfold priceS2 priceS2Axis
      split
      · omega
      change _ ≤ coeffP 32 * (seedDegree f + p * axisDegree f 1) + 32 * f.natDegree
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (coeffP_mono sm))
        (Nat.mul_le_mul_right _ (by omega))
    have nu : ¬ IsUnit f := by
      intro u
      have := natDegree_eq_zero_of_isUnit u
      omega
    have ni : ¬ Irreducible f := fun hf => sm (none f dvd_rfl hf)
    obtain ⟨a,b,eq,na,nb⟩ : ∃ a b : Equation, f = a*b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      by_contra! h
      exact ni ⟨nu,fun a b he => or_iff_not_imp_left.mpr (h a b he)⟩
    have ad : a ∣ f := ⟨b,eq⟩
    have bd : b ∣ f := ⟨a,eq.trans (mul_comm ..)⟩
    have ap := isPrimitive_of_dvd pr ad
    have bp := isPrimitive_of_dvd pr bd
    have pa : a.natDegree ≠ 0 := fun h => na (JointOwnership.zero_grade_unit ap h)
    have pb : b.natDegree ≠ 0 := fun h => nb (JointOwnership.zero_grade_unit bp h)
    rw [eq,natDegree_mul ap.ne_zero bp.ne_zero] at le
    rw [eq,K1_14_4.seedDegree_mul ap.ne_zero bp.ne_zero] at ct
    rw [eq,Polynomial.map_mul] at se
    let ev (z : K) (A : Equation) := (A.map (graphEval (M.label z))).eval (atX (F.scalar z))
    have root (z : K) (hz : z ∈ S) : ev z a = 0 ∨ ev z b = 0 := by
      have h0 := hit z hz
      rw [eq,Polynomial.map_mul,eval_mul,mul_eq_zero] at h0
      exact h0
    let U := S.filter fun z => ev z a = 0
    let V := S.filter fun z => ¬ ev z a = 0
    have uc := ih ap (by omega) (se.of_dvd (dvd_mul_right ..)) (by omega)
      (fun H d h => none H (d.trans ad) h) (show U ⊆ Γ from (filter_subset _ _).trans sub)
      (fun z hz => (mem_filter.mp hz).2)
    have vc := ih bp (by omega) (se.of_dvd (dvd_mul_left ..)) (by omega)
      (fun H d h => none H (d.trans bd) h) (show V ⊆ Γ from (filter_subset _ _).trans sub)
      (fun z hz => (root z (mem_filter.mp hz).1).resolve_left (mem_filter.mp hz).2)
    have both : U.card + V.card = S.card := S.card_filter_add_card_filter_not _
    rw [eq,K1_14_4.seedDegree_mul ap.ne_zero bp.ne_zero,
      KoalaRect.axisDegree_mul ap.ne_zero bp.ne_zero,natDegree_mul ap.ne_zero bp.ne_zero]
    omega

private theorem small_bill89 {b : Book} {w t : ℕ} (d : dual89 b w t)
    {paid card e x u : ℕ}
    (bill : paid + b.ordinateCredit*e + b.seedCredit*x ≤ b.fee)
    (sm : x ≤ b.seedMass) (lim : u ≤ w) (hw : u ≤ x)
    (lo : 33 ≤ e) (hi : e ≤ 54)
    (own : card ≤ 9116 * (x + 2130706433 * u) + 32 * e) :
    card + paid ≤ t := by
  obtain ⟨ds,do',_,_,pa,_⟩ := d
  rw [ds,do'] at bill
  omega

theorem price_small_parts89 {b : Book} {w t g : ℕ} (d : dual89 b w t) {env : Shape}
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env b.fee b.ordinateCredit b.seedCredit g b.seedMass w)
    (hiH : M.overhead.toNat ≤ 2823) (pr : ProjectedProduct P.parents P.projected)
    (lo : 33 ≤ P.projected.natDegree) (hi : P.projected.natDegree ≤ 54)
    (none : ∀ H : Equation, H ∣ P.projected → Irreducible H → H.natDegree ≤ 32) :
    Γ.card ≤ t := by
  let rem := Γ \ P.paid
  have cov := P.bill
  have sc := P.seed_cap
  have cap := P.axis_cap 1
  have wt := axisDegree_le_seedDegree P.projected 1
  have own := owned_parts89 F hiH 54 pr.primitive hi pr.separable
    ((Nat.mul_le_mul_left _ sc).trans_lt d.2.2.1) none (show rem ⊆ Γ from sdiff_subset)
    (fun z hz => by
      obtain ⟨q,hq,hat⟩ := (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
      have h0 := hat (Polynomial.C P.projected) (pr.vanishes q hq)
      simpa [K1_14.jetAt,Polynomial.eval₂_C,Polynomial.eval_map] using h0)
  have sub : Γ.card ≤ rem.card + P.paid.card := card_le_card_sdiff_add_card
  exact sub.trans (small_bill89 d cov sc cap wt lo hi own)

end
end Research6966.AxisWitness89
