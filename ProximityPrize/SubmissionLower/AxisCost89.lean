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
  91*b.seedMass < p ∧ w ≤ 12000 ∧
  b.fee + 9698*b.seedMass + 19173590987234*w + 4400 ≤ t + 170000000000000 ∧
  b.fee + 18902*b.seedMass + 1186167279848*w + 37598445716718*(min w 2499) + 4400 ≤
    t + 170000000000000

instance (b : Book) (w t : ℕ) : Decidable (dual89 b w t) := by
  unfold dual89; infer_instance

private theorem fixed89 {e n : ℕ} (le : e ≤ n) (hi : n ≤ 46) (a b : ℕ) :
    priceS2 e a b ≤ coeffP n * (a + p * b) + 2200 := by
  unfold priceS2 priceS2Axis
  split
  · omega
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (coeffP_mono le))
  exact (Nat.mul_le_mul (show max 3 e-1 ≤ 45 by omega) (by omega : e≤46)).trans (by decide)

private theorem bill89 {b : Book} {w t : ℕ} (d : dual89 b w t)
    {paid h r x y u v : ℕ}
    (bill : paid + b.ordinateCredit*(h+r) + b.seedCredit*(x+y) ≤ b.fee)
    (sm : x+y ≤ b.seedMass) (lim : u+v ≤ w) (hw : u ≤ x) (rw' : v ≤ y)
    (lo : 34 ≤ h+r) (hi : h+r ≤ 46) (rm : r ≤ 33)
    (cash : h ≤ 33 ∨ u < 2500) :
    paid + priceS2 h x u + priceS2 r y v ≤ t := by
  obtain ⟨ds,do',_,_,pa,pb⟩ := d
  rw [ds,do'] at bill
  by_cases small : h ≤ 33
  · have a := fixed89 small (by decide) x u
    have c := fixed89 rm (by decide) y v
    change priceS2 h x u ≤ 9698 * (x + 2130706433 * u) + 2200 at a
    change priceS2 r y v ≤ 9698 * (y + 2130706433 * v) + 2200 at c
    omega
  have a := fixed89 (by omega : h≤46) (by decide) x u
  have c := fixed89 (by omega : r≤12) (by decide) y v
  change priceS2 h x u ≤ 18902 * (x + 2130706433 * u) + 2200 at a
  change priceS2 r y v ≤ 1256 * (y + 2130706433 * v) + 2200 at c
  have m : u ≤ min w 2499 := by omega
  omega

theorem price_pair89 {b : Book} {w t g : ℕ} (d : dual89 b w t) {env : Shape}
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env b.fee b.ordinateCredit b.seedCredit g b.seedMass w)
    (hiH : M.overhead.toNat ≤ 2823) (pr : ProjectedProduct P.parents P.projected)
    (lo : 34 ≤ P.projected.natDegree) (hi : P.projected.natDegree ≤ 46)
    {H R : Equation} (eq : P.projected=H*R) (rm : R.natDegree ≤ 33)
    (cash : H.natDegree ≤ 33 ∨ axisDegree H 1 < 2500) :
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
  have due := bill89 d cov sc cap (axisDegree_le_seedDegree H 1) (axisDegree_le_seedDegree R 1) lo hi rm cash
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
  have ct (e a : ℕ) (ed : e ≤ 46) (ad : a ≤ b.seedMass) :
      (2*e-1)*a < p :=
    (Nat.mul_le_mul (by omega : 2*e-1 ≤ 91) ad).trans_lt d.2.2.1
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

end
end Research6966.AxisWitness89

