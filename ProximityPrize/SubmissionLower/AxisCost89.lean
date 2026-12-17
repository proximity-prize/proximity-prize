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
  91*b.seedMass < p ∧ w ≤ 10902 ∧
  b.fee + 7478*b.seedMass + 14443422705974*w + 6600 ≤ t + 150000000000000 ∧
  b.fee + 18902*b.seedMass + 38784612996566*(min w 2864) + 6600 ≤
    t + 150000000000000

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
    (lo : 30 ≤ h+r) (hi : h+r ≤ 46) (rm : r ≤ 29)
    (cash : h ≤ 29 ∨ u < 2865) :
    paid + priceS2 h x u + priceS2 r y v ≤ t := by
  obtain ⟨ds,do',_,capW,pa,pb⟩ := d
  rw [ds,do'] at bill
  by_cases small : h ≤ 29
  · have a := fixed89 small (by decide) x u
    have c := fixed89 rm (by decide) y v
    change priceS2 h x u ≤ 7478 * (x + 2130706433 * u) + 2200 at a
    change priceS2 r y v ≤ 7478 * (y + 2130706433 * v) + 2200 at c
    omega
  have m : u ≤ min w 2864 := by omega
  by_cases n : r ≤ 9
  · have a := fixed89 (by omega : h≤46) (by decide) x u
    have c := fixed89 n (by decide) y v
    change priceS2 h x u ≤ 18902 * (x + 2130706433 * u) + 2200 at a
    change priceS2 r y v ≤ 698 * (y + 2130706433 * v) + 2200 at c
    omega
  have a := fixed89 (by omega : h≤36) (by decide) x u
  have c := fixed89 (by omega : r≤16) (by decide) y v
  change priceS2 h x u ≤ 11552 * (x + 2130706433 * u) + 2200 at a
  change priceS2 r y v ≤ 2252 * (y + 2130706433 * v) + 2200 at c
  omega

theorem price_pair89 {b : Book} {w t g : ℕ} (d : dual89 b w t) {env : Shape}
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env b.fee b.ordinateCredit b.seedCredit g b.seedMass w)
    (hiH : M.overhead.toNat ≤ 2823) (pr : ProjectedProduct P.parents P.projected)
    (lo : 30 ≤ P.projected.natDegree) (hi : P.projected.natDegree ≤ 46)
    {H R : Equation} (eq : P.projected=H*R) (rm : R.natDegree ≤ 29)
    (cash : H.natDegree ≤ 29 ∨ axisDegree H 1 < 2865) :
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

theorem tiny_triple98 {b : Book} {w t g : ℕ} (d : dual89 b w t) {env : Shape}
    {u del} {M : Model u del} {Γ} (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env b.fee b.ordinateCredit b.seedCredit g b.seedMass w)
    (hiH : M.overhead.toNat ≤ 2823) (pr : ProjectedProduct P.parents P.projected)
    (lo : 30 ≤ P.projected.natDegree) (hi : P.projected.natDegree ≤ 46)
    (tiny : Triple98 P.projected) : Γ.card ≤ t := by
  obtain ⟨H,R,Rz,eq,hh,rr,zz⟩ := tiny
  have hp := isPrimitive_of_dvd pr.primitive (show H∣P.projected from ⟨R*Rz,eq⟩)
  have qp := isPrimitive_of_dvd pr.primitive (show R*Rz∣P.projected from ⟨H,eq.trans (mul_comm ..)⟩)
  have rp := isPrimitive_of_dvd qp (dvd_mul_right ..)
  have zp := isPrimitive_of_dvd qp (dvd_mul_left ..)
  have cov := P.bill
  have sc := P.seed_cap
  have cap := P.axis_cap 1
  rw [eq,natDegree_mul hp.ne_zero qp.ne_zero,natDegree_mul rp.ne_zero zp.ne_zero] at lo hi cov
  rw [eq,K1_14_4.seedDegree_mul hp.ne_zero qp.ne_zero,K1_14_4.seedDegree_mul rp.ne_zero zp.ne_zero] at sc
  rw [K1_14_4.seedDegree_mul hp.ne_zero qp.ne_zero,K1_14_4.seedDegree_mul rp.ne_zero zp.ne_zero] at cov
  rw [eq,KoalaRect.axisDegree_mul hp.ne_zero qp.ne_zero,KoalaRect.axisDegree_mul rp.ne_zero zp.ne_zero] at cap
  let rem := Γ \ P.paid
  let ev (z : K) (A : Equation) := (A.map (graphEval (M.label z))).eval (atX (F.scalar z))
  have root (z : K) (hz : z ∈ rem) : ev z H = 0 ∨ ev z R = 0 ∨ ev z Rz = 0 := by
    obtain ⟨q,hq,hat⟩ := (P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2
    have h0 := hat (Polynomial.C P.projected) (pr.vanishes q hq)
    have ez : ev z P.projected = 0 := by
      simpa [ev,K1_14.jetAt,Polynomial.eval₂_C,Polynomial.eval_map] using h0
    rw [eq] at ez
    unfold ev at ez
    simp only [Polynomial.map_mul,eval_mul,mul_eq_zero] at ez
    exact ez
  have se := pr.separable
  rw [eq,Polynomial.map_mul,Polynomial.map_mul] at se
  have ct (e a : ℕ) (ed : e ≤ 46) (ad : a ≤ b.seedMass) :
      (2*e-1)*a < p :=
    (Nat.mul_le_mul (by omega : 2*e-1 ≤ 91) ad).trans_lt d.2.2.1
  let S := rem.filter fun z => ev z H = 0
  let T := rem.filter fun z => ev z R = 0
  let V := rem.filter fun z => ev z Rz = 0
  have sq := se.of_dvd (dvd_mul_left ..)
  have subset : rem ⊆ S ∪ (T ∪ V) := by
    intro z hz
    simp only [mem_union,S,T,V,mem_filter,hz,true_and]
    exact root z hz
  have total : rem.card ≤ S.card+(T.card+V.card) :=
    (card_le_card subset).trans ((card_union_le S _).trans (Nat.add_le_add_left (card_union_le T V) _))
  have sub : Γ.card ≤ rem.card + P.paid.card := card_le_card_sdiff_add_card
  have cnt0 := owned_count_s2_6978 F
    (show S ⊆ Γ from (filter_subset _ rem).trans sdiff_subset) hiH H hp
    (se.of_dvd (dvd_mul_right ..)) (by omega) le_rfl le_rfl
    (ct _ _ (by omega) (by omega)) (fun z hz => (mem_filter.mp hz).2)
  have cost0 := cnt0.trans (fixed89 hh (by decide) _ _)
  change S.card ≤ 7478 * (K1_14_4.seedDegree H + 2130706433 * axisDegree H 1) + 2200 at cost0
  have bd0 := axisDegree_le_seedDegree H 1
  have cnt1 := owned_count_s2_6978 F
    (show T ⊆ Γ from (filter_subset _ rem).trans sdiff_subset) hiH R rp
    (sq.of_dvd (dvd_mul_right ..)) (by omega) le_rfl le_rfl
    (ct _ _ (by omega) (by omega)) (fun z hz => (mem_filter.mp hz).2)
  have cost1 := cnt1.trans (fixed89 rr (by decide) _ _)
  change T.card ≤ 7478 * (K1_14_4.seedDegree R + 2130706433 * axisDegree R 1) + 2200 at cost1
  have bd1 := axisDegree_le_seedDegree R 1
  have cnt2 := owned_count_s2_6978 F
    (show V ⊆ Γ from (filter_subset _ rem).trans sdiff_subset) hiH Rz zp
    (sq.of_dvd (dvd_mul_left ..)) (by omega) le_rfl le_rfl
    (ct _ _ (by omega) (by omega)) (fun z hz => (mem_filter.mp hz).2)
  have cost2 := cnt2.trans (fixed89 zz (by decide) _ _)
  change V.card ≤ 7478 * (K1_14_4.seedDegree Rz + 2130706433 * axisDegree Rz 1) + 2200 at cost2
  have bd2 := axisDegree_le_seedDegree Rz 1
  obtain ⟨ds,do',_,_,pa,_⟩ := d
  generalize he : P.paid.card = spent at cov sub
  rw [ds,do'] at cov
  omega

end
end Research6966.AxisWitness89

