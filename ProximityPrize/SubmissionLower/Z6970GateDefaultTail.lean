import ProximityPrize.SubmissionLower.Z6970GateLeadingSparse
import ProximityPrize.SubmissionLower.Z6970GateFastEval
import ProximityPrize.SubmissionLower.Gate6966Tail
set_option Elab.async false

-- merged module Z6970GateRowReceipt
section Merged_Z6970GateRowReceipt
set_option Elab.async false

set_option autoImplicit false
namespace Gate6970Row
open Gate6966Cell (Gt Lv)
open ExpandedGate6970.H2307Numeric (checked checked_add mass mass_add)

structure Receipt (g : Gt) (ws : List ℕ) (lv : Lv) (lo n : ℕ) (v : ℤ) : Prop where
  cells : checked g ws lv lo n = true
  amount : mass lv lo n = v



theorem join {g : Gt} {ws : List ℕ} {lv : Lv} {lo n m : ℕ} {v w : ℤ}
    (one : Receipt g ws lv lo n v) (two : Receipt g ws lv (lo+n) m w) :
    Receipt g ws lv lo (n+m) (v+w) :=
  ⟨checked_add g ws lv lo n m one.cells two.cells,
    (mass_add lv lo n m).trans (congrArg₂ (· + ·) one.amount two.amount)⟩

end Gate6970Row

end Merged_Z6970GateRowReceipt

-- merged module Z6970GateTailArithmetic
section Merged_Z6970GateTailArithmetic

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace Gate6970Row
open Gate6966Cell
open Gate6966FreeCard (mn)

attribute [local irreducible] Gate6966Cell.VD Gate6966Cell.TT

def fallbackRounded (a rho : Nat) : Nat :=
  (10000000 * a * a + rho * rho - 1) / (rho * rho)

def fallbackPair (r a : Nat) : Nat × Nat :=
  if a = 0 then (0, 0) else (2*(r-a), fallbackRounded a (r-a))

private theorem fallbackRounded_antitone {a p q : Nat} (ha : 0 < a) (hp : 0 < p) (hpq : p ≤ q) :
    fallbackRounded a q ≤ fallbackRounded a p := by
  have hN : 0 < 10000000 * a * a := by positivity
  have hp2 : 0 < p * p := by positivity
  have hq : 0 < q := hp.trans_le hpq
  have hq2 : 0 < q * q := by positivity
  unfold fallbackRounded
  rw [show 10000000 * a * a + q * q - 1 = (10000000 * a * a - 1) + q * q by omega,
    show 10000000 * a * a + p * p - 1 = (10000000 * a * a - 1) + p * p by omega,
    Nat.add_div_right _ hq2, Nat.add_div_right _ hp2]
  exact Nat.add_le_add_right (Nat.div_le_div_left (Nat.mul_le_mul hpq hpq) hp2) 1

private theorem normalized_mono {p q x y zp zq limit : Nat} (hp : 0 < p) (hpq : p ≤ q)
    (hz : zq ≤ zp) (check : x + p * y + p * p * zp ≤ p * p * limit) :
    x + q * y + q * q * zq ≤ q * q * limit := by
  have hp2 : 0 < p * p := by positivity
  apply Nat.le_of_mul_le_mul_left _ hp2
  calc
    (p*p) * (x + q*y + q*q*zq) ≤ (q*q) * (x + p*y + p*p*zp) := by
      have h0 : p*p*x ≤ q*q*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul hpq hpq)
      have h1 : p*p*(q*y) ≤ q*q*(p*y) := by
        calc
          p*p*(q*y) = (p*q*y)*p := by ring
          _ ≤ (p*q*y)*q := Nat.mul_le_mul_left _ hpq
          _ = q*q*(p*y) := by ring
      have h2 : p*p*(q*q*zq) ≤ q*q*(p*p*zp) := by
        rw [show p*p*(q*q*zq) = q*q*(p*p*zq) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz)
      simpa only [Nat.mul_add] using Nat.add_le_add (Nat.add_le_add h0 h1) h2
    _ ≤ (q*q) * (p*p*limit) := Nat.mul_le_mul_left _ check
    _ = (p*p) * (q*q*limit) := by ring

private theorem factor_rhs (sc A d v : Nat) :
    sc * A * (2*v*v*v) * d = (2*v) * (v*v*(sc*A*d)) := by ring

private theorem factor_base (v d yy ey xe : Nat) :
    2*v*d*yy + 2*v*d*ey + 2*v*v*d*xe = 2*v*(d*(yy+ey)+v*(d*xe)) := by ring

private theorem factor_fallback (v d ey xe xy c sep : Nat) :
    2*v*d*ey + 2*v*v*d*xe + 2*v*v*d*xy + 2*c*v*v*v*sep =
      (2*v) * (d*ey + v*(d*(xe+xy)) + v*v*(c*sep)) := by ring

private theorem bound_mono {p q x y zp zq limit : Nat} (hp : 0 < p) (hpq : p ≤ q)
    (hz : zq ≤ zp) (h : (2*p) * (x+p*y+p*p*zp) ≤ (2*p) * (p*p*limit)) :
    (2*q) * (x+q*y+q*q*zq) ≤ (2*q) * (q*q*limit) :=
  Nat.mul_le_mul_left (2*q) (normalized_mono hp hpq hz
    (Nat.le_of_mul_le_mul_left h (by positivity)))

private theorem ls_class_mono (G : Gt) {p q cp cq : Nat} (hp : 0 < p) (hpq : p ≤ q)
    (hc : cq ≤ cp) (yb yj yt hb hj ht : Nat)
    (h : LS G p (2*p) cp yb yj yt hb hj ht ≤ G.sc*G.A*(2*p*p*p)*VD) :
    LS G q (2*q) cq yb yj yt hb hj ht ≤ G.sc*G.A*(2*q*q*q)*VD := by
  let ey := TT G (hB G.lift hb hj) (hJ G.lift hj) (hT G.lift hj ht)
    (hB G.lift yb yj) (hJ G.lift yj) (hT G.lift yj yt)
  let xe := TT G (Gate6966FreeCard.mx G.xb G.xj) G.xj G.xt
    (hB G.lift hb hj) (hJ G.lift hj) (hT G.lift hj ht)
  let xy := TT G (Gate6966FreeCard.mx G.xb G.xj) G.xj G.xt
    (hB G.lift yb yj) (hJ G.lift yj) (hT G.lift yj yt)
  have shape (v c : Nat) : LS G v (2*v) c yb yj yt hb hj ht =
      (2*v) * (VD*ey + v*(VD*(xe+xy)) + v*v*(c*G.tsep)) := by
    unfold LS
    simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    exact factor_fallback v VD ey xe xy c G.tsep
  rw [shape p cp, factor_rhs G.sc G.A VD p] at h
  rw [shape q cq, factor_rhs G.sc G.A VD q]
  exact bound_mono (p:=p) (q:=q) (x:=VD*ey) (y:=VD*(xe+xy)) (zp:=cp*G.tsep) (zq:=cq*G.tsep)
    (limit:=G.sc*G.A*VD) hp hpq (Nat.mul_le_mul_right G.tsep hc) h

theorem fallback_lhs {G : Gt} {r s a W B0 B1 B2 yb yj yt hb hj ht : Nat}
    (positive : 0 < a) (ha : a < r) (hrs : r ≤ s)
    (h : lhsV (mkPr G r a (fallbackPair r a).1 (fallbackPair r a).2 W B0 B1 B2)
        yb yj yt hb hj ht ≤ (mkPr G r a (fallbackPair r a).1 (fallbackPair r a).2 W B0 B1 B2).rhs) :
    lhsV (mkPr G s a (fallbackPair s a).1 (fallbackPair s a).2 W B0 B1 B2)
        yb yj yt hb hj ht ≤ (mkPr G s a (fallbackPair s a).1 (fallbackPair s a).2 W B0 B1 B2).rhs := by
  rw [lhsV_eq] at h ⊢
  let p := r-a
  let q := s-a
  have hp : 0 < p := Nat.sub_pos_of_lt ha
  have hpq : p ≤ q := Nat.sub_le_sub_right hrs a
  change LS G p (fallbackPair r a).1 (fallbackPair r a).2 yb yj yt hb hj ht ≤
    G.sc*G.A*(2*p*p*p)*VD at h
  change LS G q (fallbackPair s a).1 (fallbackPair s a).2 yb yj yt hb hj ht ≤
    G.sc*G.A*(2*q*q*q)*VD
  simp only [fallbackPair, if_neg (ne_of_gt positive)] at h ⊢
  have hc := fallbackRounded_antitone positive hp hpq
  exact ls_class_mono G (p:=p) (q:=q) (cp:=fallbackRounded a p) (cq:=fallbackRounded a q)
    hp hpq hc yb yj yt hb hj ht h

theorem cell_transfer (P Q : Pr)
    (t0 : Q.t0 = P.t0) (t1 : Q.t1 = P.t1) (t2 : Q.t2 = P.t2) (w : Q.W = P.W)
    (transfer : ∀ yb yj yt hb hj ht,
      lhsV P yb yj yt hb hj ht ≤ P.rhs → lhsV Q yb yj yt hb hj ht ≤ Q.rhs) :
    ∀ f l0 l1 l2 h0 h1 h2, cell P f l0 l1 l2 h0 h1 h2 = true →
      cell Q f l0 l1 l2 h0 h1 h2 = true := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ h; simp [cell] at h
  | succ f ih =>
    intro l0 l1 l2 h0 h1 h2 h
    unfold cell at h ⊢
    simp only [t0, t1, t2, w, Bool.cond_eq_ite, Bool.or_eq_true, Nat.blt_eq,
      Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h ⊢
    split_ifs at h with outside free gate singleton split0 split1
    · simp only [if_pos outside]
    · simp only [if_neg outside, if_pos free]
    · simp only [if_neg outside, if_neg free, if_pos (transfer _ _ _ _ _ _ gate)]
    · obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
      simp only [if_neg outside, if_neg free, if_neg singleton, if_pos split0,
        ih _ _ _ _ _ _ left, ih _ _ _ _ _ _ right]
      split <;> rfl
    · obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
      simp only [if_neg outside, if_neg free, if_neg singleton, if_neg split0, if_pos split1,
        ih _ _ _ _ _ _ left, ih _ _ _ _ _ _ right]
      split <;> rfl
    · obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
      simp only [if_neg outside, if_neg free, if_neg singleton, if_neg split0, if_neg split1,
        ih _ _ _ _ _ _ left, ih _ _ _ _ _ _ right]
      split <;> rfl

end Gate6970Row

end Merged_Z6970GateTailArithmetic

-- merged module Z6970GateDefaultTail
section Merged_Z6970GateDefaultTail
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

namespace Gate6970Row
open Gate6966Cell

attribute [local irreducible] Gate6966Cell.cell

private theorem noClass {word r a : Nat} (hw : word % 256 = 0) :
    wordCV word r a = fallbackPair r a := by
  by_cases h : a = 0
  · simp [wordCV, fallbackPair, h]
  · simp [wordCV, fallbackPair, fallbackRounded, hw, h, Bool.cond_eq_ite]

private def baseOnly (G : Gt) (r : Nat) : Bool :=
  cellF (mkPr G r 0 0 0 0 4024 1679 500) 80 0 0 0 4024 1679 500

def baseTailOK (G : Gt) (lo n : Nat) : Bool :=
  (List.range n).all fun i => baseOnly G (lo+i+1)

private theorem rowAtLeast (G : Gt) {r s word : Nat}
    (classLimit : min (4024/G.lb) (min (1679/G.lj) (500/G.lt)) < r)
    (hrs : r ≤ s) (fallback : word % 256 = 0) (base : baseOnly G s = true)
    (h : rowOK G r 0 (4024,1679,500,0) = true) :
    rowOK G s word (4024,1679,500,0) = true := by
  simp only [rowOK, levelOKF_eq, levelOK, List.all_eq_true] at h ⊢
  intro a ha
  have hab : a < r := (Nat.lt_succ_iff.mp (List.mem_range.mp ha)).trans_lt classLimit
  have has : a < s := hab.trans_le hrs
  specialize h a ha
  simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.not_le.mpr hab, Nat.not_le.mpr has, if_false,
    noClass (show 0 % 256 = 0 by rfl), noClass fallback] at h ⊢
  by_cases az : a = 0
  · subst a
    rw [baseOnly, cellF_eq] at base
    simpa only [fallbackPair, if_pos (show (0 : Nat) = 0 by rfl), ite_true, Nat.zero_mul, Nat.sub_zero] using base
  · let P := mkPr G r a (fallbackPair r a).1 (fallbackPair r a).2 0 4024 1679 500
    let Q := mkPr G s a (fallbackPair s a).1 (fallbackPair s a).2 0 4024 1679 500
    exact cell_transfer P Q rfl rfl rfl rfl
      (fun _ _ _ _ _ _ => fallback_lhs (G:=G) (r:=r) (s:=s) (a:=a)
        (W:=0) (B0:=4024) (B1:=1679) (B2:=500) (Nat.pos_of_ne_zero az) hab hrs)
      80 0 0 0 (4024-a*G.lb) (1679-a*G.lj) (500-a*G.lt) h

open ExpandedGate6970.H2307Numeric (checked defaultRow)

def defaultTailOK (ws : List Nat) (lv : Lv) (lo n : Nat) : Bool :=
  (List.range n).all fun i =>
    let row := lv.getD (lo+i) defaultRow
    decide (row = defaultRow ∧ (ws.getD (lo+i) 0) % 256 = 0)

theorem defaultTail (G : Gt) (ws : List Nat) (lv : Lv) (lo n : Nat)
    (classLimit : min (4024/G.lb) (min (1679/G.lj) (500/G.lt)) < lo+1)
    (fallback : defaultTailOK ws lv lo n = true)
    (first : rowOK G (lo+1) 0 defaultRow = true)
    (base : baseTailOK G lo n = true)
    (mass : Gate6970Leading.sparseMass lv lo n = 0) : Receipt G ws lv lo n 0 := by
  refine ⟨?_, (Gate6970Leading.sparseMass_eq lv lo n).symm.trans mass⟩
  simp only [checked, List.all_eq_true]
  intro i hi
  have localOK : decide (lv.getD (lo+i) defaultRow = defaultRow ∧
      (ws.getD (lo+i) 0) % 256 = 0) = true := List.all_eq_true.mp fallback i hi
  obtain ⟨hrow, hword⟩ := of_decide_eq_true localOK
  rw [hrow]
  simp only [← wordCV_eq ws (lo+i)]
  exact rowAtLeast G classLimit (by omega) hword (List.all_eq_true.mp base i hi) first

end Gate6970Row

end Merged_Z6970GateDefaultTail
