import ProximityPrize.SubmissionLower.Z6970GateLeadingSparse
import ProximityPrize.SubmissionLower.Gate6966Tail

section ZMerged_Z6970GateFastEval
set_option Elab.async false

set_option autoImplicit false
namespace Gate6970Row
open Gate6966Cell (Gt Lv levelOKF cellF freeF mkPr Pr mnN lhsF hBF hJF hTF ZNpF ZNmF DqF kCp kAp kBp kCm kAm kBm kUp lin tabCp tabAp tabBp)

/-- Packed 10-bit table lookup: entry `i` of `T`. -/
def sel (T i : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 10 i)) 1023

def linT (T1 T2 T3 i b j : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mul (sel T1 i) b) (Nat.mul (sel T2 i) j)) (sel T3 i)

theorem linC_eq (i b j : ℕ) (h : i < 6) :
    linT 635852784843510624 538611609003030888 594159332842159968 i b j = lin (tabCp i) b j := by
  interval_cases i <;> rfl
theorem linA_eq (i b j : ℕ) (h : i < 12) :
    linT 826641052925887916639648146936001448 527424203134835235573737019526207776
      684950618798889078941322767602640736 i b j = lin (tabAp i) b j := by
  interval_cases i <;> rfl
theorem linB_eq (i b j : ℕ) (h : i < 12) :
    linT 966833201803980009447676023254361000 457328128695789189169723081367028000
      790094730457458148547343674841410400 i b j = lin (tabBp i) b j := by
  interval_cases i <;> rfl

def ZNpG (b j : ℕ) : ℕ :=
  bif Nat.ble j b then Nat.add (kCp b j) (linT 635852784843510624 538611609003030888 594159332842159968 (Nat.mod j 6) b j)
  else bif Nat.ble (Nat.mul 3 b) j then kUp b
  else bif Nat.ble j (Nat.mul 2 b) then Nat.add (kAp b j)
    (linT 826641052925887916639648146936001448 527424203134835235573737019526207776
      684950618798889078941322767602640736 (Nat.add (Nat.mul 6 (Nat.mod b 2)) (Nat.mod j 6)) b j)
  else Nat.add (kBp b j)
    (linT 966833201803980009447676023254361000 457328128695789189169723081367028000
      790094730457458148547343674841410400 (Nat.add (Nat.mul 6 (Nat.mod b 2)) (Nat.mod j 6)) b j)

theorem ZNpG_eq (b j : ℕ) : ZNpG b j = ZNpF b j := by
  have h2 : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h6 : j % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h12 : 6 * (b % 2) + j % 6 < 12 := by omega
  have h12' : Nat.add (Nat.mul 6 (Nat.mod b 2)) (Nat.mod j 6) < 12 := by
    show 6 * (b % 2) + j % 6 < 12
    omega
  have e1 := linC_eq (Nat.mod j 6) b j h6
  have e2 := linA_eq (Nat.add (Nat.mul 6 (Nat.mod b 2)) (Nat.mod j 6)) b j h12'
  have e3 := linB_eq (Nat.add (Nat.mul 6 (Nat.mod b 2)) (Nat.mod j 6)) b j h12'
  unfold ZNpG ZNpF
  rw [e1, e2, e3]

def DqG (b j : ℕ) : ℕ :=
  Nat.div (bif Nat.ble j b then Nat.sub (Nat.add (kCp b j) (linT 635852784843510624 538611609003030888 594159332842159968 (Nat.mod j 6) b j)) (kCm j)
  else bif Nat.ble (Nat.mul 3 b) j then kUp b
  else bif Nat.ble j (Nat.mul 2 b) then Nat.sub (Nat.add (kAp b j)
    (linT 826641052925887916639648146936001448 527424203134835235573737019526207776
      684950618798889078941322767602640736 (Nat.add (Nat.mul 6 (Nat.mod b 2)) (Nat.mod j 6)) b j)) (kAm b j)
  else Nat.sub (Nat.add (kBp b j)
    (linT 966833201803980009447676023254361000 457328128695789189169723081367028000
      790094730457458148547343674841410400 (Nat.add (Nat.mul 6 (Nat.mod b 2)) (Nat.mod j 6)) b j)) (kBm b j)) 864

theorem DqG_eq (b j : ℕ) : DqG b j = DqF b j := by
  unfold DqG DqF
  rw [← ZNpG_eq]
  unfold ZNpG ZNmF
  cases Nat.ble j b <;> cases Nat.ble (Nat.mul 3 b) j <;> cases Nat.ble j (Nat.mul 2 b) <;>
    simp only [Bool.cond_true, Bool.cond_false] <;> rfl

def freeG (b j t : ℕ) : ℕ :=
  let m := mnN t (mnN b (Nat.div j 3))
  Nat.sub (DqG b j) (cond (Nat.ble (Nat.add m 1) (mnN (Nat.div j 3) b))
    (DqG (Nat.sub (Nat.sub b m) 1) (Nat.sub (Nat.sub j (Nat.mul 3 m)) 3)) 0)

theorem freeG_eq (b j t : ℕ) : freeG b j t = freeF b j t := by
  unfold freeG freeF; simp only [DqG_eq]

def lhsQ (m00 m01 m02 m11 m12 m22 q00 q01 q02 q10 q11 q12 q20 q21 q22 w0 w1 w2 v0 v1 v2 c0 a0 a1 a2 e0 e1 e2 : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul a0 (Nat.add (Nat.add (Nat.add (Nat.mul m00 a0) (Nat.mul m01 a1)) (Nat.mul m02 a2)) v0))
    (Nat.mul a1 (Nat.add (Nat.add (Nat.mul m11 a1) (Nat.mul m12 a2)) v1)))
    (Nat.mul a2 (Nat.add (Nat.mul m22 a2) v2)))
    (Nat.mul e0 (Nat.add (Nat.add (Nat.add (Nat.mul q00 a0) (Nat.mul q01 a1)) (Nat.mul q02 a2)) w0)))
    (Nat.mul e1 (Nat.add (Nat.add (Nat.add (Nat.mul q10 a0) (Nat.mul q11 a1)) (Nat.mul q12 a2)) w1)))
    (Nat.mul e2 (Nat.add (Nat.add (Nat.add (Nat.mul q20 a0) (Nat.mul q21 a1)) (Nat.mul q22 a2)) w2)))
    c0

def lhsG (P : Pr) (yb yj yt hb hj ht : ℕ) : ℕ :=
  lhsQ P.m00 P.m01 P.m02 P.m11 P.m12 P.m22 P.q00 P.q01 P.q02 P.q10 P.q11 P.q12 P.q20 P.q21 P.q22
    P.w0 P.w1 P.w2 P.v0 P.v1 P.v2 P.c0
    (Nat.sub (hBF P.lift yb yj) (hJF P.lift yj))
    (Nat.sub (hJF P.lift yj) (Nat.mul 3 (hTF P.lift yj yt)))
    (hTF P.lift yj yt)
    (Nat.sub (hBF P.lift hb hj) (hJF P.lift hj))
    (Nat.sub (hJF P.lift hj) (Nat.mul 3 (hTF P.lift hj ht)))
    (hTF P.lift hj ht)

theorem lhsG_eq (P : Pr) (yb yj yt hb hj ht : ℕ) : lhsG P yb yj yt hb hj ht = lhsF P yb yj yt hb hj ht := by
  unfold lhsG lhsQ lhsF
  simp only [Nat.add_eq, Nat.mul_eq]
  ring

/-- One node of the cell recursion, with the recursive calls abstracted. -/
def cellStep (P : Pr) (rec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (l0 l1 l2 h0 h1 h2 : ℕ) : Bool :=
    bif Nat.blt (mnN h2 (mnN (Nat.div h1 3) h0)) l2 || Nat.blt (Nat.add (Nat.mul 2 h0) (mnN h2 (mnN (Nat.div h1 3) h0))) l1 then true
    else bif Nat.ble (lhsG P (Nat.sub P.t0 l0) (Nat.sub P.t1 l1) (Nat.sub P.t2 l2) h0 h1 h2) P.rhs then true
    else bif Nat.ble (freeG (Nat.sub P.t0 l0) (Nat.sub P.t1 l1) (Nat.sub P.t2 l2)) P.W then true
    else bif Nat.beq l0 h0 && Nat.beq l1 h1 && Nat.beq l2 h2 then false
    else bif Nat.ble (Nat.mul 13 (Nat.sub h1 l1)) (Nat.mul 2 (Nat.sub h0 l0)) && Nat.ble (Nat.mul 3 (Nat.sub h2 l2)) (Nat.mul 2 (Nat.sub h0 l0)) then
      rec l0 l1 l2 (Nat.div (Nat.add l0 h0) 2) h1 h2 && rec (Nat.add (Nat.div (Nat.add l0 h0) 2) 1) l1 l2 h0 h1 h2
    else bif Nat.ble (Nat.mul 3 (Nat.sub h2 l2)) (Nat.mul 13 (Nat.sub h1 l1)) then
      rec l0 l1 l2 h0 (Nat.div (Nat.add l1 h1) 2) h2 && rec l0 (Nat.add (Nat.div (Nat.add l1 h1) 2) 1) l2 h0 h1 h2
    else
      rec l0 l1 l2 h0 h1 (Nat.div (Nat.add l2 h2) 2) && rec l0 l1 (Nat.add (Nat.div (Nat.add l2 h2) 2) 1) h0 h1 h2

/-- Direct `Nat.rec` on the fuel (no `brecOn` packaging). -/
def cellG (P : Pr) (f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ _ _ => false) (fun _ ih => cellStep P ih) f

theorem cellG_eq (P : Pr) : ∀ (fuel l0 l1 l2 h0 h1 h2 : ℕ),
    cellG P fuel l0 l1 l2 h0 h1 h2 = cellF P fuel l0 l1 l2 h0 h1 h2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ f ih =>
    intro l0 l1 l2 h0 h1 h2
    unfold cellF
    show cellStep P (cellG P f) l0 l1 l2 h0 h1 h2 = _
    unfold cellStep
    have hL : Nat.ble (lhsG P (Nat.sub P.t0 l0) (Nat.sub P.t1 l1) (Nat.sub P.t2 l2) h0 h1 h2) P.rhs =
        Nat.ble (lhsF P (Nat.sub P.t0 l0) (Nat.sub P.t1 l1) (Nat.sub P.t2 l2) h0 h1 h2) P.rhs := by
      rw [lhsG_eq]
    have hF : Nat.ble (freeG (Nat.sub P.t0 l0) (Nat.sub P.t1 l1) (Nat.sub P.t2 l2)) P.W =
        Nat.ble (freeF (Nat.sub P.t0 l0) (Nat.sub P.t1 l1) (Nat.sub P.t2 l2)) P.W := by
      rw [freeG_eq]
    simp only [ih]
    rw [hL, hF]
    generalize Nat.ble (lhsF P (Nat.sub P.t0 l0) (Nat.sub P.t1 l1) (Nat.sub P.t2 l2) h0 h1 h2) P.rhs = L
    generalize Nat.ble (freeF (Nat.sub P.t0 l0) (Nat.sub P.t1 l1) (Nat.sub P.t2 l2)) P.W = F
    cases L <;> cases F <;> simp only [Bool.cond_true, Bool.cond_false]

def levelG (G : Gt) (r W B0 B1 B2 fuel : ℕ) (cv : ℕ → Option (ℕ × ℕ)) : Bool :=
  (List.range (Nat.add (mnN (Nat.div B0 G.lb) (mnN (Nat.div B1 G.lj) (Nat.div B2 G.lt))) 1)).all fun a =>
    bif Nat.ble r a then Nat.ble (freeG (Nat.sub B0 (Nat.mul a G.lb)) (Nat.sub B1 (Nat.mul a G.lj)) (Nat.sub B2 (Nat.mul a G.lt))) W
    else match cv a with
      | none => Nat.ble (freeG (Nat.sub B0 (Nat.mul a G.lb)) (Nat.sub B1 (Nat.mul a G.lj)) (Nat.sub B2 (Nat.mul a G.lt))) W
      | some c => cellG (mkPr G r a c.1 c.2 W B0 B1 B2) fuel 0 0 0 (Nat.sub B0 (Nat.mul a G.lb)) (Nat.sub B1 (Nat.mul a G.lj)) (Nat.sub B2 (Nat.mul a G.lt))

theorem levelG_eq (G : Gt) (r W B0 B1 B2 fuel : ℕ) (cv : ℕ → Option (ℕ × ℕ)) :
    levelG G r W B0 B1 B2 fuel cv = levelOKF G r W B0 B1 B2 fuel cv := by
  unfold levelG levelOKF
  simp only [freeG_eq, cellG_eq]
  rfl

def rowG (g : Gt) (r word : ℕ) (row : Row) : Bool :=
  let (b,j,t,w) := row
  levelG g r w b j t 80 (fun a => some (wordCV word r a))

def runG (g : Gt) : ℕ → ℕ → List ℕ → Lv → Bool
  | 0, _, _, _ => true
  | n+1, r, ws, lv =>
    rowG g r (ws.getD 0 0) (lv.getD 0 ExpandedGate6970.H2307Numeric.defaultRow) && runG g n (r+1) ws.tail lv.tail

def scanG (g : Gt) (ws : List ℕ) (lv : Lv) (lo n : ℕ) : Bool :=
  runG g n (lo+1) (ws.drop lo) (lv.drop lo)

theorem runG_eq (g : Gt) : ∀ (n r : ℕ) (ws : List ℕ) (lv : Lv), runG g n r ws lv = run g n r ws lv := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro r ws lv
    unfold runG run rowG rowOK
    simp only [levelG_eq, ih]

theorem scanG_eq (g : Gt) (ws : List ℕ) (lv : Lv) (lo n : ℕ) : scanG g ws lv lo n = scan g ws lv lo n :=
  runG_eq g n (lo+1) _ _

theorem scanG_checked (g : Gt) (ws : List ℕ) (lv : Lv) (lo n : ℕ) (h : scanG g ws lv lo n = true) :
    ExpandedGate6970.H2307Numeric.checked g ws lv lo n = true :=
  (scan_eq g ws lv lo n).symm.trans ((scanG_eq g ws lv lo n).symm.trans h)

end Gate6970Row

end ZMerged_Z6970GateFastEval

section ZMerged_Z6970GateDefaultTail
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

end ZMerged_Z6970GateDefaultTail
