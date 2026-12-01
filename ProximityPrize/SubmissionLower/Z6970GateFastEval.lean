import ProximityPrize.SubmissionLower.Z6970GateLeadingSparse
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
