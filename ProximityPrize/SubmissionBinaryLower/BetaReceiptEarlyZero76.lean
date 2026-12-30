import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
import ProximityPrize.SubmissionBinaryLower.TEdgePart0x70
set_option Elab.async false
set_option linter.all false

section LocalBCert
namespace BCertEZ76
section Core
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
def SH : Nat := 80
def B80 : Nat := 1 <<< SH
def M80 : Nat := B80 - 1
theorem b80_eq : B80 = 2 ^ SH := by
  simp [B80, Nat.shiftLeft_eq]
theorem b80_pos : 0 < B80 := by
  rw [b80_eq]; exact Nat.pow_pos (by decide)
theorem shr_eq_div (x : Nat) : x >>> SH = x / B80 := by
  rw [Nat.shiftRight_eq_div_pow, b80_eq]
theorem land_eq_mod (x : Nat) : x &&& M80 = x % B80 := by
  have h : M80 = 2 ^ SH - 1 := by simp [M80, b80_eq]
  rw [h, b80_eq, Nat.and_two_pow_sub_one_eq_mod]
structure ZRow where
  p : Nat
  n : Nat
  r : Nat
inductive FitsN (B : Nat) : (Nat → Nat) → Nat → Nat → Prop where
  | done {m : Nat} : FitsN B (fun _ => 0) 0 m
  | step {f : Nat → Nat} {v m : Nat} (c : Nat) :
      FitsN B f v m → c ≤ m →
      FitsN B (fun j => match j with | 0 => c | j + 1 => f j) (c + B * v) m
theorem FitsN.weaken {B : Nat} {f : Nat → Nat} {v m₁ m₂ : Nat}
    (hf : FitsN B f v m₁) (hle : m₁ ≤ m₂) : FitsN B f v m₂ := by
  induction hf with
  | done => exact .done
  | step c _ hc ih => exact .step c (ih hle) (Nat.le_trans hc hle)
theorem FitsN.add {B : Nat} {f₁ f₂ : Nat → Nat} {v₁ v₂ m₁ m₂ : Nat}
    (h₁ : FitsN B f₁ v₁ m₁) (h₂ : FitsN B f₂ v₂ m₂) :
    FitsN B (fun j => f₁ j + f₂ j) (v₁ + v₂) (m₁ + m₂) := by
  induction h₁ generalizing f₂ v₂ m₂ with
  | done => simpa [Nat.zero_add] using h₂.weaken (Nat.le_add_left _ _)
  | @step f₁' v₁' m₁' c₁ hf₁ hc₁ ih =>
    cases h₂ with
    | done => simpa [Nat.add_zero] using (FitsN.step c₁ hf₁ hc₁).weaken (Nat.le_add_right _ _)
    | @step f₂' v₂' m₂' c₂ hf₂ hc₂ =>
      have hf : (fun j => (match j with | 0 => c₁ | j + 1 => f₁' j) +
          (match j with | 0 => c₂ | j + 1 => f₂' j)) =
          (fun j => match j with | 0 => c₁ + c₂ | j + 1 => f₁' j + f₂' j) := by
        funext j; cases j <;> rfl
      have hv : (c₁ + B * v₁') + (c₂ + B * v₂') = (c₁ + c₂) + B * (v₁' + v₂') := by
        rw [Nat.mul_add]; omega
      rw [hf, hv]
      exact .step (c₁ + c₂) (ih hf₂) (Nat.add_le_add hc₁ hc₂)
theorem FitsN.scale {B : Nat} {f : Nat → Nat} {v m : Nat} (k : Nat)
    (hf : FitsN B f v m) : FitsN B (fun j => k * f j) (k * v) (k * m) := by
  induction hf with
  | done =>
    have h0 : (fun _ : Nat => k * 0) = fun _ => 0 := by funext _; simp
    rw [h0, Nat.mul_zero]; exact .done
  | @step f' v' m' c _ hc ih =>
    have hf : (fun j => k * (match j with | 0 => c | j + 1 => f' j)) =
        (fun j => match j with | 0 => k * c | j + 1 => k * f' j) := by
      funext j; cases j <;> rfl
    have hv : k * (c + B * v') = k * c + B * (k * v') := by
      rw [Nat.mul_add, Nat.mul_left_comm]
    rw [hf, hv]
    exact .step (k * c) ih (Nat.mul_le_mul_left k hc)
theorem FitsN.zero_eq {B : Nat} (hB : 0 < B) {f : Nat → Nat} {v m : Nat}
    (h : FitsN B f v m) (hv : v = 0) : ∀ j, f j = 0 := by
  induction h with
  | done => intro _; rfl
  | @step f' v' _ c _ _ ih =>
    have hc0 : c = 0 := by omega
    have hv0 : v' = 0 := by
      have : B * v' = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h0 | h0
      · omega
      · exact h0
    intro j; cases j with
    | zero => exact hc0
    | succ j => exact ih hv0 j
theorem FitsN.eq_of_val {B : Nat} (hB : 0 < B) {f₁ f₂ : Nat → Nat} {v₁ v₂ m₁ m₂ : Nat}
    (hm₁ : m₁ < B) (hm₂ : m₂ < B) (h₁ : FitsN B f₁ v₁ m₁) (h₂ : FitsN B f₂ v₂ m₂)
    (heq : v₁ = v₂) : ∀ j, f₁ j = f₂ j := by
  induction h₁ generalizing f₂ v₂ m₂ with
  | done => intro j; exact (FitsN.zero_eq hB h₂ heq.symm j).symm
  | @step f₁' v₁' m₁' c₁ h₁' hc₁ ih =>
    cases h₂ with
    | done => intro j; exact FitsN.zero_eq hB (.step c₁ h₁' hc₁) heq j
    | @step f₂' v₂' m₂' c₂ h₂' hc₂ =>
      have hlt₁ : c₁ < B := Nat.lt_of_le_of_lt hc₁ hm₁
      have hlt₂ : c₂ < B := Nat.lt_of_le_of_lt hc₂ hm₂
      have hmod := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
      subst hmod
      have hv : v₁' = v₂' := Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel heq)
      intro j; cases j with
      | zero => rfl
      | succ j => exact ih hm₁ hm₂ h₂' hv j
theorem FitsN.head_tail {B : Nat} (hB : 0 < B) {f : Nat → Nat} {v m : Nat}
    (hm : m < B) (h : FitsN B f v m) :
    f 0 = v % B ∧ FitsN B (fun j => f (j + 1)) (v / B) m := by
  cases h with
  | done => exact ⟨by simp, by simpa using FitsN.done⟩
  | step c h' hc =>
    have hlt : c < B := Nat.lt_of_le_of_lt hc hm
    exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt],
           by rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hlt, Nat.zero_add]; exact h'⟩
def evalEnv : List Int → (Nat → Int) → Int
  | [], _ => 0
  | x :: xs, f => f 0 * x + evalEnv xs (fun j => f (j + 1))
theorem evalEnv_zero (env : List Int) : evalEnv env (fun _ => 0) = 0 := by
  induction env with
  | nil => rfl
  | cons _ _ ih => simp [evalEnv, ih]
theorem evalEnv_add (env : List Int) (f₁ f₂ : Nat → Int) :
    evalEnv env (fun j => f₁ j + f₂ j) = evalEnv env f₁ + evalEnv env f₂ := by
  induction env generalizing f₁ f₂ with
  | nil => simp [evalEnv]
  | cons _ _ ih => simp only [evalEnv, ih]; ring
theorem evalEnv_scale (env : List Int) (k : Int) (f : Nat → Int) :
    evalEnv env (fun j => k * f j) = k * evalEnv env f := by
  induction env generalizing f with
  | nil => simp [evalEnv]
  | cons _ _ ih => simp only [evalEnv, ih]; ring
theorem evalEnv_congr (env : List Int) {f₁ f₂ : Nat → Int} (h : ∀ j, f₁ j = f₂ j) :
    evalEnv env f₁ = evalEnv env f₂ := by
  induction env generalizing f₁ f₂ with
  | nil => rfl
  | cons _ _ ih => simp only [evalEnv, h 0, ih (fun j => h (j + 1))]
def ValidRow (env : List Int) (r : ZRow) : Prop :=
  ∃ fp fn : Nat → Nat,
    FitsN B80 fp r.p r.r ∧ FitsN B80 fn r.n r.r ∧
    evalEnv env (fun j => (fp j : Int) - (fn j : Int)) ≤ 0
def AllZ (env : List Int) : List ZRow → Prop
  | [] => True
  | r :: rs => ValidRow env r ∧ AllZ env rs
theorem validRow_zero (env : List Int) : ValidRow env ⟨0, 0, 0⟩ :=
  ⟨fun _ => 0, fun _ => 0, .done, .done, by simp [evalEnv_zero]⟩
theorem validRow_add {env : List Int} {r₁ r₂ : ZRow}
    (h₁ : ValidRow env r₁) (h₂ : ValidRow env r₂) :
    ValidRow env ⟨r₁.p + r₂.p, r₁.n + r₂.n, r₁.r + r₂.r⟩ := by
  obtain ⟨fp₁, fn₁, hp₁, hn₁, he₁⟩ := h₁
  obtain ⟨fp₂, fn₂, hp₂, hn₂, he₂⟩ := h₂
  refine ⟨fun j => fp₁ j + fp₂ j, fun j => fn₁ j + fn₂ j, hp₁.add hp₂, hn₁.add hn₂, ?_⟩
  have heq : evalEnv env (fun j => ((fp₁ j + fp₂ j : Nat) : Int) - ((fn₁ j + fn₂ j : Nat) : Int)) =
      evalEnv env (fun j => (fp₁ j : Int) - (fn₁ j : Int)) +
      evalEnv env (fun j => (fp₂ j : Int) - (fn₂ j : Int)) := by
    rw [← evalEnv_add]; apply evalEnv_congr; intro j; push_cast; ring
  rw [heq]; linarith
theorem validRow_scale {env : List Int} (k : Nat) {r : ZRow} (h : ValidRow env r) :
    ValidRow env ⟨k * r.p, k * r.n, k * r.r⟩ := by
  obtain ⟨fp, fn, hp, hn, he⟩ := h
  refine ⟨fun j => k * fp j, fun j => k * fn j, hp.scale k, hn.scale k, ?_⟩
  have heq : evalEnv env (fun j => ((k * fp j : Nat) : Int) - ((k * fn j : Nat) : Int)) =
      (k : Int) * evalEnv env (fun j => (fp j : Int) - (fn j : Int)) := by
    rw [← evalEnv_scale]; apply evalEnv_congr; intro j; push_cast; ring
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) he
def dropZ : Nat → List ZRow → List ZRow
  | 0, rs => rs
  | _, [] => []
  | k + 1, _ :: rs => dropZ k rs
theorem allZ_drop {env : List Int} : ∀ (k : Nat) (rs : List ZRow), AllZ env rs → AllZ env (dropZ k rs)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | k + 1, _ :: rs, ⟨_, hrs⟩ => allZ_drop k rs hrs
def checkDone (acc : ZRow) : Bool :=
  Nat.blt acc.r B80 && ((acc.p >>> SH) == (acc.n >>> SH)) && Nat.blt (acc.n &&& M80) (acc.p &&& M80)
def runLeafAux : Nat → List ZRow → Nat → ZRow → Bool
  | 0, _, _, acc => checkDone acc
  | fuel + 1, ctx, wpack, acc =>
    if wpack == 0 then checkDone acc
    else
      let skip := wpack &&& 63
      let nb := (wpack >>> 6) &&& 15
      let bits := if nb == 15 then 128 else (nb + 1) * 4
      let rest0 := wpack >>> 10
      let w := rest0 &&& ((1 <<< bits) - 1)
      let rest := rest0 >>> bits
      match dropZ skip ctx with
      | [] => false
      | row :: tail =>
        runLeafAux fuel tail rest ⟨acc.p + w * row.p, acc.n + w * row.n, acc.r + w * row.r⟩
def runLeaf (ctx : List ZRow) (wpack : Nat) : Bool :=
  runLeafAux 32 ctx wpack ⟨0, 0, 0⟩
theorem checkDone_false {xs : List Int} {acc : ZRow}
    (hv : ValidRow (1 :: xs) acc) (hok : checkDone acc = true) : False := by
  simp only [checkDone, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, shr_eq_div, land_eq_mod] at hok
  obtain ⟨⟨hR, hdiv⟩, hmod⟩ := hok
  obtain ⟨fp, fn, hp, hn, he⟩ := hv
  obtain ⟨hp0, hpt⟩ := hp.head_tail b80_pos hR
  obtain ⟨hn0, hnt⟩ := hn.head_tail b80_pos hR
  have htail := FitsN.eq_of_val b80_pos hR hR hpt hnt hdiv
  have hz : evalEnv xs (fun j => (fp (j + 1) : Int) - (fn (j + 1) : Int)) = 0 := by
    rw [← evalEnv_zero xs]; apply evalEnv_congr; intro j; simp [htail j]
  simp only [evalEnv, hz, add_zero, mul_one] at he
  omega
theorem runLeafAux_sound {xs : List Int} :
    ∀ (fuel : Nat) (ctx : List ZRow) (wpack : Nat) (acc : ZRow),
      AllZ (1 :: xs) ctx → ValidRow (1 :: xs) acc →
      runLeafAux fuel ctx wpack acc = true → False
  | 0, _, _, _, _, hv, hok => checkDone_false hv hok
  | fuel + 1, ctx, wpack, acc, hctx, hv, hok => by
    unfold runLeafAux at hok
    split at hok
    · exact checkDone_false hv hok
    · dsimp only at hok
      have hdrop := allZ_drop (wpack &&& 63) ctx hctx
      cases hd : dropZ (wpack &&& 63) ctx with
      | nil => rw [hd] at hok; cases hok
      | cons row tail =>
        rw [hd] at hok hdrop
        exact runLeafAux_sound fuel tail _ _ hdrop.2 (validRow_add hv (validRow_scale _ hdrop.1)) hok
def evalAt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, j + 1 => evalAt xs j
def termsVal (env : List Int) : List (Nat × Int) → Int
  | [] => 0
  | (j, c) :: ts => c * evalAt env j + termsVal env ts
theorem termsVal_neg (env : List Int) (ts : List (Nat × Int)) :
    termsVal env (ts.map fun p => (p.1, -p.2)) = -termsVal env ts := by
  induction ts with
  | nil => simp [termsVal]
  | cons p ts ih => simp [termsVal, ih]; ring
def addTerm (acc : ZRow) (p : Nat × Int) : ZRow :=
  let (j, c) := p
  let k := c.natAbs <<< (j * SH)
  if c ≥ 0 then ⟨acc.p + k, acc.n, acc.r + c.natAbs⟩
  else ⟨acc.p, acc.n + k, acc.r + c.natAbs⟩
def mkRow (ts : List (Nat × Int)) : ZRow :=
  ts.foldl addTerm ⟨0, 0, 0⟩
theorem fitsN_basis (j c : Nat) :
    FitsN B80 (fun i => if i = j then c else 0) (c <<< (j * SH)) c := by
  induction j with
  | zero =>
    have hf : (fun i : Nat => if i = 0 then c else 0) =
        (fun i : Nat => match i with | 0 => c | _ + 1 => 0) := by
      funext i; cases i <;> rfl
    rw [hf, Nat.zero_mul, Nat.shiftLeft_zero]
    simpa [Nat.mul_zero, Nat.add_zero] using FitsN.step (B := B80) c FitsN.done (Nat.le_refl c)
  | succ j ih =>
    have hf : (fun i : Nat => if i = j + 1 then c else 0) =
        (fun i : Nat => match i with | 0 => 0 | i + 1 => if i = j then c else 0) := by
      funext i; cases i <;> simp
    have hv : c <<< ((j + 1) * SH) = 0 + B80 * (c <<< (j * SH)) := by
      rw [Nat.zero_add, Nat.shiftLeft_eq, Nat.shiftLeft_eq, b80_eq,
          Nat.add_mul, Nat.one_mul, Nat.pow_add]; ring
    rw [hf, hv]
    exact FitsN.step 0 ih (Nat.zero_le c)
theorem evalEnv_basis (env : List Int) (j : Nat) (c : Int) :
    evalEnv env (fun i => if i = j then c else 0) = c * evalAt env j := by
  induction env generalizing j with
  | nil => simp [evalEnv, evalAt]
  | cons x xs ih =>
    cases j with
    | zero => simp [evalEnv, evalAt, evalEnv_zero]
    | succ j => simp [evalEnv, evalAt, ih j]
theorem mkRow_fits (env : List Int) (ts : List (Nat × Int)) :
    ∀ acc fp fn,
      FitsN B80 fp acc.p acc.r → FitsN B80 fn acc.n acc.r →
      ∃ fp' fn',
        FitsN B80 fp' (ts.foldl addTerm acc).p (ts.foldl addTerm acc).r ∧
        FitsN B80 fn' (ts.foldl addTerm acc).n (ts.foldl addTerm acc).r ∧
        evalEnv env (fun i => (fp' i : Int) - (fn' i : Int)) =
        evalEnv env (fun i => (fp i : Int) - (fn i : Int)) + termsVal env ts := by
  induction ts with
  | nil =>
    intro acc fp fn hp hn
    exact ⟨fp, fn, hp, hn, by simp [termsVal]⟩
  | cons p ts ih =>
    intro acc fp fn hp hn
    rcases p with ⟨j, c⟩
    simp only [List.foldl_cons, addTerm, termsVal]
    split_ifs with hc
    · have hp1 := hp.add (fitsN_basis j c.natAbs)
      have hn1 := hn.weaken (Nat.le_add_right acc.r c.natAbs)
      obtain ⟨fp', fn', hp', hn', he'⟩ := ih ⟨acc.p + c.natAbs <<< (j * SH), acc.n, acc.r + c.natAbs⟩ _ _ hp1 hn1
      refine ⟨fp', fn', hp', hn', ?_⟩
      have hstep : evalEnv env (fun i => ((fp i + if i = j then c.natAbs else 0 : Nat) : Int) - (fn i : Int)) =
          evalEnv env (fun i => (fp i : Int) - (fn i : Int)) + c * evalAt env j := by
        rw [← evalEnv_basis env j c, ← evalEnv_add]
        apply evalEnv_congr; intro i
        by_cases hij : i = j
        · subst hij; simp only [ite_true]; push_cast; rw [abs_of_nonneg hc]; ring
        · simp [hij]
      linarith
    · have hp1 := hp.weaken (Nat.le_add_right acc.r c.natAbs)
      have hn1 := hn.add (fitsN_basis j c.natAbs)
      obtain ⟨fp', fn', hp', hn', he'⟩ := ih ⟨acc.p, acc.n + c.natAbs <<< (j * SH), acc.r + c.natAbs⟩ _ _ hp1 hn1
      refine ⟨fp', fn', hp', hn', ?_⟩
      have hstep : evalEnv env (fun i => (fp i : Int) - ((fn i + if i = j then c.natAbs else 0 : Nat) : Int)) =
          evalEnv env (fun i => (fp i : Int) - (fn i : Int)) + c * evalAt env j := by
        rw [← evalEnv_basis env j c, ← evalEnv_add]
        apply evalEnv_congr; intro i
        by_cases hij : i = j
        · subst hij; simp only [ite_true]; push_cast; rw [abs_of_neg (by omega)]; ring
        · simp [hij]
      linarith
theorem mkRow_valid {env : List Int} {ts : List (Nat × Int)}
    (h : termsVal env ts ≤ 0) : ValidRow env (mkRow ts) := by
  obtain ⟨fp, fn, hp, hn, he⟩ := mkRow_fits env ts ⟨0, 0, 0⟩ (fun _ => 0) (fun _ => 0) .done .done
  have h0 : evalEnv env (fun _ => ((0 : Nat) : Int) - ((0 : Nat) : Int)) = 0 := by
    simpa using evalEnv_zero env
  exact ⟨fp, fn, hp, hn, by linarith⟩
def pushRows : List ZRow → List ZRow → List ZRow
  | [], ctx => ctx
  | r :: rs, ctx => r :: pushRows rs ctx
theorem allZ_push {env : List Int} : ∀ {rs ctx : List ZRow},
    AllZ env rs → AllZ env ctx → AllZ env (pushRows rs ctx)
  | [], _, _, hctx => hctx
  | _ :: _, _, ⟨hr, hrs⟩, hctx => ⟨hr, allZ_push hrs hctx⟩
def DisjValid (env : List Int) (d : List (List ZRow)) : Prop :=
  ∃ br ∈ d, AllZ env br
def AllDisj (env : List Int) (ds : List (List (List ZRow))) : Prop :=
  ∀ d ∈ ds, DisjValid env d
def getDisj : Nat → List (List (List ZRow)) → Option (List (List ZRow))
  | _, [] => none
  | 0, d :: _ => some d
  | k + 1, _ :: ds => getDisj k ds
theorem getDisj_mem {env : List Int} {k : Nat} {ds : List (List (List ZRow))} {brs : List (List ZRow)}
    (had : AllDisj env ds) (h : getDisj k ds = some brs) : DisjValid env brs := by
  induction ds generalizing k with
  | nil => simp [getDisj] at h
  | cons d0 ds ih =>
    cases k with
    | zero => simp [getDisj] at h; subst h; exact had d0 (by simp)
    | succ k => exact ih (fun x hx => had x (by simp [hx])) h
mutual
inductive BTree where
  | L (w : Nat)
  | S (idx : Nat) (t : Int) (a b : BTree)
  | SLin (ts : List (Nat × Int)) (t : Int) (a b : BTree)
  | D (k : Nat) (bs : BList)
inductive BList where
  | nil
  | cons (h : BTree) (t : BList)
end
mutual
def checkBTree (ds : List (List (List ZRow))) (ctx : List ZRow) : BTree → Bool
  | .L w => runLeaf ctx w
  | .S idx t a b =>
    checkBTree ds (mkRow [(0, -t), (idx, 1)] :: ctx) a &&
    checkBTree ds (mkRow [(0, t + 1), (idx, -1)] :: ctx) b
  | .SLin ts t a b =>
    checkBTree ds (mkRow ((0, -t) :: ts) :: ctx) a &&
    checkBTree ds (mkRow ((0, t + 1) :: ts.map fun p => (p.1, -p.2)) :: ctx) b
  | .D k bs =>
    match getDisj k ds with
    | none => false
    | some brs => checkBranches ds ctx brs bs
def checkBranches (ds : List (List (List ZRow))) (ctx : List ZRow) :
    List (List ZRow) → BList → Bool
  | [], .nil => true
  | r :: rs, .cons t ts => checkBTree ds (pushRows r ctx) t && checkBranches ds ctx rs ts
  | _, _ => false
end
mutual
theorem checkBTree_sound {xs : List Int} {ds : List (List (List ZRow))}
    (hds : AllDisj (1 :: xs) ds) :
    ∀ (t : BTree) (ctx : List ZRow), AllZ (1 :: xs) ctx → checkBTree ds ctx t = true → False
  | .L w, ctx, hctx, hok => runLeafAux_sound 32 ctx w ⟨0, 0, 0⟩ hctx (validRow_zero _) hok
  | .S idx t a b, ctx, hctx, hok => by
    simp only [checkBTree, Bool.and_eq_true] at hok
    rcases le_or_gt (evalAt (1 :: xs) idx) t with hle | hgt
    · apply checkBTree_sound hds a _ _ hok.1
      exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    · apply checkBTree_sound hds b _ _ hok.2
      exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
  | .SLin ts t a b, ctx, hctx, hok => by
    simp only [checkBTree, Bool.and_eq_true] at hok
    rcases le_or_gt (termsVal (1 :: xs) ts) t with hle | hgt
    · apply checkBTree_sound hds a _ _ hok.1
      exact ⟨mkRow_valid (by simp [termsVal, evalAt]; omega), hctx⟩
    · apply checkBTree_sound hds b _ _ hok.2
      exact ⟨mkRow_valid (by simp [termsVal, evalAt, termsVal_neg]; omega), hctx⟩
  | .D k bs, ctx, hctx, hok => by
    unfold checkBTree at hok
    cases hg : getDisj k ds with
    | none => rw [hg] at hok; cases hok
    | some brs =>
      rw [hg] at hok
      exact checkBranches_sound hds bs brs ctx hctx (getDisj_mem hds hg) hok
theorem checkBranches_sound {xs : List Int} {ds : List (List (List ZRow))}
    (hds : AllDisj (1 :: xs) ds) :
    ∀ (bs : BList) (brs : List (List ZRow)) (ctx : List ZRow),
      AllZ (1 :: xs) ctx → DisjValid (1 :: xs) brs → checkBranches ds ctx brs bs = true → False
  | .nil, [], _, _, ⟨_, hmem, _⟩, _ => by cases hmem
  | .nil, _ :: _, _, _, _, hok => by cases hok
  | .cons _ _, [], _, _, _, hok => by cases hok
  | .cons t ts, r :: rs, ctx, hctx, ⟨br, hmem, hval⟩, hok => by
    simp only [checkBranches, Bool.and_eq_true] at hok
    cases hmem with
    | head => exact checkBTree_sound hds t _ (allZ_push hval hctx) hok.1
    | tail _ hmem' => exact checkBranches_sound hds ts rs ctx hctx ⟨br, hmem', hval⟩ hok.2
end
def blOf : List BTree → BList
  | [] => .nil
  | t :: ts => .cons t (blOf ts)
abbrev R := mkRow
abbrev V := @mkRow_valid
def D' (k : Nat) (ts : List BTree) : BTree := .D k (blOf ts)
end Core
end BCertEZ76
end LocalBCert

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000

def rateTwoJ076: Rate:=⟨6291243,3014490,3936928,1003588,56791,283376,224671⟩
open BCertEZ76 BCertEZ76.BTree
private def bc0:=L 0x1000400
private def bc1:=L 0x401440b400a00040044040
private def bc2:=L 0x100c400
private def bc3:=L 0x1004400
private def bc4:=L 0x41a1000800
private def bc5:=L 0x1008400
private def bc6:=L 0x1413d00814100404140100404281006040
private def bc7:=L 0x1010400
private def bc8:=L 0x41b1000800
private def bc9:=L 0x4191000800
private def bc10:=L 0x106040110144002000800
private def bc11:=L 0x100440510008001000800
private def bc12:=L 0x1809a00868401a10e80030110400341045040
private def bc13:=L 0xc9f4040c5ebcb14020162c5046a59014011aec05048209d1446db3e4006eeb9071e3008504800651858518b888d003c601050122736140
private def bc14:=L 0xc9f4040c5d7df1401fc1cc5046d47014010cdc0504828d11446db3e4006eeb9071ea088504800660c18518b67bd003d41105011ff5e140
private def bc15:=L 0x411c007c008019400
private def bc16:=L 0x403101c4011034800
private def bc17:=L 0x403101c4011030800
private def bc18:=L 0x40010048041004400
private def bc19:=L 0x982d3006065d97401841791a526017d49894421951cf60118bffa5836e100ad8db01811a03aa160b0111a5442c2c548601537b5540
private def bc20:=L 0x4212000400
private def bc21:=L 0x4181000800
private def bc22:=L 0x4121008800
private def bc23:=L 0x4101000800
private def bc24:=L 0x375640141dc37005108920d9408aa66415fabe1d411840a15068003f1c40504a2bb554213527750095fdc1423081425060562d00
private def bc25:=L 0x372760141dc37005108920d9408aa6641603179d41185cc15068003f1c40504a295d5421369e75009d9bc14230b98250607bad00
private def bc26:=L 0x11113806153095e6180dc6ae850173c3ed4059765806137b557d4038539750e1b9cb54034e31d7605044689242050b64c03540
private def bc27:=L 0x801dc02700840330044041e0005040
private def bc28:=L 0x700e005701dc021010450401003800
private def bc29:=L 0x18e6d006047850755843db52e503e64790452c807502f3a1054312101c665014134ade1508bb925544883a6050071291d40
private def bc30:=L 0x18d1b80604784eb35843db52e503e64790453f1af502fecc654312101c6650141348ab9508bacd75448b2860500711fbd40
private def bc31:=L 0x108bd0141524e56512923750029985414a21b6941569f2404c0012eee05064dd79029e26e40051ee6142ad3e44055a7c900
private def bc32:=L 0x400840c4009005800100010106000
private def bc33:=L 0x280717106807a000c04410005040
private def bc34:=L 0x2007800a00410004041141044040
private def bc35:=L 0x1010409100840010120052004800
private def bc36:=L 0x1000402100040620008001000800
private def bc37:=L 0xdc9d8050770dc01442248365022a99904317e055019e928d43a000fc71014125c28b508457fcd4441e218501eda1d00
private def bc38:=L 0x520b2051447e36e18032c8303d459d0011e4780610b2444d40b43eb40cc05125409423eb5074021b6da0504c0512540
private def bc39:=L 0x520b2051447a67e18032c8303d03fd0011e4780610b2444d40b43eb40cc092c54096eec35074021b8c18504c092c540
private def bc40:=L 0x588a01411b6932510db67d00ddd731753079011cbe640440064fa0404c52290234792401a7f2102397cc40472f9900
private def bc41:=L 0x10098041004400
private def bc42:=L 0x14f5c8515751de140110748501c8545006e1b8051044906d404553340e977650042337b505406a985840842e50540
private def bc43:=L 0x3000c00fc00800040418105400
private def bc44:=L 0x1020400
private def bc45:=L 0xc00300480100404181045040
private def bc46:=L 0x4091008400100c4062004800
private def bc47:=L 0x403101c40110388032001000
private def bc48:=L 0x302d00d6000c004000400
private def bc49:=L 0x103440f40084002000400
private def bc50:=L 0x103440f40044011004800
private def bc51:=L 0x102c40d20004001008800
private def bc52:=L 0x102c40d20004001004800
private def bc53:=L 0x102c40d20004001000800
private def bc54:=L 0x101040710044088014800
private def bc55:=L 0x4201000800
private def bc56:=L 0x41c1000800
private def bc57:=L 0x41a2000400
private def bc58:=L 0x4182000400
private def bc59:=L 0x40f2008400
private def bc60:=L 0x4028036004101085040
private def bc61:=L 0x3409f0020041001400
private def bc62:=L 0x81040054021000800
private def bc63:=L 0x81040054002005c00
private def bc64:=L 0x409101c4081000800
private def bc65:=L 0x40510044091018800
private def bc66:=L 0x40310244091000800
private def bc67:=L 0x403101c4011038800
private def bc68:=L 0xd02a004410005040
private def bc69:=L 0x302d00f4000400
private def bc70:=L 0x203d4021004800
private def bc71:=L 0x100c4061000800
private def bc72:=L 0x10084081000800
private def bc73:=L 0x404180352042101170071410440320114804090100c00
private def bc74:=L 0x8001004400
private def bc75:=L 0x4272000400
private def bc76:=L 0x4202000400
private def bc77:=L 0x41d1000800
private def bc78:=L 0x41b2000400
private def bc79:=L 0x4192000400
private def bc80:=L 0x4171000800
private def bc81:=L 0x4151000800
private def bc82:=L 0x4141000800
private def bc83:=L 0x4132000400
private def bc84:=L 0x4131000800
private def bc85:=L 0x4102014400
private def bc86:=L 0x4102010400
private def bc87:=L 0x410200c400
private def bc88:=L 0x4102008400
private def bc89:=L 0x40f200c400
private def bc90:=L 0x101484045c01c5041103880418008804048100c00
private def bc91:=L 0xa0511102130095010440e50100f0401410088080
private def bc92:=L 0x4041804c904924104c0c881011040201006040
private def bc93:=L 0x4010480543c1260041503a0040601011040
private def bc94:=L 0x28104505e501044035012cf040c00044080
private def bc95:=L 0x281045054c0254041103940403c10044080
private def bc96:=L 0x20108011005805202d003100f0002002000
private def bc97:=L 0x141144001411c804114122004328100a040
private def bc98:=L 0x141144001411c804114122004228100a040
private def bc99:=L 0x5042801dc027008403300f80410100a040
private def bc100:=L 0x141410085011050401000a040141007040
private def bc101:=L 0x1409801cc023019403600440210106800
private def bc102:=L 0x14002010c038014c0f100c4042a001800
private def bc103:=L 0x10106014f024804520100604050084440
private def bc104:=L 0x1018400
private def bc105:=L 0x800501454125d84170384040c0008840
private def bc106:=L 0x401c4041401c40411030a04014106000
private def bc107:=L 0x14108404210010071010500728102000
private def bc108:=L 0xc008404210010071010500718102000
private def bc109:=L 0xa0054143024504514103c0010091040
private def bc110:=L 0x40048142a124ec458001800e0084440
private def bc111:=L 0x50472110450488011040014100a040
private def bc112:=L 0x50472010450488010040114100a040
private def bc113:=L 0x400dc0014116002701c40728103800
private def bc114:=L 0x40014118804114120504080100a040
private def bc115:=L 0x3007800084084c4100c01a41037040
private def bc116:=L 0x30041028504130104a040141005040
private def bc117:=L 0x504814154401c000504120104a040
private def bc118:=L 0x444620138401d030a040141090040
private def bc119:=L 0x3024c083016800300100020005040
private def bc120:=L 0x50320043008c065016802100d800
private def bc121:=L 0x300c407500440b40008004000800
private def bc122:=L 0x280716106807a004408301105040
private def bc123:=L 0x280716106807a0044073010c5040
private def bc124:=L 0x280716106807a000c04010045040
private def bc125:=L 0x201cc01205080110150016001000
private def bc126:=L 0x1c03a01c5c41a01c400301105040
private def bc127:=L 0x1c03a01c5c41a01c4003010c5040
private def bc128:=L 0x1c03a01c5c41a01c400301045040
private def bc129:=L 0x18051a10680aa000c04010005040
private def bc130:=L 0x18051a106809a000c04010045040
private def bc131:=L 0x102440d2000c0010004001001800
private def bc132:=L 0x102440c2000c0010004001001800
private def bc133:=L 0x1008141030004000c04010005040
private def bc134:=L 0x1007101050071010440fc0005040
private def bc135:=L 0x40820106807a004c040a00c5040
private def bc136:=L 0x40820106807a004c040a0045040
private def bc137:=L 0x40820106807a004c040a0005040
private def bc138:=L 0x4043401c4041402040114106000
private def bc139:=L 0x402801e00280244040101005040
private def bc140:=L 0x400a0185841a016803301005040
private def bc141:=L 0x400a0185841a016800301005040
private def bc142:=L 0x3403401c4441401c401c0085040
private def bc143:=L 0x24151007400802ca04014106000
private def bc144:=L 0x20028008401c030604010106000
private def bc145:=L 0x4043401c40414020401c006000
private def bc146:=L 0x1c037012002703040014103800
private def bc147:=L 0x14068010c0d5010402a0044040
private def bc148:=L 0xc01040b1410c5044281008040
private def bc149:=L 0xc01040b14108a040141008040
private def bc150:=L 0x40a201d802200a00040004040
private def bc151:=L 0x14164400c0045040281008040
private def bc152:=L 0x1412f00a100c5046281008040
private def bc153:=L 0x1412f00a100c5044281008040
private def bc154:=L 0x1410c5042101b00b281048040
private def bc155:=L 0x14108505510108043c000a040
private def bc156:=L 0x1410850421023009281008040
private def bc157:=L 0x14108408c0345046281008040
private def bc158:=L 0x14108408c0345044281008040
private def bc159:=L 0x14108408c030a040141048040
private def bc160:=L 0x1410440c281005042c0048040
private def bc161:=L 0x1112f4091010a040141008040
private def bc162:=L 0x1112f40910105046281008040
private def bc163:=L 0x1112f40910105044281008040
private def bc164:=L 0x1112f409100ca040141008040
private def bc165:=L 0x1003305b800700a801d004400
private def bc166:=L 0xc03101d40110290024000800
private def bc167:=L 0xc03101d40110248034001000
private def bc168:=L 0xc03101d40110208034001000
private def bc169:=L 0xc01040b10108804010101000
private def bc170:=L 0x8011010c0110848006001000
private def bc171:=L 0x40740044074018c001009400
private def bc172:=L 0x403201440a40044011000800
private def bc173:=L 0x403101c40110348032001000
private def bc174:=L 0x4021008405100c8001000800
private def bc175:=L 0x1012c5041401c400c0105040
private def bc176:=L 0x1012c5041401c400c0085040
private def bc177:=L 0x10108408c030804010105000
private def bc178:=L 0x101084042102300920101000
private def bc179:=L 0xc01e003d0244011010d400
private def bc180:=L 0xc01e003d02440110109400
private def bc181:=L 0xc01e003d02440110101400
private def bc182:=L 0x800a015101200910103000
private def bc183:=L 0x4058400400600040004040
private def bc184:=L 0x4008404210230098001000
private def bc185:=L 0x1054400300a00040004040
private def bc186:=L 0x10108408c0320004005000
private def bc187:=L 0x502cc0ca0014031006000
private def bc188:=L 0x5008815700d000a000800
private def bc189:=L 0x302d00c6000c004000400
private def bc190:=L 0x302540710068005002000
private def bc191:=L 0x300b10005040141008040
private def bc192:=L 0x300a801004013c1005040
private def bc193:=L 0x300914104409141008040
private def bc194:=L 0x3004102850413010c5040
private def bc195:=L 0x300410285041301085040
private def bc196:=L 0x200442d40008004004c00
private def bc197:=L 0x103440e40084002000400
private def bc198:=L 0x103440e40044011004800
private def bc199:=L 0x10308011026000100c800
private def bc200:=L 0x103080110260001004800
private def bc201:=L 0x103080110260001000800
private def bc202:=L 0x102c40c20004001008800
private def bc203:=L 0x102c40c20004001004800
private def bc204:=L 0x102c40c20004001000800
private def bc205:=L 0x101040710204058004800
private def bc206:=L 0x101040710204028004800
private def bc207:=L 0x101040710044088018800
private def bc208:=L 0x10104071004408800c800
private def bc209:=L 0x101040710044088008800
private def bc210:=L 0x101040710044088004800
private def bc211:=L 0x101040610044068000800
private def bc212:=L 0x1010405100440b8004800
private def bc213:=L 0x1010405100440a8008800
private def bc214:=D' 4 [bc3,L 0x405100440a1008800,L 0x101b00d801045040,L 0x406c033c008005400,bc212,bc129,L 0x419200c400,L 0x4191010400]
private def bc215:=D' 4 [bc156,L 0x403101c4011020800,bc178,bc184,bc107,bc108,bc58,L 0x4181004400]
private def bc216:=D' 0 [bc70,bc49]

private abbrev dsK:=[[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(0,1),(4,-1)]],[R [(0,-13),(1,-7),(3,-20),(4,8)]]],[[R [(4,1)]],[R [(1,-7),(3,-20),(4,8)]],[R [(0,-16),(1,-4),(2,-4),(3,-20),(4,8)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(17,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(0,-1),(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(0,-3),(4,1)]],[R [(0,5),(4,-1)]],[R [(4,1),(16,-1)]]]]
private abbrev ctxK:=[R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(0,-1),(2,-1)],R [(0,-12),(1,-8),(3,-20),(4,8)],R [(16,-1)],R [(0,-2),(4,1),(16,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(1,-1),(3,-1),(4,2),(5,-1),(17,2)],R [(0,-1),(1,1),(3,1),(4,-2),(5,1),(17,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1),(17,2)],R [(0,-1),(7,-1)],R [(4,-1)]]
private theorem runK {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0)
 (badR:ZRow) (hbad:ValidRow (1::[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(ucQ76 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)≤ a then (1:ℤ) else 0)]) badR) (bt:BTree)
 (hok:checkBTree dsK (badR::ctxK) bt=true):False:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4: 0≤(a%2)∧0≤1-(a%2):=by lia
 have f5: 0≤ a-(a%2):=by clear * - ha;lia
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;lia
 have f7: 0≤ a:=by clear * - ha;lia
 have f9: 0≤ i:=by clear * - hn;lia
 have f10: 0≤ m:=by clear * - mn;lia
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;lia
 have f12: 0≤(ρ)-2*(ρ/2)∧0≤1-(ρ)+2*(ρ/2):=by lia
 have f13: 0≤ H+1:=by clear * - mh;lia
 have f14: 0≤(8*a+20*ρ-8*τ)+12:=by clear * - d;lia
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> lia
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> lia
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> lia
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> lia
 have f22: 0≤τ-1∨0≤(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;lia
 have f23: 0≤-τ∨0≤(8*a+20*ρ-8*τ)-a∨0≤(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;lia
 have f25: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by lia
 have f27: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;lia
 have f28: 0≤φ+1:=by clear * - floor0;lia
 have f37: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   lia
  unfold uiu ufA at eq
  lia
 have f40: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   lia
  unfold uiu ufA at eq
  lia
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> lia
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> lia
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(ucQ76 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)≤ a then (1:ℤ) else 0)]) (ds:=dsK) ?_ bt (badR::ctxK) ?_ hok
 · intro _ hmem; simp only [dsK, List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
   · rcases f20 with ⟨h0,h1⟩|⟨h0,h1⟩
     · refine ⟨_,.head _,V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];linarith only [h0,h1])
     · refine ⟨_,.tail _ (.head _),V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];linarith only [h0,h1])
   · rcases f22 with h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f23 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f37 with h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f40 with h|h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f104 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
 · (refine ⟨hbad,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   · linarith only [f4.1]
   · linarith only [f4.2]
   · linarith only [f5]
   · linarith only [f6.1]
   · linarith only [f6.2]
   · linarith only [f7]
   · linarith only [f9]
   · linarith only [f10]
   · linarith only [f11.1]
   · linarith only [f11.2]
   · linarith only [f12.1]
   · linarith only [f12.2]
   · linarith only [f13]
   · linarith only [f14]
   · linarith only [f15]
   · linarith only [f16]
   · linarith only [f19.1]
   · linarith only [f19.2]
   · linarith only [f25.1]
   · linarith only [f25.2]
   · linarith only [f27]
   · linarith only [f28]
   · linarith only [f112]

private abbrev dsL:=[[[R [(0,-3),(4,1)]],[R [(0,5),(4,-1)]],[R [(4,1),(16,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,-12),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-11),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-15),(1,-5),(3,-20),(4,40)]]],[[R [(4,1)]],[R [(1,-7),(3,-20),(4,8)]],[R [(0,-12),(1,-4),(2,-4),(3,-20),(4,8)]]],[[R [(0,-11),(1,-7),(3,-20),(4,8)]],[R [(0,-12),(1,-4),(2,-4),(3,-20),(4,8)]]],[[R [(0,-7),(1,-8),(3,-20),(4,8)]],[R [(0,1),(1,1),(2,-1)],R [(0,1),(4,-1)]]],[[R [(0,-3),(1,-8),(3,-20),(4,8)]],[R [(0,5),(1,8),(3,20),(4,-8)]],[R [(0,1),(4,-1)]],[R [(0,1),(4,1)]],[R [(0,8),(1,-1)]],[R [(0,-6),(1,1)]],[R [(0,5),(2,-1)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(17,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(6,1),(18,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-4),(1,-1),(3,-4),(4,8),(5,-4),(7,-4)]],[R [(0,-4),(4,8),(5,-1),(7,-4)]],[R [(0,-2),(1,-2),(3,-2),(4,8),(5,-3),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,6),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-2),(3,-2),(4,4),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(0,-1),(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(16,-1)]]]]
private abbrev ctxL:=[R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(0,-1),(2,-1)],R [(0,-8),(1,-8),(3,-20),(4,8)],R [(16,-1)],R [(0,-2),(4,1),(16,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(1,-1),(3,-1),(4,2),(5,-1),(17,2)],R [(0,-1),(1,1),(3,1),(4,-2),(5,1),(17,-2)],R [(6,-1),(15,2)],R [(0,-1),(6,1),(15,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1),(17,2)],R [(0,-1),(7,-1)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(18,2)],R [(0,-1),(1,1),(3,1),(4,-2),(5,1),(6,1),(18,-2)],R [(6,-1),(18,-1),(19,2)],R [(0,-1),(6,1),(18,1),(19,-2)],R [(4,-1)]]
private theorem runL {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0)
 (badR:ZRow) (hbad:ValidRow (1::[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(ucQ76 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)≤ a then (1:ℤ) else 0)]) badR) (bt:BTree)
 (hok:checkBTree dsL (badR::ctxL) bt=true):False:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by lia
 have f4: 0≤(a%2)∧0≤1-(a%2):=by lia
 have f5: 0≤ a-(a%2):=by clear * - ha;lia
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;lia
 have f7: 0≤ a:=by clear * - ha;lia
 have f8: 0≤τ:=by clear * - ht;lia
 have f9: 0≤ i:=by clear * - hn;lia
 have f10: 0≤ m:=by clear * - mn;lia
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;lia
 have f12: 0≤(ρ)-2*(ρ/2)∧0≤1-(ρ)+2*(ρ/2):=by lia
 have f13: 0≤ H+1:=by clear * - mh;lia
 have f14: 0≤(8*a+20*ρ-8*τ)+8:=by clear * - d;lia
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> lia
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> lia
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> lia
 have f21: 0≤-τ∨0≤(8*a+20*ρ-8*τ)+4*H-4*a+12∨0≤(8*a+20*ρ-8*τ)-a-16*τ-3*H+11∨0≤(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;lia
 have f23: 0≤-τ∨0≤(8*a+20*ρ-8*τ)-a∨0≤(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;lia
 have f24: 0≤(8*a+20*ρ-8*τ)-a+11∨0≤(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;lia
 have f26: 0≤(8*a+20*ρ-8*τ)+7∨0≤ H-a-1∧0≤τ-1:=by clear * - d pos;lia
 have f27: 0≤(8*a+20*ρ-8*τ)-(-3)∨0≤(-5)-(8*a+20*ρ-8*τ)∨0≤τ-(1)∨0≤(-1)-τ∨0≤ a-(8)∨0≤(6)-a∨0≤ H-5:=by clear * - first;lia
 have f31: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by lia
 have f32: 0≤(t)-2*(t/2)∧0≤1-(t)+2*(t/2):=by lia
 have f33: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;lia
 have f34: 0≤φ+1:=by clear * - floor0;lia
 have f35: 0≤((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)∧0≤1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by lia
 have f38: 0≤(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)∧0≤1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by lia
 have f43: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   lia
  unfold uiu ufA at eq
  lia
 have f44: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)+t∨0≤2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   lia
  unfold uiu ufA at eq
  lia
 have f45: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤φ+(a+y+ρ-2*τ)∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0≤2*φ+2*(a+y+ρ-2*τ)+2-t∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   lia
  unfold uiu ufA at eq
  lia
 have f46: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   lia
  unfold uiu ufA at eq
  lia
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> lia
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> lia
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(ucQ76 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)≤ a then (1:ℤ) else 0)]) (ds:=dsL) ?_ bt (badR::ctxL) ?_ hok
 · intro _ hmem; simp only [dsL, List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · rcases f17 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f20 with ⟨h0,h1⟩|⟨h0,h1⟩
     · refine ⟨_,.head _,V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];linarith only [h0,h1])
     · refine ⟨_,.tail _ (.head _),V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];linarith only [h0,h1])
   · rcases f21 with h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f23 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f24 with h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f26 with h|⟨h0,h1⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · refine ⟨_,.tail _ (.head _),V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];linarith only [h0,h1])
   · rcases f27 with h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f43 with h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f44 with h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f45 with h|h|h|h|h|h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f46 with h|h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f108 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
 · (refine ⟨hbad,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   · linarith only [f3.1]
   · linarith only [f3.2]
   · linarith only [f4.1]
   · linarith only [f4.2]
   · linarith only [f5]
   · linarith only [f6.1]
   · linarith only [f6.2]
   · linarith only [f7]
   · linarith only [f8]
   · linarith only [f9]
   · linarith only [f10]
   · linarith only [f11.1]
   · linarith only [f11.2]
   · linarith only [f12.1]
   · linarith only [f12.2]
   · linarith only [f13]
   · linarith only [f14]
   · linarith only [f15]
   · linarith only [f16]
   · linarith only [f19.1]
   · linarith only [f19.2]
   · linarith only [f31.1]
   · linarith only [f31.2]
   · linarith only [f32.1]
   · linarith only [f32.2]
   · linarith only [f33]
   · linarith only [f34]
   · linarith only [f35.1]
   · linarith only [f35.2]
   · linarith only [f38.1]
   · linarith only [f38.2]
   · linarith only [f112]

private abbrev dsM:=[[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,4),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-3),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-5),(1,-5),(3,-20),(4,40)]]],[[R [(0,1),(4,-1)]],[R [(1,-7),(3,-20),(4,8)]]],[[R [(1,1)],R [(20,1)]],[R [(0,1),(1,-1)],R [(0,1),(20,-1)],R [(0,-1),(20,1)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(17,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-4),(1,-1),(3,-4),(4,8),(5,-4),(7,-4)]],[R [(0,-4),(4,8),(5,-1),(7,-4)]],[R [(0,-2),(1,-2),(3,-2),(4,8),(5,-3),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,6),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-2),(3,-2),(4,4),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(0,-1),(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(0,-3),(4,1)]],[R [(0,5),(4,-1)]],[R [(4,1),(16,-1)]]]]
private abbrev ctxM:=[R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(2,-1)],R [(1,-8),(3,-20),(4,8)],R [(16,-1)],R [(0,-2),(4,1),(16,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(0,-1),(20,1)],R [(1,-1),(3,-1),(4,2),(5,-1),(17,2)],R [(0,-1),(1,1),(3,1),(4,-2),(5,1),(17,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1),(17,2)],R [(0,-1),(7,-1)],R [(4,-1)]]
private theorem runM {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0)
 (badR:ZRow) (hbad:ValidRow (1::[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(ucQ76 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)≤ a then (1:ℤ) else 0)]) badR) (bt:BTree)
 (hok:checkBTree dsM (badR::ctxM) bt=true):False:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by lia
 have f4: 0≤(a%2)∧0≤1-(a%2):=by lia
 have f5: 0≤ a-(a%2):=by clear * - ha;lia
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;lia
 have f7: 0≤ a:=by clear * - ha;lia
 have f8: 0≤τ:=by clear * - ht;lia
 have f9: 0≤ i:=by clear * - hn;lia
 have f10: 0≤ m:=by clear * - mn;lia
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;lia
 have f13: 0≤ H:=by clear * - mh;lia
 have f14: 0≤(8*a+20*ρ-8*τ):=by clear * - d;lia
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> lia
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> lia
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> lia
 have f21: 0≤-τ∨0≤(8*a+20*ρ-8*τ)+4*H-4*a+(-4)∨0≤(8*a+20*ρ-8*τ)-a-16*τ-3*H+3∨0≤(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;lia
 have f22: 0≤τ-1∨0≤(8*a+20*ρ-8*τ)-a+0:=by clear * - pol;lia
 have f26: 0≤-a∧0≤-(if (1:ℤ)≤ a then (1:ℤ) else 0)∨0≤ a-1∧0≤(if (1:ℤ)≤ a then (1:ℤ) else 0)-1∧0≤1-(if (1:ℤ)≤ a then (1:ℤ) else 0):=by split_ifs <;> lia
 have f27: 0≤1-(if (1:ℤ)≤ a then (1:ℤ) else 0):=by split_ifs <;> lia
 have f35: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by lia
 have f37: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;lia
 have f38: 0≤φ+1:=by clear * - floor0;lia
 have f47: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   lia
  unfold uiu ufA at eq
  lia
 have f49: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤φ+(a+y+ρ-2*τ)∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0≤2*φ+2*(a+y+ρ-2*τ)+2-t∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   lia
  unfold uiu ufA at eq
  lia
 have f50: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   lia
  unfold uiu ufA at eq
  lia
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> lia
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> lia
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(ucQ76 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)≤ a then (1:ℤ) else 0)]) (ds:=dsM) ?_ bt (badR::ctxM) ?_ hok
 · intro _ hmem; simp only [dsM, List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · rcases f20 with ⟨h0,h1⟩|⟨h0,h1⟩
     · refine ⟨_,.head _,V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];linarith only [h0,h1])
     · refine ⟨_,.tail _ (.head _),V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];linarith only [h0,h1])
   · rcases f21 with h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f22 with h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f26 with ⟨h0,h1⟩|⟨h0,h1,h2⟩
     · refine ⟨_,.head _,V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];linarith only [h0,h1])
     · refine ⟨_,.tail _ (.head _),V ?_,V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];linarith only [h0,h1,h2])
   · rcases f47 with h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f49 with h|h|h|h|h|h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f50 with h|h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f104 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
 · (refine ⟨hbad,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   · linarith only [f3.1]
   · linarith only [f3.2]
   · linarith only [f4.1]
   · linarith only [f4.2]
   · linarith only [f5]
   · linarith only [f6.1]
   · linarith only [f6.2]
   · linarith only [f7]
   · linarith only [f8]
   · linarith only [f9]
   · linarith only [f10]
   · linarith only [f11.1]
   · linarith only [f11.2]
   · linarith only [f13]
   · linarith only [f14]
   · linarith only [f15]
   · linarith only [f16]
   · linarith only [f19.1]
   · linarith only [f19.2]
   · linarith only [f27]
   · linarith only [f35.1]
   · linarith only [f35.2]
   · linarith only [f37]
   · linarith only [f38]
   · linarith only [f112]

private abbrev dsN:=[[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(17,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-4),(1,-1),(3,-4),(4,8),(5,-4),(7,-4)]],[R [(0,-4),(4,8),(5,-1),(7,-4)]],[R [(0,-2),(1,-2),(3,-2),(4,8),(5,-3),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,6),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-2),(3,-2),(4,4),(5,-2),(6,1),(7,-2)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(0,-3),(4,1)]],[R [(0,5),(4,-1)]],[R [(4,1),(16,-1)]]],[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(16,-1)]]]]
private abbrev ctxN:=[R [(10,-1)],R [(0,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(2,-1)],R [(0,16),(1,-8),(3,-20),(4,8)],R [(16,-1)],R [(0,-2),(4,1),(16,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(0,1),(1,-1)],R [(0,-1),(1,1)],R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1),(17,2)],R [(0,-1),(7,-1)],R [(4,-1)],R [(1,-1),(3,-1),(4,2),(5,-1),(17,2)]]
private theorem runN {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0)
 (badR:ZRow) (hbad:ValidRow (1::[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(ucQ76 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)≤ a then (1:ℤ) else 0)]) badR) (bt:BTree)
 (hok:checkBTree dsN (badR::ctxN) bt=true):False:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4: 0≤(a%2)∧0≤1-(a%2):=by lia
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;lia
 have f9: 0≤ i:=by clear * - hn;lia
 have f10: 0≤ m:=by clear * - mn;lia
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;lia
 have f13: 0≤ H:=by clear * - mh;lia
 have f14: 0≤(8*a+20*ρ-8*τ)-16:=by clear * - d;lia
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> lia
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> lia
 have f19: 0≤ y∧0≤1-y:=by clear * - hy;split_ifs at hy <;> lia
 have f20: 0≤-τ∧0≤-y∨0≤τ-1∧0≤ y-1:=by clear * - hy;split_ifs at hy <;> lia
 have f22: 0≤ a-1∧0≤-(a-1):=by clear * - sim;lia
 have f26: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;lia
 have f27: 0≤φ+1:=by clear * - floor0;lia
 have f36: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   lia
  unfold uiu ufA at eq
  lia
 have f38: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤φ+(a+y+ρ-2*τ)∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0≤4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0≤2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0≤2*φ+2*(a+y+ρ-2*τ)+2-t∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   lia
  unfold uiu ufA at eq
  lia
 have f112: 0≤τ:=by exact s.ht
 have f118: 0≤(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by lia
 have f115: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  have ha0:=s.ha
  clear * - info ha0
  by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   unfold zz at law;lia
  unfold uiu ufA at eq;lia
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> lia
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> lia
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(ucQ76 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)≤ a then (1:ℤ) else 0)]) (ds:=dsN) ?_ bt (badR::ctxN) ?_ hok
 · intro _ hmem; simp only [dsN, List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl
   · rcases f20 with ⟨h0,h1⟩|⟨h0,h1⟩
     · refine ⟨_,.head _,V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];linarith only [h0,h1])
     · refine ⟨_,.tail _ (.head _),V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];linarith only [h0,h1])
   · rcases f36 with h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f38 with h|h|h|h|h|h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f104 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f108 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
 · (refine ⟨hbad,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   · linarith only [f4.1]
   · linarith only [f4.2]
   · linarith only [f6.1]
   · linarith only [f6.2]
   · linarith only [f9]
   · linarith only [f10]
   · linarith only [f11.1]
   · linarith only [f11.2]
   · linarith only [f13]
   · linarith only [f14]
   · linarith only [f15]
   · linarith only [f16]
   · linarith only [f19.1]
   · linarith only [f19.2]
   · linarith only [f22.1]
   · linarith only [f22.2]
   · linarith only [f26]
   · linarith only [f27]
   · linarith only [f112]
   · linarith only [f118]

private abbrev dsO:=[[[R [(4,1)]],[R [(5,1)]]],[[R [(1,-7),(3,-20),(4,8),(5,-3)]],[R [(1,-4),(2,-4),(3,-20),(4,8)]]],[[R [(0,1),(1,-8),(3,-20),(4,8)]],[R [(0,1),(4,-1)]],[R [(1,1)]]],[[R [(1,-4),(2,-4),(3,-20),(4,8),(5,4)]],[R [(1,-7),(2,3),(3,-20),(4,24),(5,-3)]],[R [(1,-5),(3,-20),(4,40),(5,-5)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(1,1),(3,1),(4,-2),(5,1),(17,-2)]]],[[R [(4,1)]],[R [(0,1),(6,1)]],[R [(0,-1),(1,1),(3,1),(4,6)]],[R [(0,2),(1,4),(3,4),(5,3)]],[R [(0,1),(4,4),(5,-1),(6,1)]],[R [(0,1),(1,1),(3,1),(4,2),(6,1)]],[R [(1,-1),(3,-1),(4,2),(5,-1)]],[R [(0,-1),(1,-1),(3,-1),(4,2),(5,-1),(7,-1)]],[R [(0,-2),(1,-1),(3,-1),(4,2),(5,-1),(6,1),(7,-2)]]],[[R [(0,-3),(4,1)]],[R [(0,5),(4,-1)]],[R [(4,1),(16,-1)]]],[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(16,-1)]]],[[R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(4,1),(16,-1)],R [(4,-1),(16,1)]],[R [(0,2),(4,-1)],R [(0,2),(4,-1),(14,4)],R [(0,-2),(4,1),(14,-4)],R [(0,-2),(4,1),(16,-1)],R [(0,2),(4,-1),(16,1)]],[R [(0,-1),(4,1)],R [(16,-1)],R [(16,1)]]]]
private abbrev ctxO:=[R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(2,-1)],R [(1,-8),(3,-20),(4,8)],R [(16,-1)],R [(0,-2),(4,1),(16,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(1,-1),(3,-1),(4,2),(5,-1),(17,2)],R [(0,-1),(1,1),(3,1),(4,-2),(5,1),(17,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(7,-1),(17,2)],R [(0,-1),(7,-1)],R [(4,-1)]]
private theorem runO {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0)
 (badR:ZRow) (hbad:ValidRow (1::[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(ucQ76 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)≤ a then (1:ℤ) else 0)]) badR) (bt:BTree)
 (hok:checkBTree dsO (badR::ctxO) bt=true):False:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0≤(a%2)-a+2*(a/2)∧0≤-((a%2)-a+2*(a/2)):=by lia
 have f4: 0≤(a%2)∧0≤1-(a%2):=by lia
 have f5: 0≤ a-(a%2):=by clear * - ha;lia
 have f6: 0≤2*t-a-H-y∧0≤-(2*t-a-H-y):=by clear * - tt0;lia
 have f7: 0≤ a:=by clear * - ha;lia
 have f8: 0≤τ:=by clear * - ht;lia
 have f9: 0≤ i:=by clear * - hn;lia
 have f10: 0≤ m:=by clear * - mn;lia
 have f11: 0≤τ-2*(τ/2)∧0≤-(τ-2*(τ/2)):=by clear * - dv;lia
 have f12: 0≤(ρ)-2*(ρ/2)∧0≤1-(ρ)+2*(ρ/2):=by lia
 have f13: 0≤ H:=by clear * - mh;lia
 have f14: 0≤(8*a+20*ρ-8*τ):=by clear * - d;lia
 have f15: 0≤(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> lia
 have f16: 0≤(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> lia
 have f19: 0≤ y∧0≤1-y:=by clear * - yl yh;lia
 have f20: 0≤-τ∨0≤-y:=by clear * - yu;lia
 have f22: 0≤(8*a+20*ρ-8*τ)-a+3*y∨0≤(8*a+20*ρ-8*τ)-4*a+4*H:=by clear * - pol;lia
 have f30: 0≤(8*a+20*ρ-8*τ)-1∨0≤τ-1∨0≤-a:=by have hn70:=s.ht;clear * - d e0 hn70;lia
 have f31: 0≤(8*a+20*ρ-8*τ)+4*H-4*a-4*y∨0≤(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H∨0≤(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;lia
 have f33: 0≤((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0≤1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by lia
 have f35: 0≤φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;lia
 have f36: 0≤φ+1:=by clear * - floor0;lia
 have f45: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   lia
  unfold uiu ufA at eq
  lia
 have f48: 0≤-τ∨0≤-t-1∨0≤1-a-ρ-6*τ∨0≤-(4*a+3*y+4*ρ+1)-1∨0≤-(t+4*τ-y)-1∨0≤-(t+4*τ-y+(a+y+ρ-2*τ))-1∨0≤(a+y+ρ-2*τ)∨0≤φ+(a+y+ρ-2*τ)+1∨0≤2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   lia
  unfold uiu ufA at eq
  lia
 have f112: 0≤τ:=by exact s.ht
 have f104: 0≤3-τ∨0≤τ-5∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> lia
 have f108: 0≤7-τ∨0≤τ-9∨0≤(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> lia
 have hq2:τ%4=0∧ucQ76 2 τ=τ∨2≤τ∧τ%4=2∧ucQ76 2 τ=τ-2∨τ<2∧ucQ76 2 τ=0:=by have hh:=s.ht;clear * - dv hh;unfold ucQ76 ucQ;split_ifs<;>omega
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(t/2),(ucQ76 2 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),(((a+y+ρ-2*τ+t)/2+t)/2),(if (1:ℤ)≤ a then (1:ℤ) else 0)]) (ds:=dsO) ?_ bt (badR::ctxO) ?_ hok
 · intro _ hmem; simp only [dsO, List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · rcases f20 with h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f22 with h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f30 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f31 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f45 with h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f48 with h|h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f104 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f108 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases hq2 with ⟨h1,h2⟩|⟨h1,h2,h3⟩|⟨h1,h2⟩
     · refine ⟨_,.head _,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];omega)
     · refine ⟨_,.tail _ (.head _),V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];omega)
     · refine ⟨_,.tail _ (.tail _ (.head _)),V ?_,V ?_,V ?_,trivial⟩ <;> (simp only [termsVal,evalAt];omega)
 · (refine ⟨hbad,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   · linarith only [f3.1]
   · linarith only [f3.2]
   · linarith only [f4.1]
   · linarith only [f4.2]
   · linarith only [f5]
   · linarith only [f6.1]
   · linarith only [f6.2]
   · linarith only [f7]
   · linarith only [f8]
   · linarith only [f9]
   · linarith only [f10]
   · linarith only [f11.1]
   · linarith only [f11.2]
   · linarith only [f12.1]
   · linarith only [f12.2]
   · linarith only [f13]
   · linarith only [f14]
   · linarith only [f15]
   · linarith only [f16]
   · linarith only [f19.1]
   · linarith only [f19.2]
   · linarith only [f33.1]
   · linarith only [f33.2]
   · linarith only [f35]
   · linarith only [f36]
   · linarith only [f112]

private theorem uDJK76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=by clear * - zB;lia
 exact runK s dv info lev (R [(0,6291244),(1,2556800),(2,1443200),(3,6392000),(4,-4001624),(5,138872),(7,413600),(8,56791),(9,224671),(10,-1003588),(16,1445824)]) (V (by simp only [termsVal,evalAt];linarith only [bad])) (S 12 (-1) (S 17 (-1) (D' 0 [bc144,D' 2 [bc0,bc39,L 0x193e801458fc3f850344e02140101031504829bf518336d9f0503775c1038f5e7850196972141101010537ea18121e78050560580140]]) (D' 0 [D' 1 [bc0,L 0x24270c018ade451560fc01415816005136d9f1003775c40cddc7d0039c9f1505001315bc850040d0114030b2c050049176d40],D' 2 [bc0,bc39,L 0x3f1c40141c211545005a6fe5181a76fa0500b2c198181bde3445122483614022a99850c69c43c180bd79b0504a04137d04a860ab2f8bd40]])) (D' 0 [L 0x64fa0144879e040560fc01401245db5016058014118ade450b6d9f1003775c40e77ca1003361e8505000315bc8505883a2140,D' 3 [bc0,L 0x40610044051004800,L 0x101f008801005040,L 0x407c01fc008001400,bc211,bc141,L 0x1f8e20143156c428604df1d614018173a8600c5903d401b86e00604906e1318244906c50045533144132455060450404837098608604962180,SLin [(1,1),(3,1),(4,-2),(5,1)] (-2) (S 4 1 (L 0x407c01c5042141008040) (D' 4 [bc0,L 0x40610044051010800,L 0x101f00b801005040,L 0x407c01fc038001400,bc114,bc140,bc3,S 17 (-2) (S 3 0 (D' 2 [bc2,bc42,L 0x367a721402ed338501affa5052923745029985103b7c33050b0013b4818505b657e1424bbb805036cafc140fc04bc50108420140]) (D' 2 [bc2,bc42,L 0x4312805044e1cba180288918502ef27500a80328510db67c140ddd7040fd41101421011993e8014112f2d84600b854d940])) (S 2 (-1) (S 6 0 (L 0x12f2d8460c583f0018039d1d3500d1f69718436d9f0503775c1021e7825c603d411014210105d5096143125e82060193e8014025e5b08604f3c12e180) (L 0x16e05514010b2828606c1f80141380034008839b14123847706086db3e1406eeb8406387651427a82205060004708ee0614c9f40140b702a8504470eca180)) (L 0x1cb974500b5f85141583f005058073d02d806e050b6d9f1003775c40cd81e51407397c4050001b00dc061464fa01403972e850160580140)),S 7 0 (L 0x4b3042182160fc0060090c7bd4035654cc610db67c140ddd704087d7f33181f504405044044a75444500f679281803ebf998601dcbe4c180) (S 17 (-2) (S 3 0 (D' 2 [bc7,L 0x373dde14041d54850056e40d40132ca48610b2444d40b43eb408520b21402385715028e380d41d005c25410429059050c9e7e6540,L 0x583f005058f24505db67c400ddd710264fa0400edb0b1401d4e4405001382234504d7dfd142c9f40405afbfa140a53bc05005e65a140]) (D' 5 [L 0x2c1f8014112d23b502f32d01441b6cf8501bbae1001a68c850727d01007a822050a0014548041064fa014217a9ae4601bbb7a140,S 13 2 bc82 (S 12 0 (D' 2 [bc5,L 0x373dde14041d54850056e40d40132ca48610b2444d40b43eb408520b21402385715028e380d41d005c2541042905905189e7e6540,L 0x583f001823c9fcc5012b0a11426eede8500db67c140ddd7040093fa3141193e80503d4110142101062a40104327d00513776f41409585085013cf6b540]) (S 4 6 (L 0x108bd00604950a5d4011b30e060460d5dd182292374502998510212eee05025c99a140209cc850700167ec041097770145306aee860178aba140) (D' 2 [bc0,L 0x373dde14041d54850056e40d40132ca48610b2444d40b43eb408520b21402385715028e380d41d005c25410429059051c9e7e6540,L 0x1b3ed15401537b4045e78614411241b501154cd00103bb4505f8e21004c91545094012b4d0413f1c410617fe8d5005e60f140]))),L 0x33abfa14012f89c1601717c7e184db67c0500ddd701424491f8504f50440181401050c3021448923f0502068081412248fc5012d5006180])) (S 6 0 (L 0x194278460c583f0018039d1d3500d1f69718436d9f0503775c1021e7825c603d411014210105d5096143125e82060593e801403284f08600f3c12e180) (L 0x237f9514010b2828606c1f80141380034008839b14123847706086db3e1406eeb8406387651427a82205060004708ee0618c9f4014011bfca8600470eca180)))])) (L 0x327d0050b09e0d142b07e005020d16d00b02c005046530bc1821b6cf8501bbae103230d345015dd3b1418000ca6178182327d005034dafd140)]])) (by decide +kernel)

private theorem uDJL76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=by clear * - zB;lia
 exact runL s dv info lev (R [(0,3014491),(1,2556800),(2,1443200),(3,6392000),(4,-4001624),(5,138872),(7,413600),(8,56791),(9,224671),(10,-1003588),(16,1445824)]) (V (by simp only [termsVal,evalAt];linarith only [bad])) (S 3 (-1) (D' 5 [S 12 (-1) (S 1 1 (L 0x802450401006000) (S 6 0 bc66 (D' 1 [S 11 0 (L 0x1008404100c800) (S 18 0 bc117 (S 19 0 (L 0x108c4031000800) (S 1 2 (L 0x64fa0420583f014158caa410db67d00ddd730841e35944f50444044014e07040883c6b140e5a5e400582f61401ea0885087f246940) (S 17 0 bc155 (S 15 0 (L 0x115af814026363706086e046a183f2ad4050488fb8e18425b5d5502620f50023cacf86084c6c6e181a872ec50ec011c2b5650ed1f2a1453fafb1060131b1b8180) (S 19 1 bc170 (SLin [(1,2),(3,5),(4,-2)] (-1) (S 7 1 (S 3 (-3) (D' 4 [D' 6 [L 0x400c400,L 0x806450408001c00,L 0x102c400,L 0x106c400,L 0x10021000400,L 0x806450401001c00,L 0x193e810621e78400582f61403e8206580250436d9f403775cc5f504440c4014e070443295dd00],L 0x3feda2140814298518befe6e180245c70861b447b8d4034dc3b510deee561802a66dc50cf4411f14242440a14c1843a7138060053f4f8180]) (S 1 4 (S 11 1 bc120 (L 0x68c3ec181d187d8506dc14814727fc8c06045114ef184636b0350064856d4213a4bc46106f05ed1811d105e73029432856524602d0ae10416e0a40604d187d81833e1eb40600de0bda180)) (L 0x201c4015000800))) (S 17 1 (S 3 (-3) bc182 (L 0xcda3a051669b901413354b05105ffd6540610e14099b4741426b31dc50dc011548d650d5ff2214010124b861466d1d01822c2d60504404322180)) (D' 4 [L 0x156bb614311eccc06044791e01842c9113502d0fad05c7137450f4017b40a40ce88b0140958238521482c8140ab5db0500cda3a140,L 0x2a61610619692350153967541eb13841044906d40455334113245514450190f795543c7d8c41053d721401530b05005f6a4940]))) (L 0x193e810621e784004b3ed0014e2c55045816014436d9f403775cc5f504440c40614dedd51c4e070140)))))))),D' 3 [bc0,D' 2 [bc3,L 0xb7052051e34a7a1401f29ed86198dac0d4019215b512e1f1c9401039b4260c74404dd71e8610f5ce61412c0a825027e9f8140,L 0xfc7100520dc9d801813f860576122483614022a998510df72394022cae1260ca04018dbbd8611530b0141a9c861500b4b07540,L 0xe33280520c68dc018019039400c631801847b6a5c5007cc8f144df9a2d50051ebd8d83241153123814195323450063354d40],L 0x520b2051d351a100119f858618b2444d40b43eb4171c4dd143d000b01b7a1801b0c82505207c1011b8c185051e478140]]))) (L 0x40e1004800),L 0x8ad7c0518ba794140159c2d86022e5ea1407cb1d7502145c1044b6baa5004c41e944150e5d8610584015c244c6047709e4180]) (D' 1 [L 0x193e8051a1e78101583f0050235475005816005136d9f1003775c404609021423d4110511000d57cbc506b651e140,D' 5 [S 13 0 (L 0x40f1004800) (D' 10 [L 0x4102000400,L 0x4071004407100c800,L 0xc02a004010045040,L 0x3009f0020001005400,bc209,bc124,D' 9 [L 0x4102004400,L 0x40710044071010800,L 0xc02a004010085040,bc192,bc208,bc112,L 0x882c6542160fc050458160143b43ca400db67d00ddd7310b67bd00c765540c4003d5f2f50c5a1e51401dd9f150193e8100,L 0x8b543542160fc050458160143cd7b2400db67d00ddd7311b2ecd008849140c4003c953b50c66bd91401ea3e550064fa100,L 0x6bc61542160fc05045816014368812400db67d00ddd7312e1dad003c8d940c400460cab50f44091001b7c1550064fa100,L 0x1af185508583f014117996850da20490036d9f403775cc3193e840346d4d00234f140c400460cab50f4409100152c75500c9f4100,L 0x1af185508583f014117996850da20490036d9f403775cc3193e840346d4d00234f140c400460cab50f4409100185445500c9f4100,L 0x22d50d508583f014117996850fffe090036d9f403775cc3193e840083fed00d404940c4003b015350c7ffc11402037cd500c9f4100,L 0x22d50d508583f014117996850fffe090036d9f403775cc3193e840083fed00d404940c4003b015350c7ffc1140235f9d500c9f4100],S 3 0 (D' 3 [bc88,D' 7 [bc87,bc28,bc68,bc61,bc54,bc33,D' 9 [bc86,bc172,L 0xd02a004410045040,L 0x3409f0020041005400,bc207,bc111,L 0x2423859426e4ec0505b86e0143329f1450044906d404553341532455143500369dfe943653e285096cf79007b984e5007e388140,L 0x1c3ffd9426e4ec0505b86e0143329f1450044906d404553341532455143500170fde943653e2850b65d99005c0a2e501f8e2100,L 0x3333461422abe840604aaaaa01833e60d8501a91905401add09511c9a79001d3919e60c7c447cc1b050a30655940dd9488500c3a46140,L 0xcccd18508aafa101812db939860cf98361406a46415006b74254330e918500e03ed9401a2a88660c7c447cc1b050a3065594019f0285018748c140,L 0xcccd18508aafa101812db939860cf98361406a46415006b74254330e918500e03ed9401a2a88660c7c447cc1b050a306559407bc2585018748c140,L 0x9b996e509b93b014175ff0850d2f76514011241b501154cd037e3884053245514350039c5ce94397bb2850907fd9008e872e503f1c4100,L 0x9b996e509b93b014175ff0850d2f76514011241b501154cd037e3884053245514350039c5ce94397bb2850907fd9009e4e3e503f1c4100],SLin [(1,2),(3,5),(4,-2)] 0 bc63 (S 1 2 bc62 (S 6 1 bc64 (D' 0 [L 0x65d5f141160fc050b04b0c436d9f403775cc215445450bd4111031000fa89094464fa040d6df19012a88a8503bc33100,L 0x6b82585146a3820181af1d04060abb2ea01841b361e1601b836a544a83f3e501bc249f9837f114ad7f82181248a4766111614d6180,L 0xbca408522650621401d40f8500f7bde01849a44f35009bfb2d448037825008c391c9832d1157d6c6141b96e2a510d1e0ce180])))],S 11 0 bc34 (S 17 (-1) (D' 7 [bc85,bc46,bc45,bc43,bc35,bc12,bc76,S 4 2 bc36 (S 13 1 bc21 (L 0x43128404583f01423c6e040e2f5e90036d9f403775cc5db043079d50101101593e810148fa840073aa014215f6e40045ebd140))]) bc14)]) (S 7 1 (L 0x9fe694507cab50142f23c8051096d755409883d407bb72102a872ec512c037d202406dcd6f1402dd425c601c7277140) (SLin [(4,4),(5,-1),(6,1)] 8 (L 0x583bd541422f405092e2ff544a48dd400a6615013a61315065edf5002df0cc510c0368a43044bbb81401097e906044bdbe940) (S 4 2 (L 0x7eda901821b3d8f26113b65254013ee515091a963941160361c6105c432c6250505dd8959404d438aa600671429408d4b1c500d912fb180) (S 13 1 (L 0x4161000800) (D' 0 [L 0x4162000400,S 13 2 bc21 (S 12 0 (D' 3 [bc5,L 0x29660404583f0142160580510db67d00ddd73107452900d7efa40c4054b4d840466b210378ba8409290c900,L 0x218940506c1f80142f947c40124b251426e2c485006db3e1406eeb8411941df140157aa450e005327d0051b71624140925928500a0978540]) (S 17 (-5) (D' 7 [bc2,L 0x40710044071034800,L 0xc02c4078010c5040,L 0x3009f004407800d400,bc104,bc123,L 0x4252000400,D' 3 [bc7,L 0x1b93b01426e1b8051044906d404553341045fca9403b122a50d40510c950507b13410311074850b187c100630f84005f6a4940,L 0x134dc8018216d0ef4612ffeb2140308708510d663b81843810594153141372d64504585ac01851d15e0508a7e30618014fc60c60364250d40]]) (L 0x309bbc50137cf51419a6e4050a689a014117368cc6085ffd6540610e14117391d140e4d6840dc03aed5e404b0b581472e6d19860184dde140))),L 0x135b84513c8f2014425b5d5502620f5042ad5a4501f6752143b00cabd319412aaaac502ac5871401ac13450fcab50140]))))),S 3 0 (D' 3 [bc88,D' 7 [bc87,bc28,bc68,bc61,bc54,bc33,L 0x9b996e509b93b014175ff0850d2f76514011241b501154cd037e3884053245514350039c5ce94397bb28503f1c410141ff64027938f940,SLin [(1,2),(3,5),(4,-2)] 0 bc63 (S 1 2 bc62 (S 6 1 bc64 (D' 0 [L 0x4c977141160fc0508fa3f10436d9f403775cc2121c8450bd4111031000c80c0944327d040e37e59012760d8503bc33100,L 0x4ec621411a32b40608689a201844122cd50041dbd545122f50c60c4c453bf470500d7fbe1405c5c0a5088b2729403bf470501d743a140,L 0x510681415c3b605136d9f1003775c40d0958100bc707400c5e82543400ceaf2501c9f40407cd19d03454804010ff58140])))],S 11 0 bc34 (S 17 (-1) (D' 7 [bc85,bc46,bc45,bc43,bc35,bc12,bc76,S 4 2 bc36 (S 13 1 bc21 (L 0x583f014217a1440d9c2b90036d9f403775cc3193e840fd41110110062a40c3327d040040eed140587d54007a82214251e024033857100))]) bc14)]) (S 19 (-1) (SLin [(4,4),(5,-1),(6,1)] 7 (L 0x95ed8d41f2ad405084bc1c2d8425b5d5502620f501112b51f604f32a2d40a872ec512c03182624048ad7c1403effaa86055b7c9940) (SLin [(1,2),(3,5),(4,-2)] 0 (S 4 2 (L 0x20394021000800) (S 13 1 bc80 (D' 0 [L 0x4172000400,S 13 2 bc9 (S 12 0 (D' 3 [bc5,bc188,bc73]) (S 7 3 bc96 (S 17 (-5) (D' 7 [bc7,L 0x4071004407103c800,L 0xc02c408801105040,L 0x3009f0044088011400,bc44,bc122,bc75,S 19 (-3) (SLin [(4,4),(5,-1),(6,1)] 25 bc106 (D' 8 [bc95,L 0x40710044071048800,bc93,bc105,bc0,bc134,bc196,S 13 3 bc91 (D' 11 [bc20,S 13 4 (L 0x4231000800) (S 3 3 (D' 3 [bc5,L 0x81570350005000800,bc90]) (S 12 1 (L 0x4271000800) (SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1059000) (S 7 7 (L 0x88df901422f405092a3d9944a48dd400a66150387ee64006621a94014686250cc0510fdcc5491051f141298198503c32e100) (S 6 0 (L 0x583f01421834c6510db67d00ddd730c8bd19002332e40347459031005136f9169c42044dff314064fa040117a3100) (L 0x8f0b101160fc05084f58e94436d9f403775cc222f4640bd41110310148ad79128b73c4044551b9401f8e4401a27a900)))))),L 0x3fcb21014c037d0612f234a5402fa93150d425410134a3e9c60cdc416f827850442e5b9981a12a0400a12a108146f6206192b5bde180])])) (SLin [(4,4),(5,-1),(6,1)] 26 bc92 (S 1 0 (L 0xfac9041811f59208619116e5958146523406084fa6eb584aed6ad500b0c755423247cd3604c33f631843310f5e592941a0ee70531f5920818010931fe601efbea9d80) (D' 3 [bc94,L 0x100a1000400,D' 11 [bc160,L 0x10199a018120333406193455541818b436c061c568feed805785d3508995c961811f0eea0601066f0d1836510cc0af894113eb510632033340182192ae4a6014df2c2180,L 0xdf1c861811be390c628490c1e980fea8524612ed10359802f5600660d0c86014034480828710da885ac5ec20608b402841896f8e4306008d3cfb181ee1d8d76012d471601c0]])))]) (S 6 0 bc102 (L 0x3d41d1001c8658504583f01426b124404f52e514236d9f403775cc2f545c40bd411103100c42f590a7a972850193e81001ea0e85007aa2e140))))),SLin [(1,1),(3,1),(4,-2),(5,1)] (-6) (D' 3 [bc193,L 0x510681415e65a05136d9f1003775c40d93e8100ec11f400b9ffc54340048a901012dbf140727d010643fd605044010fd40,L 0x97f1f144db67c400ddd710360350400f504414440076881101567f440727d010298a030d60fc0140b2b7440381cd500]) (L 0x2db41c5111b30e143fa1e040292375002998540d2eee1002df0cc510c03261464065ddc100bc358c5107d0f0140422f40500bd4f3140)]))) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 17 (-2) (D' 7 [bc109,L 0x40710044071028800,bc103,bc110,bc2,bc171,bc3,D' 0 [bc190,L 0x57a8594025aa3045e65a14436d9f403775cc3193e8407d41110310062a40c3327d040327d0c212b7cc50d267d900,L 0x23b05d6184153647d6015728954367f6d85057b029318363105a746414111a5dce6044e195c180d0af0c505a1df01402b97ebc60e2205d0180]]) bc55) (L 0x220ec901160fc05085e65a14436d9f403775cc3193e840373789001826240c405327d0400c3883142749ba4024390900)))) (D' 4 [D' 3 [bc86,L 0x2aa07e1415540fc51b410d9941c68dc0509520cb9441eda97501f323d0271ae52507e4769007a408a50e4051c665050071bd4518015503f0607dd6e100,L 0x29be3a141537c7451b33b4c9419a6e4050a42ee90417ff595018438502722f5650459aa594054c74650dc051616b050069a43b18014df1d0605eeb7100],L 0x29be3a141537c7451b33b4c9419a6e4050a42ee90417ff595018438502722f5650459aa594054c74650dc051616b050069a43b18014df1d0601eeb7100]))]),D' 7 [bc3,L 0x801101c4021000800,L 0x102300b801045040,L 0x408c027c018005400,bc201,bc137,L 0xa4164051626caf141108bc106004d375c1807527a1515648899401687d6504eaec914218e26e8610684423c8f00603032bb140,D' 10 [bc5,L 0x801101c4021004800,L 0x102300b801085040,L 0x408c027c018009400,bc200,bc136,L 0xa4164051626caf141108bc106004d375c1807527a1515648899401687d6504eaec914218e26e8610684423c8f00607032bb140,S 18 (-1) (D' 8 [bc7,L 0x801101c402100c800,L 0x102300b801105040,L 0x408c027c018011400,bc199,bc135,L 0x4242000400,S 3 0 bc150 (L 0x1926f05054cb221403131f850067ba05451491ba5014cc29011d02a05096f86614460121084014125ddc050872d2b140)]) (L 0x1cb4ac519b8860941913fa05033ef18140478b11514db67c140ddd704073f80c0e5a56407d411014410110547f6a98164fa00500e5a56140),S 4 1 (L 0x244fe900cfbc64012e0310536d9f403775cc17f85c40464fa100f50444104018a903085e65a141327d0401fad7900) (S 3 0 (L 0x913fa14033ef185005b577d45db67c400ddd710133f830593e81003d411051100122a4040979968141c9f404053cc6b140) (D' 0 [L 0xb07e01418029d415b6cf9001bbae4046d724141327d04007a822144200445481022f32d050593e81011c8d9c50052c2100,L 0x583f01414b80c400e8bb50436d9f403775cc14556f40464fa100f50444104018a903084fd9ed41327d0409441a100,L 0x14453500510684012e031007f85c410db67d00ddd730c64fa100f50444104018a9030be843101327d040afb82d00]))]]]])) (by decide +kernel)

private theorem uDJM76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)≤ a then (1:ℤ) else 0)+0:=by
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ)≤ a then (1:ℤ) else 0)+0):=by clear * - zB;lia
 exact runM s dv info lev (R [(0,1),(1,2556800),(2,1443200),(3,6392000),(4,-4001624),(5,138872),(7,413600),(8,56791),(9,224671),(10,-1003588),(16,1445824),(20,-283376)]) (V (by simp only [termsVal,evalAt];linarith only [bad])) (D' 3 [S 7 (-1) (S 17 (-1) (D' 0 [bc154,D' 1 [bc0,bc214,L 0x1482c814711eccc060094a2c14016cfe80608b2444d40b43eb4131c4dd144d000e0d8c140acd6745086e30614085360850068f40140,L 0x504df02ca04014104400]]) (D' 0 [L 0x193e8106160fc050123ea100160580508db67d00ddd7313d411104100114bc1001319a450727d010043128402fcb6100,L 0x10662050f91ea102160fc050103a2100160580508db67d00ddd7313d411104100114bc10019272450285a010020cc405050c4a100])) (D' 0 [L 0x21e78404583f01404e0704005816014236d9f403775cc4f5044410400452f0403d41110064fa0404582f6140,D' 1 [bc0,S 13 0 (L 0x4111004800) (D' 6 [L 0x4122000400,L 0x4051004409100c800,L 0x101b00c801085040,L 0x406c02fc008009400,bc213,bc130,L 0xb6495141145d5850167c5a14117ce7c50844906d4045533411324551445000567ac14017f7845007e388142159341504e0aab140,S 7 1 (S 6 0 (L 0x40510044091014800) (L 0x148f76142160fc050d5c53a14036d9f403775cc21027d8507d411104100114bc1004286bc50c5dda900ae29d050110d1e1403de4d8500813ec140)) (S 3 0 bc60 (S 6 0 bc65 (SLin [(1,2),(3,5),(4,-2)] 0 (S 4 2 (L 0x20454011000800) (S 13 1 bc9 (L 0x2c46a40508bd0144ea508402923750029985407a98d9022df0cc510c00cf8d04104210814191fd240273c390295e6a40475284140))) (L 0x7b9c0404582f61403e8210db67d00ddd730a760e101f5044410400452f04033ecd10330b5240993e810113b070501d51e100)))),S 7 0 (L 0x196f401426e4ec0506a75c2141f93c4850044906d404553340dc15561404c9154511400159eb0500b9bbf143d26744007c9e24180e0aab05006871d0180) (S 3 0 bc60 (S 6 0 bc65 (SLin [(4,4),(5,-1),(6,1)] 8 (L 0x14da72504583f014536d9f403775cc11adbc400409f6141f5044410400452f04105dda90264fa040110d1e1402720c2501b444900) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 4 2 (L 0x406c02c5048141008040) (S 13 1 bc4 (D' 7 [bc57,S 13 2 bc56 (L 0xad25101160fc05085e8510127334400db67d00ddd73086acf101f5044410400452f04112e03101327d04099f9210429d34401399a100),L 0x452f040a7606100eb08304c95410236d9f403775cc11ab3c40bd41110410152e03101327d0408879e1001095840ed328100]))) (L 0x6f72c4506117a01451491ba5014cc29022a5cbc5056f866144600067c681407e4cc450c59c4454225ddc0504789c9140369254502217cb140)))))]),L 0x47b3301802b78505005683e81822c9113502d0fad04c71374513400383630502cc985140520b205006e306140203c085004fb58140,L 0x94ea501806fbe7050094a5201825c8fc55005d96b54419d772c6106c4074bf50500586bc3180aa65e0500e4daa1402a6c385004fb58140]]),S 6 0 (L 0x403101c4081000800) (D' 0 [D' 2 [bc0,S 3 (-1) (S 6 1 bc146 (S 2 0 (S 11 1 bc174 (S 6 2 (L 0x193e81053af1c404583f0141179624508db67d00ddd730c64291018df304059c45101100114bc104160bd8501381c103ce228400c852100) (L 0x193e810646ea3005723594113e708508db67d00ddd7308879e102c8e4c404b07e101100114bc10415c4ee501381c103583f04010f3c100))) (L 0x64fa0418a6019001377ba510db67d00ddd7308879e1012c1f84032393103100114bc1041373d2501381c10143cf04004f9c2140))) (L 0x2c2d6051e69b901413f549a5085ffd6540610e14096b4799426b31dc50dc001e449050ad68f31404bfc9e5036c6ae1401a0a1650287ce2140)],D' 1 [bc0,D' 5 [bc3,bc2,L 0x1047002801045040,L 0x411c007c008005400,bc206,bc133,S 13 0 bc22 (S 10 0 (L 0x10c4a101bf2d8402873a1013c6e0408db67d00ddd73112860c4100114bc101e2b2840d23ea10064fa0407c18b100) (S 3 0 (L 0x4312814111bf0850119ffe141155430b6d9f1003775c410ab3b514012723c50d000114bc05145800ad40193e805092c7b7140) (SLin [(4,4),(5,-1),(6,1)] 8 (L 0x92d04404583f014212cd0c508db67d00ddd7313d411104100114bc101e2b284013ef7102ce1d30193e81024b1edc5013ef7100) (S 7 1 (L 0x121004504583f0142717a0408db67d00ddd7308f9c9102f504440c400452f0414b06bd001815a05084945d1407ce4840047180140) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-2) (S 4 2 (L 0x40110144021000800) (S 13 1 bc8 (L 0x184bac504422f40182281edc5053ef701402923745029985104b7c33051300033e340506a2981033808c9500c6e531441a023450a7dee0140))) (L 0x165946504b07e014250686409b6cf9001bbae409a9b19015c58a400636bf943200229781058176d4135363100c9f4040084f3f140)))))),S 13 0 bc22 (S 10 0 (S 11 0 bc71 (L 0x43128406fcb6100a1ce8404f1b810236d9f403775cc47033a40a1342901100114bc1013e0b440d23ea100193e840842685140)) (S 3 0 (L 0x218941015cd084009949e1405fa530db6cf9001bbae4106f5c21402c98040c8008a5e0416c0b0100327d0408b4f69140) (S 17 (-1) (D' 4 [bc10,bc44,bc41,bc15,bc6,bc18,bc20,S 4 2 bc11 (S 13 1 bc4 (L 0x43128404583f01423c6e04059f4b10036d9f403775cc4f5044410400452f0404f82d10348fa840064fa10539fbc4033e96100))]) (L 0xb49c0407deba102160fc050645cd10236d9f403775cc4d378c400862e103100114bc10533b9340064fa102f47e44005a4e0140)))),S 4 1 (L 0x42ea4400478471411f930408db67d00ddd730a2a40c1f5044410400452f0404e9bb10011520409381c100193e84014f7d100) (S 17 (-1) (D' 4 [bc3,bc104,L 0x1047005801045040,L 0x411c007c038005400,bc205,L 0x411c0005044301045040,L 0x41f2000400,L 0x13e88014089d004136d9f1003775c40934431013d4110511000114bc050483b2d1409a2184005e3be14114d13d50193e8101346b8850068d71140]) (L 0x1a35c45045bd99141e9bf0401d70a41411454745085246e9405330a4116f866144600067c681414311840c6fcc8d4097770404d1ae2140)),L 0x138b845126c71494134da18500822fda18164e5a4509648899401687d650da6e610018e26e86106840706c60508ec38b94277913d50121157940,L 0x13948412fe6fa141ccb180500ca88c018190950c50a76ca494027dca2510b01b0e1842e1031b9c81414d4218502422af142d919fd502422af140,S 13 0 bc22 (S 10 0 (S 11 0 bc71 (L 0x10c4a101bf2d8402873a1013c6e0408db67d00ddd731172f11028a97c404400452f0408c9f410248fa8400c9f4101db04300454be140)) (S 3 0 (L 0xa7500406dbda1004ccf98504cf49102db67c400ddd710364fa0400b7da9140f4a6c40d000114bc05145b287d40c9f404096b97b140) (S 17 (-1) (D' 4 [bc10,bc44,bc41,bc15,bc6,bc18,bc20,S 4 2 bc11 (S 13 1 bc4 (L 0xd589101160fc0509287910181114400db67d00ddd730f6c10c0f5044410400452f04085c7210248fa8400c9f410520bd44004088a140))]) (L 0x304ed101eb0f4408583f0141b7510408db67d00ddd730c64fa100a0fbc4015022103100114bc10530916400c9f4102126fb4500609da140)))),S 13 0 bc22 (S 11 0 (S 3 0 bc139 (S 17 (-1) (D' 4 [bc10,bc44,bc41,bc15,bc6,bc18,bc20,S 4 2 bc11 (S 13 1 bc4 (D' 7 [bc57,S 13 2 bc56 (S 7 3 (L 0x274de101422f4050b3eba1011cdf1850292375002998540c754f1002df0cc510c00cf8d040b9669102dbab54004810714839be3050044656140) (L 0x1178b18601d06a10121929c508b2444d40b43eb4131c4dd144d000e0d8c14132fbdc5011a531001722cc504fcb4e5404694c42524e22140)),L 0xa5d7041869aba140110748507ac4e10211241b501154cd01c7d8c409324551445000567ac142a98584085f6a4940a985841d0b724140]))]) (L 0x64fa04069ff3101eb0f4408583f014184d40408db67d00ddd73121ef51006d47040c400452f0414db84103c2014400867b6140))) (L 0x425610110ff58501441a10132550408db67d00ddd73111525902afbae404400452f04046acf100327d04092e03100327d040457dd7140))],L 0xb0b581479a6e40502ccbd900def6ce5085ffd6540610e14105bc069405441c250dc001e449050fb552100d4aeb85005bc06940,L 0x7e3881476e4ec050042f349406e1b8050844906d40455334105bc0694035a13a50d400159eb050ea616100867088501e957900]])]) (by decide +kernel)

private theorem uDJN76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear * - zB;lia
 exact runN s dv info lev (R [(0,-3936927),(1,2556800),(2,1443200),(3,6392000),(4,-4001624),(5,138872),(7,413600),(8,56791),(9,224671),(10,-1003588),(16,1445824)]) (V (by simp only [termsVal,evalAt];linarith only [bad])) (S 6 0 (L 0x401100c405100c800) (D' 0 [L 0x193e81013ab84410583f01404e0704004967f14236d9f403775cc03ab84407d4111011001d5c210018d0c400582f6140,S 13 0 (L 0x40a1000800) (S 17 (-1) (D' 1 [L 0x40a2004400,bc7,L 0xc01040c801085040,L 0x3004102fc008009400,L 0x10384014008400,bc195,L 0x64fa014188ee345076ef73142583f005020624500581600504453da0180db67c400ddd71023d4110505003229ed0060790deb140,D' 2 [bc149,L 0x1014400,bc169,L 0x3004102fc00800d400,bc116,bc194,S 3 1 bc1 (D' 3 [L 0x28c4a850218941012c1f80504c518d002c0b00509b6cf9001bbae4087a822141201b27d010078da8450070766140,S 13 2 bc23 (L 0xf25810143128404583f014148fa8400581601413f1e4400db67d00ddd730bd411101101993e810162b04401f8f2100),L 0x98528418c87a10095d9d400b02c01426db3e4006eeb9021ea088504801122d8410c6861004a724400a3f66140]),S 3 1 bc1 (D' 3 [L 0x3563e850218941012c1f80504abda5002c0b00509b6cf9001bbae4087a8221412018c9f410080be0c5007d15a140,S 13 2 bc23 (L 0x3c960c043128404583f014148fa840058160141585cc400db67d00ddd730bd411101101864fa1014971c402c2e6100),L 0x4312805086519a143224d38501273bdd401605800608db67c140ddd7040bd41101411011a1e781003279345004fabb2180]),S 3 1 bc1 (L 0xa728214251a6a8501a616100e033740157af0142db67c400ddd710022a40404f50441414001152010564fa0401b78ad140),L 0x1754f4509db0dc140d9b104007cd17d408421005085246e9405330a4096f86614160004bbb814020aadc50a660561404cc0ac5004bbb8140,S 3 1 bc1 (L 0x70b4e14010c4a0504d501614022fea85039a0c50058160050b6d9f1003775c408f5044141400327d0105c9f40401657fb140),S 3 1 bc1 (D' 3 [L 0xbc51214086250404b07e014124a6f400b02c01426db3e4006eeb9021ea08850480064fa041593e810088a19450089b4e140,S 13 2 bc23 (L 0x23578404a750101160fc050523ea100179968505c66d10036d9f403775cc1193e8403d4111011018c9f4101303344038cda100),L 0x218941023ee830d017610093165400b02c01426db3e4006eeb9021ea08850480021e78414879e1006f8ac400a066a140]),S 3 1 bc1 (D' 3 [L 0x1080ca140212b0404b07e0141b687300b02c01426db3e4006eeb9021ea08850480064fa041593e8100ae7f54500eeaee140,S 13 2 bc23 (S 17 (-4) (S 4 6 bc148 (S 13 3 bc84 (D' 4 [bc83,S 13 4 bc81 (L 0xdb5830c583f01414b80c4005c3b6141483d4400db67d00ddd73044256100f504440440011520414c9f41068c9430241ea100),L 0x17fda1041d7adc50084215140a167e85085ffd6540610e1405d05a1006b31dc505c00793e0414585ac1445f7fc405f3cd9140]))) (L 0x18a24f1433d03d45057d277141845e805045d8c15408d9870506f02b41401491ba5014cc2901977704016f86614160184bbb814217815a06031449e140)),L 0x19ac4106321e840257675002c0b00509b6cf9001bbae4087a8221412000c686100122d8410c6861004a724400a3f66140])]]) (L 0xab6b0c50864fa014075ff54506f0beb142583f005026b1e50058160050789e60140db67c400ddd71023d41105050031c4f3006006254c6180))])) (by decide +kernel)

private theorem uDJO76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138872*(y)-1444824*(τ)+1445824*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear * - zB;lia
 exact runO s dv info lev (R [(0,1),(1,2556800),(2,1443200),(3,6392000),(4,-4001624),(5,138872),(7,413600),(8,56791),(9,224671),(10,-1003588),(16,1445824)]) (V (by simp only [termsVal,evalAt];linarith only [bad])) (S 7 (-1) (S 17 (-1) bc215 (S 6 0 (L 0x371d9c50c473ff141583f00500430115409889b85136d9f1003775c40d01cee1401f61f4500777c71434000777c71406e3b38502039dc140) (D' 2 [SLin [(1,1),(3,1),(4,-2),(5,1)] 1 (S 5 0 (D' 1 [D' 3 [L 0x2032e85045baad143583f00506de50c4db67c400ddd7102145d58507647e1002faf1850d0006f468401b8ece14028bab051043011540,L 0x97770146845e80504b24a5d441491ba5014cc2902b795d45096f86614360085bcaea181ed6c50500e35e814091f2b4008009e540,L 0x1f8e201461b93b006191241b1401154cc5086e1b80182132455060c5042370dc006014f0321402141ef86010f70714091100a18a3540],L 0x39c34914451ab84005c7c4218158f594510e91e3d40ebb474124b19c140718e1450c44407bc384500738692183c3072c5011d67ed40]) (D' 0 [bc191,bc0])) (S 17 0 bc8 (S 12 (-1) (S 1 3 (L 0x1861a41425f6818508583f0141160580510db67d00ddd730217faa144f504440c4005b36f05087041c30d20504ea0fc140) (S 11 1 bc72 (D' 1 [SLin [(1,1),(3,1),(4,-2),(5,1)] 3 (D' 3 [L 0x43d7f80614ab4a60180c256b8060593b97518424da6d46025431d1444b641a860164eb02183ac111e56fd1184c681d850487ccc2d80,L 0x105e870186e4e36806044babddcdc4239151a6023f65a9453617968605a324ac181a610f6baa2144d19256060045968fd80686b36060062f334580,L 0x296a8a01862431d70070490841801c459fd8dc6005afd2f185e245b54606bed50f1811a420d610fbb18415f6a87870056a758580850db5860062f334580]) (S 17 1 (L 0x4211000800) (S 1 6 (L 0x18608c142917014509b93b01416e1b8051044906d4045533400b72121444c915450d40041f4105204e085141c304605009bfcf140) (D' 0 [L 0x64fa040f20a1102160fc05045816014436d9f403775cc5f504440c4031c11538151024e054400582f6140,D' 3 [L 0x5f745406162d19a4180c267cf060697fd4518433da04e60346d4f944782f598601bdbaac183f212467b102180795bf4460ca713ded80,L 0x25ddc051a117a01419cee535105246e9405330a4156f866143600f20cb10587b0340842fdd14025878c502111c500,L 0x4bbb80518422f401811084200610a48dd140a6614416df0cc143c00cb142d5455f01a4087af5b54021b8e3502111c500]]))),L 0x5eaa6051445f59a1803315d8504b04ea144336c515033fe650452bdcc5024bd8c143f0107f242142b86ed45051e3ed940]))) (L 0x9127605085ca2e618157c80850068e88e1811fa7e806049d3b241824ed9495004fb94545160361c60c5c433bc1045004488401801224ec06013a7648180))),D' 0 [bc0,D' 3 [L 0x2032e85045baad143583f00506de50c4db67c400ddd7102145d58507647e1002faf1850d0006f468401b8ece14028bab050843011540,L 0x6b49a05185dc2f0180273bb45007e582d1843a478f503aed1d042babbc50362a321431110c50fc9a1805efd3c500aeaef140,L 0xdce2e0518c109d01807f0394500c0b02018477fcbd50079519544830334500653d861832310c9c763e180903044500aeaef140]],L 0x371d9c508fda17142583f00500430115404751605136d9f1003775c408431281413d41105110001ddf1c501b8ece140218940501bc5dd140]))) (D' 1 [D' 2 [S 1 0 (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 17 (-1) (D' 4 [L 0x504bc028401141048040,bc17,L 0x404bc02840110105000,L 0x404bc0284014005000,bc138,bc145,bc3,S 3 0 bc183 (D' 5 [bc53,bc67,bc48,bc69,bc166,bc121,bc2,S 7 1 (D' 0 [bc51,L 0x9a6e40506689a014417ff5950184385046b31dc511c02c415c40183520143110f1cc60292c111407882e4502576bf140]) (SLin [(1,2),(3,5),(4,-2)] 1 (S 17 (-2) (S 4 2 bc153 (S 13 1 bc9 (D' 6 [bc79,L 0x43128404583f0142160580510db67d00ddd7313b4171007fe830c40248fa84004a66f14464fa0416873a100,L 0x470aa850591e460184fa4257500fd093d44ac58840114c7771834910493fa614013cd1ec614aed1c1401a1003061180dcc6180]))) bc216) (L 0x5d4778500441d21416e1b8051044906d4045533410a3e1f1402398d850d4032f53e4512a61610014f5c85017da92140)),D' 0 [bc52,SLin [(4,4),(5,-1),(6,1)] 6 (L 0x583f01411d97fb510db67d00ddd7304554b1d417927b403d411104100b6590c44d6520500c9f410057403402ff49900) (SLin [(1,2),(3,5),(4,-2)] 1 (S 7 0 bc131 (S 17 (-2) (S 4 2 bc152 (S 13 1 bc8 (D' 6 [bc78,S 13 2 bc77 (S 3 2 (L 0x200e100200d101005040) (D' 7 [L 0x22a40c0160fc05085e65a14436d9f403775cc1bbf9440464fa100f504441040214bf8414c9f41094471905005940e140,S 13 4 bc55 (L 0x160fc05085e65a143519c300db67d00ddd730c64fa100f50444104012e303012277100f72dc410c9f410a4becc4028ce0c0),L 0x5161caa1c4317ea7960320b40543797c28501897d6140d6f0e0460f9c417aab60500f7eceb185f2f85050cf2fa3018318846d86084fa0d901c0])),L 0x42108051292375002998541396fb1001f94e050cc0121e7840320b6100c3d744204bbb8141bb820508bd0140]))) bc50)) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 7 0 bc47 (L 0x21e78400582f61403e82045816014436d9f403775cc4e14d44004edc103100f85351071381c050593e8100)) (L 0x2f8de100a2c484045e65a14436d9f403775cc3193e8403d411104100c462e0144327d0400a9b7101123cb4500cc5b100)))]])]) bc4) (D' 0 [L 0x6e4ec0505b86e014411241b501154cd0434b6c25005f6a494350007e38814117da92500ec48a940a9858401751de140,L 0x583f0050560580144db67c400ddd71042c80cb50043011543400064fa014110c045501364a3d40371d9c500ba8ef140])) (S 6 0 bc66 (S 5 0 (S 4 0 (D' 3 [L 0x1b93b01412e730651044906d4045533408470c8941290b105008e19114350007e388140ce8da4088e1911416e3b38502de55900,S 11 0 (L 0x2c1f805047dbf25446db3e4006eeb90214dfa8508a6fd4142b1ec8400800c9f40401bfd950229bf50500b79561412c17b40058f64140) (S 12 (-1) (S 6 1 bc113 (L 0xb07e01412d5a39511b6cf9001bbae409bd4e1021ea08850c800c9f404010cef5002cba84085e5fc1412c17b40b7a9c100)) (L 0x39e95806051324485811b562050a3ff059402465465146b31dc181d663b8504a84010910406024399b5432095db8604ea382d401acc770600dab10140)),L 0x583f0141e5d5e410db67d00ddd730059bd21417a82240bd411103100193e810037c9740bd41110016f2ac50458f6500]) (S 13 0 bc84 (D' 5 [bc83,bc2,L 0x1003002801045040,L 0x301510074028005400,L 0x10004004004400,L 0x400c0005041301045040,D' 3 [L 0x2c1f805051a971034a2f0401b6cf9001bbae409ad1e1017f1b84005abb4143200327d0103d68f040a51781001e74a45020ec2d00,L 0x583f00505c1cb0544db67c400ddd710481eeb400d4889543400064fa0141b62d540bf8b850029bf5050a07bad00,L 0x1770bc06045d97601843a478f503aed1d0430b9825034e6c094311101ad26814142a99a508b4bcd94090f16850840f75940],S 11 0 (S 3 0 bc27 (D' 6 [L 0x583f014736d9f403775cc2160580505f4e010077cc440c4025b5c304b02c01401a36a850993e81015415f05005e15e140,L 0x160fc0509e73b10436d9f403775cc2e689440873ca4142da24c40040148fa84087344a1402048b450993e81001b4498506873a100,L 0x6e1b8051044906d40455334137b191003ea4f050d40011b54450453a621423408440b7637101379444501b93b0140])) (S 3 0 (D' 3 [L 0x40cd31407a7304039a241011a10c410db67d00ddd7314c036101c4f6c40440864fa0400627b6140abd244014647500,bc31,bc25]) (D' 3 [L 0xd8403140341708500909fe1411141545136d9f1003775c414518f1013bfad4505008193e80501dfd6a140abd2440046d4ad40,bc30,bc37])),S 11 0 (S 3 0 bc27 (SLin [(1,2),(3,5),(4,-2)] 1 (S 13 1 (L 0x81020194001001000) (D' 6 [bc58,S 13 2 bc4 (S 12 0 bc99 (S 17 (-5) (D' 4 [bc2,L 0x1030400,L 0x10030098010c5040,L 0x30151007409800d400,L 0x1000407400c400,L 0x400c00050483010c5040,bc75,S 7 4 (L 0x403101c8001000800) (SLin [(4,4),(5,-1),(6,1)] 27 bc143 (S 13 3 bc118 (L 0x7eda901861be8585013b65254013ee515087e9fa01822f5bc7060865619518017105bd3671424063610600ca38e7182113910500cac32a1886eb540504df42c140)))]) bc101)),L 0x302c08060d4e29614077fcbd50079519545217f94c60c8c4036dfa0506813c71415301a050235ce1025301a0505f209c141a714b0500c109d0180])) (L 0x160fc0509fca810436d9f403775cc2e12e040868ddb142ae7284004041f4d90503c70e102327d040057394140ca904400415ff140))) (S 3 0 (D' 3 [L 0x135b1c50373f610083fe84045e8510436d9f403775cc2137c313d4111011010d3b2103327d04007a8221407f6c0401477f100,bc31,bc25]) (D' 3 [L 0x2a23d4500e57421408d2384051b8f104a48dd400a66150283134410b7c33141301067676143977704016f866140fed804035711100,bc30,bc37]))]))) (S 17 0 (D' 0 [bc151,bc3]) (S 1 1 (L 0xb0b581417a2dd05025e17a1429a6e40506689a014417ff5950184385006fd898511acc7714370086746d14314cb6606018f414140) (S 11 0 bc72 (D' 0 [SLin [(1,1),(3,1),(4,-2),(5,1)] 2 (L 0x40214107001201005040) (S 12 (-1) (SLin [(1,2),(3,5),(4,-2)] 0 (L 0x1025000) (L 0x1cf4ac0604739ce018447fe0b50048ca8d45141959460c544084882050262471001f78dc5186d62c6180fe484407c9bcb140)) (L 0x8b07614214aec406045294a018163d050508cdb14540cff9941796cff143f0017aa9814140d5345184209b2180428ae05031e828140)),bc2])))))),S 13 0 (L 0x40f1000800) (D' 5 [L 0x40f2000400,L 0x403101c4011028800,L 0x102300a801045040,bc181,bc210,bc128,D' 0 [L 0x40f2004400,D' 3 [L 0x583f014161e7440cdbe310036d9f403775cc4516f04028e55103100193e810135a3c401b7c6100120584504fe70d00,L 0x1770bc0600b62d51401e671d4610e91e3d40ebb4741095707140def86850c44406b49a05077be1a1424c0e5c50095707140,L 0x3042740602154cd140302c080611dff2f5401e5465511c05151401a7e4f860c8c40dce2e050469f93e18270a22450095707140]],S 17 (-2) (D' 4 [bc59,bc17,L 0x102300a8010c5040,bc180,bc98,bc127,L 0x41c2000400,S 4 2 bc164 (S 13 1 bc82 (D' 6 [L 0x4142000400,D' 0 [bc0,D' 3 [S 13 2 (L 0x4161008800) (L 0x3835e100160fc0508f1b8103b99c300db67d00ddd73139d50100db0430c40464fa041258d310148fa84005cce100),L 0x6fafbc0600435dfd1808705ff4610456bd3d80463107511f62df14045ada0860d44401ff31a06237be1a140ccfe7c501f62df140,L 0x3c0bf034a04014110400]],L 0x7ac635409a26805105ffd6540610e1415acc7714370027dc510032db440888d9314039d44050073a881408953840669b90140]))]) (D' 0 [bc59,S 6 0 (L 0x12e152143422f4050191d1500a50c5b50d53f2e140a48dd400a66150362fbdb500b7c331443004e842501a9f9705004bbb8140970a9050717ded940) (D' 3 [S 17 (-1) (S 1 1 (L 0xb5e9b143160fc0514f344214036d9f403775cc2cdf5c40bd411103100de688414064fa04016bd361403564cc50066fae140249894048b303140) (D' 4 [L 0x40f201c400,bc2,L 0x104e0047c0005040,L 0x30151002007d001400,bc100,bc115,L 0x4202004400,S 11 0 (L 0x100840b1004800) (L 0x11ede8500447861404f1a8404c85e10436d9f403775cc7f504440440464fa040d2e40900676104006ea710033b084007a822140)])) (L 0x1482c814168e12450c47b330185c79a8400b2444d40b43eb409184cd14121f9bc5029466e143d00c63cd4142d3f144023099a140360d135005d7622180),L 0x1770bc0600b62d51401e671d4610e91e3d40ebb4741095707140def86850c44406b49a05077be1a1434c0e5c50495707140,L 0x3042740602154cd140302c080611dff2f5401e5465511c05151401a7e4f860c8c40dce2e050469f93e18370a22450495707140])]),S 7 0 (D' 0 [bc59,D' 3 [L 0x422f405059291914392a83850292375002998540d09feb140129f0c5006d470143300c49541c18084ff58503dc3f41401c387c501febc900,L 0x1770bc0600b62d51401e671d4610e91e3d40ebb4741095707140def86850c44406b49a05077be1a1434c0e5c50095707140,L 0x3042740602154cd140302c080611dff2f5401e5465511c05151401a7e4f860c8c40dce2e050469f93e18370a22450095707140]]) (S 17 (-2) (D' 4 [bc89,bc16,L 0x102300a801105040,bc179,bc97,bc126,L 0x41d2000400,S 4 2 bc161 (S 13 1 bc81 (D' 6 [L 0x4152000400,S 13 2 bc80 (S 3 2 (D' 0 [bc5,D' 3 [S 12 0 (L 0x704aaf1801cf4ac0608c702e14012cbe5060b8a92a14047fe0b50048ca8d4321220850050656518415104ab531024244105187152541826f7534500965f28180) (S 17 (-5) (L 0x558b8450108bd01427360041292375002998540d2eee1002df0cc510c015c75840a5ddc10225aba4511c2ce1141fe58e4052d5d2140) (L 0x90e131422c1f8050b03e91034d5700501b6cf9001bbae40cc9f4100383b84006c734143201193e81069aae005005c9921418c8cb40521c26140)),bc165,L 0x280050087841f004400]]) (D' 0 [bc5,D' 7 [L 0x583f0141caca3005e65a14436d9f403775cc1e85b440464fa100f50444104012e30308c9f41074aed6850463a0a140,S 13 4 bc8 (D' 3 [L 0xbd76c400583f014290d6840d36de10036d9f403775cc3193e8403d41110410044543102327d0424d3c0c09b6f0400e8c0100,L 0x13affbc602512c11405793e85007ebcd618447fe0b50048ca8d44ed5484004cb0131831511612208148595b84507b552100,L 0x3c0bf038a04014120400]),L 0xe559c54013a6cf6610bffac940c21c240d87fd9001a6f70502efd12143e005f637902c3fec400ff6ba1463188685044d3720180]])),D' 0 [bc5,L 0x309004005e65a14351068400db67d00ddd730c64fa10015e444037c8010310046bc3102327d04128834100160fc050120a5100]]))]) (D' 0 [bc89,S 6 0 (L 0x179d0a143422f4050191d1500a50c5b50d53f2e140a48dd400a66150362fbdb500b7c331443004e842501a9f9705044bbb8140bce85050717ded940) (D' 3 [S 1 1 (L 0xcf283143160fc0514f344214036d9f403775cc2cdf5c40bd411103100de688414164fa04019e5061403564cc50066fae140249894008b303140) (S 11 0 (L 0x100840b1000800) (L 0x11e108500528d614016c68418db67d00ddd7308ac34104f5044404404e1503012340102642f0401354b100cc6c3007a822140)),L 0x1770bc0600cf6bd1401d382f4610e91e3d40ebb474107c31f140e5480850c444279fe68509ad268141391f7c5047c31f140,L 0x30427406022e8b5140302c080611dff2f5401e54655117495d1401bad3d860c8c42ddf0f850b738b81415114045047c31f140])]))]),SLin [(4,4),(5,-1),(6,1)] 0 (D' 0 [L 0x160fc0501381c1001823f8510db67d00ddd730c879e100f504441040064fa04074c7310043cf04014606100,L 0x160fc0501381c10018c6fb510db67d00ddd730cb05ed00f504441040064fa040723b2500582f64028c0cc0]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 17 (-1) (D' 4 [L 0x444bd024402141048040,bc17,L 0x340bd02440210105000,L 0x340bd0244024005000,bc5,bc142,bc3,S 3 0 bc185 (D' 5 [bc53,bc67,bc48,bc69,bc7,bc167,bc2,S 7 1 (D' 0 [bc51,L 0x33d47850396b210015b3b40108420144a48dd400a6615042df0cc510c07cd39c8500f0ff71402950fc500d791d140]) (SLin [(1,2),(3,5),(4,-2)] 1 (S 17 (-2) (S 4 2 bc163 (S 13 1 bc9 (D' 6 [bc79,D' 0 [bc0,L 0x160fc050523ea100160580510db67d00ddd7313cbb7100216830c40212f83c51593e8105a1ce84010c4a100],L 0xc82d840108420144a48dd400a6615047efe44009803a1433004879e1005d16c4184bbb8142bb820508bd0140]))) bc216) (L 0x5d4778500441d21416e1b8051044906d4045533410a3e1f1402398d850d4022f53e4516a61610014f5c85017da92140)),D' 0 [bc52,SLin [(4,4),(5,-1),(6,1)] 6 (L 0xb07e014017c6f400ed993d446db3e4006eeb9012c8eaf507d6d3d001ea0885108079f093450193e8100b1e5f400619bf940) (SLin [(1,2),(3,5),(4,-2)] 1 (S 7 0 bc119 (S 17 (-2) (S 4 2 bc162 (S 13 1 bc8 (D' 6 [bc78,S 13 2 bc77 (S 3 2 (L 0x404803a00e101005040) (D' 7 [L 0x583f0141caca3005e65a14436d9f403775cc1e85b440464fa100f50444104012e30318c9f41094aed6850063a0a140,S 13 4 bc55 (L 0x160fc0505227710017996850d36de10036d9f403775cc3193e8403d4111041004b8c0c0f72dc414c9f410a34f03026dbc100),L 0xe559c54013a6cf6610bffac940c21c240d87fd9001a6f70502efd12143e005f637906c3fec40cff6ba1453188685004d3720180])),L 0xc82d840108420144a48dd400a6615041adec45004c4821433004879e10018c04c5244bbb8141bb820508bd0140]))) bc50)) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 7 0 bc47 (L 0x21e78400582f61403e82045816014436d9f403775cc4e14d44004edc103100b85351081381c050593e8100)) (L 0x2f8de100a2c484045e65a14436d9f403775cc3193e8403d4111041008462e0145327d0400a9b7101123cb4500cc5b100)))]])]) bc4) (D' 0 [L 0x108bd0140c82d840108420144a48dd400a6615042df0cc510c0012eee0500879e1002bd254509088e2140,L 0x160fc014010c04550160580144db67c400ddd71043d4110511000193e80505794b5141371d9c500ba8ef140]))],SLin [(4,4),(5,-1),(6,1)] 0 (D' 0 [L 0x160fc0505288e10436d9f403775cc164ff4404879e100f504441040064fa0401381c10043cf04014606100,L 0x160fc0505514ed0436d9f403775cc16f2f7404b05ed00f504441040064fa0401381c100582f64028c0cc0]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 17 (-1) (D' 4 [L 0x5042102300b141048040,L 0x403101c401102c800,L 0x4042102300b10105000,L 0x4042102300b4005000,bc5,bc176,bc3,S 3 0 (D' 5 [bc159,bc16,bc177,bc186,bc7,bc175,bc74,S 11 0 bc32 (L 0x260a0c1da8e040219b8101108e4410db67d00ddd731fd4111011000e64010053f27412873b1002b6a04007a822140),S 11 0 bc32 (L 0x8a90302a044100b8eb04045e8510436d9f403775cc3193e840069d9102da8e0404401587d541040eed140327d04006d470140)]) (D' 5 [bc204,bc16,bc189,L 0x302d00e4000400,bc7,bc168,bc74,S 7 1 (D' 0 [bc202,L 0x1b51c050043370141269e14511b6cf9001bbae4107a822144200456ced047df758500a7e631401d5a4c50096f27140]) (SLin [(1,2),(3,5),(4,-2)] 1 (S 17 (-2) (S 4 2 bc158 (S 13 1 bc21 (D' 6 [bc58,D' 0 [bc0,S 13 2 (L 0x41a1004800) (L 0x583f01423c6e040ee670c036d9f403775cc4e75404036c10c3100523ea10564fa041658d3100431284005cce100)],L 0xfa99c400441d214031f634006cbb114411241b501154cd044c915451140114bb2f516a61610014f5c851136777140]))) (D' 0 [L 0x20394021004800,bc197])) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 4 2 (L 0x140b30444005002000) (D' 0 [bc0,S 13 1 (L 0x4181004800) (L 0x31a370142aef95450cf83921401eda97501f323d0589d26450e4015ce0b4149acbd1401219ac5024268c14213a0bc501f0724140)])) (D' 0 [bc187,L 0x160fc05085816014436d9f403775cc47c728401e24710310187c5b114164fa0402ef231007c3404016932100]))),D' 0 [bc203,SLin [(4,4),(5,-1),(6,1)] 6 (L 0xb07e0141357493511b6cf9001bbae404ca01ad41f5b4f4007a82214420045f1bd049f093450193e8100b1e5f400619bf940) (SLin [(1,2),(3,5),(4,-2)] 1 (S 7 0 bc132 (S 17 (-2) (S 4 2 bc157 (S 13 1 bc4 (D' 6 [bc57,S 13 2 bc56 (S 3 2 (S 12 0 (L 0xf27c1009a6e4050b40f6100643f705092e30e14017ff5950184385012ad4c406c2d61006b31dc511c01260b80514585ac14897187050721fb8140) (S 17 (-5) (L 0xd191c400583f0141171d6401e8e0c436d9f403775cc3193e8403d411104100571f3103c8e8c404c9f410925912c50464746140) bc125)) (D' 7 [L 0x22a40c0160fc0507e3e8c0179968510db67d00ddd730795e1101193e8403d411104101cc9f41094aed6850063a0a140,S 13 4 (L 0x41f1000800) (L 0x8a90300583f0141cfc9301fe171034db78400db67d00ddd730c64fa100f50444104013e843414c9f410a34f03026dbc100),L 0x4b275001468b40905cad0436d9f403775cc129d17407c76cc0f50444104014b80c414c9f41011441a4205324d540])),L 0x4b275001468b40905cad0436d9f403775cc129d17407c76cc0f50444104014b80c414c9f41011441a4145324d540]))) bc198)) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 7 0 bc173 (S 17 (-2) (D' 6 [S 13 1 bc147 bc4,S 13 2 bc8 (L 0x8a90300583f01421748a050cd3a310036d9f403775cc3193e8407d411103100450c8c5327d04084a3da1431c1dc401a746100),L 0x4b275034172b410db67d00ddd7304a745d01f1db303d41110410052e031006cd9310c9f4101d741310583f0140]) (L 0x4211004800))) (L 0x2f8de100a2c484045e65a14436d9f403775cc3193e8403d411104101918b80140327d040050c97141b13430052f3b140)))]])]) bc9) (D' 0 [L 0x1b93b014031f634006cbb114411241b501154cd044c91545114001f8e2050052ecbd41a9858401751de140,D' 2 [S 1 0 (L 0x160fc01411514ec5136d9f1003775c410f5044144400064fa014010c045504dc7671402ea3bc5046d470140) (S 6 0 (L 0x403102440c1000800) (S 4 0 (L 0x63ec6401a03fe941eb13841044906d40455334113245514450007e38814017da92506a616102c7d8c4055c22c940) (L 0x1b93b014611241b501154cd021be95c506113d100444c6050d4001f8e20500523225414cb10c5017808414237d2b85031e6a100))),L 0x583f005046fa57144db67c400ddd710469d90400da8e0143400064fa0140f0b29405650f314050c9ec500da8e0140,L 0x160fc01411514ec5136d9f1003775c410f5044144400064fa014010c045504dc7671402ea3bc5006d470140]]))])) (by decide +kernel)

theorem uBYX76 {j:ℕ} (lev:j=0):
 uAC676 ⟨319600,1443200,0,138872,-1444824,1445824,413600⟩ rateTwoJ076 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJK76 s div info lev
  norm_num [rateTwoJ076,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJL76 s div info lev
  norm_num [rateTwoJ076,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJM76 s div info lev
  by_cases ap: (1:ℤ)≤ a <;> norm_num [rateTwoJ076,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJN76 s div info lev
  norm_num [rateTwoJ076,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJO76 s div info lev
  norm_num [rateTwoJ076,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

end ProximityPrize.SubmissionBinaryLower.ufn.J60

set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
def rateTwoJ0Flat76: Rate:=⟨6291243,3014490,3936928,989188,56791,280376,224671⟩

open BCertEZ76 BCertEZ76.BTree
private theorem uDJKFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+6291243:=by
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+6291243):=by clear * - zB;lia
 exact runK s dv info lev (R [(0,6291244),(1,2556800),(2,1443200),(3,6392000),(4,-4006424),(5,138272),(7,413600),(8,56791),(9,224671),(10,-989188),(16,1450624)]) (V (by simp only [termsVal,evalAt];linarith only [bad])) (S 12 (-1) (S 17 (-1) (D' 0 [bc144,D' 2 [bc0,bc38,L 0x193e8014591733850342d32140fffc94048249ed18336d9f0503775c1038fe1b8501867a2141101010493da18121c20050560580140]]) (D' 0 [D' 1 [bc0,L 0x5c6710017cce4515622801415816005136d9f1003775c40d0257d003856b15050012f99c8503d7191003265c050049446d40],D' 2 [bc0,bc38,L 0x3f1c40141c0c9345005a354d181ac6aa0500b23e58181bda1a45122483614022a99850c6a05dc180b3a930504a04137a746860ab33a5d40]])) (D' 0 [L 0x64fa0144870804056228014012511b5016058014117cce450b6d9f1003775c40e614a10032dae85050002f99c850587fe2140,D' 3 [bc0,L 0x40610044051004800,L 0x101f008801005040,L 0x407c01fc008001400,bc211,bc141,L 0x1f8e201431566fc8604e7066140180f068600c5d1dd401b86e00604903cdb18244906c5004553314412de0506045040481e6d8608602892180,SLin [(1,1),(3,1),(4,-2),(5,1)] (-2) (S 4 1 (L 0x407c01c5042141008040) (D' 4 [bc0,L 0x40610044051010800,L 0x101f00b801005040,L 0x407c01fc038001400,bc114,bc140,bc3,S 17 (-2) (S 3 0 (D' 2 [bc2,bc26,L 0x362162140311878501c8005052923745029985103b5203050b0013b89b8505b7cee1424bbb805036f9dc14010328dc60108420140]) (D' 2 [bc2,bc26,L 0x4338005044eb76a180274a58503315d500acc5e8510db67c140ddd7040fc60101421011993e801411324a64600b3921940])) (S 2 (-1) (S 6 0 (L 0x1324a6460c588a0018039a9fb500d18d1f18436d9f0503775c1021e5dc7c603c601014210105c1686143129b72060193e8014026494c8604f2ee3e180) (L 0x16cfed14010ab7a8606c45001413906b4008940314123740f06086db3e1406eeb8406376fd14278c02050600046e81e0614c9f40140b67f6850446edfa180)) (L 0x1c77d4500b5175141588a00505848dd02d7006050b6d9f1003775c40cd717d14069a1c4050001ae00c061464fa014038efa850160580140)),S 7 0 (L 0x4b18d2182162280060091095d403558fec610db67c140ddd704087d4dfb181f180405044044a712a4500f5aae81803ea6fd8601dbf96c180) (S 17 (-2) (S 3 0 (D' 2 [bc7,L 0x377ace14041d5485005725ad40132ca48610b2444d40b43eb408520b2140237509502830cad41d005bab610429059050c9e3cc540,L 0x588a005058b0a505db67c400ddd710264fa0400eeb73140b24430500137d734504d6d95142c9f40405adb2a140a435405005e65a140]) (D' 5 [L 0x2c450014112aa63502f32d01441b6cf8501bbae1001d698850727d010078c02050a001441c041064fa014217db7c4601c0b2a140,S 13 2 bc82 (S 12 0 (D' 2 [bc5,L 0x377ace14041d5485005725ad40132ca48610b2444d40b43eb408520b2140237509502830cad41d005bab61042905905189e3cc540,L 0x588a001823c006c501377d9142702ca8500db67c140ddd704009f8cb141193e80503c60101421010620e0104327d00513816541409bbec85013d961540]) (S 4 6 (L 0x1099e00604954bfd4011b30e06046083d5182292374502998510212eee05025a8ca1401e7d08507001662a0410977701453041ea8601769ea140) (D' 2 [bc0,L 0x377ace14041d5485005725ad40132ca48610b2444d40b43eb408520b2140237509502830cad41d005bab610429059051c9e3cc540,L 0x1b603754012ba34045e78614411241b501154cd001154f4505f8e21004b78145094012a918413f1c41061826655005e60f140]))),L 0x34ef6a14012f53d960171e84e184db67c0500ddd70142464138504f1804018140105031b21448c8270501eb8c814123209c5012d3896180])) (S 6 0 (L 0x197446460c588a0018039a9fb500d18d1f18436d9f0503775c1021e5dc7c603c601014210105c1686143129b72060593e8014032e88c8600f2ee3e180) (L 0x236f2d14010ab7a8606c45001413906b4008940314123740f06086db3e1406eeb8406376fd14278c02050600046e81e0618c9f4014011b796860046edfa180)))])) (L 0x327d0050b09bb5142b114005021388d00b02c0050464b6dc1821b6cf8501bbae103225b14501599431418000c96db8182327d005034d3f5140)]])) (by decide +kernel)

private theorem uDJLFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+3014490:=by
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+3014490):=by clear * - zB;lia
 exact runL s dv info lev (R [(0,3014491),(1,2556800),(2,1443200),(3,6392000),(4,-4006424),(5,138272),(7,413600),(8,56791),(9,224671),(10,-989188),(16,1450624)]) (V (by simp only [termsVal,evalAt];linarith only [bad])) (S 3 (-1) (D' 5 [S 12 (-1) (S 1 1 (L 0x802450401006000) (S 6 0 bc66 (D' 1 [S 11 0 (L 0x1008404100c800) (S 18 0 bc117 (S 19 0 (L 0x108c4031000800) (S 1 2 (L 0x64fa0420588a014158caa410db67d00ddd730841e35944f18044044014e07040883c6b140e5cb6400587a61401e30085087e436940) (S 17 0 bc155 (S 15 0 (L 0x115af814025e1d706086ceb2a183f37b805048852ce18425b5d5502620f500234d6b86084bc3ae181a6082c50ec011c639650ecb51c1453f231106012f0eb8180) (S 19 1 bc170 (SLin [(1,2),(3,5),(4,-2)] (-1) (S 7 1 (S 3 (-3) (D' 4 [D' 6 [L 0x400c400,L 0x806450408001c00,L 0x102c400,L 0x106c400,L 0x10021000400,L 0x806450401001c00,L 0x193e810621c20400587a61403e820658ca50436d9f403775cc5f180440c4014e0704432895d00],L 0x40116018080b3a0518c05f2a180244bbd861b447b8d4034dc3b510df0d641801c836450cf4411f39a4244059d01843a6b36860053f4f8180]) (S 1 4 (S 11 1 bc120 (L 0x68c3ec181d187d8506dc148147281e8806045114ef184636b0350064856d4213a4bc46106d6e1d1811d105e7302943285a91c603589e10416e0a40604d187d81833db8c00600dadc3a180)) (L 0x201c4015000800))) (S 17 1 (S 3 (-3) bc182 (L 0xca1fa05166bc601413516b05105ffd6540610e1409943f414269a81c50dc0115811650d592bc140ffe5f8514650fd01822c2d60507f29e2140)) (D' 4 [L 0x150df614311fc0806044791e01842c9113502d0fad05c4383450f4018a7ca40ce328e14098cdf8521482c8140a86fb0500ca1fa140,L 0x2a3281061b0f035014e75f541eaee041044906d40455334112de0514450190aa3d543da02c410540601401519405005f6ca140]))) (L 0x193e810621c204005246d0014d9655045816014436d9f403775cc5f180440c40614d57d51c4e070140)))))))),D' 3 [bc0,D' 2 [bc3,L 0xb7052051e3f33a1401f21b986198dac0d4019215b512e3bd2940fcc92a50c74404dc29c8610f4be81412bfa1a5027e9f8140,L 0xfc7100520dd59001813f95d776122483614022a998510e7a63940221d71260ca040187dfd861151940141a92901500b601f540,L 0xe33280520c7368018024961400c631801847b6a5c5007cc8f144df0b35500501556d83241152fd201419463f45006389ad40],L 0x520b2051d92da1001197518618b2444d40b43eb41710e0d143d000afc9721801afc1a505414c1011b6da05051e478140]]))) (L 0x40e1004800),L 0x8ad7c0518b9ab0140159075860237bea1407cfcd7502b3bc1044b6baa5004c41e94414c10586105840162004c604766a84180]) (D' 1 [L 0x193e8051a1c20101588a0050235475005816005136d9f1003775c404641421423c6010511000d57cbc506b77de140,D' 5 [S 13 0 (L 0x40f1004800) (D' 10 [L 0x4102000400,L 0x4071004407100c800,L 0xc02a004010045040,L 0x3009f0020001005400,bc209,bc124,D' 9 [L 0x4102004400,L 0x40710044071010800,L 0xc02a004010085040,bc192,bc208,bc112,L 0x8814f54216228050458160143b20a2400db67d00ddd7310b888d00c35e140c4003d676350c590511401dd1bd50193e8100,L 0x8b3cc54216228050458160143cb48a400db67d00ddd7311b4f9d008441d40c4003c9d6f50c65a451401e9bb150064fa100,L 0x6baea54216228050458160143664ea400db67d00ddd7312e3e7d003886540c4004614df50f32751001b73e150064fa100,L 0x1aeba9508588a014117996850d993a90036d9f403775cc3193e840348e1d001f47d40c4004614df50f3275100152441500c9f4100,L 0x1aeba9508588a014117996850d993a90036d9f403775cc3193e840348e1d001f47d40c4004614df50f3275100184c11500c9f4100,L 0x22cf31508588a014117996850ff71690036d9f403775cc3193e8400860bd00cffd540c4003b098750c7ee2d140202f99500c9f4100,L 0x22cf31508588a014117996850ff71690036d9f403775cc3193e8400860bd00cffd540c4003b098750c7ee2d140235769500c9f4100],S 3 0 (D' 3 [bc88,D' 7 [bc87,bc28,bc68,bc61,bc54,bc33,D' 9 [bc86,bc172,L 0xd02a004410045040,L 0x3409f0020041005400,bc207,bc111,L 0x2409bd9426eac80505b86e014331dee450044906d40455334152de051435003668ac94363bdc850971119007b25765007e388140,L 0x1c26359426eac80505b86e014331dee450044906d40455334152de0514350016da8c94363bdc850b69f39005b9756501f8e2100,L 0x32f3681422ae2d80604aaaaa01833a0e98501a91905401add09511fef99001cbec9660c7c44741d3050a30a6f940dc4c68500c3a46140,L 0xcbcda0508ab8b601812db939860ce83a61406a46415006b74254330e918500e393f94019b037e60c7c44741d3050a30a6f94018a8085018748c140,L 0xcbcda0508ab8b601812db939860ce83a61406a46415006b74254330e918500e393f94019b037e60c7c44741d3050a30a6f9407a7a385018748c140,L 0x9b324e509bab2014175ff0850d2c75914011241b501154cd037e3884052de0514350039907c943963ac85090c179008e1456503f1c4100,L 0x9b324e509bab2014175ff0850d2c75914011241b501154cd037e3884052de0514350039907c943963ac85090c179009ddb66503f1c4100],SLin [(1,2),(3,5),(4,-2)] 0 bc63 (S 1 2 bc62 (S 6 1 bc64 (D' 0 [L 0x655c114116228050b87f0c436d9f403775cc215238450bc6011031000f940e94464fa040d720b9012a4708503b3ff100,L 0x6cca785146a3082181afb1d8060abb2ea01841b361e1601b836a544a91486501b4f55d9837f114ad2d7a181248b4de611159196180,L 0xbd0d80522626321401e61d6500f7bde01849a44f35009bfb2d447f5b3250089f7609832d1157bc68141b85292510d2ddee180])))],S 11 0 bc34 (S 17 (-1) (D' 7 [bc85,bc46,bc45,bc43,bc35,bc12,bc76,S 4 2 bc36 (S 13 1 bc21 (L 0x43380404588a01423c6e040e2b4490036d9f403775cc5a2c43079d50101101593e810148fa840073aa014216fd640045689140))]) bc13)]) (S 7 1 (L 0xa09fbc507cdee0142f23c8051096d755409883d40447dfa142a6082c512c037aa2a406df5471402dfbfdc601c9a4f140) (SLin [(4,4),(5,-1),(6,1)] 8 (L 0x1d845d0116228050864cc5d4436d9f403775cc113d5d3504cb65d00f18044104031e7430593e810058d81050596cb900) (S 4 2 (L 0x7f46601821b200ae6113b65254013ee5150921f7494115b285c6105c432c94b4505e412c9404cea67e600608ab94090fba4500db8d8d180) (S 13 1 (L 0x4161000800) (D' 0 [L 0x4162000400,S 13 2 bc21 (S 12 0 (D' 3 [bc5,L 0xacb00850572c1e01825c3708061396c275403a0f45511ea6e9940378ad6660d0c4513a0c68605b329e1431f77ff86084dc25f980,L 0x219c00506c4500142fb54c401222211426deaa85006db3e1406eeb841194a131401397d450e005327d0051b6f554140911108500a076b540]) (S 17 (-5) (D' 7 [bc2,L 0x40710044071034800,L 0xc02c4078010c5040,L 0x3009f004407800d400,bc104,bc123,L 0x4252000400,D' 3 [bc7,L 0xc1ade0182302c080611dff2f5401e5465511eabde140195991460c8c457504625059f79f94376afb8509596011402b2c025029bf86140,L 0x135e30018217a9254612ffeb2140308708510d35038184381059a16b1413aa804504585ac018519dce0508a8e4d6180151c9ac60356a1ad40]]) (L 0x305a1c501370a71419af18050a689a0141172624c6085ffd6540610e1411728b5140d054840dc03afdc6404b0b581472e4c49860182d0e140))),L 0x129dac513c8f2014425b5d5502620f50429fe04501f028a143b00cacaab94129d30c5029ede71401b98d450fcdee0140]))))),S 3 0 (D' 3 [bc88,D' 7 [bc87,bc28,bc68,bc61,bc54,bc33,L 0x9b324e509bab2014175ff0850d2c75914011241b501154cd037e3884052de0514350039907c943963ac8503f1c41014305e402776d9940,SLin [(1,2),(3,5),(4,-2)] 0 bc63 (S 1 2 bc62 (S 6 1 bc64 (D' 0 [L 0x4c1d9141162280509027310436d9f403775cc211fbb450bc6011031000c6c3e944327d040e3bff901271f38503b3ff100,L 0x4f7841411a48f80608689a201844122cd50041dbd54511ec84c60c4c453bf470500d2db61405c4ba25088cf289403bf470501d536a140,L 0x510681415c44c05136d9f1003775c40d0bb0100bb8f7400c29c6543400cf0ce501c9f40407c73dd03441c040111218140])))],S 11 0 bc34 (S 17 (-1) (D' 7 [bc85,bc46,bc45,bc43,bc35,bc12,bc76,S 4 2 bc36 (S 13 1 bc21 (L 0x588a0142141d440d8a0190036d9f403775cc3193e840fc601101100620e0c3327d04004553d140595e540078c021425d72a4031403100))]) bc13)]) (S 19 (-1) (SLin [(4,4),(5,-1),(6,1)] 7 (L 0x96f40d41f37b805084bcbb8d8425b5d5502620f5011168677604f3c98d40a6082c512c0315a8a4048ad7c1403f317886055cbb5940) (SLin [(1,2),(3,5),(4,-2)] 0 (S 4 2 (L 0x20394021000800) (S 13 1 bc80 (D' 0 [L 0x4172000400,S 13 2 bc9 (S 12 0 (D' 3 [bc5,bc188,bc73]) (S 7 3 bc96 (S 17 (-5) (D' 7 [bc7,L 0x4071004407103c800,L 0xc02c408801105040,L 0x3009f0044088011400,bc44,bc122,bc75,S 19 (-3) (SLin [(4,4),(5,-1),(6,1)] 25 bc106 (D' 8 [bc95,L 0x40710044071048800,bc93,bc105,bc0,bc134,bc196,S 13 3 bc91 (D' 11 [bc20,S 13 4 (L 0x4231000800) (S 3 3 (D' 3 [bc5,L 0x81570350005000800,bc90]) (S 12 1 (L 0x4271000800) (SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1059000) (S 7 7 (L 0x868790142678050929fbf944a48dd400a66150386e7e400655cc94013f0da50cc0510dcfc5490e44f14129a268503b2c6100) (S 6 0 (L 0x588a014218245e510db67d00ddd730c87b7900222c64033d4f90310050ebf9169c42044dff314064fa04010f6f100) (L 0x876d1011622805084f9a894436d9f403775cc221ede40bc601103101486bd9128759c40445935940219b4401962c900)))))),L 0x468821414c0c790612f234a5402fa93150d664410133e28dc60cdc416e71d050442e13b981b3220400b322108144b7206192bf1de180])])) (SLin [(4,4),(5,-1),(6,1)] 26 bc92 (S 1 0 (L 0xfc57741811f8aee861913566f581468df806084e543f584aed6ad500b0c75542329c783604c072331843310f5db9c941a0ee70531f8aee818010a70be601eebbadd80) (D' 3 [bc94,L 0x100a1000400,D' 11 [bc160,L 0x1005180181200a30061932f65a1818bb9c8061c568feed805785d350898667e1811fa2920600fe941d1836510cbd5a694113eb51063200a300182193a4626014cec42180,L 0xdd5f361811babe6c6285597ef98010b87a24712ed10359802f5600660d242e41403387fda8710da885ac5ec20608b3c9181896eaf9b06008d1d57181eafd61b6012e472401c0]])))]) (S 6 0 bc102 (L 0x2a0cd71401395c50607cdee014249de2c504a84e3718225b5d5502620f502a85e5450a9820b143b00ee4a690a54271b860115af814015066b8600542f2a180))))),SLin [(1,1),(3,1),(4,-2),(5,1)] (-6) (D' 3 [bc193,L 0x510681415e65a05136d9f1003775c40d93e8100ea62b400b6e79543400488381012f6e540727d0106444860507fa52d00,L 0x7e20f3184b2444c500b43eb1434e0590500c4383418434106c0a9514148f3c45069059014280b2040d1fc080180907964502ce9fc540]) (L 0x2cb4a45111b30e143f442040292375002998540d2eee1002d480c510c032972e4065ddc100b905ec5107a210140426780500b9353140)]))) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 17 (-2) (D' 7 [bc109,L 0x40710044071028800,bc103,bc110,bc2,bc171,bc3,D' 0 [bc190,L 0x57dd79402b223045e65a14436d9f403775cc3193e8407c601103100620e0c3327d040327d0c212b7cc50d251f900,L 0x23b05d6184153647d6015728954367f6d850575926318363105a3a6214111c42f66044e195c180d0af0c505a1df01402b1ea1c60e23d5e0180]]) bc55) (L 0x21d689011622805085e65a14436d9f403775cc3193e84036f5e90015a8a40c405327d0400c281b14275a224023f76900)))) (D' 4 [D' 3 [bc86,L 0x2a7fae14154ff5c51b3ed1b941c73680509539679441eda97501f323d02714be2507f0c490078151250e4051c6650500717ba5180153fd70607e188100,L 0x29add2141535ba451b32ae49419af18050a470890417ff59501843850271fe1e5045a6f3940530c4e50dc051616b050069836b18014d6e90605f0c4100],L 0x29add2141535ba451b32ae49419af18050a470890417ff59501843850271fe1e5045a6f3940530c4e50dc051616b050069836b18014d6e90601f0c4100]))]),D' 7 [bc3,L 0x801101c4021000800,L 0x102300b801045040,L 0x408c027c018005400,bc201,bc137,L 0xa416405162df8714110826106004dd6bc1807513b5515648899401687d6504fe0a51421887068610684423c8f0060309657140,D' 10 [bc5,L 0x801101c4021004800,L 0x102300b801085040,L 0x408c027c018009400,bc200,bc136,L 0xa416405162df8714110826106004dd6bc1807513b5515648899401687d6504fe0a51421887068610684423c8f0060709657140,S 18 (-1) (D' 8 [bc7,L 0x801101c402100c800,L 0x102300b801105040,L 0x408c027c018011400,bc199,bc135,L 0x4242000400,S 3 0 bc150 (L 0x19350050550f1a140309298500676a55451491ba5014cc29011ef3805096a40614460121084014125ddc0508790c7140)]) (L 0x1e431c519c272a9418fee2050348e78140477725514db67c140ddd704047598100f218e407c601014410110544d9c98164fa00500f218e140),S 4 1 (L 0x23fb8900d239e4012e0310536d9f403775cc18309c40464fa100f180441040188383085e65a141327d040204cd900) (S 3 0 (L 0x8fee2140348e785005ba72d45db67c400ddd7101759830593e81003c6010511001220e040979968141c9f4040543007140) (D' 0 [L 0xb11401417eeb1415b6cf9001bbae40471b1c141327d040078c021442004441c1022f32d050593e81011e1c0c5007a9a100,L 0x588a01414b80c400e3c050436d9f403775cc14a19b40464fa100f1804410401883830850299d41327d0409441a100,L 0x135f8500510684012e031008309c410db67d00ddd730c64fa100f1804410401883830bda33101327d040b0e8dd00]))]]]])) (by decide +kernel)

private theorem uDJMFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-280376*(if (1:ℤ)≤ a then (1:ℤ) else 0)+0:=by
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-280376*(if (1:ℤ)≤ a then (1:ℤ) else 0)+0):=by clear * - zB;lia
 exact runM s dv info lev (R [(0,1),(1,2556800),(2,1443200),(3,6392000),(4,-4006424),(5,138272),(7,413600),(8,56791),(9,224671),(10,-989188),(16,1450624),(20,-280376)]) (V (by simp only [termsVal,evalAt];linarith only [bad])) (D' 3 [S 7 (-1) (S 17 (-1) (D' 0 [bc154,D' 1 [bc0,bc214,L 0x1482c814711fc080600944e614016d3dc8608b2444d40b43eb41310e0d144d000de776140a9e61c5086db681408593c850069486140,L 0x504df02ca04014104400]]) (D' 0 [L 0x193e810616228050123ea100160580508db67d00ddd7313c601104100111ce10012e16450727d0100433804030166100,L 0x41cd3c50ce572f142588a0050040ddf54058160050b6d9f1003775c410f180414440004473814063db34500a23af140839a7850443380140])) (D' 0 [L 0x21c20404588a01404e0704005816014236d9f403775cc4f180441040044738403c60110064fa0404587a6140,D' 1 [bc0,S 13 0 (L 0x4111004800) (D' 6 [L 0x4122000400,L 0x4051004409100c800,L 0x101b00c801085040,L 0x406c02fc008009400,bc213,bc130,L 0xb806a141141bb85016a43214117e26850844906d40455334112de05144500055906140172df45007e388142158e46504e2392140,S 7 1 (S 6 0 (L 0x40510044091014800) (L 0x14cbd014216228050d6103a14036d9f403775cc2104fb0507c601104100111ce1004315b450c5b5d100b081d050113eec1403eac10500827d8140)) (S 3 0 bc60 (S 6 0 bc65 (SLin [(1,2),(3,5),(4,-2)] 0 (S 4 2 (L 0x20454011000800) (S 13 1 bc9 (L 0x2fd40405099e0144ef4b8402923750029985407cc451022d480c510c00cd5a841042108141951a040267501029686040477a5c140))) (L 0x7e3f0404587a61403e8210db67d00ddd730a8004101f18044104004473840344a91033015c40993e8101140020501df14100)))),S 7 0 (L 0x19a3fc1426eac80506abb7c141fb5c0850044906d404553340dc47241404b7814511400156418500b7351143d12884007dae04180e23920500693908180) (S 3 0 bc60 (S 6 0 bc65 (SLin [(4,4),(5,-1),(6,1)] 8 (L 0x15188e504588a014536d9f403775cc11e5fc400413ec141f1804410400447384105b5d10264fa040113eec14027845e501b93f900) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 4 2 (L 0x406c02c5048141008040) (S 13 1 bc4 (D' 7 [bc57,S 13 2 bc56 (L 0xbbcb1011622805085075101262cc400db67d00ddd730878df101f1804410400447384112e03101327d0409bbb21042ad9c4013166100),L 0x4473840a79d5100e1a8304c95410236d9f403775cc11e37c40bc60110410152e03101327d0408870810010bb040ed661100]))) (L 0x70bf94506133c01451491ba5014cc29022aac6c5056a406144600066ad41407e89b450c5974954225ddc0504789c91403731b450227b67140)))))]),L 0x47f0201802b63385005693ba1822c9113502d0fad04c43834513400379dd8502c0d6f140520b205006db681402099c85005009e140,L 0x9568e01806fa95850094a5201825c8fc55005d96b544197886c6106c407382e850056e041180aa65e0500e3dd81402b14f85005009e140]]),S 6 0 (L 0x403101c4081000800) (D' 0 [D' 2 [bc0,S 3 (-1) (S 6 1 bc146 (S 2 0 (S 11 1 bc174 (S 6 2 (L 0x193e8105368cc404588a014117522c508db67d00ddd730c532b1018eae84058b47101100111ce104161e98501381c103c5a38400a656100) (L 0x193e810667ba30056eb194113e960508db67d00ddd73088708102c53b4404b114101100111ce10415b6de501381c103588a04010e10100))) (L 0x64fa0418adea900136ad6510db67d00ddd730887081012c45040314ed103100111ce1041366ee501381c101438404004fa58140))) (L 0x2c2d6051e6bc6014140427e5085ffd6540610e14096790094269a81c50dc001df28850acf2011404b1f225036a3861401a2c125027d2f6140)],D' 1 [bc0,D' 5 [bc3,bc2,L 0x1047002801045040,L 0x411c007c008005400,bc206,bc133,S 13 0 bc22 (S 10 0 (L 0x10ce0101c0598402873a1013c6e0408db67d00ddd7310b7e0c4100111ce101e474840d23ea10064fa0407ba83100) (S 3 0 (L 0x43380141124248501191ee141317430b6d9f1003775c410ababd14011751c50d000111ce051457e48d40193e805092a48f140) (SLin [(4,4),(5,-1),(6,1)] 8 (L 0x9214c404588a014212b0ec508db67d00ddd7313c601104100111ce101e47484013b73102d52530193e81024a923c5013b73100) (S 7 1 (L 0x11f63c504588a01426fb80408db67d00ddd7308f9c9102f180440c40044738414b22dd0017f9805084783d1407ce4840046a78140) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-2) (S 4 2 (L 0x40110144021000800) (S 13 1 bc8 (L 0x17db2c5044267801822802bc5053b7301402923745029985104b520305130003356a05076778103380fd1500c4b2b1441a8ed450a76e60140))) (L 0x1612f6504b114014250686409b6cf9001bbae409a5019016234a4006032f9432002239c10581c1d4134a03100c9f40400837cf140)))))),S 13 0 bc22 (S 10 0 (S 11 0 bc71 (L 0x433804070166100a1ce8404f1b810236d9f403775cc46d90a40a0fbe901100111ce101418f440d23ea100193e840841f7d140)) (S 3 0 (L 0x219c010162ac84009868e140589d30db6cf9001bbae410703d2140220c040c80088e70416c0b0100327d0408b2c41140) (S 17 (-1) (D' 4 [bc10,bc44,bc41,bc15,bc6,bc18,bc20,S 4 2 bc11 (S 13 1 bc4 (L 0x43380404588a01423c6e0405984310036d9f403775cc4f180441040044738405063d10348fa840064fa1053bbdc4033086100))]) (L 0xb4060407dcf8102162280506411d10236d9f403775cc4d2e2c4007a76103100111ce1053404340064fa102ef3844005a030140)))),S 4 1 (L 0x45d844004713f1411fb88408db67d00ddd730a20e0c1f180441040044738404f86110011070409381c100193e84014875100) (S 17 (-1) (D' 4 [bc3,bc104,L 0x1047005801045040,L 0x411c007c038005400,bc205,L 0x411c0005044301045040,L 0x41f2000400,L 0x13c30014097e004136d9f1003775c4093b4b1013c6010511000111ce0504850451409da584005b73614114ca3550193e810133524850066a49140]) (L 0x19a92450459df5141fed70401d38641411438545085246e9405330a4116a406144600066ad41415f31840c6fe8ad4097770404cd492140)),L 0x18bb4413170690145d384009f9f214174794409b6cf9001bbae40e3e0801e300851080088e704095df5902933194016271900,L 0x25288412fbb9e141d32380500c9c3e01819078ec50a76ca494027dca2510ad942e1842e1031330414157ce185023ff87142d921055023ff87140,S 13 0 bc22 (S 10 0 (S 11 0 bc71 (L 0x10ce0101c0598402873a1013c6e0408db67d00ddd73116f6d1028b78c40440044738408c9f410248fa8400c9f4101a2c430045bc6140)) (S 3 0 (L 0xa7e60406fcaa1004c9758504d651102db67c400ddd710364fa0400b84b1140e4d4c40d000111ce05145b0c5d40c9f4040969653140) (S 17 (-1) (D' 4 [bc10,bc44,bc41,bc15,bc6,bc18,bc20,S 4 2 bc11 (S 13 1 bc4 (L 0xe42f1011622805091a691017f4f4400db67d00ddd730e8b10c0f180441040044738408789210248fa8400c9f4105227f4403fa7a100))]) (L 0x30295101ea9ec408588a0141b6250408db67d00ddd730c64fa100a065c401446a103100111ce10530dc6400c9f4102121b545006052a140)))),S 13 0 bc22 (S 11 0 (S 3 0 bc139 (S 17 (-1) (D' 4 [bc10,bc44,bc41,bc15,bc6,bc18,bc20,S 4 2 bc11 (S 13 1 bc4 (D' 7 [bc57,S 13 2 bc56 (S 7 3 (L 0x299c810142678050af1621011bfe1850292375002998540eeff0c02d480c510c00cd5a840bffe1102dc1bd40045ddf14837fc3050040006140) (L 0x11833d8601e32a101219bfc508b2444d40b43eb41310e0d144d000de77614135b19c501260b10016d574504fcab85404982c425236b2140)),L 0xa74e04186a0e114010f488507abb810211241b501154cd01da02c4092de05144500055906142a8ca04085f6ca140a8ca041d0cd1d140]))]) (L 0x64fa04069d9b101ea9ec408588a014183a80408db67d00ddd73121c9d1006a59040c40044738414dcb0103bcbb440086306140))) (L 0x42ec101111218501441a10132550408db67d00ddd73110a99902aed9e4044004473840478df100327d04092e03100327d0404576cf140))],L 0x193e8107162280500673a9001fd012508db67d00ddd7310d0e1900bd47e40c4004473840c87081001e19c8500d0e1900,L 0x7e3881476eac80500431289406e1b8050844906d40455334105b62a940349f6a50d40015641850ea3281008518c8501e763900]])]) (by decide +kernel)

private theorem uDJNFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-3936928:=by
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))-3936928):=by clear * - zB;lia
 exact runN s dv info lev (R [(0,-3936927),(1,2556800),(2,1443200),(3,6392000),(4,-4006424),(5,138272),(7,413600),(8,56791),(9,224671),(10,-989188),(16,1450624)]) (V (by simp only [termsVal,evalAt];linarith only [bad])) (S 6 0 (L 0x401100c405100c800) (D' 0 [L 0x193e810137344410588a01404e0704004a48f14236d9f403775cc037344407c6011011001b9a210015724400587a6140,S 13 0 (L 0x40a1000800) (S 17 (-1) (D' 1 [L 0x40a2004400,bc7,L 0xc01040c801085040,L 0x3004102fc008009400,L 0x10384014008400,bc195,L 0x64fa014188bcfc5076dd49142588a00502072ad00581600504450a10180db67c400ddd71023c601050500322850806078f969140,D' 2 [bc149,L 0x1014400,bc169,L 0x3004102fc00800d400,bc116,bc194,S 3 1 bc1 (D' 3 [L 0x28a3d850219c01012c4500504c61f5002c0b00509b6cf9001bbae40878c02141201b27d010078887c5006ff32140,S 13 2 bc23 (L 0xf25810143380404588a014148fa8400581601413e17c400db67d00ddd730bc601101101993e810163b6c401f0be100),L 0x9f0f8418ad8610096b17400b02c01426db3e4006eeb9021e3008504801189f8410ab921004056c400a63ba140]),S 3 1 bc1 (D' 3 [L 0x35431850219c01012c4500504ace0d002c0b00509b6cf9001bbae40878c021412018c9f4100806c045007c926140,S 13 2 bc23 (L 0x3c960c043380404588a014148fa84005816014157564400db67d00ddd730bc601101101864fa1014a784402bab2100),L 0x219c0050b0b36103117c2850093db7540b02c005086db3e1406eeb8409e300814180190e10100181bbc5027e5f6140]),S 3 1 bc1 (L 0xa6ca614251d0d8501ae4a100e075140157d48142db67c400ddd7100220e0404f18041414001107010564fa0401b642b140),L 0x1723bc509dac2c140e1e504007cc115408421005085246e9405330a4096a40614160004bbb8140204ac450a637521404c6ea45004bbb8140,S 3 1 bc1 (L 0x7031a14010ce00504d5aa2140231f785039b12d0058160050b6d9f1003775c408f1804141400327d0105c9f4040164379140),S 3 1 bc1 (D' 3 [L 0xbbcde14086700404b114014124e89400b02c01426db3e4006eeb9021e300850480064fa041593e8100884f8c5008931a140,S 13 2 bc23 (L 0x23578404a7e610116228050523ea100179968505c25310036d9f403775cc1193e8403c6011011018c9f41013139c40384a6100),L 0x86700142922830c41b8614024d51b502c0b001421b6cf8501bbae10278c020506000870804161c201001abee45028297a140]),S 3 1 bc1 (D' 3 [L 0x10789614021760404b1140141baa1300b02c01426db3e4006eeb9021e300850480064fa041593e8100ae2d4c500ee2ba140,S 13 2 bc23 (S 17 (-4) (S 4 6 bc148 (S 13 3 bc84 (D' 4 [bc83,S 13 4 bc81 (L 0xd90030c588a01414b80c4005c44c1414736c400db67d00ddd730442ec100f180440440011070414c9f41069cfc30239b6100),L 0x17bc01041db0c450084215140a178505085ffd6540610e1405d47410069a81c505c0077310414585ac1445c214405f502f140]))) (L 0x188dcd1433cd29c5057c17914184cf005045d9c7d408d9870506ee1e41401491ba5014cc2901977704016a40614160184bbb81421770f2060311b9a140)),L 0x1d0ac1062b6184025ac5d002c0b00509b6cf9001bbae40878c021412000ab92100189f8410ab921004056c400a63ba140])]]) (L 0xab190450864fa014075ce1c506ef9c1142588a005026c24d0058160050786ad0140db67c400ddd71023c60105050031c35680600622bc2180))])) (by decide +kernel)

private theorem uDJOFlat76 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0≤319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+0:=by
 by_contra! zB
 have bad: 0≤-1-(319600*((8*a+20*ρ-8*τ))+1443200*(H)+138272*(y)-1449624*(τ)+1450624*((ucQ76 2 τ))+413600*(φ)+56791*(i)+224671*(m)-989188*((a%2))+0):=by clear * - zB;lia
 exact runO s dv info lev (R [(0,1),(1,2556800),(2,1443200),(3,6392000),(4,-4006424),(5,138272),(7,413600),(8,56791),(9,224671),(10,-989188),(16,1450624)]) (V (by simp only [termsVal,evalAt];linarith only [bad])) (S 7 (-1) (S 17 (-1) bc215 (S 6 0 (L 0x374c7c50c428ff141588a0050042f7b5409795f85136d9f1003775c40cfdffe1401e52145007837f14340007837f1406e98f8501fbffc140) (D' 2 [SLin [(1,1),(3,1),(4,-2),(5,1)] 1 (S 5 0 (D' 1 [D' 3 [L 0x1fb9085045e4dd143588a0050440a5104db67c400ddd7102141bb85076b861002eb1f850d00067a88401ba63e14028377051042f7b540,L 0x9777014684cf00504b8c5bd441491ba5014cc2902b4ba945096a40614360085a5d4a181e90750500e71ac140950634007e640540,L 0x3f1c40146375640060765f9d048920d85008aa66142363441960896f02818328109b1a20c980a76b4250105707518088ccf05053fbfbd40],L 0x39abd91446ef784005c56c218158e2d4510e91e3d40ebb474124c45c1406d86d450c44407b65c45007357b2183c2d1445011d7aad40]) (D' 0 [bc191,bc0])) (S 17 0 bc8 (S 12 (-1) (S 1 3 (L 0x1807cc1425e0310508588a0141160580510db67d00ddd73020eb3a144f180440c40059cf905084850c1c03e60504e6b14140) (S 11 1 bc72 (D' 1 [SLin [(1,1),(3,1),(4,-2),(5,1)] 3 (D' 3 [L 0x43d7f80614af8530180c21194060593d3d318424da6d46025431d1444b7b3f86015b1bae183ac111e4c2f7184c6bec850487c62b580,L 0x105e870186e5a5f006044b971a2dc4239151a6023f65a945354bf986059d34c0181a610f89e9e144ce9a60060043d1a1d8066dcc60600628476580,L 0x296a8a018624509a0070490841801c459fd8dc6005afd2f185dfde794606b15fbf1811a420d64e81b184158afdf870052917258081b0618600628476580]) (S 17 1 (L 0x4211000800) (S 1 6 (L 0x1753041428de764509bab201416e1b8051044906d40455334009ab621444b781450d4003dbdf05204edff141ba98205009109d140) (D' 0 [L 0x64fa040f13bd1021622805045816014436d9f403775cc5f180440c403121431533971024ce5c400587a6140,D' 3 [L 0x5f74540616329c94180c222ab060698003318433da04e60346d4f944784ae38601b00164183f212467ba621807930bdc60ca71323580,L 0x25ddc051a133c01419d036b5105246e9405330a4156a406143600f2edb10583bbb408421cd14024ecdc50212de500,L 0x4bbb805184267801811084200610a48dd140a6614416d480c143c00cb34675455682a408792a554020605b50212de500]]))),L 0x5eaa605144649fa18032dd98504b0328144336c515033fe650453041c5023d908143f0107e978142b844a45051e45e140]))) (L 0x9127605085c8f9018159fa8850068c7be1811fa7e806049d09ec1824ed9495004fb9454515b285c60c5c433bd16c5004467701801224ec06013a13d8180))),D' 0 [bc0,D' 3 [L 0x1fb9085045e4dd143588a0050440a5104db67c400ddd7102141bb85076b861002eb1f850d00067a88401ba63e14028377050842f7b540,L 0x6b49a05185e12a01802761345007e3c0d1843a478f503aed1d042b863c503544821431110c5016ea1805eb494500ae18f140,L 0xdce2e0518c1ade01807f2914500c0b02018477fcbd500795195448292b4500636d761832310c9aa62e1808fc6cc500ae18f140]],L 0x374c7c508fea7f142588a0050042f7b5404748005136d9f1003775c408433801413c60105110001e0dfc501ba63e140219c00501b96fd140]))) (D' 1 [D' 2 [S 1 0 (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 17 (-1) (D' 4 [L 0x504bc028401141048040,bc17,L 0x404bc02840110105000,L 0x404bc0284014005000,bc138,bc145,bc3,S 3 0 bc183 (D' 5 [bc53,bc67,bc48,bc69,bc166,bc121,bc2,S 7 1 (D' 0 [bc51,L 0x9af180506689a014417ff59501843850469a81c511c02c253c4017c6f8143112722c602958991407935045025a761140]) (SLin [(1,2),(3,5),(4,-2)] 1 (S 17 (-2) (S 4 2 bc153 (S 13 1 bc9 (D' 6 [bc79,L 0x43380404588a0142160580510db67d00ddd7313affd100581030c40248fa84004a25514464fa0416873a100,L 0x4e12a850591e460184fa4257500fd093d446728040111d9a9183491048d3a414013e49b4614c065c14019c9b306118070f6180]))) bc216) (L 0x5db7f850043d221416e1b8051044906d4045533410a261914022dfb050d4032eecc4512a3281001501805017db28140)),D' 0 [bc52,SLin [(4,4),(5,-1),(6,1)] 6 (L 0x26bc60141cf54655105ffd6540610e14065f6ae541352de5501a6a071447009756710421ff660600585ac14026690550151146940) (SLin [(1,2),(3,5),(4,-2)] 1 (S 7 0 bc131 (S 17 (-2) (S 4 2 bc152 (S 13 1 bc8 (D' 6 [bc78,S 13 2 bc77 (S 3 2 (L 0x200e100200d101005040) (D' 7 [L 0x220e0c01622805085e65a14436d9f403775cc1c5bd440464fa100f180441040213f78414c9f4109456b905005ad0e140,S 13 4 bc55 (L 0x1622805085e65a1437654300db67d00ddd730c64fa100f18044104012d6830122a9100f3b64410c9f410a49a14403b2a0c0),L 0x51476ca1c4317ea7960320b4054372e4a850194bb8140d397cbc60f9c417c2968500f7b799185e5c95050cf991b01831732ed86084fe48601c0])),L 0x4210805129237500299854136c351001f973850cc0121c20403214c100b94b44204bbb8141bb8205099e0140]))) bc50)) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 7 0 bc47 (L 0x21c20400587a61403e82045816014436d9f403775cc4e0214400457c103100f80851071381c050593e8100)) (L 0x2eace100a77484045e65a14436d9f403775cc3193e8403c601104100c45bd8144327d0400b605101123354500d813100)))]])]) bc4) (D' 0 [L 0x6eac80505b86e014411241b501154cd04339cec5005f6ca14350007e38814117db28500e7c53140a8ca040176dfe140,L 0x588a0050560580144db67c400ddd71042ba22350042f7b543400064fa014110bded50133401d40374c7c500bb6ff140])) (S 6 0 bc66 (S 5 0 (S 4 0 (D' 3 [L 0x1bab201412fa73a51044906d404553340843eaf94129829850087d5f14350007e388140d03ce40887d5f1416e98f8502d798900,S 11 0 (L 0x2c45005047f9d45446db3e4006eeb902146f28508a3794142aae48400800c9f40401bf4350228de50500b5e621412c3d340055724140) (S 12 (-1) (S 6 1 bc113 (L 0xb11401412d86c1511b6cf9001bbae409b3ee1021e300850c800c9f4040102f95002f1284085c1a81412c3d340b67dc100)) (L 0x3a1a900605131f02581128c2050a3ff0594024654651469a81c181d35038504a84010910406024577d54320b11a8604ea1c0d401a6a07060094610140)),L 0x588a0141e797e410db67d00ddd7300526a214178c0240bc601103100193e810038aa740bc60110016bcc45045572500]) (S 13 0 bc84 (D' 5 [bc83,bc2,L 0x1003002801045040,L 0x301510074028005400,L 0x10004004004400,L 0x400c0005041301045040,D' 3 [L 0x2c45005051231103451b0401b6cf9001bbae409b4261017eb7840059124143200327d0103da13040a28d81001e594c5020f1a500,L 0x588a00505c15a8544db67c400ddd71048158b400d12a1543400064fa0141b6c3540bf40850028de5050a0562d00,L 0x1784a806045d97601843a478f503aed1d04308142503405c094311101ad26814142bc5a508b3e539408d5aa850840ac5940],S 11 0 (S 3 0 bc27 (D' 6 [L 0x588a014736d9f403775cc2160580505e8601007768440c402619c304b02c01401a390050993e81015398f05005d4de140,L 0x162280509ebeb10436d9f403775cc2e55d4408729e4142d8f8c40040148fa840872aea14020384c50993e81001b1f18506873a100,L 0x6e1b8051044906d404553341368591003dd6b050d40012004450453f121423013c40b6377101366844501bab20140])) (S 3 0 (D' 3 [L 0x4078d1407df7040390c41011b3cc410db67d00ddd7314ad76101c622c40440864fa040063116140a5f64401451b500,bc40,bc24]) (D' 3 [L 0xd865b140343c885009135e141112e945136d9f1003775c415dff0c13be814505008193e80501df40a140a5f6440046e76d40,bc29,bc19])),S 11 0 (S 3 0 bc27 (SLin [(1,2),(3,5),(4,-2)] 1 (S 13 1 (L 0x81020194001001000) (D' 6 [bc58,S 13 2 bc4 (S 12 0 bc99 (S 17 (-5) (D' 4 [bc2,L 0x1030400,L 0x10030098010c5040,L 0x30151007409800d400,L 0x1000407400c400,L 0x400c00050483010c5040,bc75,S 7 4 (L 0x403101c8001000800) (SLin [(4,4),(5,-1),(6,1)] 27 bc143 (S 13 3 bc118 (L 0x7f46601861990585013b65254013ee515087e9fa01822efbaf06086524a518017105bd817142404bf10600c9f6b1182fc210400ca494a18871a340504cc82c140)))]) bc101)),L 0x6e1b8050eebba10011241b501154cd054b781450d400857604045bbb1141b9b6040043b0102b9b6040445a44141175dd0501bab20140])) (L 0x16228050a015810436d9f403775cc2e002040867b1b142ad4684004041f2810503c2f4102327d040056a34140ca904400415ff140))) (S 3 0 (D' 3 [L 0x1346045036f4610086568404507510436d9f403775cc238fc313c6011011010e672103327d040078c021408548040148ab100,bc40,bc24]) (D' 3 [L 0x29290c500e781214088738404f15f104a48dd400a6615028ff74410b520314130106dd96143977704016a40614010a90050354b9100,bc29,bc19]))]))) (S 17 0 (D' 0 [bc151,bc3]) (S 1 1 (L 0xb0b5814175f7b05024d80c1429af180506689a014417ff595018438500689858511a6a071437008681e71431444a206018525c140) (S 11 0 bc72 (D' 0 [SLin [(1,1),(3,1),(4,-2),(5,1)] 2 (L 0x40214107001201005040) (S 12 (-1) (SLin [(1,2),(3,5),(4,-2)] 0 (L 0x1025000) (L 0x1d0d480604739ce018447fe0b50048ca8d4513cf85460c54408488205025fa41002100445186dcc3e180fd2f0407b1fd0140)) (L 0x84d7014214c05806045294a0181614970508cdb14540cff9941789a0f143f0017aa98141410b1c51842bbd218040dba05030a4b8140)),bc2])))))),S 13 0 (L 0x40f1000800) (D' 5 [L 0x40f2000400,L 0x403101c4011028800,L 0x102300a801045040,bc181,bc210,bc128,D' 0 [L 0x40f2004400,D' 3 [L 0x588a014161e1040cd2e710036d9f403775cc4518804027fe1103100193e81013684c401a5ce100120390504fe77100,L 0x1784a80600b6c351401e60154610e91e3d40ebb4741094da7140db61a850c44406b49a05076d86a1424bc5b450094da7140,L 0x306b78060215e2d140302c080611dff2f5401e5465511be8f51401a0a4b860c8c40dce2e050468292e1827038ac50094da7140]],S 17 (-2) (D' 4 [bc59,bc17,L 0x102300a8010c5040,bc180,bc98,bc127,L 0x41c2000400,S 4 2 bc164 (S 13 1 bc82 (D' 6 [L 0x4142000400,D' 0 [bc0,D' 3 [S 13 2 (L 0x4161008800) (L 0x382c8100162280508f1b8103a6dc300db67d00ddd73139d50100a2c430c40464fa04125d8310148fa8400536e100),L 0x700ea8060043549d180870d074610456bd3d80463107511f6c3f140448e84860d44401ff31a06236d86a140ce2cd4501f6c3f140,L 0x3c0bf034a04014110400]],L 0x7ad571409a26805105ffd6540610e1415a6a0714370029e3110032a3040886d2714038dc9850071b9314088bd84066bc60140]))]) (D' 0 [bc59,S 6 0 (L 0x12f8c21434267805019df9d00a4d12d50d5569e140a48dd400a66150362c0ad500b52031443004daedd01aab4f05004bbb814097c61050716056940) (D' 3 [S 17 (-1) (S 1 1 (L 0xb56cb143162280514f231214036d9f403775cc2cd91c40bc601103100de462414064fa04016ad96140353b6450066c8e14024b194048ab33140) (D' 4 [L 0x40f201c400,bc2,L 0x104e0047c0005040,L 0x30151002007d001400,bc100,bc115,L 0x4202004400,S 11 0 (L 0x100840b1004800) (L 0x125c10500471b614045ba8404c3ae10436d9f403775cc7f180440440464fa040d2f6c900731904008f77100398c840078c02140)])) (L 0x1482c814168836450c47f020185aefe8400b2444d40b43eb4091801d14122577c5028782e143d00c577f4142cda4c4023003a1403611c35005d4742180),L 0x1784a80600b6c351401e60154610e91e3d40ebb4741094da7140db61a850c44406b49a05076d86a1434bc5b450494da7140,L 0x306b78060215e2d140302c080611dff2f5401e5465511be8f51401a0a4b860c8c40dce2e050468292e1837038ac50494da7140])]),S 7 0 (D' 0 [bc59,D' 3 [L 0x16228050485f6314330aea8500db67d00ddd730c5880914063b444023730103100d857541402c404850148c3c14095bec400aa81900,L 0x1784a80600b6c351401e60154610e91e3d40ebb4741094da7140db61a850c44406b49a05076d86a1434bc5b450094da7140,L 0x306b78060215e2d140302c080611dff2f5401e5465511be8f51401a0a4b860c8c40dce2e050468292e1837038ac50094da7140]]) (S 17 (-2) (D' 4 [bc89,bc16,L 0x102300a801105040,bc179,bc97,bc126,L 0x41d2000400,S 4 2 bc161 (S 13 1 bc81 (D' 6 [L 0x4152000400,S 13 2 bc80 (S 3 2 (D' 0 [bc5,D' 3 [S 12 0 (L 0x6deb111801d0d480608db84e14012ef0d060b8e16a14047fe0b50048ca8d432122085004f3e1518415105046310242441051871c2d41826e2d14500977868180) (S 17 (-5) (L 0x546b3c501099e01427dec041292375002998540d2eee1002d480c510c015ff9840a5ddc10225e3e4511c6521141fbb5e4052f1f2140) (L 0x908cd1422c450050b08031034d0c00501b6cf9001bbae40cc9f41003a9384006a1b4143201193e81069a18005005afca1418c4b14052119a140)),bc165,L 0x280050087841f004400]]) (D' 0 [bc5,D' 7 [L 0x588a0141c2323005e65a14436d9f403775cc1f082c40464fa100f18044104012d68308c9f41074ba8e850464cca140,S 13 4 bc8 (D' 3 [L 0xb51d4400588a01429586840d403e10036d9f403775cc3193e8403c601104100449f3102327d0427dc080a01f0400e410100,L 0x13da5146024cbdb14057a4505007eb08818447fe0b50048ca8d44ec4e04004b8cdd183151161220814859709c507b138100,L 0x3c0bf038a04014120400]),L 0x72d0a1409d21ae5105ffd6540610e140cbecb900cfac840172b551437004fb799025f65c4008102a146181dcc5066bc60140]])),D' 0 [bc5,L 0x341404005e65a14351068400db67d00ddd730c64fa100126044037c8010310045db3102327d04128834100162280500f70b100]]))]) (D' 0 [bc89,S 6 0 (L 0x17b47a1434267805019df9d00a4d12d50d5569e140a48dd400a66150362c0ad500b52031443004daedd01aab4f05044bbb8140bda3d050716056940) (D' 3 [S 1 1 (L 0xceab3143162280514f231214036d9f403775cc2cd91c40bc601103100de462414164fa04019d566140353b6450066c8e14024b194008ab33140) (S 11 0 (L 0x100840b1000800) (L 0x7e1d50502489aa1408cad84185ffd6540610e14084ac0c14469a81c505c0456db0400854801422ace10500877651407dc344034d40e140)),L 0x1784a80600d001d1401d31274610e91e3d40ebb474107b9bf140e1b14850c44427667a8509ad26814138d6d45047b9bf140,L 0x6eac805004fe031406e1b8051044906d40455334134f9b1003e39a850d4021eab885087e388141b86144051a89100])]))]),SLin [(4,4),(5,-1),(6,1)] 0 (D' 0 [L 0x162280501381c1001821a0510db67d00ddd730c8708100f180441040064fa04073ef9100438404014f66100,L 0x162280501381c10018c953510db67d00ddd730cb0f4d00f180441040064fa0407150c500587a64029eccc0]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 17 (-1) (D' 4 [L 0x444bd024402141048040,bc17,L 0x340bd02440210105000,L 0x340bd0244024005000,bc5,bc142,bc3,S 3 0 bc185 (D' 5 [bc53,bc67,bc48,bc69,bc7,bc167,bc2,S 7 1 (D' 0 [bc51,L 0x32e0b8503e1b210015feb40108420144a48dd400a6615042d480c510c07cc58c8500f30c714029d43c500d9baf140]) (SLin [(1,2),(3,5),(4,-2)] 1 (S 17 (-2) (S 4 2 bc163 (S 13 1 bc9 (D' 6 [bc79,D' 0 [bc0,D' 8 [L 0x105c5376014fd3e0184d11ee3500d370ed441335d8500e160c71833d10489c251461961e450059e5cf184298ae8509518e20182,S 13 2 (L 0x41b1018800) (L 0x123ea10016058050d0608036d9f403775cc4f180441040212e16451593e8105a18d04010ce010116228050e0c080),bc2]],L 0xc853040108420144a48dd400a661504747244009803a1433004870810052b044184bbb8142bb8205099e0140]))) bc216) (L 0x5db7f850043d221416e1b8051044906d4045533410a261914022dfb050d4022eecc4516a3281001501805017db28140)),D' 0 [bc52,SLin [(4,4),(5,-1),(6,1)] 6 (L 0xb114014017567400edc81d446db3e4006eeb9012d4327507d9c1d001e30085108079f95d450193e8100b2ec740061f9b940) (SLin [(1,2),(3,5),(4,-2)] 1 (S 7 0 bc119 (S 17 (-2) (S 4 2 bc162 (S 13 1 bc8 (D' 6 [bc78,S 13 2 bc77 (S 3 2 (L 0x404803a00e101005040) (D' 7 [L 0x588a0141c2323005e65a14436d9f403775cc1f082c40464fa100f18044104012d68318c9f41094ba8e850064cca140,S 13 4 bc55 (L 0x16228050522a910017996850d403e10036d9f403775cc3193e8403c6011041004b5a0c0f3b64414c9f410af70202807c100),L 0x72d0a1409d21ae5105ffd6540610e140cbecb900cfac840172b551437004fb799065f65c40c8102a145181dcc5026bc60140])),L 0xc853040108420144a48dd400a6615041a36045004c482143300487081001819e45244bbb8141bb8205099e0140]))) bc50)) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 7 0 bc47 (L 0x21c20400587a61403e82045816014436d9f403775cc4e0214400457c103100b80851081381c050593e8100)) (L 0x2eace100a77484045e65a14436d9f403775cc3193e8403c601104100845bd8145327d0400b605101123354500d813100)))]])]) bc4) (D' 0 [L 0x1099e0140c853040108420144a48dd400a6615042d480c510c0012eee050087081002b2bec509096f2140,L 0x16228014010bded50160580144db67c400ddd71043c6010511000193e805057637d141374c7c500bb6ff140]))],SLin [(4,4),(5,-1),(6,1)] 0 (D' 0 [L 0x16228050527f810436d9f403775cc1685dc4048708100f180441040064fa0401381c100438404014f66100,L 0x16228050551e4d0436d9f403775cc172d8f404b0f4d00f180441040064fa0401381c100587a64029eccc0]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 17 (-1) (D' 4 [L 0x5042102300b141048040,L 0x403101c401102c800,L 0x4042102300b10105000,L 0x4042102300b4005000,bc5,bc176,bc3,S 3 0 (D' 5 [bc159,bc16,bc177,bc186,bc7,bc175,bc74,S 11 0 bc32 (L 0x2fb50c1d4b2040235d8101f4f8310db67d00ddd731fc6011011000dd2b10054422412a9371002daf440078c02140),S 11 0 bc32 (L 0x883830288d4100bff30404507510436d9f403775cc3193e84007339102d4b20404401595e54104553d140327d04006a590140)]) (D' 5 [bc204,bc16,bc189,L 0x302d00e4000400,bc7,bc168,bc74,S 7 1 (D' 0 [bc202,L 0x1a964050046bb0141268b54511b6cf9001bbae41078c02144200457fad047d3bd8500a95d31401db80c500987c3140]) (SLin [(1,2),(3,5),(4,-2)] 1 (S 17 (-2) (S 4 2 bc158 (S 13 1 bc21 (D' 6 [bc58,D' 0 [bc0,S 13 2 (L 0x41a1004800) (L 0x588a01423c6e040e9b70c036d9f403775cc4e75404028b10c3100523ea10564fa04165d8310043380400536e100)],L 0xfbb3040043d221403680b400713c314411241b501154cd044b781451140114731d516a32810015018051137f32140]))) (D' 0 [L 0x20394021004800,bc197])) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 4 2 (L 0x140b30444005002000) (D' 0 [bc0,S 13 1 (L 0x4181004800) (L 0x31cda0142af319450cf5e121401eda97501f323d0587d82450e4015bffb4149954d14012776c5024394c142135814501ebc24140)])) (D' 0 [bc187,L 0x1622805085816014436d9f403775cc47b468401d8e710310187b2f114164fa0402f3d31007b0804016518100]))),D' 0 [bc203,SLin [(4,4),(5,-1),(6,1)] 6 (L 0xb1140141359c6b511b6cf9001bbae404cc630d41f670740078c0214420045d59d049f95d450193e8100b2ec740061f9b940) (SLin [(1,2),(3,5),(4,-2)] 1 (S 7 0 bc132 (S 17 (-2) (S 4 2 bc157 (S 13 1 bc4 (D' 6 [bc57,S 13 2 bc56 (S 3 2 (S 12 0 (L 0xee621009af18050b379610064faf05092f5ce14017ff5950184385014118c406c2d610069a81c511c012614e0514585ac14897ae7050727d78140) (S 17 (-5) (L 0xd2984400588a014117fe64027ee0c436d9f403775cc3193e8403c60110410056f9b103ca14c404c9f410925dc2c504650a6140) bc125)) (D' 7 [L 0x220e0c0162280507be68c0179968510db67d00ddd7307b6b1101193e8403c601104101cc9f41094ba8e850064cca140,S 13 4 (L 0x41f1000800) (L 0x8838300588a0141ddd93020c27103500f8400db67d00ddd730c64fa100f18044104013da33414c9f410af70202807c100),L 0x4a915001468b40905cad0436d9f403775cc12d557407c76cc0f18044104014b80c414c9f41011441a420536fd540])),L 0x4a915001468b40905cad0436d9f403775cc12d557407c76cc0f18044104014b80c414c9f41011441a414536fd540]))) bc198)) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-3) (S 7 0 bc173 (S 17 (-2) (D' 6 [S 13 1 bc147 bc4,S 13 2 bc8 (L 0x8838300588a01421748a050ccef310036d9f403775cc3193e8407c601103100450c8c5327d04084a3da1431d49c4019de6100),L 0x4a915034172b410db67d00ddd7304b555d01f1db303c60110410052e031006cd9310c9f4101d741310588a0140]) (L 0x4211004800))) (L 0x2eace100a77484045e65a14436d9f403775cc3193e8403c601104101916f60140327d0400511dd141c3f4300533eb140)))]])]) bc9) (D' 0 [L 0x1bab201403680b400713c314411241b501154cd044b78145114001f8e2050051cc7541a8ca040176dfe140,D' 2 [S 1 0 (L 0x162280141151e4c5136d9f1003775c410f1804144400064fa014010bded504dd31f1402edbfc5046a590140) (S 6 0 (L 0x403102440c1000800) (S 4 0 (L 0x6d0164019f71a941eaee041044906d40455334112de0514450007e38814017db28506a328102da02c4055b9f8940) (L 0x1bab2014611241b501154cd021bc3dc506401d1004277a050d4001f8e205005257a5414bf58c50174b321423787b8502bbfa100))),L 0x588a005046f0f7144db67c400ddd710473390400d4b20143400064fa0140f1489405622131405017cc500d4b20140,L 0x162280141151e4c5136d9f1003775c410f1804144400064fa014010bded504dd31f1402edbfc5006a590140]]))])) (by decide +kernel)

theorem uBYXFlat76 {j:ℕ} (lev:j=0):
 uAC676 ⟨319600,1443200,0,138272,-1449624,1450624,413600⟩ rateTwoJ0Flat76 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJKFlat76 s div info lev
  norm_num [rateTwoJ0Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJLFlat76 s div info lev
  norm_num [rateTwoJ0Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJMFlat76 s div info lev
  by_cases ap: (1:ℤ)≤ a <;> norm_num [rateTwoJ0Flat76,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJNFlat76 s div info lev
  norm_num [rateTwoJ0Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJOFlat76 s div info lev
  norm_num [rateTwoJ0Flat76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

theorem uBYXFlatEnvelope76 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤ W+n0+n1)
 (paid:(⟨6291243,3014490,3936928,989188,56791,280376,224671⟩:Rate).total
  ((⟨319600,1443200,0,138272,-1449624,1450624,413600⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 ⟨6291243,3014490,3936928,989188,56791,280376,224671⟩
   4006410 1000 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[Rate.total,Mix.eval] at paid
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]


end ProximityPrize.SubmissionBinaryLower.ufn.J60
