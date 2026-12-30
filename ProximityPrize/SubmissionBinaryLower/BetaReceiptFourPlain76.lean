import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.P8Pay74x1
import ProximityPrize.SubmissionBinaryLower.Beta9bOne69
set_option Elab.async false
set_option linter.all false

section LocalBCert
namespace BCertFP76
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
end BCertFP76
end LocalBCert

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000

def ulU4Exceptional76 : Rate:=⟨6231243,3014490,3936928,1003588,56791,383376,224671⟩
open BCertFP76 BCertFP76.BTree
private def bc0:=L 0x1000400
private def bc1:=L 0x4191000800
private def bc2:=L 0x10284192001000
private def bc3:=L 0x41a4040400
private def bc4:=L 0x41a4038400
private def bc5:=L 0x140580008043024c0a2011850431002c00
private def bc6:=L 0x10284162001000
private def bc7:=L 0x10284152001000
private def bc8:=L 0x100c400
private def bc9:=L 0x1004400
private def bc10:=L 0x4241000800
private def bc11:=L 0x41e1004800
private def bc12:=L 0x41d1000800
private def bc13:=L 0x41b1000800
private def bc14:=L 0x41a1000800
private def bc15:=L 0x4151000800
private def bc16:=L 0x4141000800

private theorem uDJPExceptional76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6231243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f24 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f25 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f26 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f27 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f112 : 0 ≤ τ := by exact s.ht
 have hq:τ%8=0∧ucQ76 4 τ=τ∨4≤τ∧ucQ76 4 τ=τ-4∨τ<4∧ucQ76 4 τ=0:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6231243) := by clear * - bad64;omega
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(ucQ76 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) ≤ a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,-16),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-13),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-20),(1,-5),(3,-20),(4,40)]]],[[R [(0,1),(4,-1)]],[R [(0,-13),(1,-7),(3,-20),(4,8)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]]]) ?_ (D' 1 [D' 4 [D' 3 [L 0x1010400,L 0x61bcc2681d04046a61714436d9f403775cc33cf1c402e04a1011001a1acc21a0736509180e100],L 0x1008400,D' 3 [bc8,L 0x61bcc26a61705136d9f1003775c40fcf1c1002e04a050500020368401a011a541820ba950446038140]],S 13 0 (L 0x40b1000800) (S 14 0 (L 0x102840b2001000) (S 12 0 (S 20 (-2) (D' 0 [L 0x404b30020002c11e0041810d604040102000,D' 2 [bc0,L 0x802c4012011d004c00d004020104400,L 0x380c10100b847701054435c100e0402c100c00,L 0x280c5000c8475013c0364100a04064100c00],L 0x5ab18149315ccb503e8230140c1abd850127618018496d7545009883d142b5630404a872ec1812c102f7461045ab1805011b09df580]) (S 2 2 (S 1 0 (L 0x201500030148061020404040020001000c00) (S 16 0 (L 0x202840810104061001000) (S 18 (-3) (S 4 4 (L 0x1411c40e1411b001281008040) (S 13 2 bc16 (S 14 1 (L 0x10284142001000) (D' 0 [L 0x41f4000400,D' 2 [bc0,L 0x110689f1866ba07e660458748851c24e7125661095208498096c82250488344f9815fa70ca6011b875b981ae114441a27c1c7b3ba5c0600b0baaf580,L 0x7020c00d031c031a113803a000400,L 0x1409f0314031e1128031e100400],L 0xb56304144a764d403bf240500d44ef14013f2450610a48dd140a6614412df0cc141c00152fe10816ac6050c4df71d580])))) (S 20 (-1) (L 0x100840110748002001000) (S 3 0 (D' 2 [L 0x4164020400,S 6 3 (S 16 1 (L 0x801200e40110022011c504010044040) bc10) (L 0x143c80c6049c2b441809c2b805005d7ffd455246e85005330a141137b39c60451b210016e3f98604604c51a5415009bd9ce180),L 0x549c525007acfc9427c0a66e60289a0554078fddb5613447b8d4034dc3b50d17c65d403602e9d604f4431527148621a2150d40,L 0x365bf90236e73a26016ed91d402ce11b4611723f15401765ad50d0003bd4015d763d6046c418f316e52869be8540]) (L 0x19fd09c1869ef3568605ae5f62180579e4b860195aced406b981486105246e81805330a0504cfe84e1825be1980605804a19fd09c0700499803d1c0)))))) (D' 4 [D' 2 [L 0x416401c400,L 0x80da1013a54e5500681d014019f804176d9f1003775c40cf50441424018ab6fc1412dc7f350bf858100,L 0x80da10143d5d8500f9390140f3c70400acf4a544db67c400ddd71043d411050500645f197510911c100,L 0x1828e101efc8885025a8f0140323e305012d33ed442923745029985104b7c330507006f3d755510911c100],D' 2 [bc0,L 0x1828e1024e15c0500ca99cd452923745029985103a364302dc7f3141c0184dece71811385688604770b500,L 0x80da1023e4e40503cf1c1002b3d295136d9f1003775c410f5044141401917c65d4143d5d8504911c100,L 0x1828e10296a3c0500c8f8c1404b4cfb510a48dd140a6614412df0cc141c01bcf5d5541efc888504911c100],L 0x4164014400]))) (S 18 (-3) (S 4 4 (L 0x40a1010406100c8002000800) (S 13 2 (L 0x4101000800) (S 14 1 (L 0x10284102001000) (D' 0 [L 0x41b4000400,S 13 4 (L 0x4131000800) (S 14 2 (L 0x10284132001000) (S 12 1 (D' 2 [bc8,L 0x6674d6180a1108404a2ad1e18229fe24500aecd6f18344906c50045533143c6e3c4501ad8631411412d99d3581805766b78601e9e90d40,L 0x7020c00d031c04e00e8021a100400,L 0x1409f031404a00c78421e100400]) (S 18 (-10) (S 3 4 (D' 2 [L 0x1014400,L 0x5a75fc51608906141a451b4176d9f1003775c40c9eb911401592cc505000587294532d3afe140128c5d06006a617140,L 0x30083019406c03060408000400,L 0x50594081e10e800f000400]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-21) (S 4 13 (L 0x40610344001000800) (S 14 3 (L 0x4241001000) (S 12 2 (D' 2 [L 0x1008400,L 0x2562b614060a38404619b12182495f44502ca92f1432923745029985103a782a450041023141c044958ad81801654978600f5c50d40,L 0xc008015406c03b00210100400,L 0xf018504e1410c400]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-26) (S 4 16 (L 0x407c0185052141008040) (S 13 8 (L 0x41e1000800) (D' 2 [bc9,L 0x80da304822419429177c40d0314d0036d9f403775cc019f8040bd41110210509d5f500818a6401180e100,L 0x14606ab180486e65a0701b3c68dd804a679ace7120acd379802109a4e60cc2fe09980217149e2704988931330774608eb614c980,L 0xf018505214108400]))) (L 0x46b9fc50441120c181bd325403530b814118cf0f06086db3e1406eeb840dc8e3314084954406012319e1e06010accb140))))) (L 0x18937714110448306053b8b500d4c2e05106db3e1406eeb84004d2a31427a822050a00e1fb4070601791c3140))) (S 1 0 (L 0xb6eaef1814fac960600b8ee57181208906060485b875401a985c0610db67c140ddd7040fd41101421012c4fac9601c15b75778600ad45a9180) (S 6 0 (L 0x408101040d1000800) (S 16 0 (L 0x4271000800) (L 0x6e4d1e1817d8efc508588db6181208906060466708540cceb84504bea11c18236d9f0503775c101dc9a3c50bd4110141101317d4238180fb1df8508dc9a3c180))))))),L 0xb56304144a764d403bf240500d44ef14013f2450610a48dd140a6614412df0cc141c00152fe10416ac6050c4df71d580])))) (L 0x61e0e61821959b70604c37b34180810fd8500480375402e8aa10605a8b9691825ffd64500610e11431acc7706087044d45cb48600c3c1cc180))))]) [R [(0,6231244),(1,2257060),(2,1742940),(3,5735520),(4,-3999990),(5,-32986),(8,56791),(9,224671),(10,-1003588),(17,2132230)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(0,-1),(2,-1)],R [(0,-12),(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 · intro _ hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl
   · rcases f17 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f19 with ⟨h0,h1⟩|⟨h0,h1⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   · rcases f20 with h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f21 with h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases hq with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
 · (refine ⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   · linarith only [bad]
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
   · linarith only [f18.1]
   · linarith only [f18.2]
   · linarith only [f24.1]
   · linarith only [f24.2]
   · linarith only [f25.1]
   · linarith only [f25.2]
   · linarith only [f26.1]
   · linarith only [f26.2]
   · linarith only [f27.1]
   · linarith only [f27.2]
   · linarith only [f112]

private theorem uDJQExceptional76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 have pay:=s.one rfl
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hit (h₀:τ=4) (h₁:a=3) (h₂:ρ=0) (h₃:H=4):1 ≤ m:=s.hit rfl h₀ h₁ h₂ h₃ lev.1 lev.2
 have hard (h₀:8 ≤ τ) (h₁:8*a+20*ρ-8*τ= -8) (h₂:t+((a+y+ρ-2*τ+t)/2)<0):
    (t+((a+y+ρ-2*τ+t)/2))%4=0:=
  (s.hard lev.2 h₀ (.inl ⟨rfl,h₁⟩)).odd lev.1 h₂
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f24 : 0 ≤ 1-a ∨ 0 ≤ -H ∨ 0 ≤ 3-τ ∨ 0 ≤ i-1 := by clear * - pay;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f30 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f32 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f34 : 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t ∧ 0 ≤ -(2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t) := by clear * - hrz;omega
 have f35 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ 7-τ ∨ 0 ≤ t+((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ t+((a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4) ∧ 0 ≤ 4*((t+(a+y+ρ-2*τ+t)/2)/4)-t-((a+y+ρ-2*τ+t)/2) := by clear * - hard d;omega
 have f36 : 0 ≤ τ-(5) ∨ 0 ≤ (3)-τ ∨ 0 ≤ a-(4) ∨ 0 ≤ (2)-a ∨ 0 ≤ ρ-(1) ∨ 0 ≤ (-1)-ρ ∨ 0 ≤ H-(5) ∨ 0 ≤ (3)-H ∨ 0 ≤ m-1 := by clear * - hit;omega
 have f112 : 0 ≤ τ := by exact s.ht
 have hq:τ%8=0∧ucQ76 4 τ=τ∨4≤τ∧ucQ76 4 τ=τ-4∨τ<4∧ucQ76 4 τ=0:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490) := by clear * - bad64;omega
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(ucQ76 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) ≤ a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,-12),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-11),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-15),(1,-5),(3,-20),(4,40)]]],[[R [(0,1),(4,-1)]],[R [(0,-11),(1,-7),(3,-20),(4,8)]]],[[R [(0,-1),(1,1)]],[R [(2,1)]],[R [(0,-3),(4,1)]],[R [(0,1),(8,-1)]]],[[R [(0,-7),(1,-8),(3,-20),(4,8)]],[R [(0,1),(1,1),(2,-1)],R [(0,1),(4,-1)]]],[[R [(0,-7),(1,-8),(3,-20),(4,8)]],[R [(0,-7),(4,1)]],[R [(6,-1),(19,-1)]],[R [(6,-1),(19,-1),(21,4)],R [(6,1),(19,1),(21,-4)]]],[[R [(0,5),(4,-1)]],[R [(0,-3),(4,1)]],[R [(0,4),(1,-1)]],[R [(0,-2),(1,1)]],[R [(0,1),(3,-1)]],[R [(0,1),(3,1)]],[R [(0,5),(2,-1)]],[R [(0,-3),(2,1)]],[R [(0,1),(9,-1)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]]]) ?_ (D' 1 [S 6 (-1) (L 0x403101c4011020800) (D' 5 [S 3 (-1) (S 12 (-1) (S 19 0 (L 0x10124604380260078004c002c1048040) (S 20 0 (L 0x10044232001000) (S 11 1 (L 0x234daa8624fc25ee98121e05d0611a91905401add095018392d94111a6d5460916686318227ee9506007c4035ee262609ada299438d36aa06013f74a8180) (D' 3 [L 0x101c400,S 2 (-1) (SLin [(1,1),(3,1),(4,-2),(5,1)] 2 (L 0x1a11dc0cd020804568104400d000b840) (S 18 1 bc10 (S 12 (-2) (S 16 1 (L 0x802101c400101480210488002001000) (SLin [(1,2),(3,5),(4,-2)] (-1) (L 0x812101c40810004034001000) (D' 8 [S 3 (-4) (S 12 (-3) (L 0x17d0645053f245140abb6240e923750029985414b7c33143300060a39085fe484147abbe94149caae50c55db1140) (S 11 4 (L 0x201080220404045005000) (L 0x45c561416a617050455db1142db67c400ddd71052681755045afe6d41400080da108106e2351dc2cb01432aed88500b5fcd940))) (L 0x29980c7117eec5053dd79144a48dd400a6615025330308b7c331433000756f90d14cc0400cdfd7941501c265094412900),L 0x1040400,S 3 (-4) (S 12 (-3) (L 0x4fc914502aed8903a48dd400a6615052df0cc50cc001828e401272ab9475fe484147abbe941619b1250855db1140) (S 11 4 (L 0x201080220404035005000) (L 0x1a985c1411576c450b6d9f1003775c4149a05d54116bf9b50500020368401c2cb0147106e2351e089061422aed88500b5fcd940))) (L 0x29980c94f75e45129237500299854094cc0c22df0cc50cc001d5be4014070994c14cc0400cdfd7941619b125054412900)]))) (L 0x3176e59451a6f54e604566f2b181e1f8e2508b2444d40b43eb4171c4dd143d003319aa140702ec251c8ec7494218bb72c60070fc71180)))) (L 0x208906518db67d00ddd73174658901236e240440080da300681cd9411983a4111b711002c7fe4006a617140)])))) (L 0x4121000800)) (L 0x28ab4794184f9cc51044906d404553341115d3914071c7040d4002844240329b9f941cd7ca402d2e86140),L 0x1004401]),D' 5 [S 13 0 (L 0x40e1004800) (S 14 0 (L 0x102840f2001000) (S 20 (-2) (S 4 5 (L 0x14132807161068061e104402501008040) (S 14 1 (L 0x41d1001000) (D' 0 [L 0x41d4000400,S 13 4 bc15 (S 14 2 bc7 (S 3 4 (D' 2 [bc8,S 12 1 (L 0x999b32180a91e2404aacf5f9834aa70cc60d1ff82d401232a351113462140fcc40c50c5442bfd8c41e666cc81818b9fe3502553866180) (S 16 0 (L 0x801200f401900920100504010044040) (D' 4 [L 0x2018101c80401410e000,S 4 12 (L 0x3972f851074e95941208906510ebc2614236d9f403775cc21cb97c50bd41110310305b7290075e130501cb97c1407d84840044468140) (S 13 6 bc12 (L 0x88e7a4048a46599861e44888600e91e3d40ebb4741113462140bf82fc50c444281168420e98a13180710787510f22444180)),L 0x1018400,SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1035000) (S 1 1 (L 0x82080014041000800) (S 11 0 (L 0x10084121000800) (S 11 1 (S 18 (-9) (S 13 6 (L 0x140b803540f1000c02a0004040) (L 0x807200880c50104024005000)) (L 0x1472488605033c9142e8683850441120c18418560d06086db3e143a39244509f23c114220ce440200cc4c27400c2b06818028e4910601bbae103419c840206792140)) (L 0x340e8100101b440504483142122ef8511b6cf9072cc0d40085b255412028d03a01418c0704086eeb90172f33050b64a940))))])),L 0xe03040497018544438108b0422e100c00,L 0xa031409501bc0428109904232100c00]) (S 20 (-5) (S 13 6 (L 0x80c1009004300440630288008002000) (S 14 3 bc2 (S 12 2 (D' 2 [L 0x101c400,L 0x58891218068b1240469bd539832a1dfcc60cb2444d40b43eb411134621408241ec50f4024254442d622448180543bf9860159bcad40,L 0xe03040402e108b0457018544b3810160415c100c00,L 0xa031400321099045501bc0b28103204164100c00]) (S 18 (-13) (S 20 (-7) (S 14 4 (L 0x50452011a807161068061e10440e501020040) (S 3 7 (D' 2 [L 0x102c400,L 0x29fb88500406d10141120c508ecc11046db3e4006eeb904136394502cf3d103204a9fb88140486bc450317db500,L 0x3008301d408c03c60428000400,L 0x5050f020504f2810c400]) (S 12 3 (L 0x4221000800) (SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1049000) (S 13 10 (L 0x80da304822419421a985c508c98a10136d9f403775cc4916dc4018e5a103104c608fb141cace44019314100) (S 14 5 (L 0x10284222001000) (L 0x97278400a110901a2ad1e50a13e7314411241b501154cd0414410c500e1412143504ce6e1f1414bf91450497278140))))))) (L 0x5cec32182fb302050c4df89a981165e342609aace4141294f47860896d755409883d40ae7619142a872ec50ec0290fc04314a7a3c1801f6604060173b0c8180)) (S 1 0 (L 0xbccc6c181533f1f0600bf307798126a2b726087e53b51844122cd50041dbd544122f50c6104c422d61ac52c533f1f01c15e66360600bcb5fc180) (S 6 0 (L 0x40910184101000800) (S 16 0 (L 0x42d1000800) (L 0x74af021817880a85085adbb698126a2b7260843fc3418131718b8609048b35401076f550ba5781142122f50c60c4c42258fb05318b8c5c180f10150508e95e04180)))))))) (L 0x15679a14683f3925078efca9428f5b505105ffd6540610e1408ab3cd1415464205005b36f1437008e2161081c85958600559e68180)))),L 0x4405214a3f4a6f504dd892018471217f5007262dd43880a44047e56311832110239749019140e2509101481407c3c21504fc97d5d80]))) (S 3 1 (S 1 0 (L 0x20181004804114102000) (S 11 0 (S 16 0 (L 0x202840910184061005000) (S 18 (-3) (L 0x40510024005001100c40418006000) (L 0x4012000410100840580044012004800))) (S 16 0 (L 0x2028409100840010084072001000) (D' 4 [L 0x100040a2004400,S 18 (-2) (D' 2 [L 0x1416450411013003281008040,S 3 0 (L 0x4065009400200010004040) (S 4 4 (L 0x2000411104100010008011000800) (S 13 2 bc13 (S 14 1 (L 0x102841b2001000) (L 0x20ef9c140284424068ab4794711241b501154cd05297d305048c509141501be015c14146284850509511012247c450c83be70180)))),L 0x1800c044c079016000200700118100400,L 0x50591411bc0328100400]) (S 11 1 (L 0x4012000410100840580044042000800) (S 12 0 (SLin [(1,2),(3,5),(4,-2)] 4 (S 3 0 (D' 2 [L 0x41a402c400,S 16 1 (L 0x801200f401900320128504010004040) (S 3 (-1) (L 0x40684045400c8011006800) (D' 8 [L 0x80da309a0741019177c410db67d00ddd7312ec4f50239f0740440719f80411cf839034603840c681cd942,S 20 0 (L 0x1008401108c8052011000) (L 0x401980d2044803300ec0220004040),bc3])),L 0x2211581488125c005000800,L 0x1185a118225400f000800]) (L 0x1008411100040d20008011001000)) (S 1 4 (L 0x80da304681cd940681d04046a61714436d9f403775cc593c207d1c210110307a3841411180e0503f609100) (S 6 2 (L 0x409101840e1000800) (S 16 1 (L 0x42b1000800) (S 1 7 (L 0x87d2e144117b36504681cd940681d0406678010436d9f403775cc210fa5c50bd41110310384603814243e970500462de140) (D' 2 [bc4,D' 8 [L 0xe17d9022d8cb0504fe91914417ff595018438504681240500c7e7103704b9f071001ea188506d8c9e942,S 11 3 (L 0x10084131010800) (L 0x80da309a0741019177c410db67d00ddd7317d16b101a9820441210e52c501180e1011a073650454c0c0),L 0x41a4044400],L 0x1b2dfc1421b739d107046a3ac6adc42e47e28602ecb5a144e4f1b950301b1e9d83d810849b48958b4abef0861057d856580,L 0x365bf814236e73a20704b3846d01c45c8fc506005d96b418432944cb6005ab8b7d5c31b02090207b818b7eb791c61057d856580])))))) (L 0x4141018800))),L 0x41a4014400,S 20 (-1) (S 13 2 (L 0x5042141308049c0030021410440518100a041501010040) (S 14 1 (L 0x10284182001000) (D' 0 [L 0x4234000400,D' 2 [bc0,L 0x5088414151568f06085b8cb1448920d8514542b9b180113dc3460ca0466a7e90460c8aa661433add8e8600410eb3580,L 0xe0304049701854452e110e0422c100c00,L 0xa031409501bc0532110a04264100c00],L 0x220290529c5c2ed416ec490060c416719580e242fe510440521413f2b18860d084011cba450448a07118739316e5022029014020b38ca605fc78b4580]))) (D' 7 [S 13 2 bc1 (S 14 1 bc2 (D' 0 [L 0x4244000400,D' 2 [bc0,L 0x5088414151568f06085b8cb1448920d8514542b9b180113dc3460ca0466a7e90460c8aa661443add8e8600410eb3580,L 0x5c9cb1425d89f14605731816d849db292514f3b3a5402837f4f60cb842724a1f51c9f728944c2b35c5015bffc540,L 0x239c3f94223f779a27047599b6d1c43ca2ec56149ba561580e7f25a760c46c823d15e1561fd4f2b5443da01ae600413ff4d80],D' 8 [D' 2 [L 0x101c400,L 0x20368c23c88f40645df10436d9f417d411104101c67e0102ddd7304ae505041cc077509180e100,L 0xa1109022fbc3b50635e9c14411241b5193245514350084c2e3147455334047896554472f0e3508b563100,L 0x1e331902693a5d50463bb59184336c5151b96cff143f008fb36f147cff994054c494d4417eccfd608b563100],L 0x1000402,L 0x4021000402]])),L 0x41a401c400,S 11 1 (L 0x100840d1000800) (S 12 0 (SLin [(1,2),(3,5),(4,-2)] 4 (S 6 2 bc5 (S 11 2 (S 16 1 (L 0x42b1004800) (S 20 0 (S 4 4 (L 0x14108505a14104409c014a040501008040) (D' 2 [bc0,S 13 2 (L 0x4211004800) (L 0xc1e7745047461d518421bba186050448301862067920601b6cf8143149b7646086c39bd18139218c504804a1bbae0500c1e774181724318510e8c3aa182825507501033c90180),L 0xc1c100900410100400,L 0x300900420100400])) (L 0x42ace94605d0aa3d18311357866027f4e4b9826fd704a61af234a5435b6bbc460ae80f3c182855fe54600dc42bb54e75051357861852fa93151842aff2a1c0e8551e860042ace941c0))) (D' 2 [L 0x41a4034400,S 3 (-1) (L 0x80da040447e3ce180e901285054416b14436d9f051899e85141ce8a2c504404addd70418674516180562005500508e99180) (S 16 1 (L 0x42b100c800) (D' 8 [L 0x101b440b40e8101122ef8511b6cf9051bb5f1508baa5d0120286eeb90133f00411754b9008c07040cd039b142,S 20 0 (L 0x3264f1022dbd9c5117f171025dee0404451ad144db67c40c4248c1443d411050500a3775c419ea0881401222235056dece1417c4538504c993c140) (L 0x8de02851b737771421138cc0618db67c14346f014513d41101411012b775c10482aff45047a822018058a56b5022ba50142f503a05048de028180),L 0x41a4048400])),L 0x10100404202040b401290002004400,L 0x80523000c06801290016000400]))) (S 6 2 (L 0x681cd940681d0404a64aa54436d9f413be93501e7133079a4c50110039e5cd09ddd7308734989411180e050077d26940) (S 11 2 (L 0x3dec9d011a0736501a074101b9e0f410db67d03efa4d4087b6eb542f8b6940040addd7310460381401df49a5007c5b4940) (S 6 3 (D' 8 [L 0xafb0f0504b757ea1845c8fc5513d37d10119d772c60c6c401b6f64056245bd471765ad511d94791421e9be8504afb0ac982,S 16 1 (L 0x42b1014800) (L 0x42c100c800),bc3]) (D' 2 [bc4,S 1 7 (L 0x42757c505a07361401a074051b6d9f103407214508f50441434028ddd71041c142450a0390a140a7bd7400631ca140) (L 0xe17d901b6327a500b632c1413fa4645105ffd6545d33f301a97a7543702984385081ea188501d6ec7540),L 0x3051c10230cd890604bcda44d845246e851465c0c540156162f60c604221873551c5330a14481cce850c9c2b4540,L 0x121ea8142124d1360707bd6cf01841eda97061443706658078f64a760e404215ca97061df323c144291567460dd481cd40]))))) (L 0x414101c800)),L 0x4ea6de46056b91b11832ae0cde602941ce998267b4c3261abb5ab54354c5a54610c33f631813310a80fd0d41ab8337860d867ec6180b5c8d88600b0c7554013a9b790702da53cc180,SLin [(1,2),(3,5),(4,-2)] 4 (L 0x1fa183146bf4ba05044217c14051152250442183944a48dd40cfd0c19422df0cc50cc0a299854007e860c18016030f3600acee4d40) (S 10 0 (L 0x365bf9012ce10a6602818bf1412ce11b4611723f154a1b10b9c4cc71765ad504990b89401cd545a600675dcb180) (S 11 1 (L 0x811200880580054061005000) (S 6 2 (L 0x409100c40210344002000800) (L 0xa1f2506b812040482241942121fdf510db67d038787d40bd411103102b775cc0a1f24400698eb140bb82f40b9a4c500)))),D' 2 [L 0x41a4020400,L 0x4a7e09414bbece5011a03c41867ed7fb5152f0101401ead99460c94421ad04551c80404d418aa3e00603d8054d40,L 0x898bca1801e3318509e8075a1817c7af8761336c51146334d48360587edb5413c10a0a3c8d41898bca060f0fdb694133fe6450a0ff7f540,L 0x109c1a5090c6a7198136da3dc611c485fd4616a544f6063c11d54121104d8875a9805a7edd51447823a9811c98b7508d7a16d40],D' 8 [D' 2 [L 0x41a4030400,L 0x80da101317403500681d0146db67c414f5044144400867e01073775c404ab6fc14136a8d550bf858100,L 0xc14710165c0c450175d5814147cab35105246e9465be19850d80216daa851d4cc290161fb6d510d9aa100,L 0xc14710177e4445012d47814133f3df5105246e9465be19850d802191f1851d4cc29016b9e49510488e100],D' 2 [bc0,L 0xe17d9022d8cb05185ffd65452250c0501238471437008543d9d47610e14064f880141b6327a5066488500,L 0xc1471025d75605005b6aa14043fb975105246e9465be19850d80a5330a405972a254165c0c4504d9aa100,L 0x203681022089060600e3ff954014ddaf6610db67c1451df9115035c2cbd431012b775c1015baaca50f40e6d00],L 0x41a4028400],SLin [(1,2),(3,5),(4,-2)] 4 (S 6 2 (L 0x140580008043024c0a2011850411002c00) (S 16 1 (L 0x4291000800) (S 11 1 (L 0x201040d100840210344024000800) (S 18 (-2) (S 4 4 (L 0x14157000c008504110346040281008040) (S 13 2 (L 0x41f1000800) (D' 2 [bc9,L 0xc1e7745047461d518421bba186050448301862067920601b6cf8143149b7646086c39bd18139218c504804a1bbae0500c1e7741833a30ea8601c90c614240cf24060209541d40,L 0x4042020414400080310104400,L 0x301500420104400]))) (S 20 0 (L 0x1008401109c8012001000) (D' 2 [bc4,D' 8 [L 0x2205a1021a0740504777fc144db67c40d9f8010137c04b50960315014028ddd7103cfc00406c0629021180e0505a0736142,S 3 (-1) (L 0x203684098b0c8146db67c4152436d001ddff05046b4115414028ddd710535a08a5086a6171411f60f8506d756c140) (L 0x10861f86068044194a0e460882241818636d9f050e10c53142f5044050c404addd7040915baf1411402090861f818049551d50c419dc140),L 0x41a4044400],L 0x80310100404202040b40121001400c400,L 0x80523000c06801210026008400])))))) (S 11 1 (L 0x811200880580054061001000) (S 12 0 (S 1 4 (L 0x80da304681cd940681d04046a61714436d9f41b9c4cc1e693140440addd7308460381401cd262507be93500) (S 6 2 (L 0x409101840f1000800) (S 16 1 (L 0x42c1000800) (S 1 7 (L 0x80e42944109d5f504681cd940681d04069ef5d0436d9f40c40721542f504440c40addd73084603814440721450042b68540) (D' 2 [L 0x41a403c400,L 0xe17d901b6327a500b632c1413fa4645105ffd6545d33f301a97a75437029843850875bb1d5007a862140,L 0x3051c10230cd890604bcda44d845246e851465c0c540156162f60c604221873551c5330a14281cce85189c2b4540,L 0x121ea8142124d1360707bd6cf01841eda97061443706658078f64a760e404215ca97061df323c1422915674619d481cd40]))))) (L 0x4141020800))),SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1029000) (S 2 3 (SLin [(1,2),(3,5),(4,-2)] 4 (S 6 2 bc5 (S 16 1 (L 0x42b1000800) (S 11 1 (L 0x201040d1008402103c4024000800) (S 18 (-2) (S 4 4 (L 0x5054c00300940c1011800a002000) (S 13 2 (L 0x4211000800) (D' 2 [bc9,L 0x3eab84507f5559144e4b998504822418186cc62a05127801d142b62b44504fb63f1411012b775c100faae10500db67c1441faaac8601f6c7e142198c5406010b854d40,L 0x4042020416400080310104400,L 0x301d00420104400]))) (S 20 0 (L 0x100840110a48012001000) (D' 2 [bc3,L 0x94195218638cb9fc605752cc1404b81dc06057533014812832a46089922a8183281288aa661418920d8509729a91449419520602a24efd40,L 0x80310100404202040b40129001400c400,L 0x80523000c06801290026008400])))))) (S 11 1 (L 0x811200880580054081001000) (S 12 0 (S 1 4 (L 0x80da304681cd940681d04046a61714b454b2406bee4901102b775cc136d9f4084603814015f724506e32b900) (S 6 2 (L 0x40910184111000800) (S 16 1 (L 0x42e1000800) (D' 2 [bc3,L 0xcaee61441a5f80504d039b140d03a040454ba108195dcc5087a82214320286eeb9016db3e40a206f104657730501a800500,L 0x1b2dfc1421b739d107046a3ac6adcae4f1b950301b1e9d83d8108524b75587bb2d68504b91f8a182422804861457d856580,L 0x365bf814236e73a20704b3846d01ca32944cb6005ab8b7d5c31b02091335901871765ad0605723f141826d89b9c61457d856580])))) (L 0x4141028800)))) (D' 8 [D' 2 [bc4,L 0x406d10115155350340e810c1ea088510802cfc031c6eeb9016db3e40455b7e1411ef919509fc2c100,L 0xa11090154cb4e501378741412eeca252d3245514350084c2e31474553340444906d415e8dce510b563100,L 0xa1108142a2ad1e0605a65d7658a95dd555010ccdfad8350108473fde58745533050444906c1811b626e761104481d40],D' 2 [bc0,L 0x2239e9026e9ed053322ef100f7c8c850c444244d81251faed1d013a478f5046b7be11811ba7a9660562e9900,L 0xa1109024de1d0504aa84b14411241b501154cd054c915450d402130b8c52d8b65114154cb4e504b563100,L 0xa1108142a2ad1e0605952f9e58411241b0601154cc14495dd555010ccdfad8350108473fde58b1fade4760d04481d40],L 0x41a4030400]))])])))) (S 12 0 bc15 (S 16 0 (L 0xc8d3d140705e1c5109d83c94013a13a5088224194139acf0510db67d00ddd730c7c525140f50444104049d83c8503234f4140254f6c50782f0e140) (L 0xe3ff840465e18144229cfe504822419426bc30410db67d00ddd73084f70b1415480303bef11031014e3ff8140494468504cbc30140)))))),S 16 0 (L 0x204880110184021001000) (S 12 0 (S 18 (-3) (S 4 4 (L 0x2007100700f8010604010102000) (D' 4 [L 0x40114150a0418002000,L 0x201040d1028400400c800,bc0,S 13 2 (L 0x4141004800) (S 14 1 bc7 (L 0x1029921431a19008600b9abf14138efca86065fc7254124c693460d7ff591432053245046b31dc1841c10cb215bb180814c9050126349a182184384505a19008180))])) (S 20 (-1) (L 0x100840110708012001000) (S 14 0 (L 0x4191015000) (D' 4 [L 0x1004800101441420008018000400,L 0x201040d10284004010800,L 0x41e4000400,D' 7 [L 0xf4b57d1865ec92ae6070cd89018117323e76145246e81831e96afa604e9253818021984a060d804380fb78660fd2d5f41815330a050223b448180,L 0x41e4004400,L 0x20368c11a0736501a07410046038414db67d0578b9d401f129d03100c6a617145ddd730049ee8d40,L 0x24c6934615b2398140382b90e6090448301806e9b57515b6cf8143126349a6087a82201832010c8b35b9983931a4d06006c8e601801bbae0501b2348140,L 0x88ed0946345a97509044831406b36d415b6cf903111da150450401ea07450c80324131750e23b421411bbae401b23e900,L 0x1828e101a4797050387cb614046fe43514a48dd145a479e85004d252143c00c4fc914185a66144005c6a2f180,L 0x60a39014e15a25004e15c140d20a8402b8a0104a48dd400a6615052df0cc50cc031b3544190ccd0140,L 0x201500030148071028c01400600010105000,L 0x820d3918631c6a966064880c04108ea0601c8116d491041a726064d80c01e9752060c804324ef10e60e0834e41811bbae0501b6cf8140]])))) (S 14 1 (L 0x161d6d14224cb50504b6f5a141619b1250585a41028cc9e050a923750029985408b0eb69412df0cc510c03238e3a502c3ada14011993c06024cb50140) (D' 0 [L 0x41c4000400,D' 6 [S 13 4 (L 0x4141004800) (S 14 2 bc7 (L 0xa990440da0741005cd5c4048224194736d9f403775cc11df83015320901f5044410403154bda50054c8214346038404681d0140)),bc0,L 0x76e671494ed7b050449344d98125e57d5147b6a5d407cc8f408b259a9417f3ea8502a4ef103900f0b1349436a1fb0500edcce140,S 13 4 (L 0x4141008800) (S 14 2 bc6 (S 21 (-2) (L 0x552d040d22f43143180490500664f0141a2ad1e5045894f14511241b501154cd021c624e50532455144500da25df940917a1850ea968102601240500aa5a0140) (L 0x12b78b14816f0ec0603392f29414d456e46068a28054582459a50083b7a94189a330501c1350941245ea186109843382506661656f161415bc3b0060095bc58180)))],L 0x20368c13e9c9401a07410046038402adbf10436d9f403775cc4f5044410403fe16040c5875b540])))]]) [R [(0,3014491),(1,2257060),(2,1742940),(3,5735520),(4,-3999990),(5,-32986),(8,56791),(9,224671),(10,-1003588),(17,2132230)],R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(0,-1),(2,-1)],R [(0,-8),(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(19,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(19,2)],R [(4,-1)]] ?_ (by decide +kernel)
 · intro _ hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · rcases f17 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f19 with ⟨h0,h1⟩|⟨h0,h1⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   · rcases f20 with h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f21 with h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f24 with h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f25 with h|⟨h0,h1⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   · rcases f35 with h|h|h|⟨h0,h1⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   · rcases f36 with h|h|h|h|h|h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases hq with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
 · (refine ⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   · linarith only [bad]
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
   · linarith only [f18.1]
   · linarith only [f18.2]
   · linarith only [f30.1]
   · linarith only [f30.2]
   · linarith only [f31.1]
   · linarith only [f31.2]
   · linarith only [f32.1]
   · linarith only [f32.2]
   · linarith only [f33.1]
   · linarith only [f33.2]
   · linarith only [f34.1]
   · linarith only [f34.2]
   · linarith only [f112]

private theorem uDJRDen76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-383376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hp:=s.umi
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f34 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f36 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f37 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f112 : 0 ≤ τ := by exact s.ht
 have hq:τ%8=0∧ucQ76 4 τ=τ∨4≤τ∧ucQ76 4 τ=τ-4∨τ<4∧ucQ76 4 τ=0:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-383376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(ucQ76 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) ≤ a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,4),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-3),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-5),(1,-5),(3,-20),(4,40)]]],[[R [(0,1),(4,-1)]],[R [(1,-7),(3,-20),(4,8)]]],[[R [(1,1)],R [(22,1)]],[R [(0,1),(1,-1)],R [(0,1),(22,-1)],R [(0,-1),(22,1)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]]]) ?_ (D' 4 [D' 1 [L 0x82241940460384006a61714436d9f403775cc3f77544084005d9904004021c14080da300681cd940,D' 2 [bc0,S 13 0 (L 0x40d1004800) (S 14 0 (L 0x102c40e2001000) (S 16 0 (L 0x202c40610044061011000) (S 3 1 (L 0x2005103e004201045040) (S 12 0 bc16 (SLin [(1,1),(3,1),(4,-2),(5,1)] (-6) (S 4 4 (L 0x40810144011000800) (S 13 2 bc15 (S 14 1 (L 0x102c4152001000) (L 0x33fe161431a0740505a7fe5141822418504439e3d45db67c400ddd710167fc2c504f775414240005d990140a5b8a850a6544c219ff0b0615a0740140)))) (L 0x180d13861448853a181104483061c6db3e1406eeb840701a271417bbaa050a0002ecc805026a77714251691408c0689c1801f8ba306057695f140)))))),L 0x68b1240869bd539801e5ac85006a55371842c9113502d0fad03c90f4450b4004c0c50502d79681415623425006a204140,L 0xd96fe408db9ce89805b9dd8500b3846d1845c8fc55005d96b5431a195dc6086c409df2305005852e8181923f4e5006a204140]],D' 1 [S 6 0 (L 0x40310204061008800) (D' 3 [bc9,S 16 0 bc11 (SLin [(1,1),(3,1),(4,-2),(5,1)] 2 (L 0x3e5f9a521866c49413099475129237500299854047cbf35422e65fc504c00118cb05089305d007eb942507a9715007cbf3450079991140) (D' 5 [S 18 1 (L 0x41f1010800) (L 0xc2441146ce7b10504566f2b1842c9113502d0fad04c90f445074004c0c505094ae509423513bc5046e74b141d87a3e50984882140),L 0x1018400,S 18 1 (L 0x41f100c800) (L 0xc2441148159bcac610b2444d40b43eb413243d1141d0013031414252b94250361e8f9413513bc5046e74b1411a6f54e60584882140)]))]),D' 2 [bc0,S 13 0 (L 0x40e1004800) (S 14 0 (L 0x102c40f2001000) (S 18 (-3) (S 3 1 (S 4 5 (L 0x802041180104040c002000) (L 0x101b44050448314117bcb415b6cf9001bbae40cf48e1001b1c70504800bb320413530b9037896b4500f4ffa140)) (S 13 2 (L 0x40c203040010108001001000) (S 14 1 (L 0x102c4132001000) (D' 0 [L 0x41f4000400,S 13 4 (L 0x4161000800) (S 14 2 (L 0x102c4162001000) (S 3 4 (L 0x1bc24a1412036840608906141188c14176d9f1003775c40c4c6c61402ac2385050001766405106a6171481bc24a060352131140) (S 16 0 (L 0x202c40810184001031000) (S 13 6 (L 0x102cfa145215ba850504483145f5258405b6cf9001bbae4048167d141fb090403cf861012002ecc8104535b14251b5bb1408167d05007a92c140) (S 14 3 (L 0x102c41a2001000) (L 0x35a0c903681d0405cd3cd0120890650898d8d0436d9f403775cc16b4194068eead0053ba94044005d990411180e10a1ad064504681d0140)))))),L 0x101b440593dcd00d03a040448bbe1446db3e4006eeb9031eeea8508800bb320404bc381028c070418b6fbe540])))) (S 12 0 (S 3 0 (L 0x60a384044c6a814017351a860258425052923745029985103131b1850299f36141c00118cb01444fc914510b74571180) (S 6 2 (L 0x801c5047401d0011004804128106000) (S 16 1 bc10 (L 0x4c8fe21812df70850f2c76714110448306048659d051b6cf8501bbae101991fc4509eeea81418000bb320144ee8c74096fb8414113a0060604991fc4180)))) (S 16 0 (L 0x202c40810184001019000) (S 20 (-1) (L 0x100840110788012001000) (L 0x7d5d7a1872fc454c6044e4b8e1801d3aa586044e4bca1814cb1a84609491ba14014cc28507eaebd1421732fe060460408c65805104a5e85439963508605f575e8180)))))),L 0x385f640b8efca94066c8040040b26718417ff595018438503143d44501601821417000a3cbc143cd1e0650060d42140,L 0x1828e409866c4940849404013f245144a48dd400a661503cd2e4400864c614130004632c1434cd75e50135da100]]]) [R [(0,1),(1,2257060),(2,1742940),(3,5735520),(4,-3999990),(5,-32986),(8,56791),(9,224671),(10,-1013588),(17,2132230),(22,-383376)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(2,-1)],R [(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(0,-1),(22,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 · intro _ hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
   · rcases f17 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f19 with ⟨h0,h1⟩|⟨h0,h1⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   · rcases f20 with h|h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f21 with h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f25 with ⟨h0,h1⟩|⟨h0,h1,h2⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),V (by simp only [termsVal,evalAt];linarith only [h2]),trivial⟩
   · rcases hq with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
 · (refine ⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   · linarith only [bad]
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
   · linarith only [f18.1]
   · linarith only [f18.2]
   · linarith only [f26]
   · linarith only [f34.1]
   · linarith only [f34.2]
   · linarith only [f35.1]
   · linarith only [f35.2]
   · linarith only [f36.1]
   · linarith only [f36.2]
   · linarith only [f37.1]
   · linarith only [f37.2]
   · linarith only [f112]

private theorem uDJSDen76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f23 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f24 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f25 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f26 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f112 : 0 ≤ τ := by exact s.ht
 have hq:τ%8=0∧ucQ76 4 τ=τ∨4≤τ∧ucQ76 4 τ=τ-4∨τ<4∧ucQ76 4 τ=0:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-3936928) := by clear * - bad64;omega
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(ucQ76 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) ≤ a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]]]) ?_ (S 6 0 (L 0x401100c4061010800) (D' 1 [L 0x6a8ac41082241940460384005203314236d9f403775cc16179040bddd510110030bc81006986a400681cd940,S 13 0 (L 0x40c1000800) (S 14 0 (L 0x102840c2001000) (S 16 0 (L 0x4181010800) (S 20 (-1) (S 3 2 (L 0x4009004401440d400e000101004040) (S 4 5 (L 0x1008405104840320010001000800) (S 14 1 (L 0x41c1001000) (D' 0 [L 0x41c4000400,S 13 4 bc16 (S 14 2 (L 0x10284142001000) (S 10 0 (L 0x2b2f6e50da0741001628d350458624541208906505180e100500a5408db67d00ddd7304565edd441015597b71461a0740503ddd5100) (S 18 (-9) (S 3 5 (L 0x400d005103500c80004040) (L 0xb68c894410e0dd5045d49ad41208906504e3ff9003c6cb408db67d00ddd73045b464542f77544044055b464452441122140)) (L 0x6a6170181369c645062dbc8140fa0ffc50443d9851811044830604811aed431b6cf8501bbae101d4c2e0509eeea81418014d4c2e018622dbc80605b4e32140)))),L 0x24470c180da3095a1a500460384006a61714236d9f403775cc4f7754404408119674046c827540])))) (L 0x8fcb591811e8a0fc60c63ee1a180378589c60517496718228ab478600eb086d4344906c50045533141213e7306084d54a4181141118fb8681803d141f86023f2d64180))))])) [R [(0,-3936927),(1,2257060),(2,1742940),(3,5735520),(4,-3999990),(5,-32986),(8,56791),(9,224671),(10,-1013588),(17,2132230)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(2,-1)],R [(0,16),(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(0,1),(1,-1)],R [(0,-1),(1,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 · intro _ hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl
   · rcases f17 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f19 with ⟨h0,h1⟩|⟨h0,h1⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h0]),V (by simp only [termsVal,evalAt];linarith only [h1]),trivial⟩
   · rcases hq with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
 · (refine ⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   · linarith only [bad]
   · linarith only [f4.1]
   · linarith only [f4.2]
   · linarith only [f5]
   · linarith only [f6.1]
   · linarith only [f6.2]
   · linarith only [f8]
   · linarith only [f9]
   · linarith only [f10]
   · linarith only [f11.1]
   · linarith only [f11.2]
   · linarith only [f13]
   · linarith only [f14]
   · linarith only [f15]
   · linarith only [f16]
   · linarith only [f18.1]
   · linarith only [f18.2]
   · linarith only [f21.1]
   · linarith only [f21.2]
   · linarith only [f23.1]
   · linarith only [f23.2]
   · linarith only [f24.1]
   · linarith only [f24.2]
   · linarith only [f25.1]
   · linarith only [f25.2]
   · linarith only [f26.1]
   · linarith only [f26.2]
   · linarith only [f112]

private theorem uDJTDen76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (ucQ76 4 τ) := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0 ≤ (ucQ76 4 τ)-τ+4 := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (ucQ76 4 τ)-τ := by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ H-a := by clear * - pos d;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f32 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f34 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f112 : 0 ≤ τ := by exact s.ht
 have hq:τ%8=0∧ucQ76 4 τ=τ∨4≤τ∧ucQ76 4 τ=τ-4∨τ<4∧ucQ76 4 τ=0:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs<;>omega
 have hext62 : 0 ≤ τ - 1 ∨ 0 ≤ ρ ∨ 0 ≤ a + 3 * ρ ∨ (0 ≤ y ∧ 0 ≤ -y ∧ 0 ≤ 7 * a - 3 * H + 20 * ρ) ∨ (0 ≤ y - 1 ∧ 0 ≤ 1 - y ∧ 0 ≤ 4 * a + 11 * ρ) := by
  by_cases hτ : τ = 0
  · by_cases hρ : ρ < 0
    · have pol := (s.ext62 rfl).2 hτ hρ; unfold ubQ.BetaExteriorPoleClass at pol; rcases pol with h|⟨h1,h2⟩|⟨h1,h2⟩
      · exact .inr (.inr (.inl (by omega)))
      · exact .inr (.inr (.inr (.inl ⟨by omega, by omega, by omega⟩)))
      · exact .inr (.inr (.inr (.inr ⟨by omega, by omega, by omega⟩)))
    · exact .inr (.inl (by omega))
  · exact .inl (by omega)
 by_contra! bad64
 have bad : 0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))+0) := by clear * - bad64;omega
 refine checkBTree_sound (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(ucQ76 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) ≤ a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)]],[R [(5,1)]]],[[R [(1,-7),(3,-20),(4,8),(5,-3)]],[R [(1,-4),(2,-4),(3,-20),(4,8)]]],[[R [(4,1)]],[R [(0,1),(1,-8),(3,-20),(4,8)]],[R [(1,1),(2,-1)]]],[[R [(1,-4),(2,-4),(3,-20),(4,8),(5,4)]],[R [(1,-7),(2,3),(3,-20),(4,24),(5,-3)]],[R [(1,-5),(3,-20),(4,40),(5,-5)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]],[[R [(0,1),(4,-1)]],[R [(3,-1)]],[R [(1,-1),(3,-3)]],[R [(5,-1)],R [(5,1)],R [(1,-7),(2,3),(3,-20)]],[R [(0,1),(5,-1)],R [(0,-1),(5,1)],R [(1,-4),(3,-11)]]]]) ?_ (S 5 0 (D' 2 [S 1 0 (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 18 (-1) (S 3 0 (L 0x40104151000c0180004040) (S 4 1 (L 0x101040b10308001000800) (S 14 0 (L 0x41d1001000) (S 3 1 (L 0x2004104e004201005040) (S 12 0 (L 0x4171000800) (S 20 (-2) (S 13 2 (L 0x808300c4024010c0110388018002000) (S 14 1 (L 0x10284172001000) (D' 0 [L 0x4224000400,S 13 4 bc14 (S 14 2 (L 0x102841a2001000) (S 18 (-10) (S 4 12 (L 0x14110444bd02440e281008040) (S 13 6 (L 0x41e1000800) (S 14 3 (L 0x102841e2001000) (S 3 6 (L 0x2004104e010201005040) (S 13 8 (L 0x2089065048d3d9001a985c50ab61010136d9f403775cc1151a040bddd510410020368d32b612850056c20140) (S 14 4 (L 0x10284212001000) (L 0x681c040882241941460364006a61714436d9f403775cc4f775441040080da3044021815128104681c0140))))))) (L 0x2088f7141e3bed0509866c494169edd4013f245144a48dd400a6615042e65fc510c0083a66a505f8bb514c38efb406004111ee180))),L 0x194f810082ae5400d4c2e1446db3e4006eeb90448bd4400698b5143200c406d104cb090410eaf8b140]))) (L 0x228d8c5160488903208906506546590436d9f403775cc21146c6507ddd51041000d154b14120db025108122214034f6d450628d8c140))))))) bc13) (L 0x2089060600e3ff95401a985c0610db67c140ddd70413ddd501441010043156f18119cb244600411207180)) (S 6 0 (L 0x40310244081000800) (D' 4 [S 16 0 bc11 (S 11 1 (S 14 0 (L 0x7fa4b35833e0bd7500a36eab5864b6baa5004c41e94210748f8604f77a9140116629460c5841fd11440483a47c1805073bc509fe92cd180) (S 11 0 (S 12 0 (L 0x200614129c027004c0010148040e000a040) (S 13 2 (L 0x2018c1e1865567afc6123b34ed180280a2286063ff0594024654650900c60f18228993c860ca84044b8a34600bc46c1421679b7500403183c1c311d9a768701405114180) (S 14 1 bc6 (D' 0 [L 0x4214000400,S 13 4 bc1 (L 0x718fd6186124d136618ea4141401eda97501f323d02e31fac50850b73e182b7ab045024001486502600914c514230ee4400e31fac18216f5608611d4828140),L 0x744b8f50462bb5d183145a815011ff82d401232a35132aab79407a1f0650c5441330012508a392194528b5025048dbc7bd80])))) (SLin [(1,2),(3,5),(4,-2)] 0 (L 0x100040230004062001000) (S 3 1 (S 12 0 (S 20 (-1) (L 0x20081013500a1011000201048040) (L 0xabec301851c199ba60ccb586598114fc7c51156d21d4015a9ff50855f6181823593c7060875a54f18019100ba04929834b0308504eb4a9e18070666e8612afb0c0180)) (L 0x4181000800)) (S 12 0 bc1 (S 4 5 (L 0x2156305188224194279f0c410db67d00ddd730842ac6144f7754404400eddba40e4e38c042ac605087bbaa1414bfd485045f8e0140) (S 14 1 (L 0x4231001000) (D' 0 [L 0x4234000400,S 13 4 bc13 (S 14 2 (L 0x102841b2001000) (S 12 1 (L 0x201940a200880740084068002800) (S 1 2 (L 0x48bbe143681d0405fa2290020890651cdb67d00ddd730a45df10228107ddcb1011011180e100245df05087bb961471a0740505e7b9100) (S 18 (-9) (S 4 12 (L 0x501141d1020c00a002000) (S 13 6 (L 0x4211000800) (L 0x765804175351900208906509592f103681d0400db67d00ddd7308ecb0102f775440c40446038403b2c010cd3d0440b40e8100))) (L 0x1a8a28141261a745057600c142a2ad1e51c44906d4045533408d45141424d54a450d400dcd8a40c4fe57d40d451405285d803018111ef440130d3a140))))),L 0x1d12e3d4118aed746111ff82d401232a35132aab79407a1f0650c5441330012508a3921947145a815048dbc7bd80])))))))) (S 18 (-1) (S 6 3 (S 16 1 (S 3 0 (L 0x2001401300d400900040184018002001101004040) (SLin [(1,2),(3,5),(4,-2)] 5 (S 18 (-2) (S 4 4 (L 0x10104101000408200c4012000800) (S 13 2 bc14 (S 14 1 (L 0x102841a2001000) (D' 0 [L 0x4254000400,S 13 4 bc12 (L 0x4400194020890650a45df1033d4b8400db67d00ddd73185e1c10010efc450440446038404877e21492ad18401ea5c100),L 0x2ec29b941292366c611dff2f5401e54655105471dc980cb890a50c8c4155001e509109e294828b502508edec59180])))) (L 0x10504001008405200d0001000800)) (S 18 (-2) (L 0x509371414112241368ad90020890650892ab294436d9f403775cc3a126e404e155101bf20040440617e400508a126e14112511a5020891100) (L 0x4d05694291fd34105d3c9940939e040490e4254436d9f403775cc39a0ad40fddd510110187bbaa1422682b450076cc91409bd1540048fe9940)))) (L 0x4221000800)) (S 18 (-2) (S 4 4 (L 0x141104450d00340310106842281008040) (S 13 2 (L 0x4171000800) (L 0x165e3426188fe5e94025b5d5502620f50283a47c50a2cc529411eef52506c017e88a408a0e779413ddea450441d23e181239a765011fcbd140))) (L 0x261a7451114b3b9405d803051844906d4045533408d45141424c35b050447bd1015003736290313f95f5048f7a1016a28a050130d3a140))) (L 0x7451d1445874c400ee2b014117ffdc511b6cf9001bbae414514ac141a9bf8404800e54c30dd30dd011537f0500e8a3a140))),S 16 0 bc11 (D' 5 [D' 4 [L 0x208910504f82f5d4411241b501154cd02145a81504927e894028b50250d40193c3b404a2d4094382240e50b2937500,D' 6 [L 0x3cf1c1007119935136d9f1003775c414f77541434002342e10070f2160890614223d61400f7754140,L 0xf77541471096f85007a4b3d40b5d4385106db3e1406eeb84087bbaa1427bbaa050e00022f578511eeea8141f3b13850d62ab5140,L 0x1eeea907520784045aea1d4436d9f403775cc23ddd540bddd5103100043eb59404340d40fddd51011b688e50c499d100,S 11 1 (L 0x8140042463fc294436d9f403775cc240a0040bec8e1023ae430040138ffe40c40a0014120890650f40e8c0f3ad4405d720c0) (L 0x3943840244b4c94411241b501154cd053ddd50507ddd510150078eef905a2ad1e50d04489002d377c5047bbaa140),L 0x1030400],L 0x1eeea81472089060600646e994016ba870610db67c140ddd70408f7754142f7754050c4040e6a9b45007f90fd43f7754051340e6d00],L 0x210b2a1980a448f05020a47cd184ded55f500e14e5d44534d2c500e67fca183411006249cc98378254850f99ff2940,D' 4 [L 0x2b394cd6122483614022a99850a8b502141124fd10600516a041832810633f4501145a81060104481d4251568f0605949ba140,D' 6 [L 0x815049402424d0e610e91e3d40ebb4741081b32940e67fca50c444086bd6c5188a46599812a0fa650399ff2940,L 0x7bbaa148903e7401c1aac144db67c400ddd7102f7754408f775414340009bed41443ddd505060890614172adc40069a91140,L 0xf7754149def10d5106db3e1406eeb84087bbaa1427bbaa050e00087d6b05004fb085437bbaa050441120c181db4474024ce8100,S 11 1 (L 0x40a0005276df6c5441b6cf8501bbae102205000509f64701421d72040200115fe2550e05000141104483060740e6d018d5c10504eb90100) (L 0x1ca1c05013ac11d5848920d85008aa661451eeea80605eeea8141281054553e54551568f060504481d411cb5710607ddd50140),L 0x102c400],L 0x1eeea8148191ba65005aea1c18436d9f0503775c1023ddd5050bddd50143101039aa6d1401fe43f50fddd50141208906060740e6d00]]),L 0x2089065044b72c94436d9f403775cc024c1aa505eeea902f775440c4001949ba5009a7c501f77544007d91d00])),SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 18 (-1) (S 3 0 (S 14 0 (L 0x2001800a00210504040c0008040) (S 10 0 (L 0x822418500fb07d05db67c400ddd710428111000203684006a617142104481c604f774a140) (S 11 1 (L 0x2004103200280145040201044040) (S 18 (-2) (L 0x1e7b910471e0a4005c58194097300418db67d00ddd7314a041f772c4044016a617408975a21421eee58503cf72100) (L 0x79ee4405d962903208906518db67d00ddd7317cf7c101396430440081fbe401a985d023514505007658a14172c8303cf72100))))) (S 4 1 (L 0x101040b102c8001000800) (S 14 0 (L 0x41c1001000) (S 3 1 (S 1 1 (L 0x2004105c804014102000) (S 11 0 (L 0x10084091000800) (S 6 1 (L 0x20014035007101080401410a000) (S 18 (-3) (S 4 4 (L 0x1411050421067002281008040) (S 13 2 bc1 (S 14 1 bc2 (L 0x70d8f850b8efca94717ff5950184385021dfe40508d565514136e9f8505c002184365009c2c4545a83eb4505b74fc1403bfc8050c70d8f8180)))) (S 20 (-1) (L 0x40410884002001000) (S 1 5 (S 2 0 (S 1 4 (L 0x80540384073014404020120011000c00) (S 6 2 (L 0x40310244151000800) (L 0x40710304001004800))) (L 0x264e9414862501250205bc614617ff5950184385024c9d28509b10d31437003a575b9402cf4140864cccf187264e94060589416140)) (L 0x20cb710820890650841c7494436d9f403775cc24196e40bddd51031003334910018347408c43fe14720cb70500405cf940))))))) (S 12 0 (L 0x4161000800) (S 20 (-2) (S 13 2 (L 0x808300c4024010c0110348018002000) (S 14 1 bc6 (D' 0 [L 0x4214000400,S 13 4 bc1 (S 14 2 bc2 (S 18 (-10) (S 4 12 (L 0x1411050421023017281008040) (S 13 6 bc12 (S 14 3 (L 0x102841d2001000) (S 3 6 (S 12 2 (L 0xb0506142619b1250bbfc81003d64a450e9237500299854109a1fe1407de0440cc001828e40040c9f550b05060505eb252140) (S 16 0 (L 0x8012001403500710408040141044040) (L 0x311d5050c4e15c142619b12508adf3104a48dd400a661502188ea85046902914014255850cc001a1136503482a1104e15c050988ea8140))) (S 13 8 (L 0x20890650847121142ad840404db67d00ddd7306895e102f775441040080da3008d3d9112b612850056c20140) (S 14 4 (L 0x10284202001000) (L 0x1a06f10220890650a45df10314100db67d00ddd73045e1c102f775441040080da301180e11228100681bc140))))))) (S 6 0 (L 0x8223dc5078efb4142619b1250a64040144a48dd400a66150363b360500b997f14430007fcc294069edd430e3bed018010447b86031d9b0140) (S 11 0 (L 0x33de0714115f78d0609866c4947a48dd400a66150244c4e050b99550142b7ef44500c00115bf8a600b04350c57de34060067bc0e1808989c05005bf7a2180) (D' 3 [L 0x1014400,S 12 1 (L 0xc13f04088224194264e6c4037b5410336d9f403775cc5150a040789ad10110020368c05127c430c13f01421c4d685046f6a8140) (S 2 1 (S 6 1 (S 16 0 (L 0x42b1014800) (L 0x42f1000800)) (S 18 (-9) (S 4 12 (L 0x1411100c10120412141008040281008040) (L 0x59164411866c4947a48dd400a6615021c638850871ba214111f774504c0023777a5033658d0db22c84048fbba14338c71050471b84140)) (L 0x9869d1415d803050a8ab4794711241b501154cd0235145050930d6c14111ef44054005db3065004fe57d4c17600c06088f7a1036a28a050130d3a140))) (L 0x1a07410220890651cdb67d00ddd7315f6c0c1ef9a440440080da300f8ac10c1a074050877cd21407d88306c367100)),L 0x681d04088224194736d9f403775cc21410ea3f11001a071850440080ee301180e10c1a0740504a040340e3050245da100]))))),L 0x681d040645df10436d9f403775cc11787040bddd510410020368c046038428681cd940]))) (S 1 0 (L 0x228d8c5160488903208906506546590436d9f403775cc21146c6507ddd51041000d154b145204888500d3db51418a3630500836c0940) (S 16 0 (L 0x201840310244101001000) (S 14 1 (L 0xbc46c141e4749850884f8e143c3362451c5246e9405330a40a270c91425ccbf850d800bbd9f05015cf0505170fd7c606f11b01411c8e93060213e38140) (L 0xff61305148ed23418232d619660a5ab7d14455b48750056a7fd427fb0985056daf31401273b6860c644018ba712601828271473fd84c060a3b48d0180)))))))))) bc14) (D' 3 [L 0x2089065065d6610436d9f403775cc4f775441040025766401122c5001d68c4005c595940,S 1 0 (L 0x20890606071618b14436d9f0503775c104f77540510404010c55bc600e3ff9540104481c606e2cac140) (S 6 0 (L 0x403102440a1000800) (S 16 0 (L 0x4201000800) (L 0x5c5958187619b12060465f7f5184a48dd0500a6614142b8b2b0504e5401002e2cac060cc0403ddb3e4602abfebd4030cd85460cb8b2b0180))),L 0x208906060734df10436d9f0503775c104f77540510404010c55bc600e3ff9540104481c602e2cac140])]) (S 6 0 (L 0x40710044061000800) (S 16 0 (L 0x41c1000800) (D' 4 [D' 1 [L 0x1f0f2d00394e41502f0e0c0151fd8511b6cf9001bbae4107bbaa14420007c3cb14280438400b12a8540,bc8],S 12 (-1) (S 1 2 (L 0x4011411600d28102000) (S 18 1 (L 0xc020c00803e4021000404050006040) (S 16 1 (L 0x802101c400101480210288012001000) (D' 5 [D' 4 [L 0x10448301808cfd1400aca4ee1846db3e05006eeb814415e8df8602417221432010241722142340e6c5213ca30d40,D' 6 [L 0x53156d431d6ce75039605ad441b6cf8501bbae1057bbaa050e00510bf940c41120c182594d940235704140,L 0x4132020400,L 0x2ac04f9449e2bd050d0645fd4036a49d6611d23c79401d768e50956027d4220dd92860c8847156027c605148cb31821284bf5006bd1fe180,L 0x1034401,L 0x23dd009485be71400b0a82c9845922265005a1f594247ba015086487a21831a11c47ba0118134dea9c60873d725408fc2a8502aec60141],L 0xcaf859444f3db850841120c1801909c7502ed8f55441b6cf8501bbae1006ec570504657c2d427bbaa050e007657c2c5127dfe500],L 0x3124e65423f097ba6012d4edd403ed6c57611a91905401add09510ab02b5401b4b27f60c7c433c531151a79461940,D' 4 [L 0x233f45002b293b8611b6cf81401bbae051057a37e180905c8850c8040905c88508d039b14541120c06053ca30d40,D' 6 [L 0x4592e54334a19401164ef5446db3e4006eeb9051eeea850c8054541f40d04483141576574008d5c1140,L 0x413201c400,L 0x6de7639842c2c3e860d0843c9407f964e2613a478f1403aed1c50b6f3b1d4241bb25060d104736f3b1c60629196618196e913500864d6d180,L 0x1030401,S 3 (-3) (L 0xececd540c116ce86104ed9491804fb94451563b88c1835c126ec4f8a181d639485004ab1051802b0fa30604affd08180) (L 0x1597dd94916f8206610a48dd140a6614408acbeed42b997f050f007acbeec504619b121811e847b5009c7899408cc76450663d0900)],L 0xcaf859444f3db850c64271d40bb63d55106db3e1406eeb8401bb15c141195f0b509eeea8143801d95f0b14110448306067dfe500]])))) (L 0x3a8b56510dce57142822418501a50c900650c0e504eb997142db67c400ddd71021d45ab508f77541434009d45ab1407fac3401d732e140),D' 5 [D' 4 [L 0x208906018052b1a95011837d5184db67c0500ddd701442bd1bf0600482e4418340100482e44182340e6c5124537ad40,D' 6 [L 0x827ddd433c9f8b50063bb59184336c515033fe650468a9340385cd6543f00d40ef5011e8075a60c4084b4180,L 0xa7079045383c40d0de0d0033e2a9511b6cf9001bbae4085383d011eeea85108025383c4025394c141120c50d3c428140,S 18 1 (L 0x18acd426013fbf10313ba0b4610961d09d8466d8a250067fcc942c566a150873fef61831e108c566a1180159fe7504f403ad1832dcac106027f7e100) (L 0x30ef134608f1a0b8183bde827503a2d4941841dff2f4601e546514587541f060e3043169ee4504472bbd21c39664cd060187789a180),L 0x1024401,S 18 1 (L 0x80a2aaa600bbbf6b18876862336105e46949805f52625090145555826a5461860db84210145554701cfb20d41dfae09460cb72b0418039113e4605777ed6180) (L 0x7fb0615170b396941213e7306111241b1401154cc5144d54a41831410f2f13d011c7e61e60df16ee540c96ef4507fd830940)],D' 6 [L 0x827ddd433c9f8b50063bb59184336c515033fe650468a9340385cd6543f0147a01d6982503bd4004084b4180,L 0xa7079045383c40d0de0d0033e2a9511b6cf9001bbae4085383d011eeea85108025383c4090448314294e53013c428140,S 18 1 (L 0x18acd426013fbf10313ba0b4610961d09d8466d8a250067fcc942c566a150873fef61831e108c566a11823d00eb4608567f9d402dcac106027f7e100) (L 0x30ef134608f1a0b8183bde827503a2d4941841dff2f4601e546514587541f060e304511caef487085a7b91409664cd060187789a180),L 0x1024401,S 18 1 (L 0x80a2aaa600bbbf6b18876862336105e46949805f52625090145555826a5461860db8421014555470b7eb82518273ec83500b72b0418039113e4605777ed6180) (L 0x7fb0615170b396941213e7306111241b1401154cc5144d54a41831411471f987982cbc4f401f16ee540c96ef4507fd830940)]],L 0xbe79b542124d1366007b0f4540ef5b3c5107b6a5d407cc8f4105301e54076717b50e40389e27408a60fe940,D' 4 [L 0x14ac6a540460df546136d9f01403775c0510af46fc180120b91060d0040120b910608d039b14182241806064537ad40,D' 6 [L 0x1c7d819432c5b0850063bb59184336c515033fe650437581c502c2974143f00c552101411e8075a60848a6f5980,L 0x16cace144b6567050c679a6d401e651946111241b1401154cc508b656714113552906105042b656705006559714128ab478608b5650d180,S 18 1 (L 0x13d6d36600d52a10313ede8c6105d4c2558444906c500455331429eb69b5084d54a4183141089eb69b1801eaf1d504a2ad1e18217bff4c601aa54100) (L 0x10e2d3c6087383f418341e0fb50109f3981848920d85008aa6614526aa52060ca0432259b4505455a3c182198a40860087169e180),L 0x1020401,S 18 1 (L 0x4566be4600498a11d8838b85d2612f234a5402fa9315088acd7c982352a30c60cdc428acd7c86018a8625416fd704a608473fde58030de42e604931423980) (L 0x1dfbb80618b65c0d407107870613a478f1403aed1c51506ec941834410d1a9ea1418a4659860847831b1803633bb0604efddc0180)],D' 6 [L 0x1c7d819432c5b0850063bb59184336c515033fe650437581c502c2974143f0147a01d698115484050048a6f5980,L 0x16cace144b6567050c679a6d401e651946111241b1401154cc508b656714113552906105042b65670508a2ad1e18119565c500b5650d180,S 18 1 (L 0x13d6d36600d52a10313ede8c6105d4c2558444906c500455331429eb69b5084d54a4183141089eb69b18228ab4786047abc754017bff4c601aa54100) (L 0x10e2d3c6087383f418341e0fb50109f3981848920d85008aa6614526aa52060ca04551568f06048966d140198a40860087169e180),L 0x1020401,S 18 1 (L 0x4566be4600498a11d8838b85d2612f234a5402fa9315088acd7c982352a30c60cdc428acd7c8609bf5c1298162a189500473fde58030de42e604931423980) (L 0x1dfbb80618b65c0d407107870613a478f1403aed1c51506ec941834411629196618146a7a850047831b1803633bb0604efddc0180)]]]])))) [R [(0,1),(1,2257060),(2,1742940),(3,5735520),(4,-3999990),(5,-32986),(8,56791),(9,224671),(10,-1013588),(17,2132230)],R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(2,-1)],R [(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 · intro _ hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
   rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · rcases f17 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f19 with h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f21 with h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f22 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases f30 with h|h|h
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
   · rcases hq with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),V (by simp only [termsVal,evalAt];omega),trivial⟩
   · rcases hext62 with h|h|h|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
     · exact ⟨_,.head _,V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.head _),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.head _)),V (by simp only [termsVal,evalAt];linarith only [h]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only [termsVal,evalAt];linarith only [h1]),V (by simp only [termsVal,evalAt];linarith only [h2]),V (by simp only [termsVal,evalAt];linarith only [h3]),trivial⟩
     · exact ⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only [termsVal,evalAt];linarith only [h1]),V (by simp only [termsVal,evalAt];linarith only [h2]),V (by simp only [termsVal,evalAt];linarith only [h3]),trivial⟩
 · (refine ⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only [termsVal,evalAt])
   · linarith only [bad]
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
   · linarith only [f18.1]
   · linarith only [f18.2]
   · linarith only [f32.1]
   · linarith only [f32.2]
   · linarith only [f33.1]
   · linarith only [f33.2]
   · linarith only [f34.1]
   · linarith only [f34.2]
   · linarith only [f35.1]
   · linarith only [f35.2]
   · linarith only [f112]

private theorem uDJRExceptional76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-383376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have h := uDJRDen76 s dv lev; omega

private theorem uDJSExceptional76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have h := uDJSDen76 s dv lev; omega

private theorem uDJTExceptional76 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((ucQ76 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have h := uDJTDen76 s dv lev; omega

theorem cert076 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 uik76 ⟨286776,1742940,-37148,-32986,-1705782,2132230,0⟩ ulU4Exceptional76 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJPExceptional76 s dv jl
  norm_num [ulU4Exceptional76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJQExceptional76 s dv jl
  norm_num [ulU4Exceptional76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJRExceptional76 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [ulU4Exceptional76,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJSExceptional76 s dv jl
  norm_num [ulU4Exceptional76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJTExceptional76 s dv jl
  norm_num [ulU4Exceptional76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

def ulU4Den76 : Rate:=⟨6241243,3024490,3936928,1013588,56791,383376,224671⟩

theorem certDen76 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 uik76 ⟨286776,1742940,-37148,-32986,-1705782,2132230,0⟩ ulU4Den76 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=uDJPExceptional76 s dv jl
  have parity:a%2≤1:=by omega
  norm_num [ulU4Den76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v,parity]
 ·have v:=uDJQExceptional76 s dv jl
  have parity:a%2≤1:=by omega
  norm_num [ulU4Den76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v,parity]
 ·have v:=uDJRDen76 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [ulU4Den76,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=uDJSDen76 s dv jl
  norm_num [ulU4Den76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=uDJTDen76 s dv jl
  norm_num [ulU4Den76,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]

end ProximityPrize.SubmissionBinaryLower.ufn.J60
