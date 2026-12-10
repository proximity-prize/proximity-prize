import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch

open BetaKernel BetaKernel6410

def formInsert : ℕ → ℕ → ℤ → BetaKernel.Form → BetaKernel.Form
  | 0, _, _, f => f
  | _ + 1, 0, c, .zero => .node c .zero .zero
  | _ + 1, 0, c, .node c0 l r => .node (c0 + c) l r
  | fuel + 1, n + 1, c, .zero =>
    if n % 2 == 0 then .node 0 (formInsert fuel (n / 2) c .zero) .zero
    else .node 0 .zero (formInsert fuel (n / 2) c .zero)
  | fuel + 1, n + 1, c, .node c0 l r =>
    if n % 2 == 0 then .node c0 (formInsert fuel (n / 2) c l) r
    else .node c0 l (formInsert fuel (n / 2) c r)

private theorem eval_formInsert (fuel : ℕ) (n : ℕ) (c : ℤ) (f : BetaKernel.Form) (x : ℕ → ℚ)
    (hfuel : n < 2 ^ fuel - 1) :
    (formInsert fuel n c f).eval x = (c : ℚ) * x n + f.eval x := by
  induction fuel generalizing n f x with
  | zero => simp at hfuel
  | succ fuel ih =>
    cases n with
    | zero =>
      cases f <;> simp [formInsert, BetaKernel.Form.eval] <;> ring
    | succ m =>
      have hm : m / 2 < 2 ^ fuel - 1 := by
        have hp : 1 ≤ 2 ^ fuel := Nat.one_le_two_pow
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      cases f with
      | zero =>
        simp only [formInsert]
        split_ifs with hmod
        · have heq : m = 2 * (m / 2) := by
            have : m % 2 = 0 := by simpa using hmod
            omega
          simp only [BetaKernel.Form.eval, Int.cast_zero, zero_mul, zero_add, add_zero]
          rw [ih (m / 2) .zero (fun i => x (2 * i + 1)) hm]
          simp only [BetaKernel.Form.eval, add_zero]
          congr 2; omega
        · have heq : m = 2 * (m / 2) + 1 := by
            have : m % 2 ≠ 0 := by simpa using hmod
            omega
          simp only [BetaKernel.Form.eval, Int.cast_zero, zero_mul, zero_add]
          rw [ih (m / 2) .zero (fun i => x (2 * i + 2)) hm]
          simp only [BetaKernel.Form.eval, add_zero]
          congr 2; omega
      | node c0 l r =>
        simp only [formInsert]
        split_ifs with hmod
        · have heq : m = 2 * (m / 2) := by
            have : m % 2 = 0 := by simpa using hmod
            omega
          simp only [BetaKernel.Form.eval]
          rw [ih (m / 2) l (fun i => x (2 * i + 1)) hm]
          have : 2 * (m / 2) + 1 = m + 1 := by omega
          rw [this]; ring
        · have heq : m = 2 * (m / 2) + 1 := by
            have : m % 2 ≠ 0 := by simpa using hmod
            omega
          simp only [BetaKernel.Form.eval]
          rw [ih (m / 2) r (fun i => x (2 * i + 2)) hm]
          have : 2 * (m / 2) + 2 = m + 1 := by omega
          rw [this]; ring

def sparseToForm : BetaKernel6410.LinearForm → BetaKernel.Form
  | [] => .zero
  | (i, c) :: rest => formInsert 12 i c (sparseToForm rest)

private theorem eval_sparseToForm (x : ℕ → ℚ) (f : BetaKernel6410.LinearForm)
    (hfit : f.all (fun (i, _) => Nat.blt i 4095) = true) :
    (sparseToForm f).eval x = BetaKernel6410.eval x f := by
  induction f with
  | nil => simp [sparseToForm, BetaKernel.Form.eval, BetaKernel6410.eval]
  | cons a rest ih =>
    rcases a with ⟨i, c⟩
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hfit
    change (formInsert 12 i c (sparseToForm rest)).eval x = (c : ℚ) * x i + BetaKernel6410.eval x rest
    rw [eval_formInsert 12 i c (sparseToForm rest) x (by omega), ih hfit.2]

def formEq : BetaKernel.Form → BetaKernel.Form → Bool
  | .zero, .zero => true
  | .node c1 l1 r1, .node c2 l2 r2 => (c1 == c2) && formEq l1 l2 && formEq r1 r2
  | _, _ => false

private theorem formEq_eq {f1 f2 : BetaKernel.Form} (h : formEq f1 f2 = true) : f1 = f2 := by
  induction f1 generalizing f2 with
  | zero => cases f2 <;> simp_all [formEq]
  | node c1 l1 r1 ihl ihr =>
    cases f2 with
    | zero => simp [formEq] at h
    | node c2 l2 r2 =>
      simp only [formEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, ihl h.1.2, ihr h.2]

def sameRowTree (r7 : BetaKernel.Row) (r10 : BetaKernel6410.Row) : Bool :=
  let relOk := match r7.relation with
    | .eq => r10.equality
    | .le => !r10.equality
    | .lt => !r10.equality
  relOk && r10.form.all (fun (i, _) => Nat.blt i 4095) && formEq r7.form (sparseToForm r10.form)

theorem holds_of_sameRowTree {x : ℕ → ℚ} {r7 : BetaKernel.Row} {r10 : BetaKernel6410.Row}
    (hcheck : sameRowTree r7 r10 = true) (h7 : r7.Holds x) : r10.Holds x := by
  unfold sameRowTree at hcheck
  simp only [Bool.and_eq_true] at hcheck
  obtain ⟨⟨hrel, hfit⟩, hfeq⟩ := hcheck
  have heval : BetaKernel6410.eval x r10.form = r7.form.eval x := by
    rw [formEq_eq hfeq, eval_sparseToForm x r10.form hfit]
  rcases r7 with ⟨f7, rel7⟩
  unfold BetaKernel6410.Row.Holds
  cases rel7 with
  | eq =>
    dsimp only at hrel
    rw [hrel, if_pos rfl, heval]
    exact h7
  | le =>
    have hf : r10.equality = false := by simpa using hrel
    rw [hf, if_neg (by decide), heval]
    exact h7
  | lt =>
    have hf : r10.equality = false := by simpa using hrel
    rw [hf, if_neg (by decide), heval]
    exact le_of_lt h7

def matchLists : ℕ → List BetaKernel.Row → List BetaKernel6410.Row → List ℕ → Bool
  | _, [], [], _ => true
  | i, r7 :: t7, r10 :: t10, skip =>
    (skip.contains i || sameRowTree r7 r10) && matchLists (i + 1) t7 t10 skip
  | _, _, _, _ => false

theorem holds_of_matchLists {x : ℕ → ℚ}
    (k : ℕ) (l7 : List BetaKernel.Row) (l10 : List BetaKernel6410.Row) (skip : List ℕ)
    (h : matchLists k l7 l10 skip = true)
    (j : ℕ) (hj : j < l10.length) (hns : skip.contains (k + j) = false)
    (h7 : (l7.getD j default).Holds x) :
    l10[j].Holds x := by
  induction l10 generalizing k l7 j with
  | nil => simp at hj
  | cons r10 t10 ih =>
    cases l7 with
    | nil => simp [matchLists] at h
    | cons r7 t7 =>
      simp only [matchLists, Bool.and_eq_true, Bool.or_eq_true] at h
      cases j with
      | zero =>
        simp only [Nat.add_zero] at hns
        have hsr : sameRowTree r7 r10 = true := by
          rcases h.1 with hs | hs
          · rw [hns] at hs; cases hs
          · exact hs
        exact holds_of_sameRowTree hsr h7
      | succ j' =>
        have hj' : j' < t10.length := by simp at hj; omega
        have hns' : skip.contains ((k + 1) + j') = false := by
          rwa [show (k + 1) + j' = k + (j' + 1) by omega]
        exact ih (k + 1) t7 h.2 j' hj' hns' h7

theorem holds_of_matchSlice {x : ℕ → ℚ}
    (rows7 : Array BetaKernel.Row) (rows10 : Array BetaKernel6410.Row)
    (off7 off10 len : ℕ) (skip : List ℕ)
    (h : matchLists off10 ((rows7.toList.drop off7).take len) ((rows10.toList.drop off10).take len) skip = true)
    (i : ℕ) (hiLo : off10 ≤ i) (hiHi : i < off10 + len) (hi10 : i < rows10.size)
    (h7sz : off7 + (i - off10) < rows7.size)
    (hns : skip.contains i = false)
    (h7 : (BetaKernel.sourceRow rows7 (off7 + (i - off10))).Holds x) :
    rows10[i].Holds x := by
  let j := i - off10
  have hj_lt : j < ((rows10.toList.drop off10).take len).length := by
    simp [j]; omega
  have hns' : skip.contains (off10 + j) = false := by
    simpa [j, Nat.add_sub_cancel' hiLo] using hns
  have h7' : (((rows7.toList.drop off7).take len).getD j default).Holds x := by
    have hj7 : j < ((rows7.toList.drop off7).take len).length := by simp [j]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj7, Option.getD_some,
      List.getElem_take, List.getElem_drop, Array.getElem_toList]
    simpa [BetaKernel.sourceRow, h7sz] using h7
  have hres := holds_of_matchLists off10 _ _ skip h j hj_lt hns' h7'
  rw [List.getElem_take, List.getElem_drop, Array.getElem_toList] at hres
  simpa [j, Nat.add_sub_cancel' hiLo] using hres

def rowEq (a b : BetaKernel6410.Row) : Bool :=
  (a.equality == b.equality) && (a.form == b.form)

theorem rowEq_eq {a b : BetaKernel6410.Row} (h : rowEq a b = true) : a = b := by
  rcases a with ⟨fa, ea⟩; rcases b with ⟨fb, eb⟩
  simp only [rowEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, h.2]

def checkExtras : ℕ → List BetaKernel6410.Row → List (ℕ × BetaKernel6410.Row) → Bool
  | _, _, [] => true
  | _, [], _ :: _ => false
  | i, r :: rs, (k, target) :: es =>
    if i == k then rowEq r target && checkExtras (i + 1) rs es
    else checkExtras (i + 1) rs ((k, target) :: es)

private theorem checkExtras_sound :
    ∀ (base : ℕ) (rs : List BetaKernel6410.Row) (es : List (ℕ × BetaKernel6410.Row)),
      checkExtras base rs es = true →
      ∀ (i : ℕ) (r : BetaKernel6410.Row), (i, r) ∈ es →
        ∃ (hge : base ≤ i) (hlt : i - base < rs.length), rs[i - base]'hlt = r
  | _, _, [], _, _, _, hm => nomatch hm
  | _, [], _ :: _, hc, _, _, _ => by simp [checkExtras] at hc
  | base, r0 :: rs, (k, target) :: es, hc, i, r, hm => by
    simp only [checkExtras] at hc
    split at hc
    · next heq =>
      have hbk : base = k := by simpa [beq_iff_eq] using heq
      simp only [Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hm with hhead | htail
      · have hi : i = k := congrArg Prod.fst hhead
        have hr : r = target := congrArg Prod.snd hhead
        subst hbk; subst hi; subst hr
        refine ⟨le_rfl, by simp, ?_⟩
        simpa [Nat.sub_self] using rowEq_eq hc.1
      · obtain ⟨hge, hlt, hget⟩ := checkExtras_sound (base + 1) rs es hc.2 i r htail
        have hsub : i - base = (i - (base + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_⟩
        simpa [hsub] using hget
    · obtain ⟨hge, hlt, hget⟩ := checkExtras_sound (base + 1) rs ((k, target) :: es) hc i r hm
      have hsub : i - base = (i - (base + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      simpa [hsub] using hget

theorem holds_of_checkExtras {x : ℕ → ℚ}
    (rows : Array BetaKernel6410.Row) (extras : List (ℕ × BetaKernel6410.Row))
    (hcheck : checkExtras 0 rows.toList extras = true)
    (i : ℕ) (hi : i < rows.size) (r : BetaKernel6410.Row)
    (hmem : (i, r) ∈ extras) (hholds : r.Holds x) :
    (rows[i]'hi).Holds x := by
  obtain ⟨_, hlt, hget⟩ := checkExtras_sound 0 rows.toList extras hcheck i r hmem
  have heq : rows[i]'hi = r := by
    simpa [Nat.sub_zero, Array.getElem_toList] using hget
  rw [heq]
  exact hholds

theorem holds_of_checkExtras_at {x : ℕ → ℚ}
    (rows : Array BetaKernel6410.Row) (extras : List (ℕ × BetaKernel6410.Row))
    (hcheck : checkExtras 0 rows.toList extras = true)
    (i : ℕ) (hi : i < rows.size) (k : ℕ) (hk : k < extras.length)
    (r : BetaKernel6410.Row) (heq : extras[k]'hk = (i, r)) (hholds : r.Holds x) :
    (rows[i]'hi).Holds x :=
  holds_of_checkExtras rows extras hcheck i hi r (heq ▸ List.getElem_mem hk) hholds

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410RowMatch
