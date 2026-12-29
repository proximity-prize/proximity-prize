import Mathlib.Algebra.Order.Ring.Abs
import ProximityPrize.SubmissionBinaryLower.RationalRows
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga
open Lean (RArray)
open FQ RationalRows
set_option maxHeartbeats 2400000
inductive Formula where
 | box (t : RArray R)
 | alt (p q : Formula)
def presentR (xs : List ℚ) : RArray R → Prop
 | .leaf r => holds xs r
 | .branch _ a b => presentR xs a ∧ presentR xs b
def seen (xs : List ℚ) : Formula → Prop
 | .box t => presentR xs t
 | .alt p q => seen xs p ∨ seen xs q
def present (xs : List ℚ) : RArray Formula → Prop
 | .leaf u => seen xs u
 | .branch _ a b => present xs a ∧ present xs b
abbrev Store := Nat → Formula
def known (xs : List ℚ) (g : Store) : Prop := ∀ i, seen xs (g i)
theorem load {xs : List ℚ} {t : RArray Formula} (h : present xs t) :
    known xs t.get := by
 intro i
 induction t with
 | leaf f => exact h
 | branch n a b l r =>
   change present xs a ∧ present xs b at h
   rw [RArray.get_eq_getImpl]
   simp only [RArray.getImpl]
   split
   ·rw [← RArray.get_eq_getImpl]; exact l h.1
   ·rw [← RArray.get_eq_getImpl]; exact r h.2
def pick (b : Bool) : Formula → Formula
 | .alt p q => bif b then q else p
 | f => f
def follow (g : Store) (i : Nat) (b : Bool) : Store :=
 fun j => bif Nat.beq i j then pick b (g i) else g j
theorem choose {xs : List ℚ} {g : Store} (h : known xs g) (i : Nat) :
    known xs (follow g i false) ∨ known xs (follow g i true) := by
 have step (s : Bool) (hs : seen xs (pick s (g i))) : known xs (follow g i s) := by
  intro j
  by_cases e : i = j
  ·subst j; simpa [follow] using hs
  ·simpa [follow,e] using h j
 have split : seen xs (pick false (g i)) ∨ seen xs (pick true (g i)) := by
  have u := h i
  cases eq : g i with
  | box t => rw [eq] at u; exact Or.inl u
  | alt p q => rw [eq] at u; exact u
 exact split.imp (step false) (step true)
def item (i : Nat) : Formula → R
 | .box t => t.get i
 | .alt _ _ => .le (.k 0) (.k 0)
theorem loadR {xs : List ℚ} {f : Formula} (h : seen xs f) (i : Nat) :
    holds xs (item i f) := by
 cases f with
 | alt p q => exact le_refl _
 | box t =>
   change presentR xs t at h
   change holds xs (t.get i)
   induction t with
   | leaf f => exact h
   | branch n a b l r =>
     change presentR xs a ∧ presentR xs b at h
     rw [RArray.get_eq_getImpl]
     simp only [RArray.getImpl]
     split
     ·rw [← RArray.get_eq_getImpl]; exact l h.1
     ·rw [← RArray.get_eq_getImpl]; exact r h.2
noncomputable def rows (g : Store) (b k : Nat) : Nat → List R :=
 Nat.rec (motive := fun _ => List R) []
  (fun i r => let z := k >>> (i*b)
              item (z%512) (g (z/512%128)) :: r)
noncomputable def weights (b k : Nat) : Nat → List Int :=
 Nat.rec (motive := fun _ => List Int) []
  (fun i w => Int.ofNat ((k >>> (i*b)) % (1 <<< b) / 65536) :: w)
theorem paid {xs : List ℚ} {g : Store} (h : known xs g) (b n k : Nat) :
    AllQ xs (rows g b k n) := by
 induction n with
 | zero => exact True.intro
 | succ n ih =>
   let z := k >>> (n*b)
   exact And.intro (loadR (h (z/512%128)) (z%512)) ih
inductive Proof where
 | s (b n k : Nat)
 | d (i : Nat) (l r : Proof)
 | q85 (dict u : Nat)
 | pivot (u : Nat)
private abbrev QVec := ℕ → ℚ
private abbrev QForm := QVec → ℚ
private def qtail (x : QVec) : QVec := fun i => x (i + 1)
private noncomputable def qinputs (xs : List ℚ) : QVec
  | 0 => 1
  | i + 1 => coord xs i
private inductive FitsQ (B : ℤ) : ℤ → ℤ → QForm → Prop
  | done {r : ℤ} (h : 0 ≤ r) : FitsQ B 0 r (fun _ => 0)
  | put {p r : ℤ} {f : QForm} (a : ℤ) (ha : |a| ≤ r) (h : FitsQ B p r f) :
      FitsQ B (a + B * p) r (fun x => (a : ℚ) * x 0 + f (qtail x))
private theorem FitsQ.weaken {B p r s f} (u : FitsQ B p r f) (h : r ≤ s) : FitsQ B p s f := by
  induction u with
  | done hn => exact .done (hn.trans h)
  | put a ha _ ih => exact .put a (ha.trans h) (ih h)
private theorem FitsQ.total {B p q r t f g} (u : FitsQ B p r f) (v : FitsQ B q t g) :
    FitsQ B (p + q) (r + t) (fun x => f x + g x) := by
  induction u generalizing q g t with
  | done h =>
    simp only [zero_add]
    exact v.weaken (le_add_of_nonneg_left h)
  | @put p r f a ha u ih =>
    cases v with
    | done ht =>
      simp only [add_zero]
      exact (FitsQ.put a ha u).weaken (le_add_of_nonneg_right ht)
    | @put q t g b hb v =>
      have h := FitsQ.put (a + b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
      rw [show a + B * p + (b + B * q) = a + b + B * (p + q) by ring]
      convert h using 1
      funext x; push_cast; ring
private theorem FitsQ.scale {B p r f} (k : ℤ) (u : FitsQ B p r f) :
    FitsQ B (k * p) (|k| * r) (fun x => (k : ℚ) * f x) := by
  induction u with
  | done h =>
    simp only [mul_zero]
    exact .done (mul_nonneg (abs_nonneg _) h)
  | @put p r f a ha _ ih =>
    have h := FitsQ.put (k * a) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
    rw [show k * (a + B * p) = k * a + B * (k * p) by ring]
    convert h using 1
    funext x; push_cast; ring
private theorem FitsQ.zero {B p r f} (u : FitsQ B p r f) (hB : 0 < B) (bound : r < B)
    (bal : p = 0) (x : QVec) : f x = 0 := by
  induction u generalizing x with
  | done => rfl
  | @put p r f a ha _ ih =>
    have t := abs_lt.mp (lt_of_le_of_lt ha bound)
    have z : a = 0 ∧ p = 0 := by
      have h1 : B * p = -a := by linarith
      have h2 : p = 0 := by
        by_contra hp
        rcases lt_or_gt_of_ne hp with hlt | hgt
        · nlinarith
        · nlinarith
      subst h2; exact ⟨by linarith, rfl⟩
    simp only [z.1, Int.cast_zero, zero_mul, zero_add]
    exact ih bound z.2 _
private theorem FitsQ.atom (B c : ℤ) : FitsQ B c |c| (fun x => (c : ℚ) * x 0) := by
  simpa using FitsQ.put (B := B) c le_rfl (.done (abs_nonneg _))
private theorem FitsQ.coeff (B : ℤ) : ∀ i : ℕ, FitsQ B (B ^ i) 1 (fun x => x i)
  | 0 => by
    have a := FitsQ.put (B := B) 1 (show |(1 : ℤ)| ≤ 1 by decide) (.done (by decide))
    simpa using a
  | i + 1 => by
    have a := FitsQ.put (B := B) 0 (show |(0 : ℤ)| ≤ 1 by decide) (FitsQ.coeff B i)
    simpa [qtail, pow_succ'] using a
private structure QN3 where
  p : Nat
  n : Nat
  r : Nat
private structure QRow where
  p : Nat
  n : Nat
  r : Nat
  strict : Bool
private noncomputable def encEQ (sh : Nat) (e : E) : QN3 :=
  @E.rec (fun _ => QN3)
    (fun i => ⟨Nat.shiftLeft 1 (Nat.mul sh (Nat.succ i)), 0, 1⟩)
    (fun c => @Int.casesOn (fun _ => QN3) c
      (fun m => ⟨m, 0, m⟩)
      (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩))
    (fun _ _ a b => @QN3.casesOn (fun _ => QN3) a fun ap an ar =>
      @QN3.casesOn (fun _ => QN3) b fun bp bn br =>
        ⟨Nat.add ap bp, Nat.add an bn, Nat.add ar br⟩)
    (fun _ _ a b => @QN3.casesOn (fun _ => QN3) a fun ap an ar =>
      @QN3.casesOn (fun _ => QN3) b fun bp bn br =>
        ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br⟩)
    (fun c _ a => @Int.casesOn (fun _ => QN3) c
      (fun m => @QN3.casesOn (fun _ => QN3) a fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
      (fun m => let m' := Nat.succ m; @QN3.casesOn (fun _ => QN3) a fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩))
    (fun _ c a => @Int.casesOn (fun _ => QN3) c
      (fun m => @QN3.casesOn (fun _ => QN3) a fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
      (fun m => let m' := Nat.succ m; @QN3.casesOn (fun _ => QN3) a fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩))
    (fun _ a => @QN3.casesOn (fun _ => QN3) a fun ap an ar => ⟨an, ap, ar⟩)
    e
private noncomputable def encRQ (sh : Nat) (r : R) : QRow :=
  @R.casesOn (fun _ => QRow) r
    (fun a b => @QN3.casesOn (fun _ => QRow) (encEQ sh a) fun ap an ar =>
      @QN3.casesOn (fun _ => QRow) (encEQ sh b) fun bp bn br =>
        ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br, false⟩)
    (fun a b => @QN3.casesOn (fun _ => QRow) (encEQ sh a) fun ap an ar =>
      @QN3.casesOn (fun _ => QRow) (encEQ sh b) fun bp bn br =>
        ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br, true⟩)
    (fun a b => @QN3.casesOn (fun _ => QRow) (encEQ sh a) fun ap an ar =>
      @QN3.casesOn (fun _ => QRow) (encEQ sh b) fun bp bn br =>
        ⟨Nat.add bp an, Nat.add bn ap, Nat.add ar br, false⟩)
    (fun a b => @QN3.casesOn (fun _ => QRow) (encEQ sh a) fun ap an ar =>
      @QN3.casesOn (fun _ => QRow) (encEQ sh b) fun bp bn br =>
        ⟨Nat.add bp an, Nat.add bn ap, Nat.add ar br, true⟩)
    (fun a b => @QN3.casesOn (fun _ => QRow) (encEQ sh a) fun ap an ar =>
      @QN3.casesOn (fun _ => QRow) (encEQ sh b) fun bp bn br =>
        ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br, false⟩)
private def CanQ (xs : List ℚ) (B : ℤ) (v rad : ℤ) (strict : Bool) : Prop :=
  ∃ f : QForm, FitsQ B v rad f ∧ (if strict then f (qinputs xs) < 0 else f (qinputs xs) ≤ 0)
private theorem encEQ_v (sh i : Nat) : encEQ sh (.v i) = ⟨Nat.shiftLeft 1 (Nat.mul sh (Nat.succ i)), 0, 1⟩ := rfl
private theorem encEQ_k (sh : Nat) (c : Int) : encEQ sh (.k c) = @Int.casesOn (fun _ => QN3) c (fun m => ⟨m, 0, m⟩) (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩) := rfl
private theorem encEQ_add (sh : Nat) (a b : E) : encEQ sh (.add a b) =
    @QN3.casesOn (fun _ => QN3) (encEQ sh a) (fun ap an ar =>
      @QN3.casesOn (fun _ => QN3) (encEQ sh b) fun bp bn br => ⟨Nat.add ap bp, Nat.add an bn, Nat.add ar br⟩) := rfl
private theorem encEQ_sub (sh : Nat) (a b : E) : encEQ sh (.sub a b) =
    @QN3.casesOn (fun _ => QN3) (encEQ sh a) (fun ap an ar =>
      @QN3.casesOn (fun _ => QN3) (encEQ sh b) fun bp bn br => ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br⟩) := rfl
private theorem encEQ_mul (sh : Nat) (c : Int) (a : E) : encEQ sh (.mul c a) =
    @Int.casesOn (fun _ => QN3) c
      (fun m => @QN3.casesOn (fun _ => QN3) (encEQ sh a) fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
      (fun m => let m' := Nat.succ m; @QN3.casesOn (fun _ => QN3) (encEQ sh a) fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩) := rfl
private theorem encEQ_mulr (sh : Nat) (a : E) (c : Int) : encEQ sh (.mulr a c) =
    @Int.casesOn (fun _ => QN3) c
      (fun m => @QN3.casesOn (fun _ => QN3) (encEQ sh a) fun ap an ar => ⟨Nat.mul m ap, Nat.mul m an, Nat.mul m ar⟩)
      (fun m => let m' := Nat.succ m; @QN3.casesOn (fun _ => QN3) (encEQ sh a) fun ap an ar => ⟨Nat.mul m' an, Nat.mul m' ap, Nat.mul m' ar⟩) := rfl
private theorem encEQ_neg (sh : Nat) (a : E) : encEQ sh (.neg a) =
    @QN3.casesOn (fun _ => QN3) (encEQ sh a) (fun ap an ar => ⟨an, ap, ar⟩) := rfl
private theorem qval_fits (xs : List ℚ) (sh : Nat) : ∀ e : E,
    ∃ f : QForm, FitsQ ((2 : ℤ) ^ sh) ((encEQ sh e).p - (encEQ sh e).n) (encEQ sh e).r f ∧
      f (qinputs xs) = qval xs e
  | .v i => by
    rw [encEQ_v]
    refine ⟨fun x => x (i + 1), ?_, rfl⟩
    change FitsQ ((2 : ℤ) ^ sh) (((1 <<< (sh * (i + 1)) : Nat) : ℤ) - (0 : Nat)) (1 : Nat) _
    rw [Nat.shiftLeft_eq, one_mul, Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_pow, pow_mul]
    exact FitsQ.coeff ((2 : ℤ) ^ sh) (i + 1)
  | .k c => by
    rw [encEQ_k]
    cases c with
    | ofNat m =>
      refine ⟨fun x => ((m : ℤ) : ℚ) * x 0, ?_, by simp [qval, qinputs]⟩
      change FitsQ ((2 : ℤ) ^ sh) ((m : ℤ) - (0 : Nat)) (m : Nat) _
      simpa using FitsQ.atom ((2 : ℤ) ^ sh) (m : ℤ)
    | negSucc m =>
      refine ⟨fun x => ((Int.negSucc m : ℤ) : ℚ) * x 0, ?_, by simp [qval, qinputs]⟩
      change FitsQ ((2 : ℤ) ^ sh) ((0 : Nat) - ((Nat.succ m : Nat) : ℤ)) ((Nat.succ m : Nat) : ℤ) _
      have h := FitsQ.atom ((2 : ℤ) ^ sh) (Int.negSucc m)
      rw [abs_of_neg (Int.negSucc_lt_zero m)] at h
      convert h using 1
      · rw [Int.negSucc_eq]; push_cast; ring
      · rw [Int.negSucc_eq]; push_cast; ring
  | .add a b => by
    obtain ⟨fa, hfa, eva⟩ := qval_fits xs sh a
    obtain ⟨fb, hfb, evb⟩ := qval_fits xs sh b
    rw [encEQ_add]
    cases h1 : encEQ sh a with | mk ap an ar =>
    cases h2 : encEQ sh b with | mk bp bn br =>
    rw [h1] at hfa; rw [h2] at hfb; dsimp only at hfa hfb ⊢
    refine ⟨fun x => fa x + fb x, ?_, by simp [qval, eva, evb]⟩
    convert hfa.total hfb using 1 <;> simp only [Nat.add_eq, Nat.cast_add] <;> ring
  | .sub a b => by
    obtain ⟨fa, hfa, eva⟩ := qval_fits xs sh a
    obtain ⟨fb, hfb, evb⟩ := qval_fits xs sh b
    rw [encEQ_sub]
    cases h1 : encEQ sh a with | mk ap an ar =>
    cases h2 : encEQ sh b with | mk bp bn br =>
    rw [h1] at hfa; rw [h2] at hfb; dsimp only at hfa hfb ⊢
    refine ⟨fun x => fa x + ((-1 : ℤ) : ℚ) * fb x, ?_, by simp [qval, eva, evb, sub_eq_add_neg]⟩
    convert hfa.total (hfb.scale (-1)) using 1 <;> simp only [Nat.add_eq, Nat.cast_add, abs_neg, abs_one, one_mul] <;> ring
  | .mul c a => by
    obtain ⟨fa, hfa, eva⟩ := qval_fits xs sh a
    rw [encEQ_mul]
    cases h1 : encEQ sh a with | mk ap an ar =>
    rw [h1] at hfa; dsimp only at hfa
    cases c with
    | ofNat m =>
      dsimp only
      refine ⟨fun x => ((m : ℤ) : ℚ) * fa x, ?_, by simp [qval, eva]⟩
      convert hfa.scale (m : ℤ) using 1
      · simp only [Nat.mul_eq, Nat.cast_mul]; ring
      · simp only [Nat.mul_eq, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg m)]
    | negSucc m =>
      dsimp only
      refine ⟨fun x => ((Int.negSucc m : ℤ) : ℚ) * fa x, ?_, by simp [qval, eva]⟩
      convert hfa.scale (Int.negSucc m) using 1
      · simp only [Nat.mul_eq, Nat.cast_mul, Int.negSucc_eq]; push_cast; ring
      · rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]; simp only [Nat.mul_eq, Nat.cast_mul]; push_cast; ring
  | .mulr a c => by
    obtain ⟨fa, hfa, eva⟩ := qval_fits xs sh a
    rw [encEQ_mulr]
    cases h1 : encEQ sh a with | mk ap an ar =>
    rw [h1] at hfa; dsimp only at hfa
    cases c with
    | ofNat m =>
      dsimp only
      refine ⟨fun x => ((m : ℤ) : ℚ) * fa x, ?_, by simp [qval, eva, mul_comm]⟩
      convert hfa.scale (m : ℤ) using 1
      · simp only [Nat.mul_eq, Nat.cast_mul]; ring
      · simp only [Nat.mul_eq, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg m)]
    | negSucc m =>
      dsimp only
      refine ⟨fun x => ((Int.negSucc m : ℤ) : ℚ) * fa x, ?_, by simp [qval, eva, mul_comm]⟩
      convert hfa.scale (Int.negSucc m) using 1
      · simp only [Nat.mul_eq, Nat.cast_mul, Int.negSucc_eq]; push_cast; ring
      · rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]; simp only [Nat.mul_eq, Nat.cast_mul]; push_cast; ring
  | .neg a => by
    obtain ⟨fa, hfa, eva⟩ := qval_fits xs sh a
    rw [encEQ_neg]
    cases h1 : encEQ sh a with | mk ap an ar =>
    rw [h1] at hfa; dsimp only at hfa ⊢
    refine ⟨fun x => ((-1 : ℤ) : ℚ) * fa x, ?_, by simp [qval, eva]⟩
    convert hfa.scale (-1) using 1 <;> simp [abs_neg, abs_one] <;> ring
private theorem encRQ_sound {xs : List ℚ} {sh : Nat} {r : R} (hr : holds xs r) :
    CanQ xs ((2 : ℤ) ^ sh) ((encRQ sh r).p - (encRQ sh r).n) (encRQ sh r).r (encRQ sh r).strict := by
  cases r with
  | le a b =>
    obtain ⟨fa, hfa, eva⟩ := qval_fits xs sh a; obtain ⟨fb, hfb, evb⟩ := qval_fits xs sh b
    dsimp only [encRQ]; cases h1 : encEQ sh a; cases h2 : encEQ sh b
    rw [h1] at hfa; rw [h2] at hfb; dsimp only at hfa hfb ⊢
    refine ⟨fun x => fa x + ((-1 : ℤ) : ℚ) * fb x, ?_, ?_⟩
    · convert hfa.total (hfb.scale (-1)) using 1 <;> simp only [Nat.add_eq, Nat.cast_add, abs_neg, abs_one, one_mul] <;> ring
    · simp only [Bool.false_eq_true, ↓reduceIte, eva, evb, Int.cast_neg, Int.cast_one]; change qval xs a ≤ qval xs b at hr; linarith
  | lt a b =>
    obtain ⟨fa, hfa, eva⟩ := qval_fits xs sh a; obtain ⟨fb, hfb, evb⟩ := qval_fits xs sh b
    dsimp only [encRQ]; cases h1 : encEQ sh a; cases h2 : encEQ sh b
    rw [h1] at hfa; rw [h2] at hfb; dsimp only at hfa hfb ⊢
    refine ⟨fun x => fa x + ((-1 : ℤ) : ℚ) * fb x, ?_, ?_⟩
    · convert hfa.total (hfb.scale (-1)) using 1 <;> simp only [Nat.add_eq, Nat.cast_add, abs_neg, abs_one, one_mul] <;> ring
    · simp only [↓reduceIte, eva, evb, Int.cast_neg, Int.cast_one]; change qval xs a < qval xs b at hr; linarith
  | ge a b =>
    obtain ⟨fa, hfa, eva⟩ := qval_fits xs sh a; obtain ⟨fb, hfb, evb⟩ := qval_fits xs sh b
    dsimp only [encRQ]; cases h1 : encEQ sh a; cases h2 : encEQ sh b
    rw [h1] at hfa; rw [h2] at hfb; dsimp only at hfa hfb ⊢
    refine ⟨fun x => fb x + ((-1 : ℤ) : ℚ) * fa x, ?_, ?_⟩
    · convert hfb.total (hfa.scale (-1)) using 1 <;> simp only [Nat.add_eq, Nat.cast_add, abs_neg, abs_one, one_mul] <;> ring
    · simp only [Bool.false_eq_true, ↓reduceIte, eva, evb, Int.cast_neg, Int.cast_one]; change qval xs a ≥ qval xs b at hr; linarith
  | gt a b =>
    obtain ⟨fa, hfa, eva⟩ := qval_fits xs sh a; obtain ⟨fb, hfb, evb⟩ := qval_fits xs sh b
    dsimp only [encRQ]; cases h1 : encEQ sh a; cases h2 : encEQ sh b
    rw [h1] at hfa; rw [h2] at hfb; dsimp only at hfa hfb ⊢
    refine ⟨fun x => fb x + ((-1 : ℤ) : ℚ) * fa x, ?_, ?_⟩
    · convert hfb.total (hfa.scale (-1)) using 1 <;> simp only [Nat.add_eq, Nat.cast_add, abs_neg, abs_one, one_mul] <;> ring
    · simp only [↓reduceIte, eva, evb, Int.cast_neg, Int.cast_one]; change qval xs a > qval xs b at hr; linarith
  | eq a b =>
    obtain ⟨fa, hfa, eva⟩ := qval_fits xs sh a; obtain ⟨fb, hfb, evb⟩ := qval_fits xs sh b
    dsimp only [encRQ]; cases h1 : encEQ sh a; cases h2 : encEQ sh b
    rw [h1] at hfa; rw [h2] at hfb; dsimp only at hfa hfb ⊢
    refine ⟨fun x => fa x + ((-1 : ℤ) : ℚ) * fb x, ?_, ?_⟩
    · convert hfa.total (hfb.scale (-1)) using 1 <;> simp only [Nat.add_eq, Nat.cast_add, abs_neg, abs_one, one_mul] <;> ring
    · simp only [Bool.false_eq_true, ↓reduceIte, eva, evb, Int.cast_neg, Int.cast_one]; change qval xs a = qval xs b at hr; linarith
private theorem CanQ_zero (xs : List ℚ) (B : ℤ) : CanQ xs B 0 0 false :=
  ⟨fun _ => 0, .done le_rfl, le_rfl⟩
private theorem CanQ_step {xs : List ℚ} {B : ℤ} {p neg rad : Nat} {st : Bool}
    (hc : CanQ xs B ((p : ℤ) - neg) rad st) {w : Nat} {qr : QRow}
    (hr : CanQ xs B ((qr.p : ℤ) - qr.n) qr.r qr.strict) :
    CanQ xs B
      (((Nat.add p (Nat.mul w qr.p) : Nat) : ℤ) - (Nat.add neg (Nat.mul w qr.n) : Nat))
      (Nat.add rad (Nat.mul w qr.r) : Nat)
      (st || (qr.strict && !Nat.beq w 0)) := by
  obtain ⟨fc, hfc, ufc⟩ := hc
  obtain ⟨fr, hfr, ufr⟩ := hr
  refine ⟨fun x => fc x + ((w : ℤ) : ℚ) * fr x, ?_, ?_⟩
  · convert hfc.total (hfr.scale (w : ℤ)) using 1
    · simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]; ring
    · simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg w)]
  · have hw0 : (0 : ℚ) ≤ ((w : ℤ) : ℚ) := by exact_mod_cast Int.natCast_nonneg w
    cases st with
    | true =>
      simp only [Bool.true_or, ↓reduceIte] at ufc ⊢
      have hle : fr (qinputs xs) ≤ 0 := by
        cases hqs : qr.strict with
        | false => rw [hqs] at ufr; simpa using ufr
        | true => rw [hqs] at ufr; exact le_of_lt (by simpa using ufr)
      have hm : ((w : ℤ) : ℚ) * fr (qinputs xs) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0 hle
      linarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at ufc ⊢
      cases hs : qr.strict with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ufr ⊢
        rw [hs] at ufr; simp only [Bool.false_eq_true, ↓reduceIte] at ufr
        linarith [mul_nonpos_of_nonneg_of_nonpos hw0 ufr]
      | true =>
        rw [hs] at ufr; simp only [↓reduceIte, Bool.true_and] at ufr ⊢
        cases hwb : Nat.beq w 0 with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          linarith [mul_nonpos_of_nonneg_of_nonpos hw0 (le_of_lt ufr)]
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          have hwne : w ≠ 0 := by intro h0; subst h0; simp at hwb
          have hwpos : (0 : ℚ) < ((w : ℤ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hwne
          linarith [mul_neg_of_pos_of_neg hwpos ufr]
private def overNatQ (lim p neg rad : Nat) (st : Bool) : Bool :=
  (Nat.ble (Nat.add neg 1) p && Nat.ble (Nat.add rad p) (Nat.add neg lim)) ||
  (st && Nat.beq p neg && Nat.ble rad lim)
private theorem overNatQ_sound {xs : List ℚ} {sh p neg rad : Nat} {st : Bool}
    (hc : CanQ xs ((2 : ℤ) ^ sh) ((p : ℤ) - neg) rad st)
    (ho : overNatQ (Nat.sub (Nat.shiftLeft 1 sh) 1) p neg rad st = true) : False := by
  have hB : (0 : ℤ) < (2 : ℤ) ^ sh := by positivity
  have hlim : ((Nat.sub (Nat.shiftLeft 1 sh) 1 : Nat) : ℤ) = (2 : ℤ) ^ sh - 1 := by
    have h1 : 1 ≤ (1 <<< sh : Nat) := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.one_le_two_pow
    change (((1 <<< sh) - 1 : Nat) : ℤ) = (2 : ℤ) ^ sh - 1
    rw [Nat.cast_sub h1, Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  obtain ⟨f, hf, uf⟩ := hc
  unfold overNatQ at ho
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq] at ho
  rcases ho with ⟨h1, h2⟩ | ⟨⟨hst, heq⟩, hrad⟩
  · have hpos : (0 : ℤ) < (p : ℤ) - neg := by omega
    have hsmall : (rad : ℤ) + |(p : ℤ) - neg| < (2 : ℤ) ^ sh := by
      rw [abs_of_pos hpos]; omega
    have hz := hf.total ((FitsQ.atom ((2 : ℤ) ^ sh) ((p : ℤ) - neg)).scale (-1))
    have hzero := hz.zero hB (by simpa [abs_neg, abs_one] using hsmall) (by ring) (qinputs xs)
    simp only [qinputs, Int.cast_neg, Int.cast_one, Int.cast_sub, Int.cast_natCast, neg_mul, one_mul, mul_one] at hzero
    have hfval : f (qinputs xs) = (p : ℚ) - (neg : ℚ) := by linarith
    have hqpos : (0 : ℚ) < (p : ℚ) - (neg : ℚ) := by exact_mod_cast hpos
    cases st <;> simp_all <;> linarith
  · subst hst
    have hbal : (p : ℤ) - neg = 0 := by omega
    have hsmall : (rad : ℤ) < (2 : ℤ) ^ sh := by omega
    have hzero := hf.zero hB hsmall hbal (qinputs xs)
    simp only [↓reduceIte] at uf
    linarith
private noncomputable def payLoopQS (g : Store) (sh lim b mask : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool → Bool)
    (fun _ p neg rad st => overNatQ lim p neg rad st)
    (fun _ ih rem p neg rad st =>
      let w := Nat.shiftRight (Nat.land rem mask) 16
      let rem' := Nat.shiftRight rem b
      @Bool.casesOn (fun _ => Bool) (Nat.beq w 0)
        (@QRow.casesOn (fun _ => Bool) (encRQ sh (item (Nat.land rem 511) (g (Nat.land (Nat.shiftRight rem 9) 127))))
          fun rp rn rr rs =>
            ih rem' (Nat.add p (Nat.mul w rp)) (Nat.add neg (Nat.mul w rn)) (Nat.add rad (Nat.mul w rr)) (st || rs))
        (ih rem' p neg rad st))
private theorem payLoopQS_sound {xs : List ℚ} {g : Store} (hg : known xs g) (sh b mask : Nat) :
    ∀ (n rem p neg rad : Nat) (st : Bool),
      CanQ xs ((2 : ℤ) ^ sh) ((p : ℤ) - neg) rad st →
      payLoopQS g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) b mask n rem p neg rad st = true → False
  | 0, _, p, neg, rad, st, hc, hok => overNatQ_sound hc hok
  | n + 1, rem, p, neg, rad, st, hc, hok => by
    change (let w := Nat.shiftRight (Nat.land rem mask) 16
      let rem' := Nat.shiftRight rem b
      @Bool.casesOn (fun _ => Bool) (Nat.beq w 0)
        (@QRow.casesOn (fun _ => Bool) (encRQ sh (item (Nat.land rem 511) (g (Nat.land (Nat.shiftRight rem 9) 127))))
          fun rp rn rr rs =>
            payLoopQS g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) b mask n rem'
              (Nat.add p (Nat.mul w rp)) (Nat.add neg (Nat.mul w rn)) (Nat.add rad (Nat.mul w rr)) (st || rs))
        (payLoopQS g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) b mask n rem' p neg rad st)) = true at hok
    dsimp only at hok
    set w := Nat.shiftRight (Nat.land rem mask) 16
    cases hw : Nat.beq w 0 with
    | true =>
      rw [hw] at hok; exact payLoopQS_sound hg sh b mask n _ p neg rad st hc hok
    | false =>
      rw [hw] at hok
      have hr := encRQ_sound (sh := sh) (loadR (hg (Nat.land (Nat.shiftRight rem 9) 127)) (Nat.land rem 511))
      have hst := CanQ_step hc hr (w := w)
      rw [hw, Bool.not_false, Bool.and_true] at hst
      cases hq : encRQ sh (item (Nat.land rem 511) (g (Nat.land (Nat.shiftRight rem 9) 127))) with
      | mk rp rn rr rs =>
        rw [hq] at hok hst
        exact payLoopQS_sound hg sh b mask n _ _ _ _ _ hst hok
private noncomputable def payLoopQ85 (g : Store) (dict b sh lim : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool → Bool)
    (fun _ p neg rad st => overNatQ lim p neg rad st)
    (fun _ ih k p neg rad st =>
      let odd := Nat.beq (Nat.land k 1) 1
      let pos := Nat.land (Nat.shiftRight k 1) (@Bool.casesOn (fun _ => Nat) odd 65535 63)
      let hi := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) odd 17 7)
      let tag := Nat.land hi 15
      let x := Nat.shiftRight hi 4
      @Bool.casesOn (fun _ => Bool) (Nat.beq tag 0)
        (let t1 := Nat.beq tag 1
         let wd := @Bool.casesOn (fun _ => Nat) t1 (Nat.sub (Nat.sub b 16) (Nat.shiftLeft (Nat.sub tag 2) 1)) (Nat.land x 1023)
         let a := @Bool.casesOn (fun _ => Nat) t1 x (Nat.shiftRight x 10)
         let w := Nat.land a (Nat.sub (Nat.shiftLeft 1 wd) 1)
         let q := Nat.shiftRight a wd
         @Bool.casesOn (fun _ => Bool) (Nat.beq w 0)
           (@QRow.casesOn (fun _ => Bool) (encRQ sh (item (Nat.land pos 511) (g (Nat.land (Nat.shiftRight pos 9) 127))))
             fun rp rn rr rs =>
               ih q (Nat.add p (Nat.mul w rp)) (Nat.add neg (Nat.mul w rn)) (Nat.add rad (Nat.mul w rr)) (st || rs))
           (ih q p neg rad st))
        (let rd := Nat.shiftRight dict (Nat.land x 262143)
         let w := Nat.land (Nat.shiftRight rd 10) (Nat.sub (Nat.shiftLeft 1 (Nat.land rd 1023)) 1)
         let q := Nat.shiftRight x 18
         @Bool.casesOn (fun _ => Bool) (Nat.beq w 0)
           (@QRow.casesOn (fun _ => Bool) (encRQ sh (item (Nat.land pos 511) (g (Nat.land (Nat.shiftRight pos 9) 127))))
             fun rp rn rr rs =>
               ih q (Nat.add p (Nat.mul w rp)) (Nat.add neg (Nat.mul w rn)) (Nat.add rad (Nat.mul w rr)) (st || rs))
           (ih q p neg rad st)))
private theorem payLoopQ85_sound {xs : List ℚ} {g : Store} (hg : known xs g) (dict b sh : Nat) :
    ∀ (n k p neg rad : Nat) (st : Bool),
      CanQ xs ((2 : ℤ) ^ sh) ((p : ℤ) - neg) rad st →
      payLoopQ85 g dict b sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n k p neg rad st = true → False
  | 0, _, p, neg, rad, st, hc, hok => overNatQ_sound hc hok
  | n + 1, k, p, neg, rad, st, hc, hok => by
    change (let odd := Nat.beq (Nat.land k 1) 1
      let pos := Nat.land (Nat.shiftRight k 1) (@Bool.casesOn (fun _ => Nat) odd 65535 63)
      let hi := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) odd 17 7)
      let tag := Nat.land hi 15
      let x := Nat.shiftRight hi 4
      @Bool.casesOn (fun _ => Bool) (Nat.beq tag 0)
        (let t1 := Nat.beq tag 1
         let wd := @Bool.casesOn (fun _ => Nat) t1 (Nat.sub (Nat.sub b 16) (Nat.shiftLeft (Nat.sub tag 2) 1)) (Nat.land x 1023)
         let a := @Bool.casesOn (fun _ => Nat) t1 x (Nat.shiftRight x 10)
         let w := Nat.land a (Nat.sub (Nat.shiftLeft 1 wd) 1)
         let q := Nat.shiftRight a wd
         @Bool.casesOn (fun _ => Bool) (Nat.beq w 0)
           (@QRow.casesOn (fun _ => Bool) (encRQ sh (item (Nat.land pos 511) (g (Nat.land (Nat.shiftRight pos 9) 127))))
             fun rp rn rr rs =>
               payLoopQ85 g dict b sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n q
                 (Nat.add p (Nat.mul w rp)) (Nat.add neg (Nat.mul w rn)) (Nat.add rad (Nat.mul w rr)) (st || rs))
           (payLoopQ85 g dict b sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n q p neg rad st))
        (let rd := Nat.shiftRight dict (Nat.land x 262143)
         let w := Nat.land (Nat.shiftRight rd 10) (Nat.sub (Nat.shiftLeft 1 (Nat.land rd 1023)) 1)
         let q := Nat.shiftRight x 18
         @Bool.casesOn (fun _ => Bool) (Nat.beq w 0)
           (@QRow.casesOn (fun _ => Bool) (encRQ sh (item (Nat.land pos 511) (g (Nat.land (Nat.shiftRight pos 9) 127))))
             fun rp rn rr rs =>
               payLoopQ85 g dict b sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n q
                 (Nat.add p (Nat.mul w rp)) (Nat.add neg (Nat.mul w rn)) (Nat.add rad (Nat.mul w rr)) (st || rs))
           (payLoopQ85 g dict b sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n q p neg rad st))) = true at hok
    dsimp only at hok
    set odd := Nat.beq (Nat.land k 1) 1
    set pos := Nat.land (Nat.shiftRight k 1) (@Bool.casesOn (fun _ => Nat) odd 65535 63)
    set hi := Nat.shiftRight k (@Bool.casesOn (fun _ => Nat) odd 17 7)
    set tag := Nat.land hi 15
    set x := Nat.shiftRight hi 4
    cases ht0 : Nat.beq tag 0 with
    | false =>
      rw [ht0] at hok; dsimp only at hok
      set t1 := Nat.beq tag 1
      set wd := @Bool.casesOn (fun _ => Nat) t1 (Nat.sub (Nat.sub b 16) (Nat.shiftLeft (Nat.sub tag 2) 1)) (Nat.land x 1023)
      set a := @Bool.casesOn (fun _ => Nat) t1 x (Nat.shiftRight x 10)
      set w := Nat.land a (Nat.sub (Nat.shiftLeft 1 wd) 1)
      cases hw : Nat.beq w 0 with
      | true => rw [hw] at hok; exact payLoopQ85_sound hg dict b sh n _ p neg rad st hc hok
      | false =>
        rw [hw] at hok
        have hr := encRQ_sound (sh := sh) (loadR (hg (Nat.land (Nat.shiftRight pos 9) 127)) (Nat.land pos 511))
        have hst := CanQ_step hc hr (w := w)
        rw [hw, Bool.not_false, Bool.and_true] at hst
        cases hq : encRQ sh (item (Nat.land pos 511) (g (Nat.land (Nat.shiftRight pos 9) 127))) with
        | mk rp rn rr rs =>
          rw [hq] at hok hst
          exact payLoopQ85_sound hg dict b sh n _ _ _ _ _ hst hok
    | true =>
      rw [ht0] at hok; dsimp only at hok
      set rd := Nat.shiftRight dict (Nat.land x 262143)
      set w := Nat.land (Nat.shiftRight rd 10) (Nat.sub (Nat.shiftLeft 1 (Nat.land rd 1023)) 1)
      cases hw : Nat.beq w 0 with
      | true => rw [hw] at hok; exact payLoopQ85_sound hg dict b sh n _ p neg rad st hc hok
      | false =>
        rw [hw] at hok
        have hr := encRQ_sound (sh := sh) (loadR (hg (Nat.land (Nat.shiftRight pos 9) 127)) (Nat.land pos 511))
        have hst := CanQ_step hc hr (w := w)
        rw [hw, Bool.not_false, Bool.and_true] at hst
        cases hq : encRQ sh (item (Nat.land pos 511) (g (Nat.land (Nat.shiftRight pos 9) 127))) with
        | mk rp rn rr rs =>
          rw [hq] at hok hst
          exact payLoopQ85_sound hg dict b sh n _ _ _ _ _ hst hok
private def digit76 (sh mask x i : Nat) : Nat :=
 Nat.land (Nat.shiftRight x (Nat.mul sh i)) mask
private def distance76 (x y : Nat) : Nat := Nat.add (Nat.sub x y) (Nat.sub y x)
private def weight76 (sh p neg rp rn data : Nat) : Nat :=
 let tag := Nat.land data 63
 let mask := Nat.sub (Nat.shiftLeft 1 sh) 1
 @Bool.casesOn (fun _ => Nat) (Nat.beq tag 0)
   (Nat.div (distance76 (digit76 sh mask p tag) (digit76 sh mask neg tag))
      (distance76 (digit76 sh mask rp tag) (digit76 sh mask rn tag)))
   (Nat.land (Nat.shiftRight data 16) (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight data 6) 1023)) 1))
private def next76 (data : Nat) : Nat :=
 @Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land data 63) 0)
   (Nat.shiftRight data 6)
   (Nat.shiftRight data (Nat.add 16 (Nat.land (Nat.shiftRight data 6) 1023)))
private def row76 (k : Nat) := Nat.land (Nat.shiftRight k 1)
 (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 1) 1) 65535 63)
private def data76 (k : Nat) := Nat.shiftRight k
 (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land k 1) 1) 17 7)
private noncomputable def pay76 (g : Store) (sh lim : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool → Bool)
    (fun _ p neg rad st => overNatQ lim p neg rad st)
    (fun _ ih k p neg rad st =>
      let pos := row76 k
      let d := data76 k
      @QRow.casesOn (fun _ => Bool) (encRQ sh (item (Nat.land pos 511) (g (Nat.land (Nat.shiftRight pos 9) 127))))
        fun rp rn rr rs =>
          let w := weight76 sh p neg rp rn d
          ih (next76 d) (Nat.add p (Nat.mul w rp)) (Nat.add neg (Nat.mul w rn)) (Nat.add rad (Nat.mul w rr))
             (st || (rs && !Nat.beq w 0)))
private theorem pay76_sound {xs : List ℚ} {g : Store} (hg : known xs g) (sh : Nat) :
    ∀ (n k p neg rad : Nat) (st : Bool),
    CanQ xs ((2 : ℤ)^sh) ((p : ℤ)-neg) rad st →
    pay76 g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n k p neg rad st = true → False
  | 0, _, p, neg, rad, st, hc, hok => overNatQ_sound hc hok
  | n+1, k, p, neg, rad, st, hc, hok => by
    let pos := row76 k
    let d := data76 k
    change (@QRow.casesOn (fun _ => Bool) (encRQ sh (item (Nat.land pos 511) (g (Nat.land (Nat.shiftRight pos 9) 127))))
        fun rp rn rr rs =>
          let w := weight76 sh p neg rp rn d
          pay76 g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n (next76 d) (Nat.add p (Nat.mul w rp)) (Nat.add neg (Nat.mul w rn)) (Nat.add rad (Nat.mul w rr))
             (st || (rs && !Nat.beq w 0))) = true at hok
    have hr := encRQ_sound (sh := sh) (loadR (hg (Nat.land (Nat.shiftRight pos 9) 127)) (Nat.land pos 511))
    cases hq : encRQ sh (item (Nat.land pos 511) (g (Nat.land (Nat.shiftRight pos 9) 127))) with
    | mk rp rn rr rs =>
      rw [hq] at hok hr
      have hst := CanQ_step hc hr (w := weight76 sh p neg rp rn d)
      exact pay76_sound hg sh n _ _ _ _ _ hst hok

noncomputable def valid (size : Nat) (g : Store) : Proof → Bool
 | .s b n k =>
   let sh := Nat.add b 144
   payLoopQS g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 false
 | .pivot u =>
   let sh := Nat.add 144 (Nat.land (Nat.shiftRight u 7) 1023)
   pay76 g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) (Nat.land u 127) (Nat.shiftRight u 17) 0 0 0 false
 | .q85 dict u =>
   let b := Nat.land (Nat.shiftRight u 7) 1023
   let n := Nat.land u 127
   let sh := Nat.add b 144
   payLoopQ85 g dict b sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n (Nat.shiftRight u 17) 0 0 0 false
 | .d i p q => valid size (follow g i false) p && valid size (follow g i true) q
theorem impossible {xs : List ℚ} {g : Store} (p : Proof) (h : known xs g)
    (cert : valid xs.length g p) : False := by
 induction p generalizing g with
 | s b n k =>
   exact payLoopQS_sound h (Nat.add b 144) b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 false (CanQ_zero xs _) cert
 | pivot u =>
   unfold valid at cert
   exact pay76_sound h _ _ _ 0 0 0 false (CanQ_zero xs _) cert
 | q85 dict u =>
   unfold valid at cert
   exact payLoopQ85_sound h dict _ _ _ _ 0 0 0 false (CanQ_zero xs _) cert
 | d i l r ih jh =>
   rw [valid, Bool.and_eq_true] at cert
   exact (choose h i).elim (fun u => ih u cert.1) (fun u => jh u cert.2)
theorem close (xs : List ℚ) (t : RArray Formula) (p : Proof) (h : present xs t)
    (ok : valid xs.length t.get p) : False :=
 impossible p (load h) ok
abbrev l {α : Type} (x : α) : RArray α := .leaf x
abbrev b {α : Type} (i : Nat) (x y : RArray α) : RArray α := .branch i x y
abbrev v := E.v
abbrev k := E.k
abbrev a := E.add
abbrev m := E.mul
abbrev q (e : E) := R.le e (.k 0)
abbrev t (e : E) := R.lt e (.k 0)
abbrev y := Formula.box
abbrev j := Formula.alt
abbrev d := Proof.d
abbrev s := Proof.s
private noncomputable def upd (t : RArray Formula) (i : Nat) (s : Bool) : RArray Formula :=
 @RArray.rec Formula (fun _ => RArray Formula) (fun f => .leaf (pick s f))
  (fun p a b l r => cond (Nat.ble p i) (.branch p a r) (.branch p l b)) t
private theorem chooseT {xs : List ℚ} : ∀ (t : RArray Formula) (i : Nat), present xs t →
    present xs (upd t i false) ∨ present xs (upd t i true) := by
 intro t
 induction t with
 | leaf f =>
   intro i h
   change seen xs f at h
   change seen xs (pick false f) ∨ seen xs (pick true f)
   cases f with
   | box t => exact Or.inl h
   | alt p q => exact h
 | branch p a b l r =>
   intro i h
   change present xs a ∧ present xs b at h
   change present xs (cond (Nat.ble p i) (.branch p a (upd b i false)) (.branch p (upd a i false) b)) ∨
     present xs (cond (Nat.ble p i) (.branch p a (upd b i true)) (.branch p (upd a i true) b))
   cases Nat.ble p i
   · exact (l i h.1).imp (fun u => ⟨u, h.2⟩) (fun u => ⟨u, h.2⟩)
   · exact (r i h.2).imp (fun u => ⟨h.1, u⟩) (fun u => ⟨h.1, u⟩)
private noncomputable def force (x : Nat) (f : Nat → Bool) : Bool :=
 @Nat.rec (fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) x
private theorem force_eq (x : Nat) (f : Nat → Bool) : force x f = f x := by cases x <;> rfl
private noncomputable def rowK (r : R) (f : R → Bool) : Bool :=
 @R.casesOn (fun _ => Bool) r (fun a b => f (.le a b)) (fun a b => f (.lt a b)) (fun a b => f (.ge a b))
  (fun a b => f (.gt a b)) (fun a b => f (.eq a b))
private theorem rowK_eq (r : R) (f : R → Bool) : rowK r f = f r := by cases r <;> rfl
private noncomputable def payF (g : Store) (sh lim : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool → Bool)
    (fun _ p neg rad st => overNatQ lim p neg rad st)
    (fun _ ih k p neg rad st =>
      let pos := row76 k
      let d := data76 k
      force (Nat.land (Nat.shiftRight pos 9) 127) fun j => force (Nat.land pos 511) fun i => rowK (item i (g j)) fun row =>
      @QRow.casesOn (fun _ => Bool) (encRQ sh row)
        fun rp rn rr rs =>
          force (weight76 sh p neg rp rn d) fun w =>
          force (Nat.add p (Nat.mul w rp)) fun p' =>
          force (Nat.add neg (Nat.mul w rn)) fun n' =>
          force (Nat.add rad (Nat.mul w rr)) fun r' =>
          force (next76 d) fun k' =>
          @Bool.casesOn (fun _ => Bool) (st || (rs && !Nat.beq w 0)) (ih k' p' n' r' false) (ih k' p' n' r' true))
private theorem payF_sound {xs : List ℚ} {g : Store} (hg : known xs g) (sh : Nat) :
    ∀ (n k p neg rad : Nat) (st : Bool),
    CanQ xs ((2 : ℤ)^sh) ((p : ℤ)-neg) rad st →
    payF g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n k p neg rad st = true → False
  | 0, _, p, neg, rad, st, hc, hok => overNatQ_sound hc hok
  | n+1, k, p, neg, rad, st, hc, hok => by
    let pos := row76 k
    let d := data76 k
    change (force (Nat.land (Nat.shiftRight pos 9) 127) fun j => force (Nat.land pos 511) fun i => rowK (item i (g j)) fun row =>
      @QRow.casesOn (fun _ => Bool) (encRQ sh row)
        fun rp rn rr rs =>
          force (weight76 sh p neg rp rn d) fun w =>
          force (Nat.add p (Nat.mul w rp)) fun p' =>
          force (Nat.add neg (Nat.mul w rn)) fun n' =>
          force (Nat.add rad (Nat.mul w rr)) fun r' =>
          force (next76 d) fun k' =>
          @Bool.casesOn (fun _ => Bool) (st || (rs && !Nat.beq w 0))
            (payF g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n k' p' n' r' false)
            (payF g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n k' p' n' r' true)) = true at hok
    simp only [force_eq, rowK_eq] at hok
    have hr := encRQ_sound (sh := sh) (loadR (hg (Nat.land (Nat.shiftRight pos 9) 127)) (Nat.land pos 511))
    cases hq : encRQ sh (item (Nat.land pos 511) (g (Nat.land (Nat.shiftRight pos 9) 127))) with
    | mk rp rn rr rs =>
      rw [hq] at hok hr
      have hst : CanQ xs ((2 : ℤ)^sh)
          (((Nat.add p (Nat.mul (weight76 sh p neg rp rn d) rp) : Nat) : ℤ) - (Nat.add neg (Nat.mul (weight76 sh p neg rp rn d) rn) : Nat))
          (Nat.add rad (Nat.mul (weight76 sh p neg rp rn d) rr) : Nat)
          (st || (rs && !Nat.beq (weight76 sh p neg rp rn d) 0)) :=
        CanQ_step hc hr (w := weight76 sh p neg rp rn d)
      have hok2 : (@Bool.casesOn (fun _ => Bool) (st || (rs && !Nat.beq (weight76 sh p neg rp rn d) 0))
          (payF g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n (next76 d) (Nat.add p (Nat.mul (weight76 sh p neg rp rn d) rp))
            (Nat.add neg (Nat.mul (weight76 sh p neg rp rn d) rn)) (Nat.add rad (Nat.mul (weight76 sh p neg rp rn d) rr)) false)
          (payF g sh (Nat.sub (Nat.shiftLeft 1 sh) 1) n (next76 d) (Nat.add p (Nat.mul (weight76 sh p neg rp rn d) rp))
            (Nat.add neg (Nat.mul (weight76 sh p neg rp rn d) rn)) (Nat.add rad (Nat.mul (weight76 sh p neg rp rn d) rr)) true)) = true := hok
      generalize (st || (rs && !Nat.beq (weight76 sh p neg rp rn d) 0)) = B at hok2 hst
      cases B
      · exact payF_sound hg sh n _ _ _ _ _ hst hok2
      · exact payF_sound hg sh n _ _ _ _ _ hst hok2
noncomputable def validQF (t : RArray Formula) (p : Proof) : Bool :=
 @Proof.rec (fun _ => RArray Formula → Bool) (fun _ _ _ _ => false)
  (fun i _ _ l r t => l (upd t i false) && r (upd t i true))
  (fun _ _ _ => false)
  (fun u t => payF t.get 480 (Nat.sub (Nat.shiftLeft 1 480) 1) (Nat.land u 127) (Nat.shiftRight u 17) 0 0 0 false) p t
private theorem impQF {xs : List ℚ} (p : Proof) : ∀ (t : RArray Formula), present xs t → validQF t p = true → False := by
 induction p with
 | s b n k => intro t _ c; exact Bool.false_ne_true c
 | pivot u => intro t h c; exact payF_sound (load h) 480 _ _ 0 0 0 false (CanQ_zero xs _) c
 | q85 dict u => intro t _ c; exact Bool.false_ne_true c
 | d i l r ih jh =>
   intro t h c
   have c' : (validQF (upd t i false) l && validQF (upd t i true) r) = true := c
   rw [Bool.and_eq_true] at c'
   exact (chooseT t i h).elim (fun u => ih _ u c'.1) (fun u => jh _ u c'.2)
theorem closeQF (xs : List ℚ) (t : RArray Formula) (p : Proof) (h : present xs t)
    (ok : validQF t p = true) : False := impQF p t h ok
theorem ubQF (xs : List ℚ) (t : RArray Formula) (p : Proof)
    (ok : validQF t p = true) (h : present xs t) : False := impQF p t h ok
theorem zAP0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20:Prop} (r:((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧p6)∧(p7∧(p8∧p9))))∧(((p10∧p11)∧(p12∧(p13∧p14)))∧((p15∧(p16∧p17))∧(p18∧(p19∧p20)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 =>r ⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,p6⟩,⟨p7,⟨p8,p9⟩⟩⟩⟩,⟨⟨⟨p10,p11⟩,⟨p12,⟨p13,p14⟩⟩⟩,⟨⟨p15,⟨p16,p17⟩⟩,⟨p18,⟨p19,p20⟩⟩⟩⟩⟩
theorem zAP1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21:Prop} (r:((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧(p6∧p7))∧(p8∧(p9∧p10))))∧(((p11∧p12)∧(p13∧(p14∧p15)))∧((p16∧(p17∧p18))∧(p19∧(p20∧p21)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 =>r ⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,⟨p6,p7⟩⟩,⟨p8,⟨p9,p10⟩⟩⟩⟩,⟨⟨⟨p11,p12⟩,⟨p13,⟨p14,p15⟩⟩⟩,⟨⟨p16,⟨p17,p18⟩⟩,⟨p19,⟨p20,p21⟩⟩⟩⟩⟩
theorem zAP2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19:Prop} (r:((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧p6)∧(p7∧(p8∧p9))))∧(((p10∧p11)∧(p12∧(p13∧p14)))∧((p15∧p16)∧(p17∧(p18∧p19)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 =>r ⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,p6⟩,⟨p7,⟨p8,p9⟩⟩⟩⟩,⟨⟨⟨p10,p11⟩,⟨p12,⟨p13,p14⟩⟩⟩,⟨⟨p15,p16⟩,⟨p17,⟨p18,p19⟩⟩⟩⟩⟩
theorem zAP3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22:Prop} (r:((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧(p6∧p7))∧(p8∧(p9∧p10))))∧(((p11∧(p12∧p13))∧(p14∧(p15∧p16)))∧((p17∧(p18∧p19))∧(p20∧(p21∧p22)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 =>r ⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,⟨p6,p7⟩⟩,⟨p8,⟨p9,p10⟩⟩⟩⟩,⟨⟨⟨p11,⟨p12,p13⟩⟩,⟨p14,⟨p15,p16⟩⟩⟩,⟨⟨p17,⟨p18,p19⟩⟩,⟨p20,⟨p21,p22⟩⟩⟩⟩⟩
theorem zAP4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18:Prop} (r:((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧(p7∧p8))))∧(((p9∧p10)∧(p11∧(p12∧p13)))∧((p14∧p15)∧(p16∧(p17∧p18)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 =>r ⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,⟨p7,p8⟩⟩⟩⟩,⟨⟨⟨p9,p10⟩,⟨p11,⟨p12,p13⟩⟩⟩,⟨⟨p14,p15⟩,⟨p16,⟨p17,p18⟩⟩⟩⟩⟩
theorem zAP5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23:Prop} (r:((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧(p9∧(p10∧p11))))∧(((p12∧(p13∧p14))∧(p15∧(p16∧p17)))∧((p18∧(p19∧p20))∧(p21∧(p22∧p23)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 =>r ⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨p9,⟨p10,p11⟩⟩⟩⟩,⟨⟨⟨p12,⟨p13,p14⟩⟩,⟨p15,⟨p16,p17⟩⟩⟩,⟨⟨p18,⟨p19,p20⟩⟩,⟨p21,⟨p22,p23⟩⟩⟩⟩⟩
theorem zAP6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26:Prop} (r:((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧((p9∧p10)∧(p11∧p12))))∧(((p13∧(p14∧p15))∧((p16∧p17)∧(p18∧p19)))∧((p20∧(p21∧p22))∧((p23∧p24)∧(p25∧p26)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 =>r ⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨⟨p9,p10⟩,⟨p11,p12⟩⟩⟩⟩,⟨⟨⟨p13,⟨p14,p15⟩⟩,⟨⟨p16,p17⟩,⟨p18,p19⟩⟩⟩,⟨⟨p20,⟨p21,p22⟩⟩,⟨⟨p23,p24⟩,⟨p25,p26⟩⟩⟩⟩⟩
theorem zAP7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27:Prop} (r:((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧((p7∧(p8∧p9))∧((p10∧p11)∧(p12∧p13))))∧(((p14∧(p15∧p16))∧((p17∧p18)∧(p19∧p20)))∧((p21∧(p22∧p23))∧((p24∧p25)∧(p26∧p27)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 =>r ⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨p7,⟨p8,p9⟩⟩,⟨⟨p10,p11⟩,⟨p12,p13⟩⟩⟩⟩,⟨⟨⟨p14,⟨p15,p16⟩⟩,⟨⟨p17,p18⟩,⟨p19,p20⟩⟩⟩,⟨⟨p21,⟨p22,p23⟩⟩,⟨⟨p24,p25⟩,⟨p26,p27⟩⟩⟩⟩⟩
theorem zAP8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24:Prop} (r:((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧(p9∧(p10∧p11))))∧(((p12∧(p13∧p14))∧(p15∧(p16∧p17)))∧((p18∧(p19∧p20))∧((p21∧p22)∧(p23∧p24)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 =>r ⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨p9,⟨p10,p11⟩⟩⟩⟩,⟨⟨⟨p12,⟨p13,p14⟩⟩,⟨p15,⟨p16,p17⟩⟩⟩,⟨⟨p18,⟨p19,p20⟩⟩,⟨⟨p21,p22⟩,⟨p23,p24⟩⟩⟩⟩⟩
theorem zAP9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25:Prop} (r:((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧((p9∧p10)∧(p11∧p12))))∧(((p13∧(p14∧p15))∧(p16∧(p17∧p18)))∧((p19∧(p20∧p21))∧((p22∧p23)∧(p24∧p25)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 =>r ⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨⟨p9,p10⟩,⟨p11,p12⟩⟩⟩⟩,⟨⟨⟨p13,⟨p14,p15⟩⟩,⟨p16,⟨p17,p18⟩⟩⟩,⟨⟨p19,⟨p20,p21⟩⟩,⟨⟨p22,p23⟩,⟨p24,p25⟩⟩⟩⟩⟩
theorem zAP10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25:Prop} (r:(((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧(p9∧(p10∧p11))))∧(((p12∧(p13∧p14))∧(p15∧(p16∧p17)))∧((p18∧(p19∧p20))∧((p21∧p22)∧(p23∧p24)))))∧p25)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨p9,⟨p10,p11⟩⟩⟩⟩,⟨⟨⟨p12,⟨p13,p14⟩⟩,⟨p15,⟨p16,p17⟩⟩⟩,⟨⟨p18,⟨p19,p20⟩⟩,⟨⟨p21,p22⟩,⟨p23,p24⟩⟩⟩⟩⟩,p25⟩
theorem zAP11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24:Prop} (r:(((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧(p9∧(p10∧p11))))∧(((p12∧(p13∧p14))∧(p15∧(p16∧p17)))∧((p18∧(p19∧p20))∧(p21∧(p22∧p23)))))∧p24)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨p9,⟨p10,p11⟩⟩⟩⟩,⟨⟨⟨p12,⟨p13,p14⟩⟩,⟨p15,⟨p16,p17⟩⟩⟩,⟨⟨p18,⟨p19,p20⟩⟩,⟨p21,⟨p22,p23⟩⟩⟩⟩⟩,p24⟩
theorem zAP12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28:Prop} (r:((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧((p7∧(p8∧p9))∧((p10∧p11)∧(p12∧p13))))∧(((p14∧(p15∧p16))∧((p17∧p18)∧(p19∧p20)))∧(((p21∧p22)∧(p23∧p24))∧((p25∧p26)∧(p27∧p28)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 =>r ⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨p7,⟨p8,p9⟩⟩,⟨⟨p10,p11⟩,⟨p12,p13⟩⟩⟩⟩,⟨⟨⟨p14,⟨p15,p16⟩⟩,⟨⟨p17,p18⟩,⟨p19,p20⟩⟩⟩,⟨⟨⟨p21,p22⟩,⟨p23,p24⟩⟩,⟨⟨p25,p26⟩,⟨p27,p28⟩⟩⟩⟩⟩
theorem zAP13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26:Prop} (r:(((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧((p9∧p10)∧(p11∧p12))))∧(((p13∧(p14∧p15))∧(p16∧(p17∧p18)))∧((p19∧(p20∧p21))∧((p22∧p23)∧(p24∧p25)))))∧p26)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨⟨p9,p10⟩,⟨p11,p12⟩⟩⟩⟩,⟨⟨⟨p13,⟨p14,p15⟩⟩,⟨p16,⟨p17,p18⟩⟩⟩,⟨⟨p19,⟨p20,p21⟩⟩,⟨⟨p22,p23⟩,⟨p24,p25⟩⟩⟩⟩⟩,p26⟩
theorem zAP14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22:Prop} (r:(((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧(p6∧p7))∧(p8∧(p9∧p10))))∧(((p11∧p12)∧(p13∧(p14∧p15)))∧((p16∧(p17∧p18))∧(p19∧(p20∧p21)))))∧p22)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 =>r ⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,⟨p6,p7⟩⟩,⟨p8,⟨p9,p10⟩⟩⟩⟩,⟨⟨⟨p11,p12⟩,⟨p13,⟨p14,p15⟩⟩⟩,⟨⟨p16,⟨p17,p18⟩⟩,⟨p19,⟨p20,p21⟩⟩⟩⟩⟩,p22⟩
theorem zAP15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27:Prop} (r:(((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧((p9∧p10)∧(p11∧p12))))∧(((p13∧(p14∧p15))∧((p16∧p17)∧(p18∧p19)))∧((p20∧(p21∧p22))∧((p23∧p24)∧(p25∧p26)))))∧p27)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨⟨p9,p10⟩,⟨p11,p12⟩⟩⟩⟩,⟨⟨⟨p13,⟨p14,p15⟩⟩,⟨⟨p16,p17⟩,⟨p18,p19⟩⟩⟩,⟨⟨p20,⟨p21,p22⟩⟩,⟨⟨p23,p24⟩,⟨p25,p26⟩⟩⟩⟩⟩,p27⟩
theorem zAP16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28:Prop} (r:(((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧((p9∧p10)∧(p11∧p12))))∧(((p13∧(p14∧p15))∧((p16∧p17)∧(p18∧p19)))∧((p20∧(p21∧p22))∧((p23∧p24)∧(p25∧p26)))))∧(p27∧p28))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨⟨p9,p10⟩,⟨p11,p12⟩⟩⟩⟩,⟨⟨⟨p13,⟨p14,p15⟩⟩,⟨⟨p16,p17⟩,⟨p18,p19⟩⟩⟩,⟨⟨p20,⟨p21,p22⟩⟩,⟨⟨p23,p24⟩,⟨p25,p26⟩⟩⟩⟩⟩,⟨p27,p28⟩⟩
theorem zAP17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27:Prop} (r:(((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧((p9∧p10)∧(p11∧p12))))∧(((p13∧(p14∧p15))∧(p16∧(p17∧p18)))∧((p19∧(p20∧p21))∧((p22∧p23)∧(p24∧p25)))))∧(p26∧p27))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨⟨p9,p10⟩,⟨p11,p12⟩⟩⟩⟩,⟨⟨⟨p13,⟨p14,p15⟩⟩,⟨p16,⟨p17,p18⟩⟩⟩,⟨⟨p19,⟨p20,p21⟩⟩,⟨⟨p22,p23⟩,⟨p24,p25⟩⟩⟩⟩⟩,⟨p26,p27⟩⟩
theorem zAP18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29:Prop} (r:(((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧((p7∧(p8∧p9))∧((p10∧p11)∧(p12∧p13))))∧(((p14∧(p15∧p16))∧((p17∧p18)∧(p19∧p20)))∧((p21∧(p22∧p23))∧((p24∧p25)∧(p26∧p27)))))∧(p28∧p29))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨p7,⟨p8,p9⟩⟩,⟨⟨p10,p11⟩,⟨p12,p13⟩⟩⟩⟩,⟨⟨⟨p14,⟨p15,p16⟩⟩,⟨⟨p17,p18⟩,⟨p19,p20⟩⟩⟩,⟨⟨p21,⟨p22,p23⟩⟩,⟨⟨p24,p25⟩,⟨p26,p27⟩⟩⟩⟩⟩,⟨p28,p29⟩⟩
theorem zAP19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33:Prop} (r:((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧p15))))∧((((p16∧p17)∧(p18∧p19))∧((p20∧p21)∧(p22∧p23)))∧(((p24∧p25)∧(p26∧p27))∧((p28∧p29)∧(p30∧(p31∧p32))))))∧p33)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,p15⟩⟩⟩⟩,⟨⟨⟨⟨p16,p17⟩,⟨p18,p19⟩⟩,⟨⟨p20,p21⟩,⟨p22,p23⟩⟩⟩,⟨⟨⟨p24,p25⟩,⟨p26,p27⟩⟩,⟨⟨p28,p29⟩,⟨p30,⟨p31,p32⟩⟩⟩⟩⟩⟩,p33⟩
theorem zAP20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23:Prop} (r:(((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧(p6∧p7))∧(p8∧(p9∧p10))))∧(((p11∧(p12∧p13))∧(p14∧(p15∧p16)))∧((p17∧(p18∧p19))∧(p20∧(p21∧p22)))))∧p23)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 =>r ⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,⟨p6,p7⟩⟩,⟨p8,⟨p9,p10⟩⟩⟩⟩,⟨⟨⟨p11,⟨p12,p13⟩⟩,⟨p14,⟨p15,p16⟩⟩⟩,⟨⟨p17,⟨p18,p19⟩⟩,⟨p20,⟨p21,p22⟩⟩⟩⟩⟩,p23⟩
theorem zAP21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36:Prop} (r:((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧(p7∧p8))))∧(((p9∧p10)∧(p11∧p12))∧((p13∧p14)∧(p15∧(p16∧p17)))))∧((((p18∧p19)∧(p20∧p21))∧((p22∧p23)∧(p24∧(p25∧p26))))∧(((p27∧p28)∧(p29∧p30))∧((p31∧p32)∧(p33∧(p34∧p35))))))∧p36)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,⟨p7,p8⟩⟩⟩⟩,⟨⟨⟨p9,p10⟩,⟨p11,p12⟩⟩,⟨⟨p13,p14⟩,⟨p15,⟨p16,p17⟩⟩⟩⟩⟩,⟨⟨⟨⟨p18,p19⟩,⟨p20,p21⟩⟩,⟨⟨p22,p23⟩,⟨p24,⟨p25,p26⟩⟩⟩⟩,⟨⟨⟨p27,p28⟩,⟨p29,p30⟩⟩,⟨⟨p31,p32⟩,⟨p33,⟨p34,p35⟩⟩⟩⟩⟩⟩,p36⟩
theorem zAP22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28:Prop} (r:((((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧((p9∧p10)∧(p11∧p12))))∧(((p13∧(p14∧p15))∧(p16∧(p17∧p18)))∧((p19∧(p20∧p21))∧((p22∧p23)∧(p24∧p25)))))∧p26)∧(p27∧p28))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨⟨p9,p10⟩,⟨p11,p12⟩⟩⟩⟩,⟨⟨⟨p13,⟨p14,p15⟩⟩,⟨p16,⟨p17,p18⟩⟩⟩,⟨⟨p19,⟨p20,p21⟩⟩,⟨⟨p22,p23⟩,⟨p24,p25⟩⟩⟩⟩⟩,p26⟩,⟨p27,p28⟩⟩
theorem zAP23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21:Prop} (r:(((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧p6)∧(p7∧(p8∧p9))))∧(((p10∧p11)∧(p12∧(p13∧p14)))∧((p15∧(p16∧p17))∧(p18∧(p19∧p20)))))∧p21)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 =>r ⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,p6⟩,⟨p7,⟨p8,p9⟩⟩⟩⟩,⟨⟨⟨p10,p11⟩,⟨p12,⟨p13,p14⟩⟩⟩,⟨⟨p15,⟨p16,p17⟩⟩,⟨p18,⟨p19,p20⟩⟩⟩⟩⟩,p21⟩
theorem zAP24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25:Prop} (r:(((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧(p9∧(p10∧p11))))∧(((p12∧(p13∧p14))∧(p15∧(p16∧p17)))∧((p18∧(p19∧p20))∧(p21∧(p22∧p23)))))∧(p24∧p25))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨p9,⟨p10,p11⟩⟩⟩⟩,⟨⟨⟨p12,⟨p13,p14⟩⟩,⟨p15,⟨p16,p17⟩⟩⟩,⟨⟨p18,⟨p19,p20⟩⟩,⟨p21,⟨p22,p23⟩⟩⟩⟩⟩,⟨p24,p25⟩⟩
theorem zAP25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26:Prop} (r:(((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧(p9∧(p10∧p11))))∧(((p12∧(p13∧p14))∧(p15∧(p16∧p17)))∧((p18∧(p19∧p20))∧((p21∧p22)∧(p23∧p24)))))∧(p25∧p26))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨p9,⟨p10,p11⟩⟩⟩⟩,⟨⟨⟨p12,⟨p13,p14⟩⟩,⟨p15,⟨p16,p17⟩⟩⟩,⟨⟨p18,⟨p19,p20⟩⟩,⟨⟨p21,p22⟩,⟨p23,p24⟩⟩⟩⟩⟩,⟨p25,p26⟩⟩
theorem zAP26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35:Prop} (r:((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧(p15∧p16)))))∧((((p17∧p18)∧(p19∧p20))∧((p21∧p22)∧(p23∧(p24∧p25))))∧(((p26∧p27)∧(p28∧p29))∧((p30∧p31)∧(p32∧(p33∧p34))))))∧p35)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,⟨p15,p16⟩⟩⟩⟩⟩,⟨⟨⟨⟨p17,p18⟩,⟨p19,p20⟩⟩,⟨⟨p21,p22⟩,⟨p23,⟨p24,p25⟩⟩⟩⟩,⟨⟨⟨p26,p27⟩,⟨p28,p29⟩⟩,⟨⟨p30,p31⟩,⟨p32,⟨p33,p34⟩⟩⟩⟩⟩⟩,p35⟩
theorem zAP27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33:Prop} (r:((((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧(((p7∧p8)∧(p9∧p10))∧((p11∧p12)∧(p13∧p14))))∧(((p15∧(p16∧p17))∧((p18∧p19)∧(p20∧p21)))∧(((p22∧p23)∧(p24∧p25))∧((p26∧p27)∧(p28∧p29)))))∧p30)∧(p31∧(p32∧p33)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨⟨p7,p8⟩,⟨p9,p10⟩⟩,⟨⟨p11,p12⟩,⟨p13,p14⟩⟩⟩⟩,⟨⟨⟨p15,⟨p16,p17⟩⟩,⟨⟨p18,p19⟩,⟨p20,p21⟩⟩⟩,⟨⟨⟨p22,p23⟩,⟨p24,p25⟩⟩,⟨⟨p26,p27⟩,⟨p28,p29⟩⟩⟩⟩⟩,p30⟩,⟨p31,⟨p32,p33⟩⟩⟩
theorem zAP28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36:Prop} (r:(((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧p15))))∧((((p16∧p17)∧(p18∧p19))∧((p20∧p21)∧(p22∧p23)))∧(((p24∧p25)∧(p26∧p27))∧((p28∧p29)∧(p30∧(p31∧p32))))))∧p33)∧(p34∧(p35∧p36)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,p15⟩⟩⟩⟩,⟨⟨⟨⟨p16,p17⟩,⟨p18,p19⟩⟩,⟨⟨p20,p21⟩,⟨p22,p23⟩⟩⟩,⟨⟨⟨p24,p25⟩,⟨p26,p27⟩⟩,⟨⟨p28,p29⟩,⟨p30,⟨p31,p32⟩⟩⟩⟩⟩⟩,p33⟩,⟨p34,⟨p35,p36⟩⟩⟩
theorem zAP29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17:Prop} (r:((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧(p7∧p8))))∧(((p9∧p10)∧(p11∧p12))∧((p13∧p14)∧(p15∧(p16∧p17)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 =>r ⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,⟨p7,p8⟩⟩⟩⟩,⟨⟨⟨p9,p10⟩,⟨p11,p12⟩⟩,⟨⟨p13,p14⟩,⟨p15,⟨p16,p17⟩⟩⟩⟩⟩
theorem zAP30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29:Prop} (r:((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧(((p7∧p8)∧(p9∧p10))∧((p11∧p12)∧(p13∧p14))))∧(((p15∧(p16∧p17))∧((p18∧p19)∧(p20∧p21)))∧(((p22∧p23)∧(p24∧p25))∧((p26∧p27)∧(p28∧p29)))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 =>r ⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨⟨p7,p8⟩,⟨p9,p10⟩⟩,⟨⟨p11,p12⟩,⟨p13,p14⟩⟩⟩⟩,⟨⟨⟨p15,⟨p16,p17⟩⟩,⟨⟨p18,p19⟩,⟨p20,p21⟩⟩⟩,⟨⟨⟨p22,p23⟩,⟨p24,p25⟩⟩,⟨⟨p26,p27⟩,⟨p28,p29⟩⟩⟩⟩⟩
theorem zAP31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24:Prop} (r:(((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧(p6∧p7))∧(p8∧(p9∧p10))))∧(((p11∧(p12∧p13))∧(p14∧(p15∧p16)))∧((p17∧(p18∧p19))∧(p20∧(p21∧p22)))))∧(p23∧p24))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 =>r ⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,⟨p6,p7⟩⟩,⟨p8,⟨p9,p10⟩⟩⟩⟩,⟨⟨⟨p11,⟨p12,p13⟩⟩,⟨p14,⟨p15,p16⟩⟩⟩,⟨⟨p17,⟨p18,p19⟩⟩,⟨p20,⟨p21,p22⟩⟩⟩⟩⟩,⟨p23,p24⟩⟩
theorem zAP32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30:Prop} (r:(((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧((p7∧(p8∧p9))∧((p10∧p11)∧(p12∧p13))))∧(((p14∧(p15∧p16))∧((p17∧p18)∧(p19∧p20)))∧(((p21∧p22)∧(p23∧p24))∧((p25∧p26)∧(p27∧p28)))))∧(p29∧p30))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨p7,⟨p8,p9⟩⟩,⟨⟨p10,p11⟩,⟨p12,p13⟩⟩⟩⟩,⟨⟨⟨p14,⟨p15,p16⟩⟩,⟨⟨p17,p18⟩,⟨p19,p20⟩⟩⟩,⟨⟨⟨p21,p22⟩,⟨p23,p24⟩⟩,⟨⟨p25,p26⟩,⟨p27,p28⟩⟩⟩⟩⟩,⟨p29,p30⟩⟩
theorem zAP33 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31:Prop} (r:(((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧(((p7∧p8)∧(p9∧p10))∧((p11∧p12)∧(p13∧p14))))∧((((p15∧p16)∧(p17∧p18))∧((p19∧p20)∧(p21∧p22)))∧(((p23∧p24)∧(p25∧p26))∧((p27∧p28)∧(p29∧p30)))))∧p31)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨⟨p7,p8⟩,⟨p9,p10⟩⟩,⟨⟨p11,p12⟩,⟨p13,p14⟩⟩⟩⟩,⟨⟨⟨⟨p15,p16⟩,⟨p17,p18⟩⟩,⟨⟨p19,p20⟩,⟨p21,p22⟩⟩⟩,⟨⟨⟨p23,p24⟩,⟨p25,p26⟩⟩,⟨⟨p27,p28⟩,⟨p29,p30⟩⟩⟩⟩⟩,p31⟩
theorem zAP34 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26:Prop} (r:((((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧(p9∧(p10∧p11))))∧(((p12∧(p13∧p14))∧(p15∧(p16∧p17)))∧((p18∧(p19∧p20))∧(p21∧(p22∧p23)))))∧p24)∧(p25∧p26))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨p9,⟨p10,p11⟩⟩⟩⟩,⟨⟨⟨p12,⟨p13,p14⟩⟩,⟨p15,⟨p16,p17⟩⟩⟩,⟨⟨p18,⟨p19,p20⟩⟩,⟨p21,⟨p22,p23⟩⟩⟩⟩⟩,p24⟩,⟨p25,p26⟩⟩
theorem zAP35 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27:Prop} (r:((((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧(p9∧(p10∧p11))))∧(((p12∧(p13∧p14))∧(p15∧(p16∧p17)))∧((p18∧(p19∧p20))∧((p21∧p22)∧(p23∧p24)))))∧p25)∧(p26∧p27))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨p9,⟨p10,p11⟩⟩⟩⟩,⟨⟨⟨p12,⟨p13,p14⟩⟩,⟨p15,⟨p16,p17⟩⟩⟩,⟨⟨p18,⟨p19,p20⟩⟩,⟨⟨p21,p22⟩,⟨p23,p24⟩⟩⟩⟩⟩,p25⟩,⟨p26,p27⟩⟩
theorem zAP36 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32:Prop} (r:((((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧((p7∧(p8∧p9))∧((p10∧p11)∧(p12∧p13))))∧(((p14∧(p15∧p16))∧((p17∧p18)∧(p19∧p20)))∧(((p21∧p22)∧(p23∧p24))∧((p25∧p26)∧(p27∧p28)))))∧p29)∧(p30∧(p31∧p32)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨p7,⟨p8,p9⟩⟩,⟨⟨p10,p11⟩,⟨p12,p13⟩⟩⟩⟩,⟨⟨⟨p14,⟨p15,p16⟩⟩,⟨⟨p17,p18⟩,⟨p19,p20⟩⟩⟩,⟨⟨⟨p21,p22⟩,⟨p23,p24⟩⟩,⟨⟨p25,p26⟩,⟨p27,p28⟩⟩⟩⟩⟩,p29⟩,⟨p30,⟨p31,p32⟩⟩⟩
theorem zAP37 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33:Prop} (r:((((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧(((p7∧p8)∧(p9∧p10))∧((p11∧p12)∧(p13∧p14))))∧((((p15∧p16)∧(p17∧p18))∧((p19∧p20)∧(p21∧p22)))∧(((p23∧p24)∧(p25∧p26))∧((p27∧p28)∧(p29∧p30)))))∧p31)∧(p32∧p33))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨⟨p7,p8⟩,⟨p9,p10⟩⟩,⟨⟨p11,p12⟩,⟨p13,p14⟩⟩⟩⟩,⟨⟨⟨⟨p15,p16⟩,⟨p17,p18⟩⟩,⟨⟨p19,p20⟩,⟨p21,p22⟩⟩⟩,⟨⟨⟨p23,p24⟩,⟨p25,p26⟩⟩,⟨⟨p27,p28⟩,⟨p29,p30⟩⟩⟩⟩⟩,p31⟩,⟨p32,p33⟩⟩
theorem zAP38 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13:Prop} (r:(((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧((p7∧(p8∧p9))∧((p10∧p11)∧(p12∧p13))))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 =>r ⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨p7,⟨p8,p9⟩⟩,⟨⟨p10,p11⟩,⟨p12,p13⟩⟩⟩⟩
theorem zAP39 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29:Prop} (r:(((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧((p7∧(p8∧p9))∧((p10∧p11)∧(p12∧p13))))∧(((p14∧(p15∧p16))∧((p17∧p18)∧(p19∧p20)))∧(((p21∧p22)∧(p23∧p24))∧((p25∧p26)∧(p27∧p28)))))∧p29)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨p7,⟨p8,p9⟩⟩,⟨⟨p10,p11⟩,⟨p12,p13⟩⟩⟩⟩,⟨⟨⟨p14,⟨p15,p16⟩⟩,⟨⟨p17,p18⟩,⟨p19,p20⟩⟩⟩,⟨⟨⟨p21,p22⟩,⟨p23,p24⟩⟩,⟨⟨p25,p26⟩,⟨p27,p28⟩⟩⟩⟩⟩,p29⟩
theorem zAP40 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31:Prop} (r:(((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧(((p7∧p8)∧(p9∧p10))∧((p11∧p12)∧(p13∧p14))))∧(((p15∧(p16∧p17))∧((p18∧p19)∧(p20∧p21)))∧(((p22∧p23)∧(p24∧p25))∧((p26∧p27)∧(p28∧p29)))))∧(p30∧p31))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨⟨p7,p8⟩,⟨p9,p10⟩⟩,⟨⟨p11,p12⟩,⟨p13,p14⟩⟩⟩⟩,⟨⟨⟨p15,⟨p16,p17⟩⟩,⟨⟨p18,p19⟩,⟨p20,p21⟩⟩⟩,⟨⟨⟨p22,p23⟩,⟨p24,p25⟩⟩,⟨⟨p26,p27⟩,⟨p28,p29⟩⟩⟩⟩⟩,⟨p30,p31⟩⟩
theorem zAP41 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32:Prop} (r:(((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧(((p7∧p8)∧(p9∧p10))∧((p11∧p12)∧(p13∧p14))))∧((((p15∧p16)∧(p17∧p18))∧((p19∧p20)∧(p21∧p22)))∧(((p23∧p24)∧(p25∧p26))∧((p27∧p28)∧(p29∧p30)))))∧(p31∧p32))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨⟨p7,p8⟩,⟨p9,p10⟩⟩,⟨⟨p11,p12⟩,⟨p13,p14⟩⟩⟩⟩,⟨⟨⟨⟨p15,p16⟩,⟨p17,p18⟩⟩,⟨⟨p19,p20⟩,⟨p21,p22⟩⟩⟩,⟨⟨⟨p23,p24⟩,⟨p25,p26⟩⟩,⟨⟨p27,p28⟩,⟨p29,p30⟩⟩⟩⟩⟩,⟨p31,p32⟩⟩
theorem zAP42 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32:Prop} (r:((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧p15))))∧((((p16∧p17)∧(p18∧p19))∧((p20∧p21)∧(p22∧p23)))∧(((p24∧p25)∧(p26∧p27))∧((p28∧p29)∧(p30∧p31)))))∧p32)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,p15⟩⟩⟩⟩,⟨⟨⟨⟨p16,p17⟩,⟨p18,p19⟩⟩,⟨⟨p20,p21⟩,⟨p22,p23⟩⟩⟩,⟨⟨⟨p24,p25⟩,⟨p26,p27⟩⟩,⟨⟨p28,p29⟩,⟨p30,p31⟩⟩⟩⟩⟩,p32⟩
theorem zAP43 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34:Prop} (r:((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧p15))))∧((((p16∧p17)∧(p18∧p19))∧((p20∧p21)∧(p22∧p23)))∧(((p24∧p25)∧(p26∧p27))∧((p28∧p29)∧(p30∧(p31∧p32))))))∧(p33∧p34))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,p15⟩⟩⟩⟩,⟨⟨⟨⟨p16,p17⟩,⟨p18,p19⟩⟩,⟨⟨p20,p21⟩,⟨p22,p23⟩⟩⟩,⟨⟨⟨p24,p25⟩,⟨p26,p27⟩⟩,⟨⟨p28,p29⟩,⟨p30,⟨p31,p32⟩⟩⟩⟩⟩⟩,⟨p33,p34⟩⟩
theorem zAP44 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24:Prop} (r:((((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧(p6∧p7))∧(p8∧(p9∧p10))))∧(((p11∧p12)∧(p13∧(p14∧p15)))∧((p16∧(p17∧p18))∧(p19∧(p20∧p21)))))∧p22)∧(p23∧p24))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,⟨p6,p7⟩⟩,⟨p8,⟨p9,p10⟩⟩⟩⟩,⟨⟨⟨p11,p12⟩,⟨p13,⟨p14,p15⟩⟩⟩,⟨⟨p16,⟨p17,p18⟩⟩,⟨p19,⟨p20,p21⟩⟩⟩⟩⟩,p22⟩,⟨p23,p24⟩⟩
theorem zAP45 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29:Prop} (r:((((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧((p9∧p10)∧(p11∧p12))))∧(((p13∧(p14∧p15))∧((p16∧p17)∧(p18∧p19)))∧((p20∧(p21∧p22))∧((p23∧p24)∧(p25∧p26)))))∧p27)∧(p28∧p29))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨⟨p9,p10⟩,⟨p11,p12⟩⟩⟩⟩,⟨⟨⟨p13,⟨p14,p15⟩⟩,⟨⟨p16,p17⟩,⟨p18,p19⟩⟩⟩,⟨⟨p20,⟨p21,p22⟩⟩,⟨⟨p23,p24⟩,⟨p25,p26⟩⟩⟩⟩⟩,p27⟩,⟨p28,p29⟩⟩
theorem zAP46 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30:Prop} (r:((((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧((p9∧p10)∧(p11∧p12))))∧(((p13∧(p14∧p15))∧((p16∧p17)∧(p18∧p19)))∧((p20∧(p21∧p22))∧((p23∧p24)∧(p25∧p26)))))∧p27)∧(p28∧(p29∧p30)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨⟨p9,p10⟩,⟨p11,p12⟩⟩⟩⟩,⟨⟨⟨p13,⟨p14,p15⟩⟩,⟨⟨p16,p17⟩,⟨p18,p19⟩⟩⟩,⟨⟨p20,⟨p21,p22⟩⟩,⟨⟨p23,p24⟩,⟨p25,p26⟩⟩⟩⟩⟩,p27⟩,⟨p28,⟨p29,p30⟩⟩⟩
theorem zAP47 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31:Prop} (r:((((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧((p9∧p10)∧(p11∧p12))))∧(((p13∧(p14∧p15))∧((p16∧p17)∧(p18∧p19)))∧((p20∧(p21∧p22))∧((p23∧p24)∧(p25∧p26)))))∧(p27∧p28))∧(p29∧(p30∧p31)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨⟨p9,p10⟩,⟨p11,p12⟩⟩⟩⟩,⟨⟨⟨p13,⟨p14,p15⟩⟩,⟨⟨p16,p17⟩,⟨p18,p19⟩⟩⟩,⟨⟨p20,⟨p21,p22⟩⟩,⟨⟨p23,p24⟩,⟨p25,p26⟩⟩⟩⟩⟩,⟨p27,p28⟩⟩,⟨p29,⟨p30,p31⟩⟩⟩
theorem zAP48 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30:Prop} (r:((((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧((p7∧(p8∧p9))∧((p10∧p11)∧(p12∧p13))))∧(((p14∧(p15∧p16))∧((p17∧p18)∧(p19∧p20)))∧((p21∧(p22∧p23))∧((p24∧p25)∧(p26∧p27)))))∧p28)∧(p29∧p30))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨p7,⟨p8,p9⟩⟩,⟨⟨p10,p11⟩,⟨p12,p13⟩⟩⟩⟩,⟨⟨⟨p14,⟨p15,p16⟩⟩,⟨⟨p17,p18⟩,⟨p19,p20⟩⟩⟩,⟨⟨p21,⟨p22,p23⟩⟩,⟨⟨p24,p25⟩,⟨p26,p27⟩⟩⟩⟩⟩,p28⟩,⟨p29,p30⟩⟩
theorem zAP49 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32:Prop} (r:((((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧(((p7∧p8)∧(p9∧p10))∧((p11∧p12)∧(p13∧p14))))∧(((p15∧(p16∧p17))∧((p18∧p19)∧(p20∧p21)))∧(((p22∧p23)∧(p24∧p25))∧((p26∧p27)∧(p28∧p29)))))∧p30)∧(p31∧p32))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨⟨p7,p8⟩,⟨p9,p10⟩⟩,⟨⟨p11,p12⟩,⟨p13,p14⟩⟩⟩⟩,⟨⟨⟨p15,⟨p16,p17⟩⟩,⟨⟨p18,p19⟩,⟨p20,p21⟩⟩⟩,⟨⟨⟨p22,p23⟩,⟨p24,p25⟩⟩,⟨⟨p26,p27⟩,⟨p28,p29⟩⟩⟩⟩⟩,p30⟩,⟨p31,p32⟩⟩
theorem zAP50 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34:Prop} (r:((((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧(((p7∧p8)∧(p9∧p10))∧((p11∧p12)∧(p13∧p14))))∧((((p15∧p16)∧(p17∧p18))∧((p19∧p20)∧(p21∧p22)))∧(((p23∧p24)∧(p25∧p26))∧((p27∧p28)∧(p29∧p30)))))∧p31)∧(p32∧(p33∧p34)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨⟨p7,p8⟩,⟨p9,p10⟩⟩,⟨⟨p11,p12⟩,⟨p13,p14⟩⟩⟩⟩,⟨⟨⟨⟨p15,p16⟩,⟨p17,p18⟩⟩,⟨⟨p19,p20⟩,⟨p21,p22⟩⟩⟩,⟨⟨⟨p23,p24⟩,⟨p25,p26⟩⟩,⟨⟨p27,p28⟩,⟨p29,p30⟩⟩⟩⟩⟩,p31⟩,⟨p32,⟨p33,p34⟩⟩⟩
theorem zAP51 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35:Prop} (r:(((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧p15))))∧((((p16∧p17)∧(p18∧p19))∧((p20∧p21)∧(p22∧p23)))∧(((p24∧p25)∧(p26∧p27))∧((p28∧p29)∧(p30∧p31)))))∧p32)∧(p33∧(p34∧p35)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,p15⟩⟩⟩⟩,⟨⟨⟨⟨p16,p17⟩,⟨p18,p19⟩⟩,⟨⟨p20,p21⟩,⟨p22,p23⟩⟩⟩,⟨⟨⟨p24,p25⟩,⟨p26,p27⟩⟩,⟨⟨p28,p29⟩,⟨p30,p31⟩⟩⟩⟩⟩,p32⟩,⟨p33,⟨p34,p35⟩⟩⟩
theorem zAP52 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35:Prop} (r:(((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧p15))))∧((((p16∧p17)∧(p18∧p19))∧((p20∧p21)∧(p22∧p23)))∧(((p24∧p25)∧(p26∧p27))∧((p28∧p29)∧(p30∧(p31∧p32))))))∧p33)∧(p34∧p35))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,p15⟩⟩⟩⟩,⟨⟨⟨⟨p16,p17⟩,⟨p18,p19⟩⟩,⟨⟨p20,p21⟩,⟨p22,p23⟩⟩⟩,⟨⟨⟨p24,p25⟩,⟨p26,p27⟩⟩,⟨⟨p28,p29⟩,⟨p30,⟨p31,p32⟩⟩⟩⟩⟩⟩,p33⟩,⟨p34,p35⟩⟩
theorem zAP53 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20:Prop} (r:(((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧p6)∧(p7∧(p8∧p9))))∧(((p10∧p11)∧(p12∧(p13∧p14)))∧((p15∧p16)∧(p17∧(p18∧p19)))))∧p20)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 =>r ⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,p6⟩,⟨p7,⟨p8,p9⟩⟩⟩⟩,⟨⟨⟨p10,p11⟩,⟨p12,⟨p13,p14⟩⟩⟩,⟨⟨p15,p16⟩,⟨p17,⟨p18,p19⟩⟩⟩⟩⟩,p20⟩
theorem zAP54 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21:Prop} (r:(((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧p6)∧(p7∧(p8∧p9))))∧(((p10∧p11)∧(p12∧(p13∧p14)))∧((p15∧p16)∧(p17∧(p18∧p19)))))∧(p20∧p21))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 =>r ⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,p6⟩,⟨p7,⟨p8,p9⟩⟩⟩⟩,⟨⟨⟨p10,p11⟩,⟨p12,⟨p13,p14⟩⟩⟩,⟨⟨p15,p16⟩,⟨p17,⟨p18,p19⟩⟩⟩⟩⟩,⟨p20,p21⟩⟩
theorem zAP55 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22:Prop} (r:(((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧p6)∧(p7∧(p8∧p9))))∧(((p10∧p11)∧(p12∧(p13∧p14)))∧((p15∧(p16∧p17))∧(p18∧(p19∧p20)))))∧(p21∧p22))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 =>r ⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,p6⟩,⟨p7,⟨p8,p9⟩⟩⟩⟩,⟨⟨⟨p10,p11⟩,⟨p12,⟨p13,p14⟩⟩⟩,⟨⟨p15,⟨p16,p17⟩⟩,⟨p18,⟨p19,p20⟩⟩⟩⟩⟩,⟨p21,p22⟩⟩
theorem zAP56 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30:Prop} (r:(((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧(((p7∧p8)∧(p9∧p10))∧((p11∧p12)∧(p13∧p14))))∧(((p15∧(p16∧p17))∧((p18∧p19)∧(p20∧p21)))∧(((p22∧p23)∧(p24∧p25))∧((p26∧p27)∧(p28∧p29)))))∧p30)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 =>r ⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨⟨p7,p8⟩,⟨p9,p10⟩⟩,⟨⟨p11,p12⟩,⟨p13,p14⟩⟩⟩⟩,⟨⟨⟨p15,⟨p16,p17⟩⟩,⟨⟨p18,p19⟩,⟨p20,p21⟩⟩⟩,⟨⟨⟨p22,p23⟩,⟨p24,p25⟩⟩,⟨⟨p26,p27⟩,⟨p28,p29⟩⟩⟩⟩⟩,p30⟩
theorem zAP57 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33:Prop} (r:((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧p15))))∧((((p16∧p17)∧(p18∧p19))∧((p20∧p21)∧(p22∧p23)))∧(((p24∧p25)∧(p26∧p27))∧((p28∧p29)∧(p30∧p31)))))∧(p32∧p33))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,p15⟩⟩⟩⟩,⟨⟨⟨⟨p16,p17⟩,⟨p18,p19⟩⟩,⟨⟨p20,p21⟩,⟨p22,p23⟩⟩⟩,⟨⟨⟨p24,p25⟩,⟨p26,p27⟩⟩,⟨⟨p28,p29⟩,⟨p30,p31⟩⟩⟩⟩⟩,⟨p32,p33⟩⟩
theorem zAP58 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36:Prop} (r:((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧(p15∧p16)))))∧((((p17∧p18)∧(p19∧p20))∧((p21∧p22)∧(p23∧(p24∧p25))))∧(((p26∧p27)∧(p28∧p29))∧((p30∧p31)∧(p32∧(p33∧p34))))))∧(p35∧p36))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,⟨p15,p16⟩⟩⟩⟩⟩,⟨⟨⟨⟨p17,p18⟩,⟨p19,p20⟩⟩,⟨⟨p21,p22⟩,⟨p23,⟨p24,p25⟩⟩⟩⟩,⟨⟨⟨p26,p27⟩,⟨p28,p29⟩⟩,⟨⟨p30,p31⟩,⟨p32,⟨p33,p34⟩⟩⟩⟩⟩⟩,⟨p35,p36⟩⟩
theorem zAP59 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37:Prop} (r:((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧(p7∧p8))))∧(((p9∧p10)∧(p11∧p12))∧((p13∧p14)∧(p15∧(p16∧p17)))))∧((((p18∧p19)∧(p20∧p21))∧((p22∧p23)∧(p24∧(p25∧p26))))∧(((p27∧p28)∧(p29∧(p30∧p31)))∧((p32∧p33)∧(p34∧(p35∧p36))))))∧p37)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,⟨p7,p8⟩⟩⟩⟩,⟨⟨⟨p9,p10⟩,⟨p11,p12⟩⟩,⟨⟨p13,p14⟩,⟨p15,⟨p16,p17⟩⟩⟩⟩⟩,⟨⟨⟨⟨p18,p19⟩,⟨p20,p21⟩⟩,⟨⟨p22,p23⟩,⟨p24,⟨p25,p26⟩⟩⟩⟩,⟨⟨⟨p27,p28⟩,⟨p29,⟨p30,p31⟩⟩⟩,⟨⟨p32,p33⟩,⟨p34,⟨p35,p36⟩⟩⟩⟩⟩⟩,p37⟩
theorem zAP60 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39:Prop} (r:((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧(p7∧p8))))∧(((p9∧p10)∧(p11∧(p12∧p13)))∧((p14∧p15)∧(p16∧(p17∧p18)))))∧((((p19∧p20)∧(p21∧p22))∧((p23∧p24)∧(p25∧(p26∧p27))))∧(((p28∧p29)∧(p30∧(p31∧p32)))∧((p33∧p34)∧(p35∧(p36∧p37))))))∧(p38∧p39))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,⟨p7,p8⟩⟩⟩⟩,⟨⟨⟨p9,p10⟩,⟨p11,⟨p12,p13⟩⟩⟩,⟨⟨p14,p15⟩,⟨p16,⟨p17,p18⟩⟩⟩⟩⟩,⟨⟨⟨⟨p19,p20⟩,⟨p21,p22⟩⟩,⟨⟨p23,p24⟩,⟨p25,⟨p26,p27⟩⟩⟩⟩,⟨⟨⟨p28,p29⟩,⟨p30,⟨p31,p32⟩⟩⟩,⟨⟨p33,p34⟩,⟨p35,⟨p36,p37⟩⟩⟩⟩⟩⟩,⟨p38,p39⟩⟩
theorem zAP61 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39:Prop} (r:((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧(p7∧p8))))∧(((p9∧p10)∧(p11∧(p12∧p13)))∧((p14∧p15)∧(p16∧(p17∧p18)))))∧((((p19∧p20)∧(p21∧(p22∧p23)))∧((p24∧p25)∧(p26∧(p27∧p28))))∧(((p29∧p30)∧(p31∧(p32∧p33)))∧((p34∧p35)∧(p36∧(p37∧p38))))))∧p39)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,⟨p7,p8⟩⟩⟩⟩,⟨⟨⟨p9,p10⟩,⟨p11,⟨p12,p13⟩⟩⟩,⟨⟨p14,p15⟩,⟨p16,⟨p17,p18⟩⟩⟩⟩⟩,⟨⟨⟨⟨p19,p20⟩,⟨p21,⟨p22,p23⟩⟩⟩,⟨⟨p24,p25⟩,⟨p26,⟨p27,p28⟩⟩⟩⟩,⟨⟨⟨p29,p30⟩,⟨p31,⟨p32,p33⟩⟩⟩,⟨⟨p34,p35⟩,⟨p36,⟨p37,p38⟩⟩⟩⟩⟩⟩,p39⟩
theorem zAP62 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40:Prop} (r:((((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧p6)∧(p7∧(p8∧p9))))∧(((p10∧p11)∧(p12∧(p13∧p14)))∧((p15∧p16)∧(p17∧(p18∧p19)))))∧((((p20∧p21)∧(p22∧(p23∧p24)))∧((p25∧p26)∧(p27∧(p28∧p29))))∧(((p30∧p31)∧(p32∧(p33∧p34)))∧((p35∧p36)∧(p37∧(p38∧p39))))))∧p40)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→p40→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,p6⟩,⟨p7,⟨p8,p9⟩⟩⟩⟩,⟨⟨⟨p10,p11⟩,⟨p12,⟨p13,p14⟩⟩⟩,⟨⟨p15,p16⟩,⟨p17,⟨p18,p19⟩⟩⟩⟩⟩,⟨⟨⟨⟨p20,p21⟩,⟨p22,⟨p23,p24⟩⟩⟩,⟨⟨p25,p26⟩,⟨p27,⟨p28,p29⟩⟩⟩⟩,⟨⟨⟨p30,p31⟩,⟨p32,⟨p33,p34⟩⟩⟩,⟨⟨p35,p36⟩,⟨p37,⟨p38,p39⟩⟩⟩⟩⟩⟩,p40⟩
theorem zAP63 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42:Prop} (r:((((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧p6)∧(p7∧(p8∧p9))))∧(((p10∧p11)∧(p12∧(p13∧p14)))∧((p15∧(p16∧p17))∧(p18∧(p19∧p20)))))∧((((p21∧p22)∧(p23∧(p24∧p25)))∧((p26∧p27)∧(p28∧(p29∧p30))))∧(((p31∧p32)∧(p33∧(p34∧p35)))∧((p36∧(p37∧p38))∧(p39∧(p40∧p41))))))∧p42)→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→p40→p41→p42→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 =>r ⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,p6⟩,⟨p7,⟨p8,p9⟩⟩⟩⟩,⟨⟨⟨p10,p11⟩,⟨p12,⟨p13,p14⟩⟩⟩,⟨⟨p15,⟨p16,p17⟩⟩,⟨p18,⟨p19,p20⟩⟩⟩⟩⟩,⟨⟨⟨⟨p21,p22⟩,⟨p23,⟨p24,p25⟩⟩⟩,⟨⟨p26,p27⟩,⟨p28,⟨p29,p30⟩⟩⟩⟩,⟨⟨⟨p31,p32⟩,⟨p33,⟨p34,p35⟩⟩⟩,⟨⟨p36,⟨p37,p38⟩⟩,⟨p39,⟨p40,p41⟩⟩⟩⟩⟩⟩,p42⟩
theorem zAP64 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29:Prop} (r:((((((p0∧(p1∧p2))∧(p3∧(p4∧p5)))∧((p6∧(p7∧p8))∧((p9∧p10)∧(p11∧p12))))∧(((p13∧(p14∧p15))∧(p16∧(p17∧p18)))∧((p19∧(p20∧p21))∧((p22∧p23)∧(p24∧p25)))))∧p26)∧(p27∧(p28∧p29)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨p3,⟨p4,p5⟩⟩⟩,⟨⟨p6,⟨p7,p8⟩⟩,⟨⟨p9,p10⟩,⟨p11,p12⟩⟩⟩⟩,⟨⟨⟨p13,⟨p14,p15⟩⟩,⟨p16,⟨p17,p18⟩⟩⟩,⟨⟨p19,⟨p20,p21⟩⟩,⟨⟨p22,p23⟩,⟨p24,p25⟩⟩⟩⟩⟩,p26⟩,⟨p27,⟨p28,p29⟩⟩⟩
theorem zAP65 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31:Prop} (r:((((((p0∧(p1∧p2))∧((p3∧p4)∧(p5∧p6)))∧((p7∧(p8∧p9))∧((p10∧p11)∧(p12∧p13))))∧(((p14∧(p15∧p16))∧((p17∧p18)∧(p19∧p20)))∧(((p21∧p22)∧(p23∧p24))∧((p25∧p26)∧(p27∧p28)))))∧p29)∧(p30∧p31))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 =>r ⟨⟨⟨⟨⟨⟨p0,⟨p1,p2⟩⟩,⟨⟨p3,p4⟩,⟨p5,p6⟩⟩⟩,⟨⟨p7,⟨p8,p9⟩⟩,⟨⟨p10,p11⟩,⟨p12,p13⟩⟩⟩⟩,⟨⟨⟨p14,⟨p15,p16⟩⟩,⟨⟨p17,p18⟩,⟨p19,p20⟩⟩⟩,⟨⟨⟨p21,p22⟩,⟨p23,p24⟩⟩,⟨⟨p25,p26⟩,⟨p27,p28⟩⟩⟩⟩⟩,p29⟩,⟨p30,p31⟩⟩
theorem zAP66 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34:Prop} (r:(((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧p15))))∧((((p16∧p17)∧(p18∧p19))∧((p20∧p21)∧(p22∧p23)))∧(((p24∧p25)∧(p26∧p27))∧((p28∧p29)∧(p30∧p31)))))∧p32)∧(p33∧p34))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,p15⟩⟩⟩⟩,⟨⟨⟨⟨p16,p17⟩,⟨p18,p19⟩⟩,⟨⟨p20,p21⟩,⟨p22,p23⟩⟩⟩,⟨⟨⟨p24,p25⟩,⟨p26,p27⟩⟩,⟨⟨p28,p29⟩,⟨p30,p31⟩⟩⟩⟩⟩,p32⟩,⟨p33,p34⟩⟩
theorem zAP67 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37:Prop} (r:(((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧p15))))∧((((p16∧p17)∧(p18∧p19))∧((p20∧p21)∧(p22∧p23)))∧(((p24∧p25)∧(p26∧p27))∧((p28∧p29)∧(p30∧p31)))))∧(p32∧p33))∧((p34∧p35)∧(p36∧p37)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,p15⟩⟩⟩⟩,⟨⟨⟨⟨p16,p17⟩,⟨p18,p19⟩⟩,⟨⟨p20,p21⟩,⟨p22,p23⟩⟩⟩,⟨⟨⟨p24,p25⟩,⟨p26,p27⟩⟩,⟨⟨p28,p29⟩,⟨p30,p31⟩⟩⟩⟩⟩,⟨p32,p33⟩⟩,⟨⟨p34,p35⟩,⟨p36,p37⟩⟩⟩
theorem zAP68 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36:Prop} (r:(((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧(p15∧p16)))))∧((((p17∧p18)∧(p19∧p20))∧((p21∧p22)∧(p23∧p24)))∧(((p25∧p26)∧(p27∧p28))∧((p29∧p30)∧(p31∧(p32∧p33))))))∧p34)∧(p35∧p36))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,⟨p15,p16⟩⟩⟩⟩⟩,⟨⟨⟨⟨p17,p18⟩,⟨p19,p20⟩⟩,⟨⟨p21,p22⟩,⟨p23,p24⟩⟩⟩,⟨⟨⟨p25,p26⟩,⟨p27,p28⟩⟩,⟨⟨p29,p30⟩,⟨p31,⟨p32,p33⟩⟩⟩⟩⟩⟩,p34⟩,⟨p35,p36⟩⟩
theorem zAP69 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39:Prop} (r:(((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧(p7∧p8))))∧(((p9∧p10)∧(p11∧p12))∧((p13∧p14)∧(p15∧(p16∧p17)))))∧((((p18∧p19)∧(p20∧p21))∧((p22∧p23)∧(p24∧(p25∧p26))))∧(((p27∧p28)∧(p29∧p30))∧((p31∧p32)∧(p33∧(p34∧p35))))))∧p36)∧(p37∧(p38∧p39)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,⟨p7,p8⟩⟩⟩⟩,⟨⟨⟨p9,p10⟩,⟨p11,p12⟩⟩,⟨⟨p13,p14⟩,⟨p15,⟨p16,p17⟩⟩⟩⟩⟩,⟨⟨⟨⟨p18,p19⟩,⟨p20,p21⟩⟩,⟨⟨p22,p23⟩,⟨p24,⟨p25,p26⟩⟩⟩⟩,⟨⟨⟨p27,p28⟩,⟨p29,p30⟩⟩,⟨⟨p31,p32⟩,⟨p33,⟨p34,p35⟩⟩⟩⟩⟩⟩,p36⟩,⟨p37,⟨p38,p39⟩⟩⟩
theorem zAP70 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40:Prop} (r:(((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧(p7∧p8))))∧(((p9∧p10)∧(p11∧p12))∧((p13∧p14)∧(p15∧(p16∧p17)))))∧((((p18∧p19)∧(p20∧p21))∧((p22∧p23)∧(p24∧(p25∧p26))))∧(((p27∧p28)∧(p29∧(p30∧p31)))∧((p32∧p33)∧(p34∧(p35∧p36))))))∧p37)∧(p38∧(p39∧p40)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→p40→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,⟨p7,p8⟩⟩⟩⟩,⟨⟨⟨p9,p10⟩,⟨p11,p12⟩⟩,⟨⟨p13,p14⟩,⟨p15,⟨p16,p17⟩⟩⟩⟩⟩,⟨⟨⟨⟨p18,p19⟩,⟨p20,p21⟩⟩,⟨⟨p22,p23⟩,⟨p24,⟨p25,p26⟩⟩⟩⟩,⟨⟨⟨p27,p28⟩,⟨p29,⟨p30,p31⟩⟩⟩,⟨⟨p32,p33⟩,⟨p34,⟨p35,p36⟩⟩⟩⟩⟩⟩,p37⟩,⟨p38,⟨p39,p40⟩⟩⟩
theorem zAP71 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40:Prop} (r:(((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧(p7∧p8))))∧(((p9∧p10)∧(p11∧(p12∧p13)))∧((p14∧p15)∧(p16∧(p17∧p18)))))∧((((p19∧p20)∧(p21∧p22))∧((p23∧p24)∧(p25∧(p26∧p27))))∧(((p28∧p29)∧(p30∧(p31∧p32)))∧((p33∧p34)∧(p35∧(p36∧p37))))))∧p38)∧(p39∧p40))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→p40→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,⟨p7,p8⟩⟩⟩⟩,⟨⟨⟨p9,p10⟩,⟨p11,⟨p12,p13⟩⟩⟩,⟨⟨p14,p15⟩,⟨p16,⟨p17,p18⟩⟩⟩⟩⟩,⟨⟨⟨⟨p19,p20⟩,⟨p21,p22⟩⟩,⟨⟨p23,p24⟩,⟨p25,⟨p26,p27⟩⟩⟩⟩,⟨⟨⟨p28,p29⟩,⟨p30,⟨p31,p32⟩⟩⟩,⟨⟨p33,p34⟩,⟨p35,⟨p36,p37⟩⟩⟩⟩⟩⟩,p38⟩,⟨p39,p40⟩⟩
theorem zAP72 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42:Prop} (r:(((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧(p7∧p8))))∧(((p9∧p10)∧(p11∧(p12∧p13)))∧((p14∧p15)∧(p16∧(p17∧p18)))))∧((((p19∧p20)∧(p21∧(p22∧p23)))∧((p24∧p25)∧(p26∧(p27∧p28))))∧(((p29∧p30)∧(p31∧(p32∧p33)))∧((p34∧p35)∧(p36∧(p37∧p38))))))∧p39)∧(p40∧(p41∧p42)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→p40→p41→p42→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,⟨p7,p8⟩⟩⟩⟩,⟨⟨⟨p9,p10⟩,⟨p11,⟨p12,p13⟩⟩⟩,⟨⟨p14,p15⟩,⟨p16,⟨p17,p18⟩⟩⟩⟩⟩,⟨⟨⟨⟨p19,p20⟩,⟨p21,⟨p22,p23⟩⟩⟩,⟨⟨p24,p25⟩,⟨p26,⟨p27,p28⟩⟩⟩⟩,⟨⟨⟨p29,p30⟩,⟨p31,⟨p32,p33⟩⟩⟩,⟨⟨p34,p35⟩,⟨p36,⟨p37,p38⟩⟩⟩⟩⟩⟩,p39⟩,⟨p40,⟨p41,p42⟩⟩⟩
theorem zAP73 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44:Prop} (r:(((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧(p7∧p8))))∧(((p9∧p10)∧(p11∧(p12∧p13)))∧((p14∧p15)∧(p16∧(p17∧p18)))))∧((((p19∧p20)∧(p21∧(p22∧p23)))∧((p24∧p25)∧(p26∧(p27∧p28))))∧(((p29∧p30)∧(p31∧(p32∧p33)))∧((p34∧p35)∧(p36∧(p37∧p38))))))∧(p39∧p40))∧((p41∧p42)∧(p43∧p44)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→p40→p41→p42→p43→p44→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,⟨p7,p8⟩⟩⟩⟩,⟨⟨⟨p9,p10⟩,⟨p11,⟨p12,p13⟩⟩⟩,⟨⟨p14,p15⟩,⟨p16,⟨p17,p18⟩⟩⟩⟩⟩,⟨⟨⟨⟨p19,p20⟩,⟨p21,⟨p22,p23⟩⟩⟩,⟨⟨p24,p25⟩,⟨p26,⟨p27,p28⟩⟩⟩⟩,⟨⟨⟨p29,p30⟩,⟨p31,⟨p32,p33⟩⟩⟩,⟨⟨p34,p35⟩,⟨p36,⟨p37,p38⟩⟩⟩⟩⟩⟩,⟨p39,p40⟩⟩,⟨⟨p41,p42⟩,⟨p43,p44⟩⟩⟩
theorem zAP74 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44:Prop} (r:(((((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧p6)∧(p7∧(p8∧p9))))∧(((p10∧p11)∧(p12∧(p13∧p14)))∧((p15∧p16)∧(p17∧(p18∧p19)))))∧((((p20∧p21)∧(p22∧(p23∧p24)))∧((p25∧p26)∧(p27∧(p28∧p29))))∧(((p30∧p31)∧(p32∧(p33∧p34)))∧((p35∧(p36∧p37))∧(p38∧(p39∧p40))))))∧p41)∧(p42∧(p43∧p44)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→p40→p41→p42→p43→p44→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,p6⟩,⟨p7,⟨p8,p9⟩⟩⟩⟩,⟨⟨⟨p10,p11⟩,⟨p12,⟨p13,p14⟩⟩⟩,⟨⟨p15,p16⟩,⟨p17,⟨p18,p19⟩⟩⟩⟩⟩,⟨⟨⟨⟨p20,p21⟩,⟨p22,⟨p23,p24⟩⟩⟩,⟨⟨p25,p26⟩,⟨p27,⟨p28,p29⟩⟩⟩⟩,⟨⟨⟨p30,p31⟩,⟨p32,⟨p33,p34⟩⟩⟩,⟨⟨p35,⟨p36,p37⟩⟩,⟨p38,⟨p39,p40⟩⟩⟩⟩⟩⟩,p41⟩,⟨p42,⟨p43,p44⟩⟩⟩
theorem zAP75 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 p45 p46:Prop} (r:(((((((p0∧p1)∧(p2∧(p3∧p4)))∧((p5∧p6)∧(p7∧(p8∧p9))))∧(((p10∧p11)∧(p12∧(p13∧p14)))∧((p15∧(p16∧p17))∧(p18∧(p19∧p20)))))∧((((p21∧p22)∧(p23∧(p24∧p25)))∧((p26∧(p27∧p28))∧(p29∧(p30∧p31))))∧(((p32∧p33)∧(p34∧(p35∧p36)))∧((p37∧(p38∧p39))∧(p40∧(p41∧p42))))))∧p43)∧(p44∧(p45∧p46)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→p40→p41→p42→p43→p44→p45→p46→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 p45 p46 =>r ⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,⟨p3,p4⟩⟩⟩,⟨⟨p5,p6⟩,⟨p7,⟨p8,p9⟩⟩⟩⟩,⟨⟨⟨p10,p11⟩,⟨p12,⟨p13,p14⟩⟩⟩,⟨⟨p15,⟨p16,p17⟩⟩,⟨p18,⟨p19,p20⟩⟩⟩⟩⟩,⟨⟨⟨⟨p21,p22⟩,⟨p23,⟨p24,p25⟩⟩⟩,⟨⟨p26,⟨p27,p28⟩⟩,⟨p29,⟨p30,p31⟩⟩⟩⟩,⟨⟨⟨p32,p33⟩,⟨p34,⟨p35,p36⟩⟩⟩,⟨⟨p37,⟨p38,p39⟩⟩,⟨p40,⟨p41,p42⟩⟩⟩⟩⟩⟩,p43⟩,⟨p44,⟨p45,p46⟩⟩⟩
theorem zAP76 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39:Prop} (r:((((((((p0∧p1)∧(p2∧p3))∧((p4∧p5)∧(p6∧p7)))∧(((p8∧p9)∧(p10∧p11))∧((p12∧p13)∧(p14∧p15))))∧((((p16∧p17)∧(p18∧p19))∧((p20∧p21)∧(p22∧p23)))∧(((p24∧p25)∧(p26∧p27))∧((p28∧p29)∧(p30∧(p31∧p32))))))∧p33)∧(p34∧p35))∧((p36∧p37)∧(p38∧p39)))→False) : p0→p1→p2→p3→p4→p5→p6→p7→p8→p9→p10→p11→p12→p13→p14→p15→p16→p17→p18→p19→p20→p21→p22→p23→p24→p25→p26→p27→p28→p29→p30→p31→p32→p33→p34→p35→p36→p37→p38→p39→False:=fun p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 =>r ⟨⟨⟨⟨⟨⟨⟨⟨p0,p1⟩,⟨p2,p3⟩⟩,⟨⟨p4,p5⟩,⟨p6,p7⟩⟩⟩,⟨⟨⟨p8,p9⟩,⟨p10,p11⟩⟩,⟨⟨p12,p13⟩,⟨p14,p15⟩⟩⟩⟩,⟨⟨⟨⟨p16,p17⟩,⟨p18,p19⟩⟩,⟨⟨p20,p21⟩,⟨p22,p23⟩⟩⟩,⟨⟨⟨p24,p25⟩,⟨p26,p27⟩⟩,⟨⟨p28,p29⟩,⟨p30,⟨p31,p32⟩⟩⟩⟩⟩⟩,p33⟩,⟨p34,p35⟩⟩,⟨⟨p36,p37⟩,⟨p38,p39⟩⟩⟩
end ProximityPrize.SubmissionBinaryLower.uga
namespace ProximityPrize.SubmissionBinaryLower.uga
abbrev fq76 := Proof.pivot
abbrev fq85 (dict u:Nat):Proof :=
 Proof.q85 dict u
end ProximityPrize.SubmissionBinaryLower.uga
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
end ProximityPrize.SubmissionBinaryLower.uga.Frame
