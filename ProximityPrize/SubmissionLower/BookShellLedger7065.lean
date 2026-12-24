import ProximityPrize.SubmissionLower.BookShellBill7065

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

namespace Koala7054.Layer.Persistent.Shell
noncomputable section
open Finset
open scoped BigOperators Classical

/-- At each time we may transfer two amounts between the paid shell and
    its interior. The transfers cancel identically before taking maxima. -/
structure Window where
  t : ℕ
  d : ℕ
  x : ℕ
  y : ℕ

def beginAt (r : Window) := -(r.x:ℤ)
def middleAt (r : Window) := -(r.y:ℤ)
def coreAt (r : Window) := (r.x:ℤ) + r.y

def due (k : ℕ) (z : ℤ) (a : ℚ) :=
  max (1000*a) ((k:ℚ)*a + (z:ℚ)/1000000^3)

def scaleAt (k : ℕ) (z : ℤ) (a : ℚ) :=
  if 1000*a ≤ (k:ℚ)*a + (z:ℚ)/1000000^3 then k else 1000

lemma supports (k : ℕ) (z : ℤ) (a b : ℚ) :
    due k z a + (scaleAt k z a:ℚ)*b ≤ due k z b + (scaleAt k z a:ℚ)*a := by
  unfold scaleAt due
  split
  · next h =>
    rw [max_eq_right h]
    linarith only [le_max_right (1000*b) ((k:ℚ)*b+(z:ℚ)/1000000^3)]
  · next h =>
    rw [max_eq_left (le_of_not_ge h),Nat.cast_ofNat]
    linarith only [le_max_left (1000*b) ((k:ℚ)*b+(z:ℚ)/1000000^3)]

def ledger (k : ℕ) (z : Window → ℤ) (f : ℕ → ℚ) : List Window → ℚ
  | [] => 0
  | r::s => (r.d:ℚ)*due k (z r) (f r.t) + ledger k z f s

def selected (k : ℕ) (z : Window → ℤ) (f : ℕ → ℚ) : List Window → Schedule
  | [] => []
  | r::s => (r.t,r.d * scaleAt k (z r) (f r.t)) :: selected k z f s

def load (V m l : ℚ) (I : ℕ → ℚ) (t : ℕ) := V * shell m l (I t)

lemma ledger_support (k : ℕ) (z : Window → ℤ) (V m l : ℚ) (I J : ℕ → ℚ)
    (s : List Window) :
    let f := load V m l I
    let g := load V m l J
    let u := selected k z f s
    ledger k z f s + V * total m l J u ≤ ledger k z g s + V * total m l I u := by
  let f := load V m l I
  let g := load V m l J
  change ledger k z f s + V * total m l J (selected k z f s) ≤
    ledger k z g s + V * total m l I (selected k z f s)
  induction s with
  | nil => simp [ledger,selected,total]
  | cons r s ih =>
    have ht := mul_le_mul_of_nonneg_left (supports k (z r) (f r.t) (g r.t))
      (Nat.cast_nonneg (α:=ℚ) r.d)
    rw [ledger,ledger,selected,total,total,Nat.cast_mul]
    unfold f g load at ht ih ⊢
    linarith only [ht,ih]

def invoice (m l V k : ℕ) (z : Window → ℤ) (p : List Pulse) (r : Window) : ℤ :=
  let a : ℤ := (V:ℤ) * (((m-posted r.t p:ℕ):ℤ)^3 - ((l-posted r.t p:ℕ):ℤ)^3)
  max (1000*a) ((k:ℤ)*a + z r)

def chargeList (m l V k : ℕ) (z : Window → ℤ) (p : List Pulse) : List Window → ℤ
  | [] => 0
  | r::s => (r.d:ℤ) * invoice m l V k z p r + chargeList m l V k z p s

lemma norm_gap (m x : ℕ) : gap (norm m) (norm x) = norm (m-x) := by
  unfold gap norm
  rcases le_total m x with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_left]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
  · rw [Nat.cast_sub h,sub_div,max_eq_right]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))

lemma receipt (m l V k : ℕ) (z : Window → ℤ) (p : List Pulse) (r : Window) :
    due k (z r) (load V (norm m) (norm l) (fun t => norm (posted t p)) r.t) =
      (invoice m l V k z p r : ℚ) / 1000000^3 := by
  simp only [due,load,shell,norm_gap,invoice]
  push_cast
  have hm (x y : ℚ) : max x y / 1000000^3 = max (x/1000000^3) (y/1000000^3) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h (by norm_num))]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
  rw [hm]
  congr 1 <;> unfold norm <;> ring

lemma ledger_eq (m l V k : ℕ) (z : Window → ℤ) (p : List Pulse) (s : List Window) :
    ledger k z (load V (norm m) (norm l) (fun t => norm (posted t p))) s =
      (chargeList m l V k z p s : ℚ) / 1000000^3 := by
  induction s with
  | nil => simp [ledger,chargeList]
  | cons r s ih =>
    rw [ledger,receipt,ih,chargeList]
    push_cast
    ring

theorem bill_ledger {v : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {m l n : ℕ} {I : ℕ → ℚ}
    (h : ∀ u, ∃ p, Path v e n p ∧
       total (norm m) (norm l) I u ≤ ((bill m p u : ℚ) - bill l p u) / 1000000^3)
    (V k : ℕ) (z : Window → ℤ) (s : List Window) :
    ∃ p, Path v e n p ∧
      ledger k z (load V (norm m) (norm l) I) s ≤
        (chargeList m l V k z p s : ℚ) / 1000000^3 := by
  let u := selected k z (load V (norm m) (norm l) I) s
  obtain ⟨p,hp,hc⟩ := h u
  refine ⟨p,hp,?_⟩
  rw [sub_div,←bill_eq,←bill_eq,←total_eq] at hc
  have he := ledger_support k z V (norm m) (norm l) I (fun t => norm (posted t p)) s
  dsimp only at he
  rw [←ledger_eq]
  unfold u at hc
  linarith only [he,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℚ) V)]

end
end Koala7054.Layer.Persistent.Shell
