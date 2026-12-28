-- EntryTable v5: O(128) CapTree + closed-form base + rev2=0 + 64.5% zero-edge skip + surgical CBV letN
import ProximityPrize.SubmissionLower.BevelDrop
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Contact.JointSeed.Entry
open Finset
open scoped Classical

def subtotal (g : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ 27 then
    loop (fun c => loop (fun b => g b c d) (98-3*d-2*c+1)) ((98-3*d)/2+1) else 0
def capacity := clipped (rowArea 132040 (170*178353))
def demand := clipped (rowBill 170)

@[inline] private def letN {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | Nat.succ n => k (Nat.succ n)

private theorem letN_eq {α : Type} (x : ℕ) (k : ℕ → α) : letN x k = k x := by
  cases x <;> rfl

@[inline] private def nmin (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => x | false => y

@[inline] private def nmax (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => y | false => x

@[inline] private def fastRamp (m s n : ℕ) : ℕ :=
  match Nat.ble n 0 with
  | true => 0
  | false =>
    let j := nmin n (Nat.add (Nat.div m s) 1)
    Nat.div (Nat.sub (Nat.mul (Nat.mul 2 j) m) (Nat.mul (Nat.mul j (Nat.sub j 1)) s)) 2

@[inline] private def fastRamp1 (m n : ℕ) : ℕ :=
  match Nat.ble m 0 with
  | true => 0
  | false =>
    match Nat.ble m n with
    | true => Nat.div (Nat.mul m (Nat.add m 1)) 2
    | false => Nat.div (Nat.mul n (Nat.add (Nat.sub (Nat.mul 2 m) n) 1)) 2

@[inline] private def capRowG (g : ℕ) : ℕ :=
  let tl := nmin 39 (Nat.sub 98 g)
  fastRamp (Nat.sub 30320010 (Nat.mul g 132040)) 132040 (Nat.add (Nat.sub 191 g) tl)

private inductive CapTree where
  | leaf (v : ℕ)
  | node (l r : CapTree)

private def buildCapTree : ℕ → ℕ → ℕ → CapTree × ℕ
  | 0, lo, acc => letN (Nat.add acc (capRowG lo)) fun acc' => (.leaf acc, acc')
  | d + 1, lo, acc =>
    match buildCapTree d lo acc with
    | (lt, acc1) =>
      match buildCapTree d (Nat.add lo (Nat.pow 2 d)) acc1 with
      | (rt, acc2) => (.node lt rt, acc2)

private def lookupCapTree : ℕ → CapTree → ℕ → ℕ
  | _, .leaf v, _ => v
  | 0, .node _ _, _ => 0
  | d + 1, .node l r, i =>
    let half := Nat.pow 2 d
    match Nat.ble half i with
    | false => lookupCapTree d l i
    | true => lookupCapTree d r (Nat.sub i half)

private def capLoopC (t : CapTree) (d : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | c + 1, acc =>
    let cd := Nat.add c d
    match Nat.ble cd 43 with
    | true =>
      let hi := Nat.sub (Nat.sub 99 (Nat.mul 2 d)) c
      capLoopC t d c (Nat.add acc (Nat.sub (lookupCapTree 7 t hi) (lookupCapTree 7 t cd)))
    | false => capLoopC t d c acc

private def capLoopD (t : CapTree) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc =>
    capLoopD t d (capLoopC t d (Nat.add (Nat.div (Nat.sub 98 (Nat.mul 3 d)) 2) 1) acc)

private def capAllFast : ℕ :=
  match buildCapTree 7 0 0 with
  | (t, _) => capLoopD t 28 0

@[inline] private def fastRevPos (mz ng r fr u l0 h0 j0 : ℕ) : ℕ :=
  let l := nmin ng l0
  let h := nmin ng (nmax l h0)
  let j := nmin ng (nmax h j0)
  Nat.add (Nat.add (Nat.add (fastRamp mz 2 l)
    (fastRamp1 (Nat.sub (Nat.sub mz r) l) (Nat.sub h l)))
    (Nat.mul (Nat.sub j h) (Nat.sub mz fr)))
    (fastRamp1 (Nat.sub (Nat.sub (Nat.add mz ng) 1) u) (Nat.sub ng j))

@[inline] private def fastEdge (g r fr u l0 h0 j0 : ℕ) : ℕ :=
  match Nat.ble g 59 with
  | true =>
    match Nat.ble (Nat.add 267 g) (Nat.add 288 u) with
    | true => 0
    | false =>
      let ng := Nat.sub 98 g
      fastRamp1 (Nat.sub (Nat.sub g 21) u) (Nat.sub ng (nmin ng j0))
  | false =>
    fastRevPos (Nat.sub (Nat.mul 2 g) 118) (Nat.sub 98 g) r fr u l0 h0 j0

@[inline] private def demRowBodyC (b cd f r fr r3 rf2 bmax bcr : ℕ) : ℕ :=
  let g := Nat.add b cd
  let s := Nat.sub bmax b
  let s2 := Nat.mul 2 s
  let s2b := Nat.add s2 b
  letN (nmin
    (nmin (nmin (nmin (Nat.mul 3 s) (Nat.add s2 r)) bcr)
          (nmin (Nat.div (Nat.mul 3 s2b) 4)
                (Nat.div (Nat.add (Nat.mul 2 s2b) r) 3)))
    (nmin (Nat.add s fr) (Nat.div (Nat.add s2b fr) 2))) fun u =>
  let n := Nat.sub 191 g
  match Nat.ble u r3 with
  | true =>
    let l := Nat.add (Nat.div u 3) 1
    Nat.add
      (Nat.add (Nat.mul l (Nat.sub 172 (Nat.mul 2 l)))
               (fastRamp1 (Nat.sub (Nat.sub 170 u) l) (Nat.sub n l)))
      (fastEdge g r fr u l l l)
  | false =>
    let l := Nat.add r 1
    let s1 := Nat.mul l (Nat.sub 172 (Nat.mul 2 l))
    match Nat.ble u rf2 with
    | true =>
      let h := Nat.add (Nat.div (Nat.sub u r) 2) 1
      let d1 := Nat.sub h l
      let s2p := Nat.div (Nat.mul d1 (Nat.sub (Nat.mul 2 (Nat.sub (Nat.sub 170 r) (Nat.mul 3 l))) (Nat.mul 3 (Nat.sub d1 1)))) 2
      Nat.add (Nat.add (Nat.add s1 s2p) (fastRamp1 (Nat.sub (Nat.sub 170 u) h) (Nat.sub n h)))
        (fastEdge g r fr u l h h)
    | false =>
      let h := Nat.add f 1
      let j := Nat.add (Nat.sub u fr) 1
      let d1 := Nat.sub h l
      let d2 := Nat.sub j h
      let s2p := Nat.div (Nat.mul d1 (Nat.sub (Nat.mul 2 (Nat.sub (Nat.sub 170 r) (Nat.mul 3 l))) (Nat.mul 3 (Nat.sub d1 1)))) 2
      let s3p := Nat.mul d2 (Nat.sub (Nat.sub (Nat.sub 170 fr) (Nat.mul 2 h)) (Nat.sub d2 1))
      Nat.add (Nat.add (Nat.add (Nat.add s1 s2p) s3p) (fastRamp1 (Nat.sub (Nat.sub 170 u) j) (Nat.sub n j)))
        (fastEdge g r fr u l h j)

private def demLoopB (cd f r fr r3 rf2 bmax bcr : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc =>
    demLoopB cd f r fr r3 rf2 bmax bcr b (Nat.add acc (demRowBodyC b cd f r fr r3 rf2 bmax bcr))

private def demLoopC (d : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | c + 1, acc =>
    letN (Nat.add c d) fun cd =>
    match Nat.ble cd 43 with
    | true =>
      letN (Nat.sub 43 cd) fun f =>
      letN (nmin (Nat.sub 27 d) f) fun r =>
      letN (Nat.add f r) fun fr =>
      letN (Nat.mul 3 r) fun r3 =>
      letN (Nat.add r (Nat.mul 2 f)) fun rf2 =>
      letN (Nat.sub (Nat.sub 98 (Nat.mul 3 d)) (Nat.mul 2 c)) fun bmax =>
      letN (Nat.add bmax (nmin c r)) fun bcr =>
      letN (demLoopB cd f r fr r3 rf2 bmax bcr (Nat.add bmax 1) acc) fun acc' =>
      demLoopC d c acc'
    | false => demLoopC d c acc

private def demLoopD : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc =>
    letN (demLoopC d (Nat.add (Nat.div (Nat.sub 98 (Nat.mul 3 d)) 2) 1) acc) fun acc' =>
    demLoopD d acc'

private def demAllFast : ℕ := demLoopD 28 0

private theorem nmin_eq (x y : ℕ) : nmin x y = min x y := by
  dsimp only [nmin]; cases h : Nat.ble x y
  · rw [min_eq_right]; exact Nat.le_of_not_ge fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.false_ne_true h.symm
  · rw [min_eq_left (Nat.ble_eq.mp h)]

private theorem nmax_eq (x y : ℕ) : nmax x y = max x y := by
  dsimp only [nmax]; cases h : Nat.ble x y
  · rw [max_eq_left]; exact Nat.le_of_not_ge fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.false_ne_true h.symm
  · rw [max_eq_right (Nat.ble_eq.mp h)]

private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

private theorem min_max_min (n a b : ℕ) : min n (max (min n a) b) = min n (max a b) := by omega

private theorem fastRamp_eq (m s n : ℕ) : fastRamp m s n = ramp m s n := by
  dsimp only [fastRamp, ramp]
  cases hn : Nat.ble n 0
  · dsimp only
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, nmin_eq]
  · have h0 : n = 0 := by have := Nat.ble_eq.mp hn; omega
    subst h0; simp

private theorem ramp_zero_m (s n : ℕ) : ramp 0 s n = 0 := by
  unfold ramp; dsimp only; simp

private theorem fastRamp1_eq (m n : ℕ) : fastRamp1 m n = ramp m 1 n := by
  dsimp only [fastRamp1]
  cases hm : Nat.ble m 0
  · have hm_pos : 0 < m := by
      have : ¬ m ≤ 0 := fun hle => by rw [Nat.ble_eq.mpr hle] at hm; exact Bool.false_ne_true hm.symm
      omega
    dsimp only
    cases hmn : Nat.ble m n
    · have hlt : n < m := by
        have : ¬ m ≤ n := fun hle => by rw [Nat.ble_eq.mpr hle] at hmn; exact Bool.false_ne_true hmn.symm
        omega
      dsimp only; unfold ramp; dsimp only
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Nat.div_one, Nat.mul_one]
      rw [min_eq_left (by omega : n ≤ m + 1)]
      congr 1
      rcases n with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]
        have hle1 : (k + 1) * k ≤ 2 * (k + 1) * m := by
          rw [show 2 * (k + 1) * m = (k + 1) * (2 * m) by ring]
          exact Nat.mul_le_mul_left _ (by omega)
        have : 2 * (k + 1) * m - (k + 1) * k = (k + 1) * (2 * m - (k + 1) + 1) := by
          zify [show k + 1 ≤ 2 * m by omega, hle1]; ring
        exact this.symm
    · have hle : m ≤ n := Nat.ble_eq.mp hmn
      dsimp only; unfold ramp; dsimp only
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, Nat.div_one, Nat.mul_one]
      by_cases heq : m = n
      · subst heq; rw [min_eq_left (by omega : m ≤ m + 1)]
        congr 1
        rcases m with _ | k
        · omega
        · simp only [Nat.add_sub_cancel]
          have hle1 : (k + 1) * k ≤ 2 * (k + 1) * (k + 1) := by
            rw [show 2 * (k + 1) * (k + 1) = (k + 1) * (2 * (k + 1)) by ring]
            exact Nat.mul_le_mul_left _ (by omega)
          have : 2 * (k + 1) * (k + 1) - (k + 1) * k = (k + 1) * (k + 1 + 1) := by
            zify [hle1]; ring
          exact this.symm
      · rw [min_eq_right (by omega : m + 1 ≤ n)]
        congr 1
        simp only [Nat.add_sub_cancel]
        have hle1 : (m + 1) * m ≤ 2 * (m + 1) * m := by
          rw [show 2 * (m + 1) * m = (m + 1) * (2 * m) by ring]
          exact Nat.mul_le_mul_left _ (by omega)
        have : 2 * (m + 1) * m - (m + 1) * m = m * (m + 1) := by
          zify [hle1]; ring
        exact this.symm
  · have hm0 : m = 0 := by have := Nat.ble_eq.mp hm; omega
    subst hm0; exact (ramp_zero_m 1 n).symm

private theorem loop_congr_ext {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    loop f n = loop g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [loop]; rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem loop_zero (n : ℕ) : loop (fun _ => 0) n = 0 := by
  induction n with | zero => rfl | succ k ih => simp [loop, ih]

private theorem loop_add (f : ℕ → ℕ) (a b : ℕ) :
    loop f (a + b) = loop f a + loop (fun j => f (a + j)) b := by
  induction b with
  | zero => simp [loop]
  | succ k ih => rw [Nat.add_succ, loop, ih, loop, Nat.add_assoc]

private theorem buildCapTree_spec (d lo acc : ℕ) :
    (buildCapTree d lo acc).2 = acc + loop (fun j => capRowG (lo + j)) (2 ^ d) ∧
    ∀ k < 2 ^ d, lookupCapTree d (buildCapTree d lo acc).1 k = acc + loop (fun j => capRowG (lo + j)) k := by
  induction d generalizing lo acc with
  | zero =>
    constructor
    · dsimp only [buildCapTree]; rw [letN_eq, Nat.add_eq]; simp [loop]
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0; dsimp only [buildCapTree]; rw [letN_eq]; simp [lookupCapTree, loop]
  | succ d ih =>
    dsimp only [buildCapTree]
    obtain ⟨h1, h2⟩ := ih lo acc
    have hpow : Nat.add lo (Nat.pow 2 d) = lo + 2 ^ d := rfl
    rw [hpow]
    rcases hL : buildCapTree d lo acc with ⟨lt, acc1⟩
    rw [hL] at h1 h2
    dsimp only at h1 h2 ⊢
    obtain ⟨h3, h4⟩ := ih (lo + 2 ^ d) acc1
    rcases hR : buildCapTree d (lo + 2 ^ d) acc1 with ⟨rt, acc2⟩
    rw [hR] at h3 h4
    dsimp only at h3 h4 ⊢
    constructor
    · rw [h3, h1, Nat.add_assoc, show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, loop_add]
      exact congrArg (acc + ·) (congrArg (loop (fun j => capRowG (lo + j)) (2 ^ d) + ·) (loop_congr_ext fun j _ => by rw [Nat.add_assoc]))
    · intro k hk
      dsimp only [lookupCapTree]; rw [nat_pow_eq]
      cases hb : Nat.ble (2 ^ d) k
      · have hlt : k < 2 ^ d := by
          have : ¬ 2 ^ d ≤ k := fun hle => by rw [Nat.ble_eq.mpr hle] at hb; exact Bool.false_ne_true hb.symm
          omega
        exact h2 k hlt
      · have hge : 2 ^ d ≤ k := Nat.ble_eq.mp hb
        have hlt : k - 2 ^ d < 2 ^ d := by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
        dsimp only
        rw [Nat.sub_eq, h4 (k - 2 ^ d) hlt, h1, Nat.add_assoc]
        have hsplit : loop (fun j => capRowG (lo + j)) k =
            loop (fun j => capRowG (lo + j)) (2 ^ d) + loop (fun j => capRowG (lo + (2 ^ d + j))) (k - 2 ^ d) := by
          have hk' : k = 2 ^ d + (k - 2 ^ d) := by omega
          conv_lhs => rw [hk', loop_add]
        rw [hsplit]
        exact congrArg (acc + ·) (congrArg (loop (fun j => capRowG (lo + j)) (2 ^ d) + ·) (loop_congr_ext fun j _ => by rw [Nat.add_assoc]))

private theorem capRowG_eq (b c d : ℕ) :
    capRowG (b + c + d) = rowArea 132040 (170*178353) b c d := by
  dsimp only [capRowG, rowArea, tailLen]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, fastRamp_eq, nmin_eq]

private theorem capLoopC_eq (d : ℕ) (hd : d ≤ 27) (n : ℕ) (hn : n ≤ (98 - 3 * d) / 2 + 1) (acc : ℕ) :
    capLoopC (buildCapTree 7 0 0).1 d n acc =
      acc + loop (fun c => loop (fun b => clipped (rowArea 132040 (170*178353)) b c d) (98-3*d-2*c+1)) n := by
  have hspec := (buildCapTree_spec 7 0 0).2
  induction n generalizing acc with
  | zero => simp [capLoopC, loop]
  | succ c ih =>
    dsimp only [capLoopC]; rw [Nat.add_eq]
    cases h : Nat.ble (c + d) 43 <;> dsimp only
    · have hgt : ¬ c + d ≤ 43 := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.false_ne_true h.symm
      rw [ih (by omega)]; conv_rhs => rw [loop]
      have h0 : loop (fun b => clipped (rowArea 132040 (170*178353)) b c d) (98-3*d-2*c+1) = 0 :=
        (loop_congr_ext fun b _ => by simp [clipped, hgt]).trans (loop_zero _)
      rw [h0, Nat.add_zero]
    · have hle : c + d ≤ 43 := Nat.ble_eq.mp h
      rw [ih (by omega)]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
      have hhi_lt : 99 - 2 * d - c < 2 ^ 7 := by omega
      have hcd_lt : c + d < 2 ^ 7 := by omega
      rw [hspec (99 - 2 * d - c) hhi_lt, hspec (c + d) hcd_lt, Nat.zero_add, Nat.zero_add]
      have hhi_eq : 99 - 2 * d - c = (c + d) + (98 - 3 * d - 2 * c + 1) := by omega
      rw [hhi_eq, loop_add, Nat.add_sub_cancel_left]
      conv_rhs => rw [loop]
      rw [Nat.add_assoc]; congr 1
      rw [Nat.add_comm _ (loop (fun b => clipped (rowArea 132040 (170*178353)) b c d) _)]
      congr 1; refine loop_congr_ext fun b _ => ?_
      simp only [clipped, if_pos hle, Nat.zero_add]
      rw [← capRowG_eq b c d]; congr 1; omega

private theorem capLoopD_eq (n : ℕ) (hn : n ≤ 28) (acc : ℕ) :
    capLoopD (buildCapTree 7 0 0).1 n acc =
      acc + loop (fun d => loop (fun c => loop (fun b => clipped (rowArea 132040 (170*178353)) b c d) (98-3*d-2*c+1)) ((98-3*d)/2+1)) n := by
  induction n generalizing acc with
  | zero => simp [capLoopD, loop]
  | succ d ih =>
    dsimp only [capLoopD]; rw [ih (by omega)]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
    rw [capLoopC_eq d (by omega) _ le_rfl]
    conv_rhs => rw [loop]
    rw [Nat.add_assoc]; congr 1; exact Nat.add_comm _ _

private theorem rev2_eq_zero (g r f u : ℕ) (hg : g ≤ 98) :
    reverseRamp (170 + 2 * g) 288 (98 - g - tailLen g) r f u = 0 := by
  unfold reverseRamp tailLen
  by_cases h59 : g ≤ 59
  · have hm0 : 170 + 2 * g - 288 = 0 := by omega
    have hm1 : 170 + 2 * g + (98 - g - min 39 (98 - g)) - 1 - 288 - u = 0 := by omega
    simp only [hm0, hm1, Nat.zero_sub, ramp_zero_m, Nat.mul_zero, Nat.add_zero]
  · have hlen0 : 98 - g - min 39 (98 - g) = 0 := by omega
    simp only [hlen0, Nat.zero_min, Nat.sub_zero, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    unfold ramp; simp

private theorem ramp_4_closed {l : ℕ} (hl : l ≤ 28) :
    ramp 170 4 l = l * (172 - 2 * l) := by
  unfold ramp; dsimp only
  rw [min_eq_left (by omega : l ≤ 170 / 4 + 1)]
  rcases l with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have hle1 : (k + 1) * k * 4 ≤ 2 * (k + 1) * 170 := by
      rw [show (k + 1) * k * 4 = (k + 1) * (4 * k) by ring,
          show 2 * (k + 1) * 170 = (k + 1) * 340 by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have : 2 * (k + 1) * 170 - (k + 1) * k * 4 = 2 * ((k + 1) * (172 - 2 * (k + 1))) := by
      zify [show 2 * (k + 1) ≤ 172 by omega, hle1]; ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]

private theorem ramp_3_closed {r d : ℕ} (hr : r ≤ 27) (hd : d ≤ 43 - r) :
    ramp (170 - r - 3 * (r + 1)) 3 d =
      d * (2 * (170 - r - 3 * (r + 1)) - 3 * (d - 1)) / 2 := by
  unfold ramp; dsimp only
  rw [min_eq_left (by omega : d ≤ (170 - r - 3 * (r + 1)) / 3 + 1)]
  congr 1
  rcases d with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have hle1 : (k + 1) * k * 3 ≤ 2 * (k + 1) * (170 - r - 3 * (r + 1)) := by
      rw [show (k + 1) * k * 3 = (k + 1) * (3 * k) by ring,
          show 2 * (k + 1) * (170 - r - 3 * (r + 1)) = (k + 1) * (2 * (170 - r - 3 * (r + 1))) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    zify [show 3 * k ≤ 2 * (170 - r - 3 * (r + 1)) by omega, hle1]; ring

private theorem ramp_2_closed {f r d : ℕ} (hf : f ≤ 43) (hr : r ≤ f)
    (hd : 2 * d ≤ 170 - (f + r) - 2 * (f + 1) + 2) :
    ramp (170 - (f + r) - 2 * (f + 1)) 2 d =
      d * (170 - (f + r) - 2 * (f + 1) - (d - 1)) := by
  unfold ramp; dsimp only
  rw [min_eq_left (by omega : d ≤ (170 - (f + r) - 2 * (f + 1)) / 2 + 1)]
  rcases d with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have hle1 : (k + 1) * k * 2 ≤ 2 * (k + 1) * (170 - (f + r) - 2 * (f + 1)) := by
      rw [show (k + 1) * k * 2 = (k + 1) * (2 * k) by ring,
          show 2 * (k + 1) * (170 - (f + r) - 2 * (f + 1)) = (k + 1) * (2 * (170 - (f + r) - 2 * (f + 1))) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have : 2 * (k + 1) * (170 - (f + r) - 2 * (f + 1)) - (k + 1) * k * 2 =
        2 * ((k + 1) * (170 - (f + r) - 2 * (f + 1) - k)) := by
      zify [show k ≤ 170 - (f + r) - 2 * (f + 1) by omega, hle1]; ring
    rw [this, Nat.mul_div_cancel_left _ (by decide)]

private theorem fastRevPos_eq (g r f u l0 h0 j0 : ℕ) (hg : 60 ≤ g)
    (hl0 : l0 = min r (u / 3) + 1)
    (hh0 : max l0 h0 = max (min r (u / 3) + 1) (min f ((u - r) / 2) + 1))
    (hj0 : max (max l0 h0) j0 = max (max (min r (u / 3) + 1) (min f ((u - r) / 2) + 1)) (u - (f + r) + 1)) :
    fastRevPos (Nat.sub (Nat.mul 2 g) 118) (Nat.sub 98 g) r (Nat.add f r) u l0 h0 j0 =
      reverseRamp (170 + 2 * g) 288 (98 - g) r f u := by
  dsimp only [fastRevPos, reverseRamp]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, nmin_eq, nmax_eq, fastRamp_eq, fastRamp1_eq]
  have hm1 : 170 + 2 * g - 288 = 2 * g - 118 := by omega
  have hm2 : 2 * g - 118 + (98 - g) - 1 = 170 + 2 * g + (98 - g) - 1 - 288 := by omega
  simp only [min_max_min]
  rw [hm1, hm2, hj0, hh0, hl0]

private theorem fastEdge_eq (g r f u l0 h0 j0 : ℕ)
    (hl0 : l0 = min r (u / 3) + 1)
    (hh0 : max l0 h0 = max (min r (u / 3) + 1) (min f ((u - r) / 2) + 1))
    (hj0 : max (max l0 h0) j0 = max (max (min r (u / 3) + 1) (min f ((u - r) / 2) + 1)) (u - (f + r) + 1))
    (hlj : l0 ≤ j0) (hhj : h0 ≤ j0) :
    fastEdge g r (Nat.add f r) u l0 h0 j0 = reverseRamp (170 + 2 * g) 288 (98 - g) r f u := by
  dsimp only [fastEdge]
  cases hg59 : Nat.ble g 59
  · have hge60 : 60 ≤ g := by
      have : ¬ g ≤ 59 := fun hle => by rw [Nat.ble_eq.mpr hle] at hg59; exact Bool.false_ne_true hg59.symm
      omega
    dsimp only
    exact fastRevPos_eq g r f u l0 h0 j0 hge60 hl0 hh0 hj0
  · have hle59 : g ≤ 59 := Nat.ble_eq.mp hg59
    dsimp only
    cases h267 : Nat.ble (Nat.add 267 g) (Nat.add 288 u)
    · dsimp only [reverseRamp]
      have hm0 : 170 + 2 * g - 288 = 0 := by omega
      simp only [Nat.add_eq, Nat.sub_eq, nmin_eq, fastRamp1_eq, hm0, Nat.zero_sub, ramp_zero_m, Nat.mul_zero, Nat.zero_add]
      simp only [min_max_min, ← hj0]
      have hmj : max (max l0 h0) j0 = j0 := by omega
      rw [hmj]
      have hm1 : g - 21 - u = 170 + 2 * g + (98 - g) - 1 - 288 - u := by omega
      rw [hm1]
    · have hle288 : 267 + g ≤ 288 + u := Nat.ble_eq.mp h267
      dsimp only [reverseRamp]
      have hm0 : 170 + 2 * g - 288 = 0 := by omega
      have hm1 : 170 + 2 * g + (98 - g) - 1 - 288 - u = 0 := by omega
      simp only [hm0, hm1, Nat.zero_sub, ramp_zero_m, Nat.mul_zero, Nat.add_zero]

private theorem demRowBodyC_eq (b c d : ℕ) (hd : d ≤ 27) (hcd : c + d ≤ 43) (hb : b ≤ 98 - 3 * d - 2 * c) :
    let cd := Nat.add c d
    let f := Nat.sub 43 cd
    let r := nmin (Nat.sub 27 d) f
    let fr := Nat.add f r
    let bmax := Nat.sub (Nat.sub 98 (Nat.mul 3 d)) (Nat.mul 2 c)
    demRowBodyC b cd f r fr (Nat.mul 3 r) (Nat.add r (Nat.mul 2 f)) bmax (Nat.add bmax (nmin c r)) =
      rowBill 170 b c d := by
  dsimp only [demRowBodyC, rowBill, baseFee, edgeFee, Tickets.limit]
  rw [letN_eq]
  have hg_eq : Nat.add b (Nat.add c d) = b + c + d := by simp only [Nat.add_eq]; omega
  have hg_le : b + c + d ≤ 98 := by omega
  rw [rev2_eq_zero (b + c + d) _ _ _ hg_le, Nat.sub_zero]
  set f := 43 - (c + d)
  set r := min (27 - d) f
  have hf_le : f ≤ 43 := by omega
  have hr_le_f : r ≤ f := min_le_right ..
  have hr_le_27 : r ≤ 27 := (min_le_left ..).trans (by omega)
  have hu_eq :
      nmin (nmin (nmin (nmin (Nat.mul 3 (Nat.sub (Nat.sub (Nat.sub 98 (Nat.mul 3 d)) (Nat.mul 2 c)) b))
        (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub (Nat.sub 98 (Nat.mul 3 d)) (Nat.mul 2 c)) b)) (nmin (Nat.sub 27 d) (Nat.sub 43 (Nat.add c d)))))
        (Nat.add (Nat.sub (Nat.sub 98 (Nat.mul 3 d)) (Nat.mul 2 c)) (nmin c (nmin (Nat.sub 27 d) (Nat.sub 43 (Nat.add c d))))))
        (nmin (Nat.div (Nat.mul 3 (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub (Nat.sub 98 (Nat.mul 3 d)) (Nat.mul 2 c)) b)) b)) 4)
        (Nat.div (Nat.add (Nat.mul 2 (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub (Nat.sub 98 (Nat.mul 3 d)) (Nat.mul 2 c)) b)) b)) (nmin (Nat.sub 27 d) (Nat.sub 43 (Nat.add c d)))) 3)))
        (nmin (Nat.add (Nat.sub (Nat.sub (Nat.sub 98 (Nat.mul 3 d)) (Nat.mul 2 c)) b) (Nat.add (Nat.sub 43 (Nat.add c d)) (nmin (Nat.sub 27 d) (Nat.sub 43 (Nat.add c d)))))
        (Nat.div (Nat.add (Nat.add (Nat.mul 2 (Nat.sub (Nat.sub (Nat.sub 98 (Nat.mul 3 d)) (Nat.mul 2 c)) b)) b) (Nat.add (Nat.sub 43 (Nat.add c d)) (nmin (Nat.sub 27 d) (Nat.sub 43 (Nat.add c d))))) 2))
      =
      min (min (min (min (3 * (98 - (b + 2 * c + 3 * d))) (2 * (98 - (b + 2 * c + 3 * d)) + r))
        (min (98 - (b + 2 * c + 3 * d) + b + c) (98 - (b + 2 * c + 3 * d) + b + r)))
        (min ((6 * (98 - (b + 2 * c + 3 * d)) + 3 * b) / 4) ((4 * (98 - (b + 2 * c + 3 * d)) + 2 * b + r) / 3)))
        (min (98 - (b + 2 * c + 3 * d) + f + r) ((2 * (98 - (b + 2 * c + 3 * d)) + b + f + r) / 2)) := by
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, nmin_eq]
    have h1 : 98 - 3 * d - 2 * c - b = 98 - (b + 2 * c + 3 * d) := by omega
    have h2 : 98 - 3 * d - 2 * c + min c r = min (98 - (b + 2 * c + 3 * d) + b + c) (98 - (b + 2 * c + 3 * d) + b + r) := by
      rcases le_total c r with hcr | hrc
      · rw [min_eq_left hcr, min_eq_left (by omega : 98 - (b + 2 * c + 3 * d) + b + c ≤ 98 - (b + 2 * c + 3 * d) + b + r)]; omega
      · rw [min_eq_right hrc, min_eq_right (by omega : 98 - (b + 2 * c + 3 * d) + b + r ≤ 98 - (b + 2 * c + 3 * d) + b + c)]; omega
    have h3 : 3 * (2 * (98 - 3 * d - 2 * c - b) + b) = 6 * (98 - (b + 2 * c + 3 * d)) + 3 * b := by omega
    have h4 : 2 * (2 * (98 - 3 * d - 2 * c - b) + b) = 4 * (98 - (b + 2 * c + 3 * d)) + 2 * b := by omega
    change min (min (min (min (3 * (98 - 3 * d - 2 * c - b)) (2 * (98 - 3 * d - 2 * c - b) + r)) (98 - 3 * d - 2 * c + min c r))
      (min (3 * (2 * (98 - 3 * d - 2 * c - b) + b) / 4) ((2 * (2 * (98 - 3 * d - 2 * c - b) + b) + r) / 3)))
      (min (98 - 3 * d - 2 * c - b + (f + r)) ((2 * (98 - 3 * d - 2 * c - b) + b + (f + r)) / 2)) = _
    rw [h3, h4, h2, h1]; simp only [Nat.add_assoc]
  rw [hu_eq, hg_eq]
  set u := min (min (min (min (3 * (98 - (b + 2 * c + 3 * d))) (2 * (98 - (b + 2 * c + 3 * d)) + r))
        (min (98 - (b + 2 * c + 3 * d) + b + c) (98 - (b + 2 * c + 3 * d) + b + r)))
        (min ((6 * (98 - (b + 2 * c + 3 * d)) + 3 * b) / 4) ((4 * (98 - (b + 2 * c + 3 * d)) + 2 * b + r) / 3)))
        (min (98 - (b + 2 * c + 3 * d) + f + r) ((2 * (98 - (b + 2 * c + 3 * d)) + b + f + r) / 2))
  have hu_le_sfr : u ≤ 98 - (b + 2 * c + 3 * d) + f + r :=
    (min_le_right ..).trans (min_le_left ..)
  have hu_le_half : 2 * u ≤ 2 * (98 - (b + 2 * c + 3 * d)) + b + f + r := by
    have : u ≤ (2 * (98 - (b + 2 * c + 3 * d)) + b + f + r) / 2 := (min_le_right ..).trans (min_le_right ..)
    omega
  have hu_le_98 : u ≤ 98 := by
    have : u ≤ 98 - (b + 2 * c + 3 * d) + b + c := ((min_le_left ..).trans (min_le_left ..)).trans (min_le_right ..) |>.trans (min_le_left ..)
    omega
  clear hu_eq
  clear_value u
  have h2u : 2 * u ≤ 170 + f + r := by omega
  clear hu_le_half
  have hfr_eq : Nat.add (Nat.sub 43 (Nat.add c d)) (nmin (Nat.sub 27 d) (Nat.sub 43 (Nat.add c d))) = Nat.add f r := by
    simp only [f, r, Nat.add_eq, Nat.sub_eq, nmin_eq]
  have hr_eq : nmin (Nat.sub 27 d) (Nat.sub 43 (Nat.add c d)) = r := by
    simp only [r, f, Nat.add_eq, Nat.sub_eq, nmin_eq]
  have hf_eq : Nat.sub 43 (Nat.add c d) = f := by simp only [f, Nat.add_eq, Nat.sub_eq]
  rw [hfr_eq, hr_eq, hf_eq]
  clear_value r f
  cases hu1 : Nat.ble u (Nat.mul 3 r)
  · have hgt1 : 3 * r < u := by
      have : ¬ u ≤ 3 * r := fun hle => by
        have hble : Nat.ble u (Nat.mul 3 r) = true := Nat.ble_eq.mpr hle
        rw [hble] at hu1; exact Bool.false_ne_true hu1.symm
      omega
    dsimp only
    cases hu2 : Nat.ble u (Nat.add r (Nat.mul 2 f))
    · have hgt2 : r + 2 * f < u := by
        have : ¬ u ≤ r + 2 * f := fun hle => by
          have hble : Nat.ble u (Nat.add r (Nat.mul 2 f)) = true := Nat.ble_eq.mpr hle
          rw [hble] at hu2; exact Bool.false_ne_true hu2.symm
        omega
      dsimp only
      have hl0 : r + 1 = min r (u / 3) + 1 := by omega
      have hh0 : max (r + 1) (f + 1) = max (min r (u / 3) + 1) (min f ((u - r) / 2) + 1) := by omega
      have hj0 : max (max (r + 1) (f + 1)) (u - (f + r) + 1) =
          max (max (min r (u / 3) + 1) (min f ((u - r) / 2) + 1)) (u - (f + r) + 1) := by omega
      rw [Nat.add_eq]
      congr 1
      · simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, fastRamp1_eq, clippedRamp]
        rw [show min (191 - (b + c + d)) (min r (u / 3) + 1) = r + 1 by omega,
            show min (191 - (b + c + d)) (max (r + 1) (min f ((u - r) / 2) + 1)) = f + 1 by omega,
            show min (191 - (b + c + d)) (max (f + 1) (u - (f + r) + 1)) = u - (f + r) + 1 by omega,
            ramp_4_closed (by omega : r + 1 ≤ 28),
            ramp_3_closed hr_le_27 (by omega : f + 1 - (r + 1) ≤ 43 - r),
            ramp_2_closed hf_le hr_le_f (by omega : 2 * (u - (f + r) + 1 - (f + 1)) ≤ 170 - (f + r) - 2 * (f + 1) + 2)]
      · exact fastEdge_eq (b + c + d) r f u _ _ _ (by simp only [Nat.add_eq]; exact hl0)
          (by simp only [Nat.add_eq]; exact hh0)
          (by simp only [Nat.add_eq, Nat.sub_eq]; exact hj0)
          (by simp only [Nat.add_eq, Nat.sub_eq]; omega) (by simp only [Nat.add_eq, Nat.sub_eq]; omega)
    · have hle2 : u ≤ r + 2 * f := Nat.ble_eq.mp hu2
      dsimp only
      have hl0 : r + 1 = min r (u / 3) + 1 := by omega
      have hh0 : max (r + 1) ((u - r) / 2 + 1) = max (min r (u / 3) + 1) (min f ((u - r) / 2) + 1) := by omega
      have hj0 : max (max (r + 1) ((u - r) / 2 + 1)) ((u - r) / 2 + 1) =
          max (max (min r (u / 3) + 1) (min f ((u - r) / 2) + 1)) (u - (f + r) + 1) := by omega
      rw [Nat.add_eq]
      congr 1
      · simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, fastRamp1_eq, clippedRamp]
        rw [show min (191 - (b + c + d)) (min r (u / 3) + 1) = r + 1 by omega,
            show min (191 - (b + c + d)) (max (r + 1) (min f ((u - r) / 2) + 1)) = (u - r) / 2 + 1 by omega,
            show min (191 - (b + c + d)) (max ((u - r) / 2 + 1) (u - (f + r) + 1)) = (u - r) / 2 + 1 by omega,
            Nat.sub_self, show ramp (170 - (f + r) - 2 * ((u - r) / 2 + 1)) 2 0 = 0 by unfold ramp; simp,
            ramp_4_closed (by omega : r + 1 ≤ 28),
            ramp_3_closed hr_le_27 (by omega : (u - r) / 2 + 1 - (r + 1) ≤ 43 - r)]
        simp only [Nat.add_zero]
      · exact fastEdge_eq (b + c + d) r f u _ _ _ (by simp only [Nat.add_eq]; exact hl0)
          (by simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; exact hh0)
          (by simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; exact hj0)
          (by simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]; omega) le_rfl
  · have hle1 : u ≤ 3 * r := Nat.ble_eq.mp hu1
    dsimp only
    have hl0 : u / 3 + 1 = min r (u / 3) + 1 := by omega
    have hh0 : max (u / 3 + 1) (u / 3 + 1) = max (min r (u / 3) + 1) (min f ((u - r) / 2) + 1) := by omega
    have hj0 : max (max (u / 3 + 1) (u / 3 + 1)) (u / 3 + 1) =
        max (max (min r (u / 3) + 1) (min f ((u - r) / 2) + 1)) (u - (f + r) + 1) := by omega
    rw [Nat.add_eq]
    congr 1
    · simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq, fastRamp1_eq, clippedRamp]
      rw [show min (191 - (b + c + d)) (min r (u / 3) + 1) = u / 3 + 1 by omega,
          show min (191 - (b + c + d)) (max (u / 3 + 1) (min f ((u - r) / 2) + 1)) = u / 3 + 1 by omega,
          show min (191 - (b + c + d)) (max (u / 3 + 1) (u - (f + r) + 1)) = u / 3 + 1 by omega,
          Nat.sub_self, show ramp (170 - r - 3 * (u / 3 + 1)) 3 0 = 0 by unfold ramp; simp,
          show ramp (170 - (f + r) - 2 * (u / 3 + 1)) 2 0 = 0 by unfold ramp; simp,
          ramp_4_closed (by omega : u / 3 + 1 ≤ 28)]
      simp only [Nat.add_zero]
    · exact fastEdge_eq (b + c + d) r f u _ _ _ (by simp only [Nat.add_eq, nat_div_eq]; exact hl0)
        (by simp only [Nat.add_eq, nat_div_eq]; exact hh0)
        (by simp only [Nat.add_eq, nat_div_eq]; exact hj0) le_rfl le_rfl

private theorem demLoopB_eq (cd f r fr r3 rf2 bmax bcr n acc : ℕ) :
    demLoopB cd f r fr r3 rf2 bmax bcr n acc = acc + loop (fun b => demRowBodyC b cd f r fr r3 rf2 bmax bcr) n := by
  induction n generalizing acc with
  | zero => simp [demLoopB, loop]
  | succ k ih =>
    dsimp only [demLoopB]; rw [ih, loop, Nat.add_eq, Nat.add_assoc]
    congr 1; exact Nat.add_comm _ _

private theorem demLoopC_eq (d : ℕ) (hd : d ≤ 27) (n acc : ℕ) :
    demLoopC d n acc = acc + loop (fun c => loop (fun b => clipped (rowBill 170) b c d) (98-3*d-2*c+1)) n := by
  induction n generalizing acc with
  | zero => simp [demLoopC, loop]
  | succ c ih =>
    dsimp only [demLoopC]; rw [letN_eq, Nat.add_eq]; cases h : Nat.ble (c + d) 43 <;> dsimp only
    · have hgt : ¬ c + d ≤ 43 := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.false_ne_true h.symm
      rw [ih]; conv_rhs => rw [loop]
      have h0 : loop (fun b => clipped (rowBill 170) b c d) (98-3*d-2*c+1) = 0 :=
        (loop_congr_ext fun b _ => by simp [clipped, hgt]).trans (loop_zero _)
      rw [h0, Nat.add_zero]
    · have hle : c + d ≤ 43 := Nat.ble_eq.mp h
      simp only [letN_eq]; rw [ih, demLoopB_eq]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
      conv_rhs => rw [loop]
      rw [Nat.add_assoc]; congr 1; rw [Nat.add_comm _ (loop (fun b => clipped (rowBill 170) b c d) _)]
      congr 1; refine loop_congr_ext fun b hb => ?_
      simp only [clipped, if_pos hle]
      exact demRowBodyC_eq b c d hd hle (Nat.lt_succ_iff.mp hb)

private theorem demLoopD_eq (n : ℕ) (hn : n ≤ 28) (acc : ℕ) :
    demLoopD n acc = acc + loop (fun d => loop (fun c => loop (fun b => clipped (rowBill 170) b c d) (98-3*d-2*c+1)) ((98-3*d)/2+1)) n := by
  induction n generalizing acc with
  | zero => simp [demLoopD, loop]
  | succ d ih =>
    dsimp only [demLoopD]; rw [letN_eq, ih (by omega), demLoopC_eq d (by omega)]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
    conv_rhs => rw [loop]
    rw [Nat.add_assoc]; congr 1; exact Nat.add_comm _ _

private theorem rows_trim (f : ℕ → ℕ → ℕ → ℕ) :
    rows 98 27 (clipped f) =
      loop (fun d => loop (fun c => loop (fun b => clipped f b c d) (98-3*d-2*c+1)) ((98-3*d)/2+1)) 28 := by
  unfold rows
  have hsplit : 98/3+1 = 28 + (98/3 + 1 - 28) := by decide
  rw [hsplit]
  have hzero : ∀ k : ℕ, loop (fun d => if d ≤ 27 then loop (fun c => loop (fun b => clipped f b c d) (98-3*d-2*c+1)) ((98-3*d)/2+1) else 0) (28 + k) =
      loop (fun d => if d ≤ 27 then loop (fun c => loop (fun b => clipped f b c d) (98-3*d-2*c+1)) ((98-3*d)/2+1) else 0) 28 := by
    intro k; induction k with
    | zero => rfl
    | succ m ihm => rw [Nat.add_succ, loop, ihm, if_neg (by omega), Nat.add_zero]
  rw [hzero _]
  refine loop_congr_ext fun d hd => by rw [if_pos (Nat.lt_succ_iff.mp hd)]

private theorem cap_rows_eq : rows 98 27 capacity = capAllFast := by
  unfold capacity capAllFast
  dsimp only
  rw [rows_trim, capLoopD_eq 28 le_rfl 0, Nat.zero_add]

private theorem dem_rows_eq : rows 98 27 demand = demAllFast := by
  unfold demand demAllFast
  rw [rows_trim, demLoopD_eq 28 le_rfl 0, Nat.zero_add]

theorem cap_eval : capAllFast = 65408913076780 := by decide +kernel
theorem dem_eval : demAllFast = 249511178 := by decide +kernel

theorem surplus :
    heightSum 132040 (170*178353) = 262144 * bill 170 + 1054831148 := by
  have hc : heightSum 132040 (170*178353) = 65408913076780 := by
    rw [← col_rows (show 0 < 132040 by decide) (170*178353)]
    exact cap_rows_eq.trans cap_eval
  have hf : bill 170 = 249511178 := by
    rw [← fee_rows 170]
    exact dem_rows_eq.trans dem_eval
  rw [hc, hf]

theorem small_pick {k ι : Type} [Field k] [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 170 229 98 27 132040 (170*178353),F ≠ 0 := by
  apply pick_tile
  rewrite [hn,surplus]
  exact Nat.lt_add_of_pos_right (by decide)

end Aster71.Contact.JointSeed.Entry
end
