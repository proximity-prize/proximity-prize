import Mathlib.Data.Nat.Bitwise
import ProximityPrize.SubmissionLower.LinearBigBatch19x11
import ProximityPrize.SubmissionLower.LinearSmallFast19
import ProximityPrize.SubmissionLower.SproutForm19
import ProximityPrize.SubmissionLower.OrchardTwin19
import ProximityPrize.SubmissionLower.ClusterStart19
import ProximityPrize.SubmissionLower.EntryPocket
import ProximityPrize.SubmissionLower.FixedPriorUnion19
import ProximityPrize.SubmissionLower.LinearSmallSurplus19
import ProximityPrize.SubmissionLower.BlossomExtract19
import ProximityPrize.SubmissionLower.LinearFlexLaunch19
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 28000
namespace LinearBig19
open Finset

abbrev base : ℕ := 4294967296

def enc (n : ℕ) (f : ℕ → ℕ) := ∑ j ∈ range n, f j * base ^ j

variable {n m : ℕ} {f g : ℕ → ℕ}

theorem enc_ext (h : ∀ j, j < n → f j = g j) : enc n f = enc n g := by
  unfold enc
  refine sum_congr rfl fun j hj => ?_
  rw [h _ (mem_range.mp hj)]

theorem enc_head (n : ℕ) (f : ℕ → ℕ) :
    enc (n+1) f = f 0 + base * enc n (fun j => f (j+1)) := by
  rw [enc, sum_range_succ', pow_zero, mul_one, add_comm, enc, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

theorem enc_split (n m : ℕ) (f : ℕ → ℕ) :
    enc (n+m) f = enc n f + base ^ n * enc m (fun j => f (n+j)) := by
  rw [enc, sum_range_add, enc, enc, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

theorem enc_add (n : ℕ) (f g : ℕ → ℕ) :
    enc n f + enc n g = enc n (fun j => f j + g j) := by
  simp only [enc,add_mul,sum_add_distrib]

theorem enc_sub (h : ∀ j, j < n → g j ≤ f j) :
    enc n f - enc n g = enc n (fun j => f j - g j) := by
  have e : enc n (fun j => f j - g j) + enc n g = enc n f := by
    rw [enc_add]
    exact enc_ext fun j hj => Nat.sub_add_cancel (h _ hj)
  omega

theorem enc_mul (n x : ℕ) (f : ℕ → ℕ) :
    x * enc n f = enc n (fun j => x * f j) := by
  simp only [enc,mul_sum,mul_assoc]

theorem enc_and (hf : ∀ j, j < n → f j < base) (hg : ∀ j, j < n → g j < base) :
    enc n f &&& enc n g = enc n (fun j => f j &&& g j) := by
  induction n generalizing f g with
  | zero => simp [enc]
  | succ n ih =>
    have h1 := ih (f:=fun j => f (j+1)) (g:=fun j => g (j+1))
      (fun j hj => hf _ (by omega)) (fun j hj => hg _ (by omega))
    rw [enc_head,enc_head _ g,enc_head _ (fun j => f j &&& g j),← h1]
    let x := f 0 + base * enc n (fun j => f (j+1))
    let y := g 0 + base * enc n (fun j => g (j+1))
    have hf0 := hf 0 (by omega)
    have hg0 := hg 0 (by omega)
    have hm : (x &&& y) % base = f 0 &&& g 0 := by
      rw [show (x &&& y) % base = x % base &&& y % base from Nat.and_mod_two_pow (n:=32)]
      simp only [x,y,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf0,Nat.mod_eq_of_lt hg0]
    have hd : (x &&& y) / base =
        enc n (fun j => f (j+1)) &&& enc n (fun j => g (j+1)) := by
      rw [show (x &&& y) / base = x / base &&& y / base from Nat.and_div_two_pow (n:=32)]
      simp only [x,y,Nat.add_mul_div_left _ _ (by decide : 0 < base),
        Nat.div_eq_of_lt hf0, Nat.div_eq_of_lt hg0,zero_add]
    exact (Nat.mod_add_div (x &&& y) base).symm.trans (by rw [hm,hd])

theorem enc_div (x : ℕ) (hx : 0 < x) (h : ∀ j, j < n → x ∣ f j) :
    enc n f / x = enc n (fun j => f j / x) := by
  have hp : x * enc n (fun j => f j / x) = enc n f := by
    rw [enc_mul]
    exact enc_ext fun j hj => Nat.mul_div_cancel' (h _ hj)
  exact (congrArg (· / x) hp.symm).trans (Nat.mul_div_cancel_left _ hx)

theorem enc_shift (r : ℕ) (hr : r ≤ 14) (hf : ∀ j, j < n → f j < 4096 * 2^r) :
    enc n (fun _ => 4095) &&& (enc n f >>> r) =
      enc n (fun j => f j / 2^r) := by
  have hlat : (enc n (fun _ => 4095 * 2^r)) >>> r = enc n (fun _ => 4095) := by
    rw [Nat.shiftRight_eq_div_pow, enc_div _ (by positivity)
      (fun _ _ => dvd_mul_left _ _)]
    exact enc_ext fun j _ => Nat.mul_div_cancel _ (by positivity)
  have hl (a : ℕ) (ha : a < 4096 * 2^r) :
      ((4095 * 2^r) &&& a) / 2^r = a / 2^r := by
    rw [Nat.and_div_two_pow, Nat.mul_div_cancel _ (by positivity), Nat.and_comm]
    have hq : a/2^r < 2^12 := Nat.div_lt_of_lt_mul (by rw [mul_comm];exact ha)
    exact Nat.and_two_pow_sub_one_of_lt_two_pow hq
  have db (j : ℕ) (hj : j < n) : (2^r) ∣ (4095*2^r &&& f j) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.and_mod_two_pow, Nat.mul_mod_left, Nat.zero_and]
  have ht : 2^r ≤ 16384 := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  rw [← hlat, ← Nat.shiftRight_and_distrib, enc_and
      (fun _ _ => by unfold base;omega) (fun j hj => by have := hf j hj; unfold base; omega),
      Nat.shiftRight_eq_div_pow,enc_div _ (by positivity) db]
  exact enc_ext fun j hj => hl _ (hf j hj)

theorem enc_ps (hf : ∀ j, j < n → f j < 16384) (hg : ∀ j, j < n → g j < 16384) :
    ps (enc n (fun _ => 16384)) (enc n f) (enc n g) =
      enc n (fun j => f j - g j) := by
  let d (j : ℕ) := 16384 + f j - g j
  let z (j : ℕ) := d j / 16384
  have hd (j : ℕ) (hj : j < n) : d j < 32768 := by
    unfold d; have := hf j hj; omega
  have hz (j : ℕ) (hj : j < n) : z j ≤ 1 := by unfold z; have := hd j hj; omega
  have hD : enc n (fun _ => 16384) + enc n f - enc n g = enc n d := by
    rw [enc_add,enc_sub (fun j hj => by have := hg j hj; omega)]
  have hQ : enc n d &&& enc n (fun _ => 16384) = 16384 * enc n z := by
    rw [enc_and (fun j hj => by have := hd j hj;unfold base;omega)
          (fun _ _ => by decide),enc_mul]
    refine enc_ext fun j hj => ?_
    have HH := hd j hj
    change d j &&& (2^14) = 16384*(d j/16384)
    rw [Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
    by_cases b : d j / 16384 = 1
    · rw [show (2:ℕ)^14 = 16384 by decide,b];decide
    · rw [show (2:ℕ)^14 = 16384 by decide,show d j / 16384 = 0 by omega];decide
  have hS : (16384 * enc n z) >>> 14 = enc n z := by
    rw [Nat.shiftRight_eq_div_pow,show (2:ℕ)^14 = 16384 by decide,Nat.mul_div_cancel_left _ (by decide)]
  change (enc n (fun _ => 16384) + enc n f - enc n g) &&&
     (((enc n (fun _ => 16384) + enc n f - enc n g) &&& enc n (fun _ => 16384)) -
      (((enc n (fun _ => 16384) + enc n f - enc n g) &&& enc n (fun _ => 16384)) >>> 14)) = _
  rw [hD,hQ,hS,enc_mul,enc_sub (fun j _ => by omega),
    enc_and (fun j hj => by have := hd j hj;unfold base;omega)
      (fun j hj => by have := hz j hj;unfold base;omega)]
  refine enc_ext fun j hj => ?_
  have h1 := hf j hj
  have h2 := hg j hj
  by_cases hb : g j ≤ f j
  · rw [show z j = 1 by unfold z d;omega]
    change d j &&& (2^14-1) = f j - g j
    rw [Nat.and_two_pow_sub_one_eq_mod]
    unfold d;omega
  · rw [show z j = 0 by unfold z d;omega]
    simp [Nat.sub_eq_zero_of_le (le_of_not_ge hb)]

end LinearBig19

namespace LinearBig19
open Finset

variable {n m : ℕ} {f g : ℕ → ℕ}

theorem enc_small (hf : ∀ j, j < n → f j < 1024) :
    4194304 * enc n f < base ^ n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have hs := ih (fun j hj => hf j (by omega))
    have hh := Nat.mul_le_mul_right (base ^ n) (show f n ≤ 1023 by have hh := hf n (by omega);omega)
    rw [show enc (n+1) f = enc n f + f n * base ^ n from sum_range_succ _ _,pow_succ]
    unfold base at *
    omega

theorem enc_central (hn : 0 < n) (ht : n ≤ 4096)
    (hf : ∀ j, j < n → f j < 1024) (hg : ∀ j, j < n → g j < 1024) :
    enc n f * enc n g / base ^ (n-1) % base =
      ∑ j ∈ range n, f j * g (n-1-j) := by
  let r (j : ℕ) := n-1-j
  let loss (j : ℕ) := f j * base ^ j * enc (r j) g
  let tail (j : ℕ) := f j * enc j (fun k => g (r j + (k+1)))
  have er (j : ℕ) (hj : j < n) : r j + j = n-1 := by unfold r;omega
  have key (j : ℕ) (hj : j < n) :
      f j * base ^ j * enc n g =
        loss j + base^(n-1) * (f j * g (r j) + base * tail j) := by
    have et : enc n g = enc (r j) g + base ^ r j *
        (g (r j) + base * enc j (fun k => g (r j+(k+1)))) := by
      have h := enc_split (r j) (j+1) g
      rw [show r j + (j+1) = n by unfold r;omega,enc_head] at h
      simpa only [Nat.add_zero] using h
    rw [et, ← er j hj, pow_add]
    unfold loss tail
    ring
  have low : (∑ j ∈ range n, loss j) < base ^ (n-1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n)
    rw [mul_sum]
    calc
      _ < ∑ _j ∈ range n, base ^ (n-1) := by
        refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun j hj => ?_
        have hj := mem_range.mp hj
        have hm : n * f j ≤ 4194304 :=
          Nat.mul_le_mul ht (show f j ≤ 1024 from le_of_lt (hf _ hj))
        have hs := enc_small (n:=r j) (f:=g) (fun k hk => hg k (by unfold r at hk;omega))
        rw [← er j hj,pow_add]
        calc
          n * loss j = (n * f j * enc (r j) g) * base^j := by unfold loss;ring
          _ ≤ (4194304 * enc (r j) g) * base^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
          _ < base ^ r j * base ^ j := Nat.mul_lt_mul_of_pos_right hs (by unfold base;positivity)
      _ = _ := by simp
  have high : (∑ j ∈ range n, f j * g (r j)) < base := by
    calc
      _ ≤ ∑ _j ∈ range n, 1023 * 1023 := by
        refine sum_le_sum fun j hj => ?_
        have hj := mem_range.mp hj
        have h1 := hf _ hj
        have h2 := hg (r j) (by unfold r; omega)
        exact Nat.mul_le_mul (by omega : f j ≤ 1023) (by omega : g (r j) ≤ 1023)
      _ = n * (1023*1023) := by simp
      _ < base := by unfold base; omega
  have eq : enc n f * enc n g = (∑ j ∈ range n, loss j) + base ^ (n-1) *
      ((∑ j ∈ range n, f j * g (r j)) + base * (∑ j ∈ range n, tail j)) := by
    rw [enc,sum_mul]
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j hj => key j (mem_range.mp hj)
  rw [eq,Nat.add_mul_div_left _ _ (by unfold base;positivity),Nat.div_eq_of_lt low,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt high]

theorem unit_rel (n : ℕ) : 4294967295 * enc n (fun _ => 1) + 1 = base^n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [enc_head,pow_succ]
    unfold base at *
    omega

theorem ramp_rel (n : ℕ) :
    4294967295 * enc n (fun j => j) + base * enc n (fun _ => 1) = n * base^n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [show enc (n+1) (fun j => j) = enc n (fun j => j) + n * base ^ n from sum_range_succ _ _,
      show enc (n+1) (fun _ => 1) = enc n (fun _ => 1) + 1 * base ^ n from sum_range_succ _ _,
      pow_succ]
    unfold base at *
    nlinarith only [ih]

theorem blk_eq (n : ℕ) : blk n = base ^ n := by
  change (1:ℕ) <<< (32*n) = base ^ n
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl

theorem unit_eq (n : ℕ) : unit n = enc n (fun _ => 1) := by
  change (blk n - 1) / 4294967295 = _
  rw [blk_eq, ← unit_rel n, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem ramp_eq (n : ℕ) : ramp n = enc n (fun j => j) := by
  change (n * blk n - base * unit n) / 4294967295 = _
  rw [blk_eq, unit_eq, ← ramp_rel n, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

def mirror (n j : ℕ) := min j (2*n-1-j)
def pack (n : ℕ) (f : ℕ → ℕ) := enc (2*n) (fun j => f (mirror n j))

theorem mirror_lt {j : ℕ} (hj : j < 2*n) : mirror n j < n := by unfold mirror;omega

theorem pack_ext (h : ∀ j, j < n → f j = g j) : pack n f = pack n g :=
  enc_ext fun j hj => h _ (mirror_lt hj)

theorem mirror_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range (2*n), f (mirror n j)) = 2 * ∑ j ∈ range n, f j := by
  rw [two_mul n,sum_range_add,two_mul]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [show mirror n j = j by have := mem_range.mp hj;unfold mirror;omega]
  · refine Eq.trans ?_ (sum_range_reflect f n)
    refine sum_congr rfl fun j hj => ?_
    rw [show mirror n (n+j) = n-1-j by have := mem_range.mp hj;unfold mirror;omega]

theorem sm_eq (ht : n ≤ 4096) (hf : ∀ j, j < n → f j < 1024) :
    sm (pack n f) = ∑ j ∈ range n, f j := by
  have hc (m : ℕ) (g : ℕ → ℕ) (hmg : ∀ j, j < m → g j < 1024) (hm : m ≤ 8192) :
      enc m g % 4294967295 = ∑ j ∈ range m, g j := by
    induction m with
    | zero => simp [enc]
    | succ m ih =>
      have bh : ∑ j ∈ range (m+1), g j < 4294967295 := by
        calc
          _ ≤ ∑ _j ∈ range (m+1), 1024 := sum_le_sum fun j hj => le_of_lt (hmg _ (mem_range.mp hj))
          _ = (m+1)*1024 := by simp
          _ < _ := by omega
      rw [sum_range_succ] at bh
      rw [show enc (m+1) g = enc m g + g m * base ^ m from sum_range_succ _ _,sum_range_succ,
        Nat.add_mod,ih (fun j hj => hmg _ (by omega)) (by omega),Nat.mul_mod,Nat.pow_mod,
        show base%4294967295 = 1 by decide,one_pow,
        show 1%4294967295=1 by decide,mul_one,Nat.mod_mod,
        Nat.mod_eq_of_lt (show g m < 4294967295 by omega),Nat.mod_eq_of_lt bh]
  change pack n f % 4294967295 / 2 = _
  rw [pack,hc _ _ (fun j hj => hf _ (mirror_lt hj)) (by omega),mirror_sum,
    Nat.mul_div_cancel_left _ (by decide)]

theorem pack_split (n : ℕ) (f : ℕ → ℕ) :
    pack n f = enc n f + base^n * enc n (fun j => f (n-1-j)) := by
  unfold pack
  rw [two_mul n,enc_split]
  congr 1
  · refine enc_ext fun j hj => ?_
    rw [show mirror n j = j by unfold mirror;omega]
  · congr 1
    refine enc_ext fun j hj => ?_
    rw [show mirror n (n+j) = n-1-j by unfold mirror;omega]

theorem dot_eq (hn : 0 < n) (ht : n ≤ 4096)
    (hf : ∀ j, j < n → f j < 1024) (hg : ∀ j, j < n → g j < 1024) :
    dot n (pack n f) (pack n g) = ∑ j ∈ range n, f j * g j := by
  change (2^32-1) &&& (((pack n f &&& ((1 <<< (32*n)) - 1)) * (pack n g >>> (32*n))) >>> (32*n-32)) = _
  rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod]
  have lf := enc_small hf
  have lg := enc_small hg
  have hp : 0 < base^n := by unfold base;positivity
  rw [pack_split,pack_split,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow, show 32*n-32=32*(n-1) by omega,
    pow_mul,pow_mul,show (2:ℕ)^32=base by decide, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show enc n f < base^n by omega),
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (show enc n g < base^n by omega),zero_add]
  have hr : ∀ j, j<n → g (n-1-j)<1024 := fun j hj => hg _ (by omega)
  rw [enc_central hn ht hf hr]
  refine sum_congr rfl fun j hj => ?_
  rw [show n-1-(n-1-j)=j by have := mem_range.mp hj;omega]

end LinearBig19

namespace LinearBig19
open Finset

def weld (n : ℕ) (f g : ℕ → ℕ) (j : ℕ) := if j<n then f j else g (j-n)
def Edges (n x y : ℕ) (f : ℕ → ℕ) :=
  x = enc n f ∧ y = enc n (fun j => f (n-1-j))

variable {n m x y z t : ℕ} {f g : ℕ → ℕ}

theorem push (x n : ℕ) : Nat.shiftLeft x (32*n) = base^n*x := by
  change x <<< (32*n) = _
  rw [Nat.shiftLeft_eq,pow_mul,mul_comm]; rfl

theorem Edges.whole (h : Edges n x y f) :
    x + Nat.shiftLeft y (32*n) = pack n f := by
  rw [h.1,h.2,push,pack_split]

theorem Edges.sum (h : Edges n x y f) (q : Edges m z t g) :
    Edges (n+m) (x + Nat.shiftLeft z (32*n)) (Nat.shiftLeft y (32*m)+t) (weld n f g) := by
  rw [h.1,h.2,q.1,q.2,push,push]
  constructor
  · rw [enc_split]
    apply congrArg₂ Nat.add
    · exact enc_ext fun j hj => by simp [weld,hj]
    · congr 1
      exact enc_ext fun j hj => by simp [weld]
  · rw [Nat.add_comm n m,enc_split,add_comm]
    apply congrArg₂ Nat.add
    · refine enc_ext fun j hj => ?_
      simp only [weld,if_neg (show ¬m+n-1-j<n by omega),show m+n-1-j-n=m-1-j by omega]
    · congr 1
      refine enc_ext fun j hj => ?_
      simp only [weld,show m+n-1-(m+j)=n-1-j by omega,if_pos (show n-1-j<n by omega)]

theorem Edges.rising (n : ℕ) :
    Edges n (ramp n) ((n-1)*unit n-ramp n) (fun j => j) := by
  rw [ramp_eq,unit_eq,enc_mul]
  exact ⟨rfl, by simp only [mul_one];exact enc_sub (fun j hj => by omega)⟩

theorem Edges.flat (n x : ℕ) :
    Edges n (x*unit n) (x*unit n) (fun _ => x) := by
  rw [unit_eq,enc_mul];simp only [mul_one];exact ⟨rfl,rfl⟩

def Wire (w p q : ℕ) (xStack19 : Blocks) : Prop :=
  ∃ b c : ℕ → ℕ,
    Edges xStack19.n xStack19.b xStack19.br b ∧ Edges xStack19.n xStack19.c xStack19.cr c ∧
    (∀ j, j<xStack19.n → p≤c j ∧ c j<p+q ∧ b j<w-2*c j+1) ∧
    ∀ F : ℕ → ℕ → ℕ, (∑ j ∈ range xStack19.n,F (c j) (b j)) =
      ∑ a ∈ range q, ∑ j ∈ range (w-2*(p+a)+1), F (p+a) j

theorem wires (w p q : ℕ) : Wire w p q (block w p q) := by
  induction q with
  | zero =>
    refine ⟨fun _ => 0,fun _ => 0,?_,?_,?_,?_⟩ <;> simp [Edges,block,enc]
  | succ q ih =>
    let xStack19 := block w p q
    let m := w-2*(p+q)+1
    obtain ⟨b,c,hb,hc,hlim,hs⟩ := ih
    refine ⟨weld xStack19.n b (fun j => j), weld xStack19.n c (fun _ => p+q),
      hb.sum (Edges.rising m),hc.sum (Edges.flat m (p+q)),?_,?_⟩
    · intro j hj
      change j < xStack19.n+m at hj
      by_cases hd : j<xStack19.n
      · obtain ⟨h1,h2,h3⟩ := hlim j hd
        simp only [weld,if_pos hd]
        exact ⟨h1,by omega,h3⟩
      · simp only [weld, if_neg hd]
        exact ⟨by omega,by omega,show j-xStack19.n < m by omega⟩
    intro F
    change (∑ j ∈ range (xStack19.n+m), F _ _) = _
    rw [sum_range_add,sum_range_succ _ q,← hs F]
    apply congrArg₂ Nat.add
    · exact sum_congr rfl fun j hj => by simp only [weld,if_pos (show j<xStack19.n from mem_range.mp hj)]
    · exact sum_congr rfl fun j hj => by simp [weld]

theorem block_size (w p q : ℕ) (h : 0<q) (h' : q*(w+1)≤4096) :
    0 < (block w p q).n ∧ (block w p q).n ≤ 4096 := by
  obtain ⟨_,_,_,_,_,s⟩ := wires w p q
  have sub := s fun _ _ => 1
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at sub
  rw [sub]
  constructor
  · exact sum_pos (fun j _ => Nat.succ_pos _) (nonempty_range_iff.mpr (by omega))
  calc
    _ ≤ ∑ _j ∈ range q, (w+1) := sum_le_sum fun _ _ => by omega
    _ = q*(w+1) := by simp
    _ ≤ _ := h'

end LinearBig19

namespace LinearBig19
open Finset

structure Fit (n k x : ℕ) (f : ℕ → ℕ) : Prop where
  eq : x = pack n f
  le : ∀ j, j < n → f j ≤ k

namespace Fit
variable {n k l x y : ℕ} {f g : ℕ → ℕ}

theorem coe (a : Fit n k x f) (h : k ≤ l) : Fit n l x f :=
  ⟨a.eq, fun j hj => (a.le j hj).trans h⟩

theorem item (n x : ℕ) (h : x ≤ k) :
    Fit n k (x * unit (2*n)) (fun _ => x) := by
  refine ⟨?_,fun _ _ => h⟩
  rw [unit_eq, enc_mul]
  simp only [mul_one]
  rfl

theorem one (n : ℕ) : Fit n 1 (unit (2*n)) (fun _ => 1) :=
  ⟨unit_eq _,fun _ _ => le_rfl⟩

theorem add (a : Fit n k x f) (b : Fit n l y g) :
    Fit n (k+l) (x+y) (fun j => f j + g j) := by
  refine ⟨?_,fun j hj => Nat.add_le_add (a.le j hj) (b.le j hj)⟩
  rw [a.eq,b.eq,pack,pack,enc_add]
  rfl

theorem mul (a : Fit n k x f) (v : ℕ) :
    Fit n (v*k) (v*x) (fun j => v * f j) := by
  refine ⟨?_,fun j hj => Nat.mul_le_mul_left _ (a.le j hj)⟩
  rw [a.eq,pack,enc_mul]
  rfl

theorem sub (a : Fit n k x f) (b : Fit n l y g) (h : ∀ j, j < n → g j ≤ f j) :
    Fit n k (x-y) (fun j => f j - g j) := by
  refine ⟨?_,fun j hj => (Nat.sub_le _ _).trans (a.le j hj)⟩
  rw [a.eq,b.eq,pack,pack,enc_sub (fun j hj => h _ (mirror_lt hj))]
  rfl

theorem cons (n x : ℕ) : x * unit (2*n) = enc (2*n) (fun _ => x) := by
  rw [unit_eq,enc_mul]
  simp only [mul_one]

theorem diff (a : Fit n k x f) (b : Fit n l y g)
    (ha : k < 16384 := by decide) (hb : l < 16384 := by decide) :
    Fit n k (ps (16384*unit (2*n)) x y) (fun j => f j - g j) := by
  refine ⟨?_,fun j hj => (Nat.sub_le _ _).trans (a.le j hj)⟩
  rw [a.eq,b.eq,cons,pack,pack]
  exact enc_ps (fun j hj => (a.le _ (mirror_lt hj)).trans_lt ha)
    (fun j hj => (b.le _ (mirror_lt hj)).trans_lt hb)

theorem low (a : Fit n k x f) (b : Fit n l y g)
    (ha : k < 16384 := by decide) (hb : l < 16384 := by decide) :
    Fit n (min k l) (mn (16384*unit (2*n)) x y) (fun j => min (f j) (g j)) := by
  refine ⟨?_,fun j hj => min_le_min (a.le j hj) (b.le j hj)⟩
  have h := a.sub (a.diff b ha hb) fun _ _ => Nat.sub_le _ _
  exact h.eq.trans (pack_ext fun j _ => by omega)

theorem high (a : Fit n k x f) (b : Fit n l y g)
    (ha : k < 16384 := by decide) (hb : l < 16384 := by decide) :
    Fit n (max k l) (mx (16384*unit (2*n)) x y) (fun j => max (f j) (g j)) := by
  refine ⟨?_,fun j hj => max_le_max (a.le j hj) (b.le j hj)⟩
  exact (b.add (a.diff b ha hb)).eq.trans (pack_ext fun j _ => by omega)

theorem half (a : Fit n k x f) (ha : k < 8192 := by decide) :
    Fit n (k/2) (hf (4095*unit (2*n)) x) (fun j => f j / 2) := by
  refine ⟨?_,fun j hj => Nat.div_le_div_right (a.le j hj)⟩
  rw [cons,a.eq,pack]
  exact enc_shift 1 (by decide) (fun j hj => (a.le _ (mirror_lt hj)).trans_lt ha)

theorem quarter (a : Fit n k x f) (ha : k < 16384 := by decide) :
    Fit n (k/4) (qr (4095*unit (2*n)) x) (fun j => f j / 4) := by
  refine ⟨?_,fun j hj => Nat.div_le_div_right (a.le j hj)⟩
  rw [cons,a.eq,pack]
  exact enc_shift 2 (by decide) (fun j hj => (a.le _ (mirror_lt hj)).trans_lt ha)

theorem third (a : Fit n k x f) (ha : k < 8192 := by decide) :
    Fit n (k/3) (th (4095*unit (2*n)) x) (fun j => f j / 3) := by
  refine ⟨?_,fun j hj => Nat.div_le_div_right (a.le j hj)⟩
  rw [cons,a.eq,pack]
  have hm : 5462 * enc (2*n) (fun j => f (mirror n j)) =
      enc (2*n) (fun j => 5462 * f (mirror n j)) := enc_mul ..
  have hs := enc_shift (n:=2*n) (f:=fun j => 5462 * f (mirror n j)) 14 (by decide) (fun j hj => by
    have hx := (a.le _ (mirror_lt hj)).trans_lt ha
    omega)
  rw [← hm,mul_comm 5462] at hs
  refine hs.trans (enc_ext ?_)
  intro j hj
  have hx := (a.le _ (mirror_lt hj)).trans_lt ha
  first | omega | (dsimp only;omega)

theorem linear (a : Fit n k x f) (ht : n ≤ 4096) (ha : k < 1024 := by decide) :
    sm x = ∑ j ∈ range n, f j := by
  rw [a.eq]
  exact sm_eq ht fun j hj => (a.le _ hj).trans_lt ha

theorem bilinear (a : Fit n k x f) (b : Fit n l y g)
    (hn : 0 < n) (ht : n ≤ 4096) (ha : k < 1024 := by decide) (hb : l < 1024 := by decide) :
    dot n x y = ∑ j ∈ range n, f j * g j := by
  rw [a.eq,b.eq]
  exact dot_eq hn ht (fun j hj => (a.le _ hj).trans_lt ha)
     (fun j hj => (b.le _ hj).trans_lt hb)

theorem square (a : Fit n k x f) (hn : 0 < n) (ht : n ≤ 4096) (ha : k < 1024 := by decide) :
    sq n x = ∑ j ∈ range n, f j * f j := a.bilinear a hn ht ha ha

theorem tri (a : Fit n k x f) (hn : 0 < n) (ht : n ≤ 4096) (ha : k < 1024 := by decide) :
    tp n x = ∑ j ∈ range n, qt (f j) := by
  rw [tp,a.square hn ht ha,a.linear ht ha]
  simp only [qt,sum_add_distrib]
  rfl

end Fit
end LinearBig19

namespace LinearBig19
open Finset

def collect (n i y z v uH h l lA lC hI h5 k5 k yStack19 gap fail U g : ℕ) : ℕ :=
  let a := unit (2*n)
  let reg := tp n y + tp n z + tp n v + tp n uH + 2 * dot n h l +
    tp n lA + tp n lC
  let penalty := 5*tp n h + sq n h5 + 5*sm (h+a) + 2*(sq n k + 5*sm k5) + 18*n
  let discount := 5*tp n hI + sq n (h+a) + 5*sm h5 + 2*(sq n k5 + 5*sm k)
  let fee := 10*reg + penalty + 30*n*i*(i+1) + 10*sq n yStack19 + 20*i*(sm gap + 526*sm fail)
             - (discount + 10*sm yStack19 + 20*i*(sm U + n + sm yStack19))
  let idx := sq n l + 2*dot n g l - sm l
  132178*10*idx + 262144*fee + 20*(525*178286-14*46108)*(704*n-sm l)

def spend (i y z v uH h l lA lC hI h5 k5 k yStack19 gap fail U g : ℕ) : Cell :=
  let reg := qt y + qt z + qt v + qt uH + 2*h*l + qt lA + qt lC
  let penalty := 5*qt h + h5*h5 + 5*(h+1) + 2*(k*k + 5*k5) + 18
  let discount := 5*qt hI + (h+1)*(h+1) + 5*h5 + 2*(k5*k5 + 5*k)
  ⟨10*reg + penalty + 30*i*(i+1) + 10*yStack19*yStack19 + 20*i*(gap + 526*fail),
    discount + 10*yStack19 + 20*i*(U + 1 + yStack19)⟩

def group (n i : ℕ) (y z v uH h l lA lC hI h5 k5 k yStack19 gap fail U g : ℕ → ℕ) : ℕ :=
  let L := range n
  let vals (j : ℕ) := spend i (y j) (z j) (v j) (uH j) (h j) (l j) (lA j) (lC j) (hI j) (h5 j) (k5 j) (k j) (yStack19 j) (gap j) (fail j) (U j) (g j)
  132178*10*(∑ j ∈ L, (l j*l j + 2*g j*l j - l j)) +
    262144*((∑ j ∈ L, (vals j).debit) - (∑ j ∈ L, (vals j).refund)) +
    20*(525*178286-14*46108)*(704*n - ∑ j ∈ L, l j)

theorem idx_eq (n : ℕ) (l g : ℕ → ℕ) :
    (∑ j ∈ range n, (l j*l j + 2*g j*l j - l j)) =
     (∑ j ∈ range n, l j*l j) + 2 * (∑ j ∈ range n, g j*l j) - (∑ j ∈ range n, l j) := by
  have h (j : ℕ) : l j ≤ l j*l j + 2*g j*l j := by
    apply Nat.le_add_right_of_le
    cases l j with
    | zero => simp
    | succ k => nlinarith
  have E : (∑ j ∈ range n, (l j*l j + 2*g j*l j - l j)) + (∑ j ∈ range n, l j) =
      (∑ j ∈ range n, l j*l j) + 2 * (∑ j ∈ range n, g j*l j) := by
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.sub_add_cancel (h j),mul_assoc]
  omega

theorem collect_eq (n i : ℕ) (hn : 0 < n) (ht : n ≤ 4096)
    {yV zV vV uHV hV lV lAV lCV hIV h5V k5V kV YV gapV failV UV gV : ℕ} {y z v uH h l lA lC hI h5 k5 k yStack19 gap fail U g : ℕ → ℕ}
    (sy : Fit n 1023 yV y)
    (sz : Fit n 1023 zV z)
    (sv : Fit n 1023 vV v)
    (suH : Fit n 1023 uHV uH)
    (sh : Fit n 525 hV h)
    (sl : Fit n 1023 lV l)
    (slA : Fit n 1023 lAV lA)
    (slC : Fit n 1023 lCV lC)
    (shI : Fit n 1023 hIV hI)
    (sh5 : Fit n 1023 h5V h5)
    (sk5 : Fit n 1023 k5V k5)
    (sk : Fit n 1023 kV k)
    (sY : Fit n 1023 YV yStack19)
    (sgap : Fit n 1023 gapV gap)
    (sfail : Fit n 1023 failV fail)
    (sU : Fit n 1023 UV U)
    (sg : Fit n 1023 gV g)
    : collect n i yV zV vV uHV hV lV lAV lCV hIV h5V k5V kV YV gapV failV UV gV = group n i y z v uH h l lA lC hI h5 k5 k yStack19 gap fail U g := by
  have sh1 := sh.add (Fit.one n)
  have h1 : Fit n 1023 (hV+unit (2*n)) (fun j => h j + 1) := by
    refine ⟨sh1.eq,?_⟩
    intro j hj
    have := sh.le j hj
    omega
  unfold collect group
  dsimp only
  rw [sy.tri hn ht,sz.tri hn ht,sv.tri hn ht,suH.tri hn ht,sh.bilinear sl hn ht,
    slA.tri hn ht,slC.tri hn ht,sh.tri hn ht,sh5.square hn ht,h1.linear ht,
    sk.square hn ht,sk5.linear ht,shI.tri hn ht,h1.square hn ht,sh5.linear ht,
    sk5.square hn ht,sk.linear ht,sY.square hn ht,sgap.linear ht,sfail.linear ht,sY.linear ht,
    sU.linear ht,sl.square hn ht,sg.bilinear sl hn ht,sl.linear ht,idx_eq]
  simp only [spend, mul_assoc, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul]
  simp only [Nat.mul_one,mul_comm 18 n,show n*(i*(i+1)) = i*(n*i+n) by ring]

end LinearBig19
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 30000
namespace LinearBig19
open Finset

theorem forms_safe (g s u y z B h : ℕ) (hs : s+g ≤ 368) (hu : u ≤ 368)
    (hu3 : u ≤ 3*s) (hb : B=889-2*g)
    (hy : y ≤ u) (hz : z ≤ u-y) (hh : h=525-(B+y+z)) :
    h ≤ 525-u ∧ 525 ≤ 2*B+y+h ∧ 525 ≤ 3*B+h := by omega

def subtotal (n i d : ℕ) (b c : ℕ → ℕ) :=
  let L := range n
  132178*10*(∑ j ∈ L, idx i d (c j) (b j)) +
    262144*((∑ j ∈ L, plus i d (c j) (b j)) - (∑ j ∈ L, minus i d (c j) (b j))) +
    20*(525*178286-14*46108)*(704*n - ∑ j ∈ L, length i d (c j) (b j))

theorem scene_eq (i d n : ℕ) (b c : ℕ → ℕ) (hd : i+d≤102)
    (hp : ∀ j, j<n → i+d+c j≤175) (hr : ∀ j, j<n → 2*(i+d)+c j≤204)
    (hw : ∀ j, j<n → 4*i+3*d+2*c j+b j≤368) (hn : 0<n) (ht : n≤4096) :
    scene i d n (pack n b) (pack n c) = subtotal n i d b c := by
  let w := 368-4*i-3*d
  let e := 102-i-d
  let f (j : ℕ) := 175-i-d-c j
  let r (j : ℕ) := min e (f j)
  let v₀ (j : ℕ) := 204-2*i-2*d-c j
  let t (j : ℕ) := min (f j+r j) (min (2*v₀ j) (v₀ j+min e (c j)))
  let s (j : ℕ) := w-2*c j-b j
  let g (j : ℕ) := i+d+c j+b j
  let B (j : ℕ) := 889-2*g j
  let l (j : ℕ) := min (703-g j) (B j)+1
  let u (j : ℕ) :=
    let x := min (3*s j) (2*s j+r j)
    let q := min x (w-2*c j+min (c j) (r j))
    let q := min q ((6*s j+3*b j)/4)
    let q := min q ((4*s j+2*b j+r j)/3)
    let q := min q (s j+t j)
    min q ((2*s j+b j+t j)/2)
  let y (j : ℕ) := min (min (r j) (t j/2)) (u j/3)
  let z (j : ℕ) := min (t j-y j) ((u j-y j)/2)
  let h (j : ℕ) := 525-(B j+y j+z j)
  have hs (j : ℕ) (hj : j<n) : s j + g j ≤ 368 := by
    have := hw j hj
    unfold s g w;omega
  have hg (j : ℕ) (hj : j<n) : g j ≤ 368 := by have := hs j hj;omega
  have hu (j : ℕ) (hj : j<n) : u j ≤ 368 := by
    have q : u j ≤ w-2*c j+min (c j) (r j) :=
      (min_le_left ..).trans ((min_le_left ..).trans
        ((min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..))))
    apply q.trans
    apply (Nat.add_le_add le_rfl (min_le_left (c j) (r j))).trans
    have := hw j hj;unfold w;omega
  have hu3 (j : ℕ) : u j ≤ 3*s j :=
    (min_le_left ..).trans ((min_le_left ..).trans ((min_le_left ..).trans
      ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..)))))
  have hy (j : ℕ) : y j ≤ u j := (min_le_right ..).trans (Nat.div_le_self ..)
  have hy' (j : ℕ) : y j ≤ t j :=
    (min_le_left ..).trans ((min_le_right ..).trans (Nat.div_le_self ..))
  have hz (j : ℕ) : z j ≤ u j-y j := (min_le_right ..).trans (Nat.div_le_self ..)
  have safety (j : ℕ) (hj : j < n) :=
    forms_safe (g j) (s j) (u j) (y j) (z j) (B j) (h j) (hs j hj) (hu j hj)
      (hu3 j) rfl (hy j) (hz j) rfl
  have a := Fit.one n
  have b' : Fit n 368 (pack n b) b := ⟨rfl,fun j hj => by have := hw j hj; omega⟩
  have c' : Fit n 175 (pack n c) c := ⟨rfl,fun j hj => by have := hp j hj;omega⟩
  have len' := (Fit.item n w (show w≤368 by unfold w;omega)).sub (c'.mul 2)
    (fun j hj => by have := hw j hj;unfold w;omega)
  have S := len'.sub b' (fun j hj => by have := hw j hj;unfold w;omega)
  have G := ((Fit.item n (i+d) hd).add c').add b'
  have B0 := (Fit.item n 889 le_rfl).sub (G.mul 2) (fun j hj => by
    change 2*g j ≤ 889;have := hg _ hj;omega)
  have L := (((Fit.item n 703 le_rfl).sub G (fun j hj => by
    change g j ≤ 703;have := hg _ hj;omega)).low B0).add a
  have E := Fit.item n e (show e ≤ 102 by unfold e;omega)
  have F := (Fit.item n (175-i-d) (show 175-i-d≤175 by omega)).sub c'
    (fun j hj => by have := hp j hj;omega)
  have V := (Fit.item n (204-2*i-2*d) (show 204-2*i-2*d≤204 by omega)).sub c'
    (fun j hj => by have := hr j hj;omega)
  have R := E.low F
  have T := (F.add R).low ((V.mul 2).low (V.add (E.low c')))
  have p := Fit.item n 525 le_rfl
  have xStack19 := (S.mul 3).low ((S.mul 2).add R)
  have q₀ := xStack19.low (len'.add (c'.low R))
  have q₁ := q₀.low (((S.mul 6).add (b'.mul 3)).quarter)
  have q₂ := q₁.low ((((S.mul 4).add (b'.mul 2)).add R).third)
  have q₃ := q₂.low (S.add T)
  have u' := q₃.low ((((S.mul 2).add b').add T).half)
  have U := p.sub u' (fun j hj => (hu j hj).trans (by decide))
  have y' := (R.low T.half).low u'.third
  have uY := u'.sub y' (fun j _ => hy j)
  have z' := (T.sub y' (fun j _ => hy' j)).low uY.half
  have v := uY.sub z' (fun j _ => hz j)
  have h' := p.diff ((B0.add y').add z')
  have A₀ := (((B0.mul 2).add y').add h').sub p (fun j hj => (safety j hj).2.1)
  have A₁ := ((B0.mul 3).add h').sub p (fun j hj => (safety j hj).2.2)
  have A' := A₀.low A₁.half
  have C := A₁.sub A' (fun j _ =>
    (min_le_right ..).trans (Nat.div_le_self ..))
  have W := (y'.add z').high ((u'.mul 2).diff ((S.mul 2).add b'))
  have P := ((u'.mul 3).diff ((S.mul 4).add (b'.mul 2))).high
    (((W.add a).half).high (W.diff E))
  have hi : i ≤ 102 := Nat.le_trans (Nat.le_add_right i d) hd
  have I := Fit.item n i hi
  have I5 := Fit.item n (5*i) (show 5*i ≤ 510 from Nat.mul_le_mul_left 5 hi)
  have yStack19 := I.low ((F.diff P).low (B0.diff (U.add v)))
  have k := (U.add a).diff L
  have gap := k.diff h'
  have fail := a.low ((I5.add v).diff U)
  have hI := h'.diff I
  have h5 := (h'.add a).diff I5
  have k5 := k.diff I5
  have uH := U.sub h' (fun j hj => (safety j hj).1)
  have l1 := L.sub a (fun j _ => show 1 ≤ l j from Nat.succ_pos _)
  have lA := l1.diff A'
  have lC := l1.diff C
  have HH := collect_eq n i hn ht (y'.coe (by decide)) (z'.coe (by decide)) (v.coe (by decide))
    (uH.coe (by decide)) h' (L.coe (by decide)) (lA.coe (by decide))
    (lC.coe (by decide)) (hI.coe (by decide)) (h5.coe (by decide)) (k5.coe (by decide))
    (k.coe (by decide)) (yStack19.coe (by decide)) (gap.coe (by decide)) (fail.coe (by decide))
    (U.coe (by decide)) (G.coe (by decide))
  refine Eq.trans ?_ (HH.trans ?_)
  · rfl
  · have hmin (x y : ℕ) : Nat.min x y = min x y := rfl
    simp only [w,e,subtotal,group,idx,length,plus,minus,spend,cell,len,hmin,Nat.add_sub_cancel]
end LinearBig19
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 22000
namespace LinearBig19
open Finset
def valid(i d c:ℕ):=i+d+c≤175∧2*(i+d)+c≤204∧4*i+3*d+2*c≤368
def fee(i d c b:ℕ):=
 132178*10*idx i d c b+262144*(plus i d c b-minus i d c b) +
 20*(525*178286-14*46108)*(704-length i d c b)
theorem sub_sum(n:ℕ)(f g:ℕ→ℕ)(h:∀j,j<n→ g j≤f j):
  (∑j∈range n,f j)-(∑j∈range n,g j)= ∑j∈range n,(f j-g j):=by
 have hx:(∑j∈range n,(f j-g j))+(∑j∈range n,g j)= ∑j∈range n,f j:=by
  rw[←sum_add_distrib];exact sum_congr rfl fun j hj=>Nat.sub_add_cancel (h _ (mem_range.mp hj))
 omega
theorem subtotal_eq(n i d:ℕ)(b c:ℕ→ℕ)(hd:i+d≤102)
  (hv:∀j,j<n→valid i d (c j))(hb:∀j,j<n→ b j<len i d (c j)):
  subtotal n i d b c= ∑j∈range n,fee i d (c j) (b j):=by
 have hk (j:ℕ) (hj:j<n):minus i d (c j) (b j)≤plus i d (c j) (b j):=by
  obtain⟨ha,ha',hw⟩:=hv j hj
  have:=hb j hj;unfold len at this
  exact(Nat.le_add_left ..).trans (scalar i d _ _ hd ha ha' (by omega))
 have hl:=sub_sum n (fun _=>704) (fun j=>length i d (c j) (b j)) (by
  intro j _;simp only[length];omega)
 simp only[sum_const,card_range,smul_eq_mul,mul_comm n 704] at hl
 unfold subtotal
 dsimp only
 rw[hl,sub_sum n (fun j=>plus i d (c j) (b j)) (fun j=>minus i d (c j) (b j)) hk]
 simp only[fee,sum_add_distrib,mul_sum]
theorem expanded_eq(i d c:ℕ)(hd:i+d≤102)(hv:valid i d c):
  expanded i d c= ∑b∈range (len i d c),fee i d c b:=
 subtotal_eq (len i d c) i d (fun j=>j) (fun _=>c) hd (fun _ _=>hv) (fun _ hj=>hj)
theorem group_eq(i d p q:ℕ)(hd:i+d≤102)(hv:∀j,j<q→valid i d (p+j))
  (hq:0<q)(h:q*(368-4*i-3*d+1)≤4096):
  groupCost i d q p= ∑j∈range q,expanded i d (p+j):=by
 let w:=368-4*i-3*d
 let zz:=block w p q
 obtain⟨b,c,hb,hc,hlim,hs⟩:=wires w p q
 have H (j:ℕ) (hj:j<zz.n):valid i d (c j):=by
  obtain⟨h1,h2,_⟩:=hlim j hj
  have he:=hv (c j-p) (by omega)
  rwa[Nat.add_sub_of_le h1] at he
 have B (j:ℕ) (hj:j<zz.n):b j<len i d (c j):=(hlim j hj).2.2
 have hw (j:ℕ) (hj:j<zz.n):4*i+3*d+2*c j+b j≤368:=by
  have:=(H j hj).2.2;have h₁:=B j hj;unfold len at h₁;omega
 obtain⟨hn,ht⟩:=block_size w p q hq h
 change scene i d zz.n (zz.b+Nat.shiftLeft zz.br (32*zz.n)) (zz.c+Nat.shiftLeft zz.cr (32*zz.n))=_
 change Edges zz.n zz.b zz.br b at hb
 change Edges zz.n zz.c zz.cr c at hc
 rw[hb.whole,hc.whole,scene_eq i d _ b c hd
  (fun j hj=>(H j hj).1) (fun j hj=>(H j hj).2.1) hw hn ht,
  subtotal_eq _ _ _ _ _ hd H B,hs (fee i d)]
 exact sum_congr rfl fun j hj=>(expanded_eq i d _ hd (hv _ (mem_range.mp hj))).symm
theorem upper_eq(i d c:ℕ)(hd:i+d≤102)(hp:i+d+c≤175)(hr:2*(i+d)+c≤204)
  (hw:4*i+3*d+2*c≤368):upper i d c=expanded i d c:=by
 have hv (j:ℕ) (hj:j<1):valid i d (c+j):=by
  rw[show j=0 by omega,add_zero]
  exact⟨hp,hr,hw⟩
 simpa only[upper,sum_range_one,Nat.add_zero] using group_eq i d c 1 hd hv (by decide) (by omega)
theorem loop_formula(f:ℕ→ℕ)(n:ℕ):loop f n= ∑j∈range n,f j:=by
 induction n with
 | zero=>simp[loop]
 | succ n ih=>rw[loop,ih,sum_range_succ]
theorem combine(f g:ℕ→ℕ)(m t:ℕ)(ht:0<t)
  (h:∀j,j*t< m→f j= ∑a∈range (min t (m-j*t)),g (j*t+a)):
  loop f ((m+t-1)/t)=loop g m:=by
 have hk (n:ℕ):n≤(m+t-1)/t→loop f n=loop g (min m (n*t)):=by
  induction n with
  | zero=>simp[loop]
  | succ k ih=>
   intro he
   have ht':=(Nat.le_div_iff_mul_le ht).mp he
   rw[Nat.succ_mul] at ht'
   have hl:k*t< m:=by omega
   rw[loop,ih (by omega),min_eq_right hl.le,h k hl,loop_formula,loop_formula,
     Nat.succ_mul,show min m (k*t+t)=k*t+min t (m-k*t) by omega,sum_range_add]
 have ml:m≤(m+t-1)/t*t:=by
  have:=Nat.mod_add_div (m+t-1) t
  have:=Nat.mod_lt (m+t-1) ht
  rw[Nat.mul_comm]
  omega
 simpa only[min_eq_left ml] using hk _ le_rfl
theorem block_matches(i d:ℕ)(hi:i≤92)(hd:d≤dmax i):batched i d=band i d:=by
 let w:=368-4*i-3*d
 let t:=stride i d
 let m:=cmax i d+1
 have hc:i+d≤102:=by have:=hd.trans (Nat.min_le_left ..);omega
 have hw:4*i+3*d≤368:=by have:=hd.trans (Nat.min_le_right ..);omega
 have ht:0<t:=Nat.div_pos (by show w+1≤4096;unfold w;omega) (Nat.succ_pos _)
 have hv (c:ℕ) (h:c< m):valid i d c:=by
  change c< min (175-i-d) (min (204-2*i-2*d) (w/2))+1 at h
  unfold w at h;unfold valid;omega
 change loop (fun j=>groupCost i d (min t (m-j*t)) (j*t)) ((m+t-1)/t)=loop (upper i d) m
 refine combine _ _ _ _ ht fun j hj=> ?_
 have ho:min t (m-j*t)*(w+1)≤4096:=
  (Nat.mul_le_mul_right _ (min_le_left ..)).trans (Nat.div_mul_le_self ..)
 have hh (a:ℕ) (ha:a< min t (m-j*t)):=hv (j*t+a) (by omega)
 rw[group_eq i d _ _ hc hh (by omega) ho]
 refine sum_congr rfl fun a ha=> ?_
 obtain⟨h1,h2,h3⟩:=hh a (mem_range.mp ha)
 exact(upper_eq _ _ _ hc h1 h2 h3).symm
theorem fastPage_eq(i:ℕ)(hi:i≤92):fastPage i=page i:=by
 rw[fastPage,page,loop_formula,loop_formula]
 exact sum_congr rfl fun d hd=>block_matches i d hi (Nat.le_of_lt_succ (mem_range.mp hd))
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch0 : pass 0 2 = 3616750350618241376 := by decide +kernel
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch1 : pass 2 2 = 3386512118395898536 := by decide +kernel
end LinearBig19
end
section
set_option Elab.async false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
namespace LinearBig19
theorem batch7 : pass 17 4 = 3776293188322626184 := by decide +kernel
end LinearBig19
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace LinearBig19
open Finset

theorem short_slots (i d : ℕ) :
    loop (len i d) (cmax i d + 1) =
    (cmax i d + 1)*(368-4*i-3*d+1-cmax i d) := by
  let w := 368-4*i-3*d
  let c := cmax i d
  have hm : c ≤ w/2 := (Nat.min_le_right _ _).trans (Nat.min_le_right ..)
  have hk : loop (len i d) (c+1) + (c+1)*c = (c+1)*(w+1) := by
    have ht := sum_range_id_mul_two (c+1)
    rw [Nat.add_sub_cancel] at ht
    rw [loop_formula, ← ht, sum_mul, ← sum_add_distrib]
    have eq : (∑ j ∈ range (c+1), (len i d j + j*2)) = ∑ _j ∈ range (c+1), (w+1) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      change w-2*j+1+j*2=w+1
      omega
    rw [eq];simp
  rw [Nat.mul_sub]
  change loop (len i d) (c+1) = (c+1)*(w+1)-(c+1)*c
  omega

theorem all_slots : loop (fun i => loop (fun d => loop (len i d)
    (cmax i d + 1)) (dmax i + 1)) 93 = 33343982 := by
  simp only [short_slots]
  decide +kernel

theorem next {k n a v : ℕ} (h : loop fastPage k = a) (h' : pass k n = v) :
    loop fastPage (k+n) = a+v := by
  rw [← h, ← h',pass,loop_formula,loop_formula,loop_formula,sum_range_add]

theorem payable : loop page 93 < 20*(525*178286-14*46108)*704*33343982 := by
  have eq : loop page 93 = loop fastPage 93 := by
    rw [loop_formula,loop_formula]
    exact sum_congr rfl fun i hi => (fastPage_eq i (by have := mem_range.mp hi;omega)).symm
  have h0 : loop fastPage 0 = 0 := rfl
  have h1 := next h0 batch0
  have h2 := next h1 batch1
  have h3 := next h2 batch2
  have h4 := next h3 batch3
  have h5 := next h4 batch4
  have h6 := next h5 batch5
  have h7 := next h6 batch6
  have h8 := next h7 batch7
  have h9 := next h8 batch8
  have h10 := next h9 batch9
  have h11 := next h10 batch10
  have h12 := next h11 batch11
  have hx : loop fastPage 93 = 43640052549122034368 := h12
  rw [eq,hx]
  decide
end LinearBig19
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {α β : k} {n i j t r m d w : ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)

open Mix LinearBig19
namespace Ledger
def box15 : Quota := ⟨703,368,102,175,889,204,92,525,15⟩
def H : ℕ := 525*178286-14*46108
variable {b c g l : ℕ}

def Paid : Prop :=
  ∀ i d c b : ℕ, i+d ≤ 102 → i+d+c ≤ 175 → 2*(i+d)+c ≤ 204 →
    4*i+3*d+2*c+b ≤ 368 →
    20 * (lane (368-4*i) (102-i) (175-i) (204-2*i) b c d).sum 525
      (889-2*(i+d+c+b)) (min (703-(i+d+c+b)) (889-2*(i+d+c+b))+1) i
      + LinearBig19.minus i d c b ≤ plus i d c b

def Packed : Prop := ∀ i d c : ℕ, i+d ≤ 102 → i+d+c ≤ 175 → 2*(i+d)+c ≤ 204 →
    4*i+3*d+2*c ≤ 368 → LinearBig19.upper i d c = expanded i d c

theorem loop_sum (f : ℕ → ℕ) (n : ℕ) : LinearBig19.loop f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [LinearBig19.loop]
  | succ n ih => rw [LinearBig19.loop,ih,sum_range_succ]

theorem capacity (g l : ℕ) :
    20*H*l ≤ 20*ramp (H-g*132178) 132178 l + 132178*10*(l*l+2*g*l-l) := by
  have he : l*l+2*g*l-l = ∑ a ∈ range l, ((a+g)*2) := by
    rw [←sum_mul,sum_add_distrib,sum_const,card_range,smul_eq_mul,add_mul,
      sum_range_id_mul_two]
    cases l with
    | zero => simp
    | succ l =>
      rw [show (l+1)*(l+1)+2*g*(l+1) = (l+1)*l + (l+1)*g*2+(l+1) by ring]
      rw [Nat.add_sub_cancel,Nat.add_sub_cancel]
  rw [he,ramp_eq (by decide),mul_sum,mul_sum,←sum_add_distrib]
  have hu : (20*H*l) = ∑ _a ∈ range l,20*H := by
    rw [sum_const,card_range,smul_eq_mul,mul_comm]
  rw [hu]
  apply sum_le_sum
  intro a _
  omega

theorem fits (hw : 4*i+3*d+2*c+b ≤ 368) (hd : i+d ≤ 102) (hp : i+d+c ≤ 175)
    (hr : 2*(i+d)+c ≤ 204) :
    box15.Ok i 0 b c d ∧ box15.pick i b c d = (175,204) := by
  have hc : box15.choices i c d = [(175,204)] := by
    change [(175,204)].filter
      (fun z : Quota.Shelf18 => decide (i+c+d ≤ z.1 ∧ 2*i+c+2*d ≤ z.2)) = _
    simp [show i+c+d≤175 by omega,show 2*i+c+2*d≤204 by omega]
  refine ⟨?_,?_⟩
  · unfold Quota.Ok
    rw [hc]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> simp only [box15] <;> omega
  · rw [Quota.pick,hc]
    exact if_pos (Or.inl rfl)

theorem count_eq (hw : 4*i+3*d+2*c+b ≤ 368) :
    box15.count i b c d = LinearBig19.length i d c b := by
  simp only [Quota.count,box15,LinearBig19.length]
  omega

theorem input (hw : 4*i+3*d+2*c+b ≤ 368) :
    20*H*LinearBig19.length i d c b ≤
      20*box15.area i b c d + 132178*10*idx i d c b := by
  rw [Quota.area,count_eq hw]
  have hc : box15.ceiling i - (b+c+d)*132178 = H-(i+d+c+b)*132178 := by
    change H-i*132178-(b+c+d)*132178=_
    omega
  rw [hc]
  exact capacity _ _

theorem output (pay : Paid) (hw : 4*i+3*d+2*c+b ≤ 368)
    (hd : i+d ≤ 102) (hp : i+d+c ≤ 175) (hr : 2*(i+d)+c ≤ 204) :
    20*box15.cost i b c d + LinearBig19.minus i d c b ≤ plus i d c b := by
  rw [Quota.cost,Quota.rowcost,(fits hw hd hp hr).2,count_eq hw]
  have he : box15.K - 2*i-2*(b+c+d) = 889-2*(i+d+c+b) := by simp only [box15]; omega
  rw [he]
  exact pay i d c b hd hp hr hw

end Ledger

end Aster71.Contact.Spring
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable {k : Type} [Field k] {α β : k} {n i j t r m d w : ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)

open Mix LinearBig19
namespace Ledger
variable {b c g l : ℕ}

theorem top_d (i : ℕ) : dmax i = min (102-i) ((368-4*i)/3) := rfl
theorem top_c (i d : ℕ) : cmax i d = min (175-i-d) (min (204-2*i-2*d) ((368-4*i-3*d)/2)) := rfl

def slice (i d c : ℕ) (F : ℕ → ℕ → ℕ → ℕ) := ∑ b ∈ range (len i d c), F b c d
def column (i : ℕ) (F : ℕ → ℕ → ℕ → ℕ) :=
  ∑ d ∈ range (dmax i+1), ∑ c ∈ range (cmax i d+1), slice i d c F

theorem column_eq (i : ℕ) (hi : i ≤ 92) (F : ℕ → ℕ → ℕ → ℕ) :
    rows (box15.W-4*i) (box15.H-i) (box15.clipped i F) = column i F := by
  simp only [rows,Contact.loop_eq,box15,column,slice]
  refine (sum_subset (s₁:=range (dmax i+1)) (range_mono (by rw [top_d]; omega)) ?_).symm.trans ?_
  · intro d hd hn
    simp only [mem_range,top_d] at hd hn
    rw [if_neg (by omega)]
  apply sum_congr rfl
  intro d hd
  simp only [mem_range,top_d] at hd
  rw [if_pos (by omega)]
  refine (sum_subset (s₁:=range (cmax i d+1)) (range_mono (by rw [top_c]; omega)) ?_).symm.trans ?_
  · intro c hc hn
    simp only [mem_range,top_c] at hc hn
    apply sum_eq_zero
    intro b _
    have nh : ¬box15.Ok i 0 b c d := by
      intro h
      simp only [Quota.Ok,box15] at h
      omega
    exact if_neg nh
  apply sum_congr rfl
  intro c hc
  simp only [mem_range,top_c] at hc
  apply sum_congr rfl
  intro b hb
  simp only [mem_range] at hb
  exact if_pos (fits (i:=i) (d:=d) (c:=c) (b:=b) (by omega) (by omega)
    (by omega) (by omega)).1

theorem charge_column (pay : Paid) (packed : Packed)
    (hd : i+d ≤ 102) (hp : i+d+c ≤ 175) (hr : 2*(i+d)+c ≤ 204)
    (hw : 4*i+3*d+2*c ≤ 368) :
    20*H*704*len i d c + 20*262144*slice i d c (box15.cost i) ≤
      20*slice i d c (box15.area i) + LinearBig19.upper i d c := by
  have hx (b : ℕ) (hb : b ∈ range (len i d c)) : 4*i+3*d+2*c+b ≤ 368 := by
    simp only [mem_range,len] at hb
    omega
  have hh := sum_le_sum (s:=range (len i d c)) fun b hb => input (hx b hb)
  have hu := sum_le_sum (s:=range (len i d c)) fun b hb => output pay (hx b hb) hd hp hr
  simp only [sum_add_distrib,← mul_sum] at hh hu
  rw [packed i d c hd hp hr hw]
  simp only [expanded,slice,H] at hh hu ⊢
  omega

theorem page_bound (pay : Paid) (packed : Packed) (i : ℕ) (hi : i ≤ 92) :
    20*H*704*(LinearBig19.loop (fun d => LinearBig19.loop (len i d) (cmax i d+1))
       (dmax i+1)) + 20*262144*box15.bill i ≤ 20*box15.size i + page i := by
  have step (d : ℕ) (hd : d ∈ range (dmax i+1)) (c : ℕ) (hc : c ∈ range (cmax i d+1)) :
      20*H*704*len i d c + 20*262144*slice i d c (box15.cost i) ≤
        20*slice i d c (box15.area i) + LinearBig19.upper i d c := by
    simp only [mem_range,top_c,top_d] at hd hc
    exact charge_column pay packed (by omega) (by omega) (by omega) (by omega)
  have he := sum_le_sum (s:=range (dmax i+1)) fun d hd =>
    sum_le_sum (s:=range (cmax i d+1)) (step d hd)
  simp only [sum_add_distrib,←mul_sum] at he
  rw [←Quota.cost_eq,←Quota.area_eq,column_eq _ hi,column_eq _ hi]
  simp only [page,LinearBig19.band,loop_sum,column]
  exact he
end Ledger

end Aster71.Contact.Spring
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix LinearBig19
namespace Ledger
variable{b c g l:ℕ}
end Ledger
end Aster71.Contact.Spring
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Raw Mix
set_option maxHeartbeats 220000
theorem bundled(A:Quota)(V:Fin (A.N+1)→Form k)
  (hV:∀i,V i∈Quota.tranche k A i.val):
  Qualified (bundle V) A.D A.W∧Below 132178 (ceiling A) 0 (bundle V):=by
 have he (i:ℕ) (hi:(bundle V).coeff i≠0):
   i≤A.D∧4*i≤A.W∧(bundle V).coeff i∈box k (A.D-i) (A.W-4*i) (A.W-4*i) ∧
   altitude 132178 ((bundle V).coeff i)<ceiling A-i*132178:=by
  have hil:i<A.N+1:=by
   by_contra! hh
   exact hi (bundle_stop V hh)
  rw[bundle_coeff V hil] at hi ⊢
  have h₁:=left_ne_zero_of_mul hi
  have h₂:=right_ne_zero_of_mul hi
  obtain⟨x,hx⟩:=MvPolynomial.support_nonempty.mpr h₁
  have hv:V ⟨i,hil⟩∈Quota.tranche k A i:=hV ⟨i,hil⟩
  have hh:=series_mem.mp hv x hx
  have ht:=Quota.tile.mp hh.1
  have hm:0<A.ceiling i:=by have:=hh.2;omega
  have hx':=(physical_iff hm).mp (Quota.collect_physical hv)
  rw[altitude_mul h₁ h₂,weight_height,add_zero]
  refine⟨?_,?_,?_,hx'.2⟩
  · unfold Quota.Ok at ht;omega
  · unfold Quota.Ok at ht;omega
  have hq:V ⟨i,hil⟩∈box k (A.D-i) (A.W-4*i) (A.W-4*i):=by
   apply mem_box.mpr
   intro x hx
   obtain⟨ha,hb,_⟩:=entry.mp (mem_box.mp hx'.1 x hx)
   exact entry.mpr ⟨ha,hb,by rw[ord_eq] at hb;omega⟩
  rw[mul_comm (V ⟨i,hil⟩) _,weightUnit,←map_pow (cc)]
  exact coeff_box (C ((-24:k)⁻¹)^i) hq
 refine⟨fun i hi=>⟨(he i hi).1,(he i hi).2.1,(he i hi).2.2.1⟩,?_⟩
 intro i hi
 have:=(he i hi).2.2.2
 omega
variable[CharP k 2130706433]
theorem unit_mul:weightUnit k*(-24)=(1:Form₄):=by
 have hn:(-24:k)≠0:=neg_ne_zero.mpr (by
  simpa only[Nat.cast_ofNat] using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide))
 let φ:k →+* Form k:=(cc).comp C
 have he:φ ((-24:k)⁻¹)*φ (-24)=1:=by rw[←map_mul,inv_mul_cancel₀ hn,map_one]
 rw[map_neg,map_ofNat] at he
 exact he
theorem bundle_live{N:ℕ}{V:Fin N→Form k}(h:∃i,V i≠0):bundle V≠0:=by
 obtain⟨i,hi⟩:=h
 have hu:weightUnit k≠0:=left_ne_zero_of_mul (show weightUnit k*(-24)≠0 by rw[unit_mul];exact one_ne_zero)
 intro he
 have hx:=bundle_coeff V i.isLt
 rw[he,coeff_zero] at hx
 exact(mul_ne_zero hi (pow_ne_zero i.val hu)) hx.symm
theorem plug_unit(α β:k):
  plug α β (C (weightUnit k))*plug α β Polynomial.X=top α:=by
 rw[plug_X,plug_C,weightUnit,tube_C,←mul_assoc]
 have he:=congrArg C (unit_mul (k:=k))
 rw[map_mul,map_neg,map_ofNat,map_one] at he
 rw[weightUnit] at he
 rw[he,one_mul]
theorem bundle_plug{N:ℕ}(V:Fin N→Form k)(y:Form k):
  eval y (plug α β (bundle V)) =
   ∑i:Fin N,(xx 3+lineX α*y)^i.val*tube α β (V i):=by
 rw[bundle,ofFn_eq_sum_monomial,map_sum,eval_finsetSum]
 apply sum_congr rfl
 intro i _
 rw[←C_mul_X_pow_eq_monomial,map_mul C,map_pow C,map_mul,map_mul,map_pow,map_pow,
  mul_assoc,←mul_pow,plug_unit,plug_C,eval_mul,eval_C,eval_pow,top,eval_add,eval_C,
  eval_mul,eval_C,eval_X,mul_comm]
end Aster71.Contact.Spring
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix ProximityPrize.Benchmark Koala73.Protocol Koala73.Geometry Koala73.Loom Koala73.Pivot7101
variable[CharP k 2130706433][Infinite k]
structure Collected(ρ:K →+* k) (fam:Family) (n w r H:ℕ)
  (Q:Polynomial (Form k)):Prop where
 live:Q≠0
 fit:Qualified Q n w
 level:Below 132178 H 0 Q
 hits:∀u:List (Fin 5),u.length<r→ ∀z∈fam.labels,
  readAt ((fam.g z).map ρ) (mixed u Q)=0
theorem acquire(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178)
  (A:Quota)(hm:A.depth≤A.M)
  (hs:262144*(∑i∈range (A.N+1),A.bill i) < ∑i∈range (A.N+1),A.size i):
  ∃Q,Collected ρ fam A.D A.W A.depth (ceiling A) Q:=by
 obtain⟨V,hV,hne,hc⟩:=Quota.interpolate (T:=A) (grid ρ) (word ρ fam)
  IRSProfile.card_index hs
 obtain⟨hq,hh⟩:=bundled A V hV
 have ht (i):Flat (grid ρ i) (word ρ fam i) A.M (bundle V):=by
  refine flat_iff.mpr (fun y=> ?_)
  rw[bundle_plug]
  exact hc i y
 have hb:ceiling A+(A.depth-1)*46108≤A.M*178286:=by unfold ceiling;omega
 refine⟨bundle V,bundle_live hne,hq,hh,?_⟩
 intro u hu z hz
 exact family_vanishes ρ fam fit ht hh hm hb u hu hz
end Aster71.Contact.Spring
end
end
section
set_option autoImplicit false
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix ProximityPrize.Benchmark Koala73.Protocol Koala73.Geometry Koala73.Loom Koala73.Pivot7101
variable[CharP k 2130706433][Infinite k]
end Aster71.Contact.Spring
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
inductive Plan(q:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→ Prop
 | cubic (h:q≤3):Plan q 366 185 2370000000 2364933434 6000
 | higher (h:4≤q):Plan q 272 117 5821000000 5820000000 16000
theorem Plan.prices(h:Plan q s v z g m):
  272≤ s∧117≤v∧5000≤ m ∧
  354069/(120:ℚ)*(m/120)+354069/120*(2/120)≤(z:ℚ)/120^2 ∧
  (g:ℚ)/120^2+354069/120*(2/120)≤(z:ℚ)/120^2:=by
 cases h<;>norm_num
theorem Context.charge(c:Context b κ₀ ι d j T n r)(hn:2*r.beta≤n)
  (data:Data k d j T₀ P)(sub:T⊆T₀)
  (pl:Plan P.natDegree s v z g m)(he:Speeds B 120 s v)
  (hH:Prime H)(hLaw:Law H 3 335 145)(hi:3∈H.vars)
  (hBox:PolyBox k L H)(hL:L≤1100000000)
  (aux:pocketWitness k T₀ j 540 H)
  (hp:G.IsPrime)(hd:dim G=2)(hz:∀x∈T,j x∈zeroLocus E G)
  (hm:H∈G)
  (cur:RateCap (B.chart E) G T j (fun _=>1) 1 (354069/(120:ℚ))):
  Bound B G T j 120 z:=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=aux
 obtain⟨hs,hv,hk,hw,hg⟩:=pl.prices
 by_contra hex
 obtain⟨F,inst,φ,δ,R,a,hφ,site,hr,ha,hR,hsep,hRk,haux,S,hST,hh,hreg,hns,hx⟩:=
  c.jets.bud19 he (by omega) (by omega) hp hd hz hm hH hLaw hi le_rfl le_rfl hBox hL
   hV hVd hVw hVk (fun x h=>hVz _ (sub h)) c.natDeriv cur (by positivity) hk hw hg hex
 have ready:Ready k d j S G R φ δ:=
  ⟨hφ.symm,site,⟨hr.ordinary,hr.index.mono (by omega),hr.upper⟩,hR,hsep,hRk,haux,hreg⟩
 apply hx
 cases pl with
 | cubic hq=>exact(c.sub hST).lowChart hn ready data (hST.trans sub) he hq hh
 | higher hq=>exact(c.sub hST).highChart hn ready data (hST.trans sub) he hq hh
theorem Context.curves(c:Context b κ₀ ι d j T n r)(hn:2*r.beta≤n)
  (he:Speeds B 120 s v)(hs:272≤ s)(hv:117≤v)
  (hLaw:Law H 3 335 145)(hi:3∈H.vars):
  RateCap (B.chart E) (Ideal.span {H}) T j (fun _=>1) 1 (354069/(120:ℚ)):=by
 have hs':Speeds B 40 816 351:=
  ⟨he.first,he.second,by decide,by decide,by decide,
   le_trans (show 40*816≤120*s by omega) he.horizontal,
   le_trans (show 40*351≤120*v by omega) he.vertical⟩
 have⟨_,_,_,hl,hu,_⟩:=c.valid.bounds
 refine(c.jets.mid_curve hLaw hi (by decide:335<primeK) hs'
  (by decide) (by decide) c.valid hn (by omega)).mono ?_
 have ha:(r.c:ℚ)+1≤118023:=by exact_mod_cast hu
 linarith only[ha]
theorem Context.scene(c:Context b κ₀ ι d j T₀ n r)(hn:2*r.beta≤n)
  (data:Data k d j T₀ P)(sub:T⊆T₀)
  (pl:Plan P.natDegree s v z g m)(he:Speeds B 120 s v)(std:B.Standard)
  (hH:TypeCap H a u)(ha:a≤335)(hu:u≤145)(hd:pderiv 3 H≠0)
  (hBox:PolyBox k L H)(hL:L≤1100000000)(aux:pocketWitness k T₀ j 540 H)
  {w:K→ℕ}(orders:∀x∈T,H∈thick (j x) (w x))
  (weight:0 < ∑x∈T,w x):
  B.Scene H T j w ((z:ℚ)/120^2) (354069/(120:ℚ)):=by
 have hi:3∈H.vars:=by by_contra hh;exact hd (pderiv_eq_zero_of_notMem_vars hh)
 have hLaw:Law H 3 335 145:=
  ⟨hH.degree.le.trans ha,(highest Fin.val H).mono (hH.index.le.trans hu),by intro i _;omega⟩
 have hc:=(c.sub sub).curves hn he pl.prices.1 pl.prices.2.1 hLaw hi
 refine⟨hH.prime,std,orders,weight,?_,hc,by positivity,by positivity⟩
 intro I hI hp hdim
 rw[←load_incident]
 have hsub:incident I T j⊆T:=incident_sub
 exact(c.sub (hsub.trans sub)).charge hn data (hsub.trans sub) pl he hH.prime hLaw hi
  hBox hL aux hp hdim (fun _ h=>(mem_incident.mp h).2)
  (hI (Ideal.mem_span_singleton_self H)) ((hc.restrict hI).sub hsub)
end Aster71.Orchard
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix ProximityPrize.Benchmark Koala73.Protocol Koala73.Geometry Koala73.Loom Koala73.Pivot7101
variable[CharP k 2130706433][Infinite k]
theorem acquire3(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178):
  ∃Q,Collected ρ fam 184 94 3 (137*178286-2*46108) Q:=
 acquire ρ fam fit Quota.naE6 (by decide) Quota.surplus3
theorem acquire2(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178):
  ∃Q,Collected ρ fam 141 74 2 (105*178286-46108) Q:=
 acquire ρ fam fit Quota.na0d (by decide) Quota.surplus2
theorem acquire1(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178):
  ∃Q,Collected ρ fam 97 50 1 (72*178286) Q:=
 acquire ρ fam fit Quota.na11 (by decide) Quota.surplus1
open Integral19
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {ρ:K →+* k}{fam:Family}{H:ℕ}{Q:Polynomial (Form k)}
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
theorem Collected.origin{D:Derivation ℤ E E}(h:Collected ρ fam n w r H Q)
  (hd:NaturalDeriv k D):
  Origin D fam.labels (fun z=>point E ((fam.g z).map ρ)) (Q.map toE) n w r:=
 Origin.lift hd _ h.live h.fit (fun a ha z hz=>h.hits a ha z hz)
theorem Collected.altitude(h:Collected ρ fam n w r H Q)
  (i:ℕ)(hi:Q.coeff i≠0):
  Raw.altitude 0 (Q.coeff i)≤H:=by
 have he:=h.level i hi
 exact(Raw.altitude_mono (Nat.zero_le 132178) _).trans (by omega)
end Aster71.Contact.Spring
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
theorem context(base:MidConcrete k f j):
  ∃ρ:K →+* k,Context base.basis ρ base.ι base.d j f.labels primeK base.rate ∧
   2*base.rate.beta≤primeK:=by
 obtain⟨ρ,hρ⟩:=base.properties.inclusion
 have h:=base.rates.bounds
 refine⟨ρ,⟨base.jets_at (Subset.refl _),hρ,base.properties.deriv,base.properties.char,
  base.rates,by omega,le_rfl,base.rates.ceiling⟩,by omega⟩
variable[CharP k primeK][Infinite k]
theorem from_collection(hd:NaturalDeriv k d)
  (h:∃R,Collected ρ f n v m L R):
  ∃R:Polynomial (Form k),R≠0∧ordinary R≤n∧index R≤v∧vertical R≤L ∧
   Origin d f.labels (fieldJet E ρ f) (R.map toE) n v m:=by
 obtain⟨R,h⟩:=h
 refine⟨R,h.live,ordinary_iff.mpr ?_,index_iff.mpr ?_,
  vertical_iff.mpr h.altitude,h.origin hd⟩
 · intro i hi
   obtain⟨ha,_,hb⟩:=h.fit i hi
   obtain⟨ht,_⟩:=full_box.mp hb
   omega
 intro i hi
 obtain⟨_,ha,hb⟩:=h.fit i hi
 obtain⟨_,ht⟩:=full_box.mp hb
 omega
theorem supply(ρ:K →+* k)(fit:Contact.Fits f 132178)
  (hd:NaturalDeriv k d):∃P,Data k d (fieldJet E ρ f) f.labels P:=by
 obtain⟨P,hP⟩:=Triple.nr68 (from_collection hd (acquire3 ρ f fit))
 exact⟨P,from_collection hd (acquire1 ρ f fit),from_collection hd (acquire2 ρ f fit),
  hP,exists_linear ρ f fit E⟩
end Aster71.Orchard
end
end
