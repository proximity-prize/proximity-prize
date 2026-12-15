import ProximityPrize.SubmissionLower.Occupy85

/-! If every polynomial at an order has a fixed divisor, and the layer
also misses a specified smaller box, only a difference of volumes is
available to its quotient. Combine the prefix loss inequality with a
finite upper Riemann sum on the decreasing remainder. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast simplexFast)

def SM85 : ℕ := 586102793702348689

def mult85 (k:ℕ) : ℕ := 2*K1.p/k+1

def side85 (x a:ℕ) : ℕ := ((x+1)*K1.p-1)/a

def box85 (r:Shape) (k:ℕ) : Shape :=
  let a:=mult85 k
  ⟨min 32160 (side85 r.b a), min 13920 (side85 r.j a), min 4320 (side85 r.t a)⟩

private theorem side_ok85 (x a n:ℕ) : a * min n (side85 x a) / K1.p ≤ x:=by
  have hp:0 < K1.p:=by decide
  have q:0 < (x+1)*K1.p:=Nat.mul_pos (Nat.succ_pos _) hp
  have h:a * min n (side85 x a) ≤ (x+1)*K1.p-1:=by
    apply (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (h.trans_lt (Nat.sub_lt q (by decide))))

theorem box_ok85 (r:Shape) (k:ℕ) :
    InBox (box85 r k) bank ∧ InBox (blockBox (box85 r k) (mult85 k)) r:=
  ⟨⟨min_le_left _ _,min_le_left _ _,min_le_left _ _⟩,
   ⟨side_ok85 _ _ _,side_ok85 _ _ _,side_ok85 _ _ _⟩⟩

def minB85 (m j:ℕ) : ℕ := max ((j+2)/3) (m-5*j)

def cost85 (m u:ℕ) (r:Shape) (j k:ℕ) : ℕ :=
  let c:=box85 r k
  if 32160 ≤ c.b ∧ 13920 ≤ c.j ∧ 4320 ≤ c.t then 0 else
    let d:=k+1-u
    let b:=minB85 m j
    min (simplexFast (32160-d*b))
      (outer85 ⟨b,j,0⟩ d - inner85 ⟨b,j,j/3⟩ d c)

/-- Sample the decreasing ranks at the left endpoint of each block. -/
def sum85 (c:ℕ → ℕ) (k s:ℕ) : ℕ → ℕ
  | 0 => 0
  | z+1 => sum85 c k s z + s*c (k+z*s)

def test85 (c:ℕ → ℕ) (k s z:ℕ) : Bool :=
  decide (0 < k ∧ k ≤ 456 ∧ c (k+z*s) = 0 ∧
    3*k*supportSize + (k+2)*c k + 3*sum85 c k s z <
    3*(SM85 - 3*supportSize) + (k+2)*supportSize)

private theorem add_prefix85 {n:ℕ → ℕ} (hn:Antitone n) (k s:ℕ) :
    prefixMass n (k+s) ≤ prefixMass n k + s*n k:=by
  induction s with
  | zero => simp
  | succ a ih =>
    have h:=hn (show k ≤ k+a+1 by omega)
    rw [Nat.add_succ, Nat.succ_mul]
    unfold prefixMass at *
    rw [sum_range_succ]
    omega

private theorem add_sum85 {n c:ℕ → ℕ} (hn:Antitone n) {k:ℕ}
    (hk:0 < k) (hc:∀ i,0 < i → n i ≤ c i) (s z:ℕ) :
    prefixMass n (k+z*s) ≤ prefixMass n k + sum85 c k s z:=by
  induction z with
  | zero => simp [sum85]
  | succ a ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,sum85]
    have h:=Nat.mul_le_mul_left s (hc (k+a*s) (by omega))
    have:=add_prefix85 hn (k+a*s) s
    omega

theorem test_bad85 {n c:ℕ → ℕ} {k s z:ℕ} (hn:Antitone n) (h0:n 0=supportSize)
    (hl:Losses n 456) (hs:∃ t, SM85 - 3*supportSize ≤ prefixMass n t)
    (hc:∀ i,0 < i → n i ≤ c i) (h:test85 c k s z = true) : False:=by
  obtain ⟨t,ht⟩:=hs
  unfold test85 at h
  obtain ⟨hk,hk',hz,htest⟩:=of_decide_eq_true h
  have hpre:=prefix_bound hn (k:=k) (fun i hi=>hl i (hi.trans_le hk'))
  rw [h0] at hpre
  have hkc:=Nat.mul_le_mul_left (k+2) (hc k hk)
  have he:n (k+z*s)=0:=Nat.eq_zero_of_le_zero ((hc _ (by omega)).trans_eq hz)
  have hm:Monotone (prefixMass n):=fun _ _ hle=>sum_le_sum_of_subset (range_mono hle)
  have hh:=ht.trans (hm (Nat.le_add_left t (k+z*s)))
  have ha:=add_prefix85 hn (k+z*s) t
  rw [he,mul_zero] at ha
  have:=add_sum85 hn hk hc s z
  omega
abbrev Cell85:=ℕ × ℕ × ℕ

def check85 (m u:ℕ) (r:Shape) (j:ℕ) (w:Cell85) : Bool :=
  test85 (cost85 m u r j) w.1 w.2.1 w.2.2

def rows85 (m u:ℕ) (r:Shape) : ℕ → List Cell85 → Bool
  | _, [] => true
  | j, w::ws => check85 m u r j w && rows85 m u r (j+1) ws

def Plan85 (m u:ℕ) (r:Shape) : Prop :=
  ∀ j ≤ 178, ∃ w, check85 m u r j w = true

theorem ok_rows85 {m u:ℕ} {r:Shape} {ws:List Cell85} {a:ℕ}
    (h:rows85 m u r a ws = true) {j:ℕ} (hj:a ≤ j) (hj':j < a+ws.length) :
    ∃ w, check85 m u r j w = true:=by
  induction ws generalizing a with
  | nil => simp at hj'; omega
  | cons w ws ih =>
    rw [rows85,Bool.and_eq_true] at h
    rw [List.length_cons] at hj'
    rcases eq_or_lt_of_le hj with he|hl
    · exact ⟨w, by rw [←he]; exact h.1⟩
    · exact ih h.2 hl (by omega)

theorem one_plan85 {m u:ℕ} {r:Shape} (ws:List Cell85)
    (hlen:ws.length = 179) (h:rows85 m u r 0 ws = true) : Plan85 m u r:=by
  intro j hj
  exact ok_rows85 h (Nat.zero_le j) (by omega)
end
end Koala6979.Part41

