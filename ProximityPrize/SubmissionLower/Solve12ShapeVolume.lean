import ProximityPrize.SubmissionLower.Solve12Pack

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

namespace Koala6979.Solve12.ShapeVolume

open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Part41 (bank supportSize prefixMass residual)
open scoped BigOperators

/-- The support ceiling and two elementary lattice bounds on the exact residual. -/
def boxCap (x y : ℕ) : ℕ := min supportSize (min
  ((x+1)*(x+2)*(x+3)*(x+4)/24) ((y+6)^3*(24*max x y+30-11*y)/864))

def cap (z : Shape) (a : ℕ) : ℕ :=
  if 32160 < a*z.b ∨ 13920 < a*z.j ∨ 4320 < a*z.t then 0
  else boxCap (32160-a*z.b) (13920-a*z.j)

private theorem choose_four (x : ℕ) :
    (x+4).choose 4 = (x+1)*(x+2)*(x+3)*(x+4)/24 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (x+4) 4
  have he : (x+4).descFactorial 4 = (x+1)*(x+2)*(x+3)*(x+4) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
      show x+4-3 = x+1 by omega, show x+4-2 = x+2 by omega,
      show x+4-1 = x+3 by omega, Nat.sub_zero]
    ring
  rw [he, show Nat.factorial 4 = 24 by decide] at h
  omega

private theorem box_term {F : Type*} [Field F] {x y z : ℕ} {f : Part41.Jets F}
    (hf : f ∈ Box4Submodule F x y z) {m : Part28.Exp4} (hm : m ∈ f.support) :
    Part28.Fits x y z m := by
  have h := ((MvPolynomial.mem_restrictSupport_iff F).mp hf) hm
  change m.sum (fun _ c => c) ≤ x ∧ m.sum (fun i c => i.val*c) ≤ y ∧ m 3 ≤ z at h
  obtain ⟨hb,hj,ht⟩ := h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at hb
  rw [Finsupp.sum_fintype m (fun i c => i.val * c) (fun i => Nat.mul_zero i.val), Fin.sum_univ_four] at hj
  change 0 * m 0 + 1 * m 1 + 2 * m 2 + 3 * m 3 ≤ y at hj
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hj
  exact ⟨hb, hj, ht⟩

private theorem box_rank {F : Type*} [Field F] {V : Submodule F (Part41.Jets F)}
    {x y z : ℕ} (hV : V ≤ Box4Submodule F x y z)
    (hsize : Module.finrank F V ≤ supportSize) : Module.finrank F V ≤ boxCap x y := by
  refine le_min hsize (le_min ?_ ?_)
  · rw [← choose_four]
    exact Part28.simplex_dim V x (fun f hf m hm => (box_term (hV hf) hm).1)
  · obtain ⟨C,hC,hcard⟩ := Part28.rect_cover x y z
    have hsub : V ≤ MvPolynomial.restrictSupport F (C : Set Part28.Exp4) := by
      intro f hf
      exact (MvPolynomial.mem_restrictSupport_iff F).mpr (fun m hm => hC m (box_term (hV hf) hm))
    have : Module.Finite F (MvPolynomial.restrictSupport F (C : Set Part28.Exp4)) :=
      MvPolynomial.restrictSupport_finite C.finite_toSet
    have hr := Submodule.finrank_mono hsub
    rw [MvPolynomial.finrank_restrictSupport_finset] at hr
    refine (hr.trans hcard).trans ?_
    have hh := Proof08.rect_le (z:=z) (le_max_left x y) (le_refl y) (le_max_right x y)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 864)).2
    rw [Nat.mul_comm _ 864, Nat.mul_sub_left_distrib]
    omega

/-- Quotienting by a common power bounds the rank at every exponent, including
exponents past any of the three box faces. -/
theorem division_rank {F : Type} [Field F] {V : Submodule F (Part41.Jets F)}
    (hV : V ≤ Box4Submodule F 32160 13920 4320) (hsize : Module.finrank F V ≤ supportSize)
    {f : Part41.Jets F} (hf : f ≠ 0) (a : ℕ) (hd : ∀ W ∈ V, f^a ∣ W) :
    Module.finrank F V ≤ cap (shape4 f) a := by
  have hp := pow_ne_zero a hf
  have hpow := Part42.caps_pow hf a
  change shape4 (f^a) = (shape4 f).scale a at hpow
  have hr := finrank_quotientSubmodule V hp hd
  have hquot := quotientSubmodule_le_box4_sub hV hp
  rw [hpow] at hquot
  unfold cap
  split
  · rename_i hover
    have hz : V = ⊥ := by
      apply eq_bot_iff.mpr
      intro W hW
      change W = 0
      by_contra hn
      obtain ⟨Q,hQ⟩ := hd W hW
      have hQ0 : Q ≠ 0 := fun h => hn (by rw [hQ,h,mul_zero])
      have hmul := shape4_mul_eq hp hQ0
      rw [← hQ,hpow] at hmul
      have hb := mem_box4Submodule_iff.mp (hV hW)
      simp only [Shape.scale] at hmul
      omega
    rw [hz,finrank_bot]
  · rw [← hr] at hsize ⊢
    exact box_rank hquot hsize

/-- Sum the costs of the terms after `start`. Recursion exposes one addition per
term to the kernel. -/
def tailSum (n : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len+1 => tailSum n start len + n (start+len+1)

private theorem tailSum_eq (n : ℕ → ℕ) (start len : ℕ) :
    tailSum n start len = ∑ i ∈ range len,n (start+i+1) := by
  induction len with
  | zero => simp [tailSum]
  | succ len ih => rw [tailSum,sum_range_succ,ih]

private theorem prefix_le {n c : ℕ → ℕ} {k stop : ℕ} (hk : k ≤ stop)
    (hcap : ∀ i ≥ k,n i ≤ c i) (hstop : ∀ i > stop,n i = 0) (t : ℕ) :
    prefixMass n t ≤ prefixMass n k + tailSum c k (stop-k) := by
  have ht : prefixMass n t ≤ prefixMass n (max t stop) :=
    sum_le_sum_of_subset (range_mono (le_max_left _ _))
  have hcut : prefixMass n (max t stop) = prefixMass n stop := by
    unfold prefixMass
    symm
    apply sum_subset (range_mono (le_max_right _ _))
    intro i _ hi
    exact hstop (i+1) (by have := not_lt.mp (fun h => hi (mem_range.mpr h)); omega)
  refine (ht.trans hcut.le).trans ?_
  have he : prefixMass n stop = prefixMass n k + ∑ i ∈ range (stop-k),n (k+i+1) := by
    calc
      prefixMass n stop = prefixMass n (k+(stop-k)) := by rw [Nat.add_sub_of_le hk]
      _ = _ := by unfold prefixMass; rw [sum_range_add]
  rw [he,tailSum_eq]
  apply Nat.add_le_add le_rfl
  exact sum_le_sum fun i _ => hcap _ (by omega)

/-- Apply the weight-independent rank-loss bound through `k`, followed by
an exact residual-box sum. The cutoff is certified by the coefficient of one
of the three box coordinates. -/
def Test (M u k stop : ℕ) (z : Shape) : Prop :=
  k ≤ stop ∧ (32160 < (stop+2-u)*z.b ∨ 13920 < (stop+2-u)*z.j ∨
    4320 < (stop+2-u)*z.t) ∧
  3*k*supportSize + (k+2)*cap z (k+1-u) +
    3*tailSum (fun i => cap z (i+1-u)) k (stop-k) <
    3*(M-3*supportSize)+(k+2)*supportSize

theorem incompatible {n : ℕ → ℕ} {M u k stop : ℕ} {z : Shape}
    (test : Test M u k stop z) (hn : Antitone n) (h0 : n 0 = supportSize)
    (hl : Part41.Losses n k) (hs : ∃ t, M-3*supportSize ≤ prefixMass n t)
    (hcap : ∀ i, n i ≤ cap z (i+1-u)) : False := by
  obtain ⟨hks,hstop,hnum⟩ := test
  have hz (i : ℕ) (hi : stop < i) : n i = 0 := by
    have hle : stop+2-u ≤ i+1-u := by omega
    have hzero : cap z (i+1-u) = 0 := by
      apply if_pos
      rcases hstop with h | h | h
      · exact Or.inl (h.trans_le (Nat.mul_le_mul_right _ hle))
      · exact Or.inr (Or.inl (h.trans_le (Nat.mul_le_mul_right _ hle)))
      · exact Or.inr (Or.inr (h.trans_le (Nat.mul_le_mul_right _ hle)))
    exact Nat.eq_zero_of_le_zero ((hcap i).trans hzero.le)
  obtain ⟨t,ht⟩ := hs
  have hrs := ht.trans (prefix_le hks (fun i _ => hcap i) hz t)
  have hpre := Part41.prefix_bound hn hl
  rw [h0] at hpre
  have hmul := Nat.mul_le_mul_left (k+2) (hcap k)
  omega

def EarlyTest (M d stop : ℕ) (z : Shape) : Prop :=
  (32160 < (stop+1)*z.b ∨ 13920 < (stop+1)*z.j ∨ 4320 < (stop+1)*z.t) ∧
    d*supportSize + tailSum (cap z) 0 stop < M

theorem early_incompatible {n : ℕ → ℕ} {M d stop : ℕ} {z : Shape}
    (test : EarlyTest M d stop z) (hsize : ∀ i,n i ≤ supportSize)
    (hs : ∃ t,M ≤ prefixMass n t) (hcap : ∀ i > 0,n (d+i) ≤ cap z i) : False := by
  obtain ⟨hstop,hnum⟩ := test
  have hz (i : ℕ) (hi : stop < i) : n (d+i) = 0 := by
    have hle : stop+1 ≤ i := hi
    have hzero : cap z i = 0 := by
      apply if_pos
      rcases hstop with h | h | h
      · exact Or.inl (h.trans_le (Nat.mul_le_mul_right _ hle))
      · exact Or.inr (Or.inl (h.trans_le (Nat.mul_le_mul_right _ hle)))
      · exact Or.inr (Or.inr (h.trans_le (Nat.mul_le_mul_right _ hle)))
    exact Nat.eq_zero_of_le_zero ((hcap i (by omega)).trans hzero.le)
  have hcap' (i : ℕ) : n (d+i) ≤ cap z i := by
    rcases i with _ | i
    · have hzero : cap z 0 = supportSize := by
        unfold cap
        simp only [Nat.zero_mul,Nat.sub_zero]
        decide
      rw [hzero,Nat.add_zero]
      exact hsize d
    · exact hcap _ (Nat.succ_pos _)
  obtain ⟨t,ht⟩ := hs
  have ht' : prefixMass n t ≤ prefixMass n (d+t) :=
    sum_le_sum_of_subset (range_mono (Nat.le_add_left _ _))
  have he : prefixMass n (d+t) = prefixMass n d + prefixMass (fun i => n (d+i)) t := by
    unfold prefixMass
    rw [sum_range_add]
    simp only [Nat.add_assoc]
  have hpre : prefixMass n d ≤ d*supportSize := by
    calc
      _ ≤ ∑ _i ∈ range d,supportSize := sum_le_sum fun i _ => hsize (i+1)
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  have htail := prefix_le (k:=0) (Nat.zero_le stop) (fun i _ => hcap' i) hz t
  rw [show prefixMass (fun i => n (d+i)) 0 = 0 by simp [prefixMass],zero_add] at htail
  simp only [Nat.sub_zero] at htail
  rw [he] at ht'
  omega

end Koala6979.Solve12.ShapeVolume
