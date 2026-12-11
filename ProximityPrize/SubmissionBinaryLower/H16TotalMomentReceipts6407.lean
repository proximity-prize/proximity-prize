import ProximityPrize.SubmissionBinaryLower.MixedTotalSlotBounds6407
set_option Elab.async false

-- merged module TotalDegreeDiagonals6407
section Merged_TotalDegreeDiagonals6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open scoped BigOperators
set_option autoImplicit false

def diagonalTop (s d : ℕ) : ℕ := min s d - (if s<d ∧ (d-s)%2=1 then 1 else 0)

theorem diagonalTop_iff {s d k : ℕ} (hs : 0<s) :
    k≤diagonalTop s d ↔ k≤d ∧ k+(d-k)%2≤s := by
  unfold diagonalTop
  by_cases h : s<d ∧ (d-s)%2=1
  · rw [if_pos h,min_eq_left (by omega : s≤d)]
    constructor
    · intro hk
      omega
    · rintro ⟨hk,hr⟩
      by_contra hn
      have e : k=s := by omega
      rw [e,h.2] at hr
      omega
  · rw [if_neg h,Nat.sub_zero]
    constructor
    · intro hk
      have hk' := le_min_iff.mp hk
      by_cases e : k=s
      · subst k
        have hz : (d-s)%2=0 := by omega
        omega
      · omega
    · rintro ⟨hk,hr⟩
      exact le_min (by omega) hk

private abbrev OldBlock (s J : ℕ) :=
  { a : Fin (s+1) × Fin 2 × Fin (J/2+1) //
    a.1.val+a.2.1.val≤s ∧ a.1.val+a.2.1.val+2*a.2.2.val≤J }

private abbrev DiagonalBlock (s J : ℕ) := Σ d : Fin (J+1), Fin (diagonalTop s d.val+1)

def diagonalEquiv (s J : ℕ) (hs : 0<s) : OldBlock s J ≃ DiagonalBlock s J where
  toFun a := by
    let k := a.val.1.val
    let r := a.val.2.1.val
    let i := a.val.2.2.val
    let d := k+r+2*i
    obtain ⟨h₁,h₂⟩ := a.property
    change k+r≤s at h₁
    change d≤J at h₂
    have hr : r<2 := a.val.2.1.isLt
    have e : (d-k)%2=r := by dsimp [d]; omega
    exact ⟨⟨d,by omega⟩,⟨k,Nat.lt_succ_of_le ((diagonalTop_iff hs).mpr ⟨by dsimp [d]; omega,e.symm ▸ h₁⟩)⟩⟩
  invFun a := by
    let d := a.1.val
    let k := a.2.val
    let r := (d-k)%2
    let i := (d-k)/2
    have hh := (diagonalTop_iff hs).mp (Nat.le_of_lt_succ a.2.isLt)
    change k≤d ∧ k+r≤s at hh
    have hd : d≤J := a.1.isLt |> Nat.le_of_lt_succ
    have hr : r<2 := Nat.mod_lt _ (by decide)
    have e : k+r+2*i=d := by dsimp [r,i]; omega
    exact ⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),hh.2,e ▸ hd⟩
  left_inv a := by
    obtain ⟨⟨k,r,i⟩,p⟩ := a
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      rfl
    · apply Prod.ext
      · apply Fin.ext
        change (k.val+r.val+2*i.val-k.val)%2=r.val
        have := r.isLt
        omega
      · apply Fin.ext
        change (k.val+r.val+2*i.val-k.val)/2=i.val
        have := r.isLt
        omega
  right_inv a := by
    obtain ⟨d,k⟩ := a
    have hh := (diagonalTop_iff hs).mp (Nat.le_of_lt_succ k.isLt)
    have e : k.val+(d.val-k.val)%2+2*((d.val-k.val)/2)=d.val := by omega
    apply Sigma.ext
    · exact Fin.ext e
    · exact (Fin.heq_ext_iff (congrArg (fun a => diagonalTop s a+1) e)).mpr rfl

theorem diagonal_sum (s J : ℕ) (hs : 0<s) (f : ℕ→ℕ→ℕ) :
    (∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),
      if k.val+r.val≤s ∧ k.val+r.val+2*i.val≤J then f (k.val+r.val+2*i.val) k.val else 0)=
      ∑ d : Fin (J+1),∑ k : Fin (diagonalTop s d.val+1), f d.val k.val := by
  classical
  have e := Fintype.sum_equiv (diagonalEquiv s J hs)
    (fun t : OldBlock s J => f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
    (fun t : DiagonalBlock s J => f t.1.val t.2.val)
    (fun _ => rfl)
  rw [Fintype.sum_sigma] at e
  have eq : (∑ t : OldBlock s J, f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val) =
      ∑ t : Fin (s+1) × Fin 2 × Fin (J/2+1),
        if t.1.val+t.2.1.val≤s ∧ t.1.val+t.2.1.val+2*t.2.2.val≤J
        then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0 := by
    rw [← Finset.sum_filter]
    simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
      (p := fun t : Fin (s+1) × Fin 2 × Fin (J/2+1) =>
        t.1.val+t.2.1.val≤s ∧ t.1.val+t.2.1.val+2*t.2.2.val≤J)
      (fun t => f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
  rw [eq,Fintype.sum_prod_type] at e
  simpa only [Fintype.sum_prod_type] using e

theorem linearDimension_diagonal (w W s q T J c : ℕ) (hs : 0<s) (w' : 1≤w) (room : w*J≤W) :
    linearDimension w W s q T J c =
      ∑ d ∈ Finset.range (J+1),
        let a := diagonalTop s d
        ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d) := by
  classical
  let f (d k : ℕ) := (W-w*d+c+k)*(T+1-q*d)
  unfold linearDimension
  rw [← mixed_convert_ranges]
  calc
    _ = ∑ k : Fin (s+1),∑ r : Fin 2,∑ i : Fin (J/2+1),
        if k.val+r.val≤s ∧ k.val+r.val+2*i.val≤J
        then f (k.val+r.val+2*i.val) k.val else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : k.val+r.val≤s ∧ k.val+r.val+2*i.val≤J
      · simp only [ite_eq_left h,f]
        -- The formula counts one spatial column for each two units of weight.
        have t : w*(k.val+r.val+2*i.val)≤W := (Nat.mul_le_mul_left _ h.2).trans room
        have c' : w*(k.val+r.val+2*i.val) =
            k.val*(w-1)+r.val*w+2*i.val*w+k.val := by
          have h' := Nat.mul_sub_left_distrib k.val w 1
          rw [Nat.mul_one] at h'
          have hk := Nat.mul_le_mul_left k.val w'
          rw [mul_one] at hk
          rw [mul_add,mul_add,show w*k.val=k.val*w by ring,
            show w*r.val=r.val*w by ring,show w*(2*i.val)=2*i.val*w by ring]
          omega
        exact congrArg (·*(T+1-q*(k.val+r.val+2*i.val))) (by omega)
      · simp [h]
    _ = ∑ d : Fin (J+1),∑ k : Fin (diagonalTop s d.val+1), f d.val k.val :=
      diagonal_sum s J hs f
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun d => ∑ k : Fin (diagonalTop s d+1), f d k) (J+1)]
      apply Finset.sum_congr rfl
      intro d _
      rw [Fin.sum_univ_eq_sum_range]
      change (∑ k ∈ Finset.range (diagonalTop s d+1),(W-w*d+c+k)*(T+1-q*d))=_
      rw [←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
        nsmul_eq_mul,Finset.sum_range_id]
      rw [Nat.add_sub_cancel,Nat.mul_comm (diagonalTop s d+1)]
      simp only [Nat.cast_id]

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

end Merged_TotalDegreeDiagonals6407

-- merged module MixedTotalMoments6407
section Merged_MixedTotalMoments6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open scoped BigOperators
set_option autoImplicit false

def gradeCount (s d : ℕ) : ℕ := diagonalTop s d+1

def gradeCharge (w s d : ℕ) : ℕ :=
  w*d*gradeCount s d-(diagonalTop s d)*gradeCount s d/2

def momentsAt (w s d : ℕ) : ℕ×ℕ×ℕ×ℕ :=
  (gradeCount s d, d*gradeCount s d,gradeCharge w s d,d*gradeCharge w s d)

def moments (w s n : ℕ) : ℕ×ℕ×ℕ×ℕ :=
  ∑ d ∈ Finset.range n,momentsAt w s d

theorem dimension_eq_moments (w W s q T J c : ℕ) (hs : 0<s) (hw : 1≤w)
    (room : w*J≤W) (gradeRoom : q*J≤T+1) :
    let m := moments w s (J+1)
    linearDimension w W s q T J c + (W+c)*q*m.2.1+(T+1)*m.2.2.1 =
    (W+c)*(T+1)*m.1+q*m.2.2.2 := by
  rw [linearDimension_diagonal w W s q T J c hs hw room]
  have p1 : ((moments w s (J+1)).1) = ∑ d ∈ Finset.range (J+1), gradeCount s d := by
    exact map_sum (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) _ _
  have p2 : ((moments w s (J+1)).2.1) = ∑ d ∈ Finset.range (J+1), d*gradeCount s d := by
    exact map_sum ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ))) _ _
  have p3 : ((moments w s (J+1)).2.2.1) = ∑ d ∈ Finset.range (J+1), gradeCharge w s d := by
    exact map_sum ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  have p4 : ((moments w s (J+1)).2.2.2) = ∑ d ∈ Finset.range (J+1), d*gradeCharge w s d := by
    exact map_sum ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp
      (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  dsimp only
  rw [p1,p2,p3,p4]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have dj : d≤J := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  let n := gradeCount s d
  let a := diagonalTop s d
  let C := gradeCharge w s d
  have a0 : a≤d := (diagonalTop_iff hs).mp (le_refl a) |>.1
  have n0 : a*(a+1)/2≤w*d*n := by
    apply (Nat.div_le_self _ _).trans
    change a*n≤w*d*n
    exact Nat.mul_le_mul_right _ (a0.trans (Nat.le_mul_of_pos_left _ hw))
  have ch : C+a*(a+1)/2=w*d*n := Nat.sub_add_cancel n0
  have cw : W-w*d+w*d=W := Nat.sub_add_cancel ((Nat.mul_le_mul_left _ dj).trans room)
  have cg : T+1-q*d+q*d=T+1 := Nat.sub_add_cancel ((Nat.mul_le_mul_left _ dj).trans gradeRoom)
  have l : (a+1)*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n := by
    change n*(W-w*d+c)+a*(a+1)/2+C=(W+c)*n
    rw [add_assoc,add_comm _ C,ch,mul_comm n,←add_mul,
      add_right_comm (W-w*d) c (w*d),cw]
  change ((a+1)*(W-w*d+c)+a*(a+1)/2)*(T+1-q*d)+(W+c)*q*(d*n)+(T+1)*C=
    (W+c)*(T+1)*n+q*(d*C)
  have fact := congrArg (fun x : ℕ => x*(T+1-q*d)) l
  rw [Nat.add_mul] at fact
  have ga := congrArg (fun x : ℕ => (W+c)*n*x) cg
  have gb := congrArg (C*·) cg
  rw [Nat.mul_add] at ga gb
  ring_nf at fact ga gb ⊢
  omega

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

end Merged_MixedTotalMoments6407

-- merged module H16TotalMomentReceipts6407
section Merged_H16TotalMomentReceipts6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407H16Moments

open B6407TotalDegree
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

private theorem sum_pow_identities (k : ℕ) :
    (2 * ∑ j ∈ Finset.range k, j + k = k ^ 2) ∧
    (6 * ∑ j ∈ Finset.range k, j ^ 2 + 3 * k ^ 2 = 2 * k ^ 3 + k) ∧
    (4 * ∑ j ∈ Finset.range k, j ^ 3 + 2 * k ^ 3 = k ^ 4 + k ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    refine ⟨by linarith only [h1], by nlinarith only [h2], by nlinarith only [h3]⟩

private theorem tuple_sum_eq (n : ℕ) (f : ℕ → ℕ × ℕ × ℕ × ℕ) :
    (∑ d ∈ Finset.range n, f d) =
      (∑ d ∈ Finset.range n, (f d).1,
       ∑ d ∈ Finset.range n, (f d).2.1,
       ∑ d ∈ Finset.range n, (f d).2.2.1,
       ∑ d ∈ Finset.range n, (f d).2.2.2) := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rfl

private theorem head_moments_eq (w s c0 c1 c2 c3 : ℕ) (hw : 1 ≤ w)
    (h0 : 2 * c0 = s * (s + 1))
    (h1 : 3 * c1 + s = s ^ 3)
    (h2 : 6 * c2 + (2 * w - 1) * s = (2 * w - 1) * s ^ 3)
    (h3 : 24 * c3 + (2 * w - 1) * (2 * s ^ 3 + 3 * s ^ 2) = (2 * w - 1) * (3 * s ^ 4 + 2 * s)) :
    moments w s s = (c0, c1, c2, c3) := by
  unfold moments
  rw [tuple_sum_eq]
  have heq : ∀ d ∈ Finset.range s,
      (gradeCount s d = d + 1) ∧
      (2 * gradeCharge w s d = (2 * w - 1) * (d ^ 2 + d)) := by
    intro d hd
    have hds : d < s := Finset.mem_range.mp hd
    have hdt : diagonalTop s d = d := by
      unfold diagonalTop
      rw [min_eq_right hds.le, if_neg (by omega), Nat.sub_zero]
    have hgc : gradeCount s d = d + 1 := by unfold gradeCount; rw [hdt]
    refine ⟨hgc, ?_⟩
    unfold gradeCharge
    rw [hdt, hgc]
    have hdiv : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
    have hmul : 2 * (d * (d + 1) / 2) = d * (d + 1) := Nat.mul_div_cancel' hdiv
    have hle : d * (d + 1) / 2 ≤ w * d * (d + 1) := by
      have hwd : d ≤ w * d := by simpa using Nat.mul_le_mul_right d hw
      have : d * (d + 1) ≤ w * d * (d + 1) := Nat.mul_le_mul_right (d + 1) hwd
      omega
    have hw2 : 1 ≤ 2 * w := by omega
    zify [hle, hw2] at hmul ⊢
    linarith only [hmul]
  obtain ⟨s1, s2, s3⟩ := sum_pow_identities s
  have hc0 : ∑ d ∈ Finset.range s, (momentsAt w s d).1 = c0 := by
    have h : ∑ d ∈ Finset.range s, (momentsAt w s d).1 = ∑ d ∈ Finset.range s, (d + 1) :=
      Finset.sum_congr rfl (fun d hd => (heq d hd).1)
    rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    nlinarith only [s1, h0]
  have hc1 : ∑ d ∈ Finset.range s, (momentsAt w s d).2.1 = c1 := by
    have h : ∑ d ∈ Finset.range s, (momentsAt w s d).2.1 = ∑ d ∈ Finset.range s, (d ^ 2 + d) :=
      Finset.sum_congr rfl (fun d hd => by change d * gradeCount s d = _; rw [(heq d hd).1]; ring)
    rw [h, Finset.sum_add_distrib]
    nlinarith only [s1, s2, h1]
  have hc2 : ∑ d ∈ Finset.range s, (momentsAt w s d).2.2.1 = c2 := by
    have h : 2 * ∑ d ∈ Finset.range s, (momentsAt w s d).2.2.1 =
        (2 * w - 1) * (∑ d ∈ Finset.range s, d ^ 2 + ∑ d ∈ Finset.range s, d) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d hd => (heq d hd).2)
    have hsum : 3 * (∑ d ∈ Finset.range s, d ^ 2 + ∑ d ∈ Finset.range s, d) + s = s ^ 3 := by nlinarith only [s1, s2]
    have hmul := congrArg ((2 * w - 1) * ·) hsum
    linarith only [h, hmul, h2]
  have hc3 : ∑ d ∈ Finset.range s, (momentsAt w s d).2.2.2 = c3 := by
    have h : 2 * ∑ d ∈ Finset.range s, (momentsAt w s d).2.2.2 =
        (2 * w - 1) * (∑ d ∈ Finset.range s, d ^ 3 + ∑ d ∈ Finset.range s, d ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d hd => by
        change 2 * (d * gradeCharge w s d) = _
        have hg := (heq d hd).2
        calc 2 * (d * gradeCharge w s d) = d * (2 * gradeCharge w s d) := by ring
          _ = d * ((2 * w - 1) * (d ^ 2 + d)) := by rw [hg]
          _ = (2 * w - 1) * (d ^ 3 + d ^ 2) := by ring)
    have hsum : 12 * (∑ d ∈ Finset.range s, d ^ 3 + ∑ d ∈ Finset.range s, d ^ 2) + (2 * s ^ 3 + 3 * s ^ 2) =
        3 * s ^ 4 + 2 * s := by nlinarith only [s2, s3]
    have hmul := congrArg ((2 * w - 1) * ·) hsum
    linarith only [h, hmul, h3]
  exact Prod.ext hc0 (Prod.ext hc1 (Prod.ext hc2 hc3))

private theorem tail_even_eq (w s k c0 c1 c2 c3 : ℕ) (hw : 1 ≤ w)
    (h0 : c0 = k * (s + 1))
    (h1 : c1 + k * (s + 1) = (k * s + k ^ 2) * (s + 1))
    (h2 : c2 + k * (s * (s + 1) / 2) + w * (s + 1) * k = w * (s + 1) * (k * s + k ^ 2))
    (h3 : 3 * c3 + 3 * ((k * s + k ^ 2 - k) * (s * (s + 1) / 2)) +
        w * (s + 1) * (6 * s * k + 6 * k ^ 2) =
        w * (s + 1) * (3 * k * s ^ 2 + 6 * s * k ^ 2 + 4 * k ^ 3 + 2 * k)) :
    (∑ j ∈ Finset.range k, momentsAt w s (s + 2 * j)) = (c0, c1, c2, c3) := by
  rw [tuple_sum_eq]
  have heq : ∀ j : ℕ,
      gradeCount s (s + 2 * j) = s + 1 ∧
      gradeCharge w s (s + 2 * j) + s * (s + 1) / 2 = w * (s + 1) * (s + 2 * j) := by
    intro j
    have hdt : diagonalTop s (s + 2 * j) = s := by
      unfold diagonalTop
      rw [min_eq_left (by omega), if_neg (by omega), Nat.sub_zero]
    have hgc : gradeCount s (s + 2 * j) = s + 1 := by unfold gradeCount; rw [hdt]
    have hle : s * (s + 1) / 2 ≤ w * (s + 2 * j) * (s + 1) := by
      have : s * (s + 1) / 2 ≤ s * (s + 1) := Nat.div_le_self _ _
      have hsj : s ≤ w * (s + 2 * j) := le_trans (by omega : s ≤ 1 * (s + 2 * j)) (Nat.mul_le_mul_right _ hw)
      have : s * (s + 1) ≤ w * (s + 2 * j) * (s + 1) := Nat.mul_le_mul_right (s + 1) hsj
      omega
    refine ⟨hgc, ?_⟩
    unfold gradeCharge
    rw [hdt, hgc, Nat.sub_add_cancel hle]
    ring
  obtain ⟨s1, s2, _⟩ := sum_pow_identities k
  have hSd : (∑ j ∈ Finset.range k, (s + 2 * j)) + k = k * s + k ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
    linarith only [s1]
  have hSd_eq : ∑ j ∈ Finset.range k, (s + 2 * j) = k * s + k ^ 2 - k := by omega
  have hSd2 : 3 * (∑ j ∈ Finset.range k, (s + 2 * j) ^ 2) + (6 * s * k + 6 * k ^ 2) =
      3 * k * s ^ 2 + 6 * s * k ^ 2 + 4 * k ^ 3 + 2 * k := by
    have h : ∑ j ∈ Finset.range k, (s + 2 * j) ^ 2 =
        ∑ j ∈ Finset.range k, (s ^ 2 + 4 * s * j + 4 * j ^ 2) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith only [s1, s2]
  have hc0 : ∑ j ∈ Finset.range k, (momentsAt w s (s + 2 * j)).1 = c0 := by
    change ∑ j ∈ Finset.range k, gradeCount s (s + 2 * j) = c0
    rw [Finset.sum_congr rfl (fun j _ => (heq j).1), Finset.sum_const, Finset.card_range, smul_eq_mul, h0]
  have hc1 : ∑ j ∈ Finset.range k, (momentsAt w s (s + 2 * j)).2.1 = c1 := by
    have h : ∑ j ∈ Finset.range k, (momentsAt w s (s + 2 * j)).2.1 =
        (∑ j ∈ Finset.range k, (s + 2 * j)) * (s + 1) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by change (s + 2 * j) * gradeCount s _ = _; rw [(heq j).1])
    rw [h]
    have hm := congrArg (· * (s + 1)) hSd
    linarith only [hm, h1]
  have hc2 : ∑ j ∈ Finset.range k, (momentsAt w s (s + 2 * j)).2.2.1 = c2 := by
    have hadd : (∑ j ∈ Finset.range k, gradeCharge w s (s + 2 * j)) + k * (s * (s + 1) / 2) =
        w * (s + 1) * (∑ j ∈ Finset.range k, (s + 2 * j)) := by
      have hk : k * (s * (s + 1) / 2) = ∑ _j ∈ Finset.range k, (s * (s + 1) / 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [hk, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => (heq j).2)
    have hm := congrArg ((w * (s + 1)) * ·) hSd
    change ∑ j ∈ Finset.range k, gradeCharge w s (s + 2 * j) = c2
    linarith only [hadd, hm, h2]
  have hc3 : ∑ j ∈ Finset.range k, (momentsAt w s (s + 2 * j)).2.2.2 = c3 := by
    have hadd : (∑ j ∈ Finset.range k, (s + 2 * j) * gradeCharge w s (s + 2 * j)) +
        (∑ j ∈ Finset.range k, (s + 2 * j)) * (s * (s + 1) / 2) =
        w * (s + 1) * (∑ j ∈ Finset.range k, (s + 2 * j) ^ 2) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [← mul_add, (heq j).2]; ring)
    rw [hSd_eq] at hadd
    have hm := congrArg ((w * (s + 1)) * ·) hSd2
    change ∑ j ∈ Finset.range k, (s + 2 * j) * gradeCharge w s (s + 2 * j) = c3
    linarith only [hadd, hm, h3]
  exact Prod.ext hc0 (Prod.ext hc1 (Prod.ext hc2 hc3))

private theorem tail_odd_eq (w s k c0 c1 c2 c3 : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (h0 : c0 = k * s)
    (h1 : c1 = (k * s + k ^ 2) * s)
    (h2 : c2 + k * ((s - 1) * s / 2) = w * s * (k * s + k ^ 2))
    (h3 : 3 * c3 + 3 * ((k * s + k ^ 2) * ((s - 1) * s / 2)) +
        w * s * (6 * (s + 1) * k + 6 * k ^ 2) =
        w * s * (3 * k * (s + 1) ^ 2 + 6 * (s + 1) * k ^ 2 + 4 * k ^ 3 + 2 * k)) :
    (∑ j ∈ Finset.range k, momentsAt w s (s + 2 * j + 1)) = (c0, c1, c2, c3) := by
  rw [tuple_sum_eq]
  have heq : ∀ j : ℕ,
      gradeCount s (s + 2 * j + 1) = s ∧
      gradeCharge w s (s + 2 * j + 1) + (s - 1) * s / 2 = w * s * (s + 2 * j + 1) := by
    intro j
    have hdt : diagonalTop s (s + 2 * j + 1) = s - 1 := by
      unfold diagonalTop
      rw [min_eq_left (by omega), if_pos (by omega)]
    have hgc : gradeCount s (s + 2 * j + 1) = s := by unfold gradeCount; rw [hdt]; omega
    have hle : (s - 1) * s / 2 ≤ w * (s + 2 * j + 1) * s := by
      have : (s - 1) * s / 2 ≤ (s - 1) * s := Nat.div_le_self _ _
      have h1 : s - 1 ≤ w * (s + 2 * j + 1) := le_trans (by omega : s - 1 ≤ 1 * (s + 2 * j + 1)) (Nat.mul_le_mul_right _ hw)
      have : (s - 1) * s ≤ w * (s + 2 * j + 1) * s := Nat.mul_le_mul_right s h1
      omega
    refine ⟨hgc, ?_⟩
    unfold gradeCharge
    rw [hdt, hgc, Nat.sub_add_cancel hle]
    ring
  obtain ⟨s1, s2, _⟩ := sum_pow_identities k
  have hSd : ∑ j ∈ Finset.range k, (s + 2 * j + 1) = k * s + k ^ 2 := by
    have h : ∑ j ∈ Finset.range k, (s + 2 * j + 1) = ∑ j ∈ Finset.range k, ((s + 1) + 2 * j) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
    nlinarith
  have hSd2 : 3 * (∑ j ∈ Finset.range k, (s + 2 * j + 1) ^ 2) + (6 * (s + 1) * k + 6 * k ^ 2) =
      3 * k * (s + 1) ^ 2 + 6 * (s + 1) * k ^ 2 + 4 * k ^ 3 + 2 * k := by
    have h : ∑ j ∈ Finset.range k, (s + 2 * j + 1) ^ 2 =
        ∑ j ∈ Finset.range k, ((s + 1) ^ 2 + 4 * (s + 1) * j + 4 * j ^ 2) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith only [s1, s2]
  have hc0 : ∑ j ∈ Finset.range k, (momentsAt w s (s + 2 * j + 1)).1 = c0 := by
    change ∑ j ∈ Finset.range k, gradeCount s (s + 2 * j + 1) = c0
    rw [Finset.sum_congr rfl (fun j _ => (heq j).1), Finset.sum_const, Finset.card_range, smul_eq_mul, h0]
  have hc1 : ∑ j ∈ Finset.range k, (momentsAt w s (s + 2 * j + 1)).2.1 = c1 := by
    have h : ∑ j ∈ Finset.range k, (momentsAt w s (s + 2 * j + 1)).2.1 =
        (∑ j ∈ Finset.range k, (s + 2 * j + 1)) * s := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by change (s + 2 * j + 1) * gradeCount s _ = _; rw [(heq j).1])
    rw [h, hSd, h1]
  have hc2 : ∑ j ∈ Finset.range k, (momentsAt w s (s + 2 * j + 1)).2.2.1 = c2 := by
    have hadd : (∑ j ∈ Finset.range k, gradeCharge w s (s + 2 * j + 1)) + k * ((s - 1) * s / 2) =
        w * s * (∑ j ∈ Finset.range k, (s + 2 * j + 1)) := by
      have hk : k * ((s - 1) * s / 2) = ∑ _j ∈ Finset.range k, ((s - 1) * s / 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [hk, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => (heq j).2)
    rw [hSd] at hadd
    change ∑ j ∈ Finset.range k, gradeCharge w s (s + 2 * j + 1) = c2
    linarith only [hadd, h2]
  have hc3 : ∑ j ∈ Finset.range k, (momentsAt w s (s + 2 * j + 1)).2.2.2 = c3 := by
    have hadd : (∑ j ∈ Finset.range k, (s + 2 * j + 1) * gradeCharge w s (s + 2 * j + 1)) +
        (∑ j ∈ Finset.range k, (s + 2 * j + 1)) * ((s - 1) * s / 2) =
        w * s * (∑ j ∈ Finset.range k, (s + 2 * j + 1) ^ 2) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [← mul_add, (heq j).2]; ring)
    rw [hSd] at hadd
    have hm := congrArg ((w * s) * ·) hSd2
    change ∑ j ∈ Finset.range k, (s + 2 * j + 1) * gradeCharge w s (s + 2 * j + 1) = c3
    linarith only [hadd, hm, h3]
  exact Prod.ext hc0 (Prod.ext hc1 (Prod.ext hc2 hc3))

private theorem sum_range_two_mul (k : ℕ) (f : ℕ → ℕ × ℕ × ℕ × ℕ) :
    (∑ d ∈ Finset.range (2 * k), f d) =
      (∑ j ∈ Finset.range k, f (2 * j)) + (∑ j ∈ Finset.range k, f (2 * j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
    abel

private theorem moments_split_odd (w s k : ℕ) :
    moments w s (s + 2 * k + 1) =
      moments w s s + (∑ j ∈ Finset.range (k + 1), momentsAt w s (s + 2 * j)) +
        (∑ j ∈ Finset.range k, momentsAt w s (s + 2 * j + 1)) := by
  have he : moments w s (s + 2 * k) =
      moments w s s + (∑ j ∈ Finset.range k, momentsAt w s (s + 2 * j)) +
        (∑ j ∈ Finset.range k, momentsAt w s (s + 2 * j + 1)) := by
    unfold moments
    rw [Finset.sum_range_add, sum_range_two_mul]
    have h1 : (∑ j ∈ Finset.range k, momentsAt w s (s + (2 * j + 1))) =
        ∑ j ∈ Finset.range k, momentsAt w s (s + 2 * j + 1) :=
      Finset.sum_congr rfl (fun j _ => by rw [Nat.add_assoc])
    rw [h1, add_assoc]
  rw [show s + 2 * k + 1 = (s + 2 * k) + 1 by omega]
  unfold moments
  rw [Finset.sum_range_succ]
  unfold moments at he
  rw [he, Finset.sum_range_succ]
  abel

private theorem moments_eval_odd (w s k : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℕ)
    (ha0 : 2 * a0 = s * (s + 1)) (ha1 : 3 * a1 + s = s ^ 3)
    (ha2 : 6 * a2 + (2 * w - 1) * s = (2 * w - 1) * s ^ 3)
    (ha3 : 24 * a3 + (2 * w - 1) * (2 * s ^ 3 + 3 * s ^ 2) = (2 * w - 1) * (3 * s ^ 4 + 2 * s))
    (hb0 : b0 = (k + 1) * (s + 1))
    (hb1 : b1 + (k + 1) * (s + 1) = ((k + 1) * s + (k + 1) ^ 2) * (s + 1))
    (hb2 : b2 + (k + 1) * (s * (s + 1) / 2) + w * (s + 1) * (k + 1) =
        w * (s + 1) * ((k + 1) * s + (k + 1) ^ 2))
    (hb3 : 3 * b3 + 3 * (((k + 1) * s + (k + 1) ^ 2 - (k + 1)) * (s * (s + 1) / 2)) +
        w * (s + 1) * (6 * s * (k + 1) + 6 * (k + 1) ^ 2) =
        w * (s + 1) * (3 * (k + 1) * s ^ 2 + 6 * s * (k + 1) ^ 2 + 4 * (k + 1) ^ 3 + 2 * (k + 1)))
    (hc0 : c0 = k * s) (hc1 : c1 = (k * s + k ^ 2) * s)
    (hc2 : c2 + k * ((s - 1) * s / 2) = w * s * (k * s + k ^ 2))
    (hc3 : 3 * c3 + 3 * ((k * s + k ^ 2) * ((s - 1) * s / 2)) +
        w * s * (6 * (s + 1) * k + 6 * k ^ 2) =
        w * s * (3 * k * (s + 1) ^ 2 + 6 * (s + 1) * k ^ 2 + 4 * k ^ 3 + 2 * k)) :
    moments w s (s + 2 * k + 1) = (a0, a1, a2, a3) + (b0, b1, b2, b3) + (c0, c1, c2, c3) := by
  rw [moments_split_odd,
      head_moments_eq w s a0 a1 a2 a3 hw ha0 ha1 ha2 ha3,
      tail_even_eq w s (k + 1) b0 b1 b2 b3 hw hb0 hb1 hb2 hb3,
      tail_odd_eq w s k c0 c1 c2 c3 hw hs hc0 hc1 hc2 hc3]

theorem source_moments : moments 1048575 2400 34551 = (80059676, 1430480343300, 1499965831076916700, 34602429488986674614800) := by
  have h := moments_eval_odd 1048575 2400 16075 (by decide) (by decide)
    2881200 4607999200 4831830457140400 8694878907624149800
    38598476 713106844100 747745962733986300 17301224881529692215000
    38580000 712765500000 747388037885790000 17292509728549358250000
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (by decide +kernel)

theorem cofactor_moments : moments 1048575 2399 34546 = (80015527, 1429471862744, 1498908363669444527, 34573003061981781479744) := by
  have h := moments_eval_odd 1048575 2399 16073 (by decide) (by decide)
    2878800 4602241600 4825793184599200 8680395490797811000
    38577600 712605427200 747220189552408800 17286516812047744353600
    38559127 712264193944 746862380932436527 17277805854443239315144
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (by decide +kernel)

theorem source_moments_mid : moments 1048575 2450 40251 = (95633826, 1982581384700, 2078885159560529600, 55849888871527897554275) := by
  have h := moments_eval_odd 1048575 2450 18900 (by decide) (by decide)
    3002475 4902040850 5140155033268325 9442464796113913025
    46326351 989067593850 1037111495471483775 27926964626374439141250
    46305000 988611750000 1036633509055777500 27913481780357344500000
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (by decide +kernel)

theorem cofactor_moments_mid : moments 1048575 2449 40246 = (95583777, 1981281394744, 2077522022700005677, 55806298042339638668369) := by
  have h := moments_eval_odd 1048575 2449 18898 (by decide) (by decide)
    3000025 4896040800 5133863533839600 9427056914012965500
    46302550 988420534850 1036433005632866275 27905174106199969122425
    46281202 987964819094 1035955153533299802 27891696879225656580444
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (by decide +kernel)


end ProximityPrize.SubmissionBinaryLower.B6407H16Moments

end Merged_H16TotalMomentReceipts6407
