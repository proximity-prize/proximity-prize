import ProximityPrize.SubmissionLower.ClipAmbient
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KoalaRect.Clip82
noncomputable section
theorem slice_card (U : Fin 2 → ℕ) (n : ℕ) (h0 : U 0 ≤ n) (h1 : U 1 ≤ n) :
    Fintype.card (Slice U n) =
      area U - (U 0 + U 1 - n) * (U 0 + U 1 - n + 1) / 2 := by
  let t := U 0 + U 1 - n
  let p := fun b : AxisIndex U => (b 0).val + (b 1).val ≤ n
  let C := {b : AxisIndex U // ¬ p b}
  let T := Σ i : Fin t, Fin (i.val+1)
  let f : C → T := fun b =>
    ⟨⟨U 0 - (b.val 0).val + (U 1 - (b.val 1).val), by
      have hh := b.property
      have := (b.val 0).isLt
      have := (b.val 1).isLt
      unfold p at hh
      unfold t
      omega⟩, ⟨U 1 - (b.val 1).val, by dsimp; omega⟩⟩
  have inj : Function.Injective f := by
    intro b c he
    have hi := congrArg (fun x : T => x.1.val) he
    have hj := congrArg (fun x : T => x.2.val) he
    dsimp [f] at hi hj
    have hb := (b.val 0).isLt
    have hc := (c.val 0).isLt
    have hd := (b.val 1).isLt
    have he' := (c.val 1).isLt
    apply Subtype.ext
    funext z
    apply Fin.ext
    fin_cases z <;> simp <;> omega
  have sur : Function.Surjective f := by
    rintro ⟨i,j⟩
    have hi := i.isLt
    unfold t at hi
    have hj := j.isLt
    let b : AxisIndex U := fun z => ⟨if z = 0 then U 0 - (i.val-j.val) else U 1-j.val, by
      fin_cases z <;> simp <;> omega⟩
    have hb : ¬ p b := by simp [p,b]; omega
    refine ⟨⟨b,hb⟩, ?_⟩
    apply Sigma.ext
    · apply Fin.ext; simp [f,b]; omega
    · apply (Fin.heq_ext_iff (by simp [f,b]; omega)).mpr
      simp [f,b]; omega
  have hcard : Fintype.card C = t*(t+1)/2 := by
    rw [Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)]
    simp only [T, Fintype.card_sigma, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i+1)]
    have hh := Finset.sum_range_succ' (fun i : ℕ => i) t
    simp only [add_zero] at hh
    rw [← hh]
    simp [Finset.sum_range_id, Nat.mul_comm]
  have add := Fintype.card_congr (Equiv.sumCompl p)
  rw [Fintype.card_sum] at add
  change Fintype.card (Slice U n) + Fintype.card C = _ at add
  rw [hcard, axis_card] at add
  unfold t at add
  omega
end
end KoalaRect.Clip82
