import ProximityPrize.SubmissionBinaryLower.AlphaWallCostZero6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

def last37 (d : FifthJet.Branch) (H : ℤ) : ℤ :=
  match d with
  | .e => 4*H
  | .d => 2*H
  | .z => 0

theorem detNear37 {H G b L V ν : ℤ} (hH : 16 ≤ H)
    (p : FifthJet.Local .d (G/H) b ν (L/H) V)
    (hb : b=0) (hg : G=H) : 2*H ≤ H*V := by
  have hh : G/H=1 := by rw [hg,Int.ediv_self (by omega : H≠0)]
  have hv := (p.2.2 hh).1 (by omega)
  nlinarith only [hv,hH]

theorem costNear37 {H G b L V h ν a w r i : ℤ} {d : FifthJet.Branch}
    (hH : 16 ≤ H) (hdiv : H ∣ G) (hg : G=H ∨ 2*H≤G)
    (p : FifthJet.Local d (G/H) b ν (L/H) V) (hb : b=0)
    (hν : 0 < ν)
    (hM : 4*(a+2*G-w-r) ≤ H*ν ∨ 4*G-2*(r+i) ≤ H*ν)
    (hL : H*(ν-ν%2) ≤ L) (hx : ν-2 ≤ h) (hx4 : 4≤ν → 3≤h) :
    ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
      M-H ≤ L ∧ M-2*H ≤ H*h ∧ (4*G-H < M → 4*G ≤ L) ∧ (G≠H → -2*H ≤ H*V) ∧
      (G=H → ((M ≤ H ∧ -4*H ≤ H*V) ∨
          (M ≤ 2*H ∧ 2*H ≤ L ∧ 0 ≤ H*h ∧ -2*H ≤ H*V) ∨
          (M ≤ 3*H ∧ 2*H ≤ L ∧ H ≤ H*h ∧ -2*H ≤ H*V) ∨
          (4*H ≤ L ∧ 3*H ≤ H*h ∧ last37 d H ≤ H*V))) := by
  have hpos : 0 < H := by omega
  refine ⟨H*ν,hM,?_,?_,?_,?_,?_⟩
  · have hm : ν%2≤1 := by omega
    nlinarith only [hL,hm,hH]
  · nlinarith only [hx,hH]
  · intro hm
    obtain ⟨m,hm'⟩ := hdiv
    have a1 : 4*m-1 < ν := by
      by_contra! h'
      nlinarith only [h',hH,hm',hm]
    have a2 : 4*m ≤ ν-ν%2 := by omega
    nlinarith only [a2,hH,hm',hL]
  · exact fun h0 => multiLower37 hH p (by omega)
  intro hg'
  have one : G/H=1 := by rw [hg',Int.ediv_self (by omega : H≠0)]
  have lv : -4 ≤ V := by
    cases d <;> simp only [FifthJet.Local] at p <;> omega
  have mv : 2≤ν → -2≤V := by
    intro ht
    cases d <;> simp only [FifthJet.Local] at p
    · exact (p.2.2.2.2 one).2.2.2.1 hb ht
    · exact p.1
    · omega
  have hv : 4≤ν → last37 d H ≤ H*V := by
    intro ht
    cases d
    · have h4 := (p.2.2.2.2 one).2.2.2.2 hb ht
      change 4*H ≤ H*V
      nlinarith only [h4,hH]
    · exact detNear37 hH p hb hg'
    · change 0 ≤ H*V
      rw [p.1,mul_zero]
  have types : ν=1 ∨ ν=2 ∨ ν=3 ∨ 4≤ν := by omega
  rcases types with h1|h2|h3|h4
  · exact .inl ⟨by rw [h1,mul_one],by nlinarith only [lv,hH]⟩
  · have hp : 2≤ν-ν%2 := by omega
    have hv2 := mv (by omega)
    exact .inr (.inl ⟨by rw [h2, mul_comm],by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx,h2],by nlinarith only [hH,hv2]⟩)
  · have hp : 2≤ν-ν%2 := by omega
    have hv2 := mv (by omega)
    exact .inr (.inr (.inl ⟨by rw [h3, mul_comm],by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx,h3],by nlinarith only [hH,hv2]⟩))
  · have hp : 4≤ν-ν%2 := by omega
    exact .inr (.inr (.inr ⟨by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx4 h4],hv h4⟩))

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
