import ProximityPrize.SubmissionBinaryLower.AlphaWallCostZero6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem costMainMult37 {H b L h t : ℤ} (hH : 16 ≤ H)
    (hb : H*b = 4*t)
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → -1 ≤ h) :
    (4*t≤9*H ∨ (4*t=10*H ∧ 0≤L) ∨ 11*H≤4*t) ∧
    (4*t≤15*H ∨ (4*t=16*H ∧ 0≤L ∧ -H≤H*h) ∨ 17*H≤4*t) := by
  constructor
  · have casesb : b≤9 ∨ b=10 ∨ 11≤b := by omega
    rcases casesb with low|rfl|high
    · left; nlinarith only [hb,low,hH]
    · exact .inr (.inl ⟨by linarith only [hb], hL0 (by decide)⟩)
    · right; right; nlinarith only [hb,high,hH]
  · have casesb : b≤15 ∨ b=16 ∨ 17≤b := by omega
    rcases casesb with low|rfl|high
    · left; nlinarith only [hb,low,hH]
    · exact .inr (.inl ⟨by linarith only [hb], hL0 (by decide),
        by nlinarith only [hH,hh4 (by decide)]⟩)
    · right; right; nlinarith only [hb,high,hH]

theorem costMain37_e {H G b L V h t : ℤ} (hH : 16 ≤ H)
    (hb : H*b = 4*t) (ht : 0≤t)
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → -1 ≤ h)
    (hh1 : 0 < b → b%4=1 → 0 ≤ h)
    (p : FifthJet.Local .e (G/H) b 0 (L/H) V) (hg : G=H) :
    (4*t=0*H ∧ 0≤L ∧ -H≤H*h ∧ -4*H≤H*V) ∨
       (4*t=1*H ∧ 0≤H*h ∧ 0≤H*V) ∨
       (4*t=2*H ∧ 0≤L ∧ -2*H≤H*V) ∨
       (4*t=3*H ∧ -2*H≤H*V) ∨
       (4*t=4*H ∧ 0≤L ∧ -H≤H*h ∧ -4*H≤H*V) ∨
       (4*t=5*H ∧ 0≤H*h ∧ 0≤H*V) ∨
       (4*t=6*H ∧ 0≤L ∧ -2*H≤H*V) ∨ 7*H≤4*t := by
  have hp : G/H=1 := by rw [hg,Int.ediv_self (by omega : H≠0)]
  have first : 0≤b := by by_contra! h'; nlinarith only [hH,h',hb,ht]
  have types : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ 7≤b := by omega
  have hv := p.2.2.2.2 hp
  rcases types with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hi
  · exact .inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,p.1]⟩
  · exact .inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), mul_nonneg (by omega) (hv.1 (by decide))⟩)
  · exact .inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hv.2.1 (by decide)]⟩))
  · exact .inr (.inr (.inr (.inl ⟨by linarith only [hb], by nlinarith only [hH,hv.2.2.1 (by decide)]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,p.1]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), mul_nonneg (by omega) (hv.1 (by decide))⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hv.2.1 (by decide)]⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by nlinarith only [hH,hi,hb])))))))

theorem costMain37_d {H G b L V h t : ℤ} (hH : 16 ≤ H)
    (hb : H*b = 4*t) (ht : 0≤t)
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → -1 ≤ h)
    (hh1 : 0 < b → b%4=1 → 0 ≤ h)
    (p : FifthJet.Local .d (G/H) b 0 (L/H) V) (hg : G=H) :
    (4*t=0*H ∧ 0≤L ∧ -H≤H*h ∧ 2*H≤H*V) ∨
       (4*t=1*H ∧ 0≤H*h ∧ 0≤H*V) ∨
       (4*t=2*H ∧ 0≤L ∧ -2*H≤H*V) ∨
       (4*t=3*H ∧ 4*H≤H*V) ∨
       (4*t=4*H ∧ 0≤L ∧ -H≤H*h ∧ 2*H≤H*V) ∨
       (4*t=5*H ∧ 0≤H*h ∧ 0≤H*V) ∨
       (4*t=6*H ∧ 0≤L ∧ -2*H≤H*V) ∨ 7*H≤4*t := by
  have hp : G/H=1 := by rw [hg,Int.ediv_self (by omega : H≠0)]
  have first : 0≤b := by by_contra! h'; nlinarith only [hH,h',hb,ht]
  have types : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ 7≤b := by omega
  have hv := p.2.2 hp
  rcases types with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hi
  · exact .inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,hv.1 (by decide)]⟩
  · exact .inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), mul_nonneg (by omega) (hv.2.1 (by decide))⟩)
  · exact .inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,p.1]⟩))
  · exact .inr (.inr (.inr (.inl ⟨by linarith only [hb], by nlinarith only [hH,hv.2.2 (by decide)]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,hv.1 (by decide)]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), mul_nonneg (by omega) (hv.2.1 (by decide))⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,p.1]⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by nlinarith only [hH,hi,hb])))))))

theorem costMain37_z {H G b L V h t : ℤ} (hH : 16 ≤ H)
    (hb : H*b = 4*t) (ht : 0≤t)
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → -1 ≤ h)
    (hh1 : 0 < b → b%4=1 → 0 ≤ h)
    (p : FifthJet.Local .z (G/H) b 0 (L/H) V) (hg : G=H) :
    (4*t=0*H ∧ 2*H≤L ∧ -H≤H*h ∧ 0≤H*V) ∨
       (4*t=1*H ∧ 0≤H*h ∧ 0≤H*V) ∨
       (4*t=2*H ∧ 2*H≤L ∧ 0≤H*V) ∨
       (4*t=3*H ∧ 0≤H*V) ∨
       (4*t=4*H ∧ 2*H≤L ∧ -H≤H*h ∧ 0≤H*V) ∨
       (4*t=5*H ∧ 0≤H*h ∧ 0≤H*V) ∨
       (4*t=6*H ∧ 2*H≤L ∧ 0≤H*V) ∨ 7*H≤4*t := by
  have hp : G/H=1 := by rw [hg,Int.ediv_self (by omega : H≠0)]
  have first : 0≤b := by by_contra! h'; nlinarith only [hH,h',hb,ht]
  have types : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ 7≤b := by omega
  have hl := (zlog37 hH p hg).1
  rcases types with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hi
  · exact .inl ⟨by linarith only [hb], hl (hL0 (by decide)), by nlinarith only [hH,hh4 (by decide)], by rw [p.1,mul_zero]⟩
  · exact .inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), by rw [p.1,mul_zero]⟩)
  · exact .inr (.inr (.inl ⟨by linarith only [hb], hl (hL0 (by decide)), by rw [p.1,mul_zero]⟩))
  · exact .inr (.inr (.inr (.inl ⟨by linarith only [hb], by rw [p.1,mul_zero]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hl (hL0 (by decide)), by nlinarith only [hH,hh4 (by decide)], by rw [p.1,mul_zero]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), by rw [p.1,mul_zero]⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hl (hL0 (by decide)), by rw [p.1,mul_zero]⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (by nlinarith only [hH,hi,hb])))))))


end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
