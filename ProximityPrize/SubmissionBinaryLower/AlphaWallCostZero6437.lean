import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6437

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

def Lower37 (d : FifthJet.Branch) (H V : ℤ) : Prop :=
  match d with
  | .e => -4*H ≤ V
  | .d => -2*H ≤ V
  | .z => V=0

theorem lower37 {d : FifthJet.Branch} {H m b ν L V : ℤ}
    (hH : 16 ≤ H) (p : FifthJet.Local d m b ν L V) : Lower37 d H (H*V) := by
  cases d <;> simp only [FifthJet.Local, Lower37] at p ⊢
  · nlinarith only [p.1,hH]
  · nlinarith only [p.1,hH]
  · rw [p.1,mul_zero]

theorem multiLower37 {d : FifthJet.Branch} {H G b ν L V : ℤ}
    (hH : 16 ≤ H) (p : FifthJet.Local d (G/H) b ν L V)
    (hg : 2*H ≤ G) : -2*H ≤ H*V := by
  have hq : 2 ≤ G/H := (Int.le_ediv_iff_mul_le (by omega : 0 < H)).mpr hg
  have hv : -2 ≤ V := by
    cases d <;> simp only [FifthJet.Local] at p
    · exact p.2.1 hq
    · exact p.1
    · omega
  nlinarith only [hv,hH]

theorem zlog37 {H G b ν L V : ℤ} (hH : 16 ≤ H)
    (p : FifthJet.Local .z (G/H) b ν (L/H) V) (hg : G=H) :
    (0≤L → 2*H ≤ L) ∧ (4*H ≤ L → 6*H ≤ L) := by
  have hpos : 0 < H := by omega
  have ho : G/H = 1 := by rw [hg,Int.ediv_self (by omega : H ≠ 0)]
  have h := p.2 ho
  constructor
  · intro l
    exact (Int.le_ediv_iff_mul_le hpos).mp (h.1 ((Int.le_ediv_iff_mul_le hpos).mpr (by omega)))
  · intro l
    exact (Int.le_ediv_iff_mul_le hpos).mp (h.2 ((Int.le_ediv_iff_mul_le hpos).mpr l))

theorem charge37 {H G c : ℤ} (hH : 16 ≤ H) (hd : H ∣ G)
    (hc : c = G - H*((G/H)%2)) (hg : H ≤ G) :
    G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*G≤5*c) := by
  obtain ⟨m,rfl⟩ := hd
  rw [Int.mul_ediv_cancel_left m (by omega : H≠0)] at hc
  have hp : 1 ≤ m := by by_contra! h; nlinarith only [h,hg,hH]
  have types : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ 5≤m := by omega
  rcases types with rfl|rfl|rfl|rfl|hm
  · left; ring
  · norm_num at hc; right; left; omega
  · norm_num at hc; right; right; left; omega
  · norm_num at hc; right; right; right; omega
  have rem : m%2 ≤ 1 := by omega
  right; right; right
  constructor <;> nlinarith only [hH,hm,rem,hc]

theorem costZero37 (H b L h z t V : ℤ) (d : FifthJet.Branch)
    (hH : 16 ≤ H) (hz : 0 ≤ z) (hd : H ∣ z) (hb : H*b = 4*(z+t))
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → 0 ≤ h) (hp : b = -1 → -1 ≤ h)
    (p : FifthJet.Local d (0/H) b 0 (L/H) V) :
    (t=0 ∧ 0≤L ∧ 0≤H*h ∧ 0≤H*V) ∨ (t=0 ∧ 0≤L ∧ 0≤H*h ∧ H≤z) ∨
    (4*t=H ∧ -2*H≤H*V) ∨ (4*t=H ∧ H≤z) ∨ 2*H≤4*t ∨
    (4*t= -H ∧ -H≤H*h) ∨ (4*t= -H ∧ H≤z) ∨ 4*t≤ -2*H := by
  rw [Int.zero_ediv] at p
  obtain ⟨s,hs⟩ := hd
  let u := b-4*s
  have hu : 4*t=H*u := by unfold u; linarith only [hs,hb]
  have hz' : z=0 ∨ H≤z := by
    by_cases h : z=0
    · exact .inl h
    · exact .inr (Int.le_of_dvd (by omega) ⟨s,hs⟩)
  have hz0 : z=0 → s=0 := by
    intro h
    exact (mul_eq_zero.mp (by omega : H*s=0)).resolve_left (by omega)
  have types : u≤ -2 ∨ u= -1 ∨ u=0 ∨ u=1 ∨ 2≤u := by omega
  rcases types with h'|h'|h'|h'|h'
  · have : 4*t≤ -2*H := by nlinarith only [hu,h',hH]
    omega
  · rw [h',mul_neg_one] at hu
    rcases hz' with h0|h1
    · have hb' : b= -1 := by have := hz0 h0; unfold u at h'; omega
      have : -H≤H*h := by nlinarith only [hp hb',hH]
      omega
    omega
  · rw [h',mul_zero] at hu
    have d4 : 4 ∣ b := ⟨s,by unfold u at h'; omega⟩
    have hl := hL0 (by omega)
    have hx : 0≤H*h := mul_nonneg (by omega) (hh4 d4)
    rcases hz' with h0|h1
    · have hb' : b=0 := by have := hz0 h0; unfold u at h'; omega
      have hv : 0≤V := by
        cases d <;> simp only [FifthJet.Local] at p
        · exact p.2.2.1 True.intro hb'
        · exact p.2.1 True.intro hb'
        · omega
      exact .inl ⟨by omega,hl,hx,mul_nonneg (by omega) hv⟩
    omega
  · rw [h',mul_one] at hu
    rcases hz' with h0|h1
    · have hb' : b=1 := by have := hz0 h0; unfold u at h'; omega
      have hv : -2≤V := by
        cases d <;> simp only [FifthJet.Local] at p
        · exact p.2.2.2.1 True.intro (by omega) (by omega)
        · exact p.1
        · omega
      have : -2*H≤H*V := by nlinarith only [hH,hv]
      omega
    omega
  · have : 2*H≤4*t := by nlinarith only [hu,h',hH]
    omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
