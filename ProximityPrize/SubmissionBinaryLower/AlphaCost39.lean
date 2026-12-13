import ProximityPrize.SubmissionBinaryLower.AlphaProfile39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {m b ν y z H G L h K r w a i : ℤ} {d : Spec}

def Near (d : Spec) (G H a r w i L X Y : ℤ) : Prop :=
  ∃ M : ℤ, (4*(a+2*G-w-r) ≤ M ∨ 4*G-2*(r+i) ≤ M) ∧
  M-H ≤ L ∧ M-2*H ≤ X ∧ (4*G-H < M → 4*G ≤ L ∧ 4*G ≤ M) ∧ (G≠H → d.rest*H+d.multi*M ≤ Y) ∧
  (G=H → ((M ≤ H ∧ d.near1*H ≤ Y) ∨
      (M ≤ 2*H ∧ 2*H ≤ L ∧ 0 ≤ X ∧ d.near2*H ≤ Y) ∨
      (M ≤ 3*H ∧ 2*H ≤ L ∧ H ≤ X ∧ d.near3*H ≤ Y) ∨
      (4*H ≤ L ∧ 3*H ≤ X ∧ d.near4*H ≤ Y)))

theorem nearCost (hH : 16 ≤ H) (hdiv : H ∣ G) (hg : G=H ∨ 2*H≤G)
    (p : Info d (G/H) b ν y z) (hb : b=0) (hν : 0 < ν)
    (hM : 4*(a+2*G-w-r) ≤ H*ν ∨ 4*G-2*(r+i) ≤ H*ν)
    (hL : H*(ν-ν%2) ≤ L) (hx : ν-2 ≤ h) (hx4 : 4≤ν → 3≤h) :
    Near d G H a r w i L (H*h) (H*y) := by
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
    constructor <;> nlinarith only [a2,hH,hm',hL,show 0≤ν%2 by omega]
  · intro no
    have hq : 2≤G/H := (Int.le_ediv_iff_mul_le hpos).mpr (by omega)
    have pos := mul_le_mul_of_nonneg_left (p.mn hq hb hν) (by omega : 0 ≤ H)
    linarith only [pos]
  intro hg'
  have one : G/H=1 := by rw [hg',Int.ediv_self (by omega : H≠0)]
  have types : ν=1 ∨ ν=2 ∨ ν=3 ∨ 4≤ν := by omega
  rcases types with h1|h2|h3|h4
  · exact .inl ⟨by rw [h1,mul_one],by nlinarith only [p.n1 one hb hν,hH]⟩
  · have hp : 2≤ν-ν%2 := by omega
    exact .inr (.inl ⟨by rw [h2, mul_comm],by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx,h2],by nlinarith only [hH,p.n2 one hb (by omega)]⟩)
  · have hp : 2≤ν-ν%2 := by omega
    exact .inr (.inr (.inl ⟨by rw [h3, mul_comm],by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx,h3],by nlinarith only [hH,p.n3 one hb (by omega)]⟩))
  · have hp : 4≤ν-ν%2 := by omega
    exact .inr (.inr (.inr ⟨by nlinarith only [hL,hp,hH],
      by nlinarith only [hH,hx4 h4],by nlinarith only [hH,p.n4 one hb h4]⟩))

def Main (d : Spec) (H t L X Y : ℤ) : Prop :=
  (4*t=0*H ∧ 0≤L ∧ -H≤X ∧ d.main0*H≤Y) ∨
  (4*t=1*H ∧ 0≤X ∧ d.main1*H≤Y) ∨
  (4*t=2*H ∧ 0≤L ∧ d.main2*H≤Y) ∨
  (4*t=3*H ∧ d.main3*H≤Y) ∨
  (4*t=4*H ∧ 0≤L ∧ -H≤X ∧ d.main4*H≤Y) ∨
  (4*t=5*H ∧ 0≤X ∧ d.main5*H≤Y) ∨
  (4*t=6*H ∧ 0≤L ∧ d.main6*H≤Y ∧ d.skip=false) ∨
  (7*H≤4*t ∧ d.main7*H≤Y)

theorem mainCost {t : ℤ} (hH : 16 ≤ H)
    (hb : H*b = 4*t) (ht : 0≤t)
    (hL0 : b%2=0 → 0 ≤ L)
    (hh4 : 4 ∣ b → -1 ≤ h)
    (hh1 : 0 < b → b%4=1 → 0 ≤ h)
    (p : Info d (G/H) b 0 y z) (hg : G=H) :
    Main d H t L (H*h) (H*y) := by
  have hp : G/H=1 := by rw [hg,Int.ediv_self (by omega : H≠0)]
  have first : 0≤b := by by_contra! h'; nlinarith only [hH,h',hb,ht]
  have types : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ 7≤b := by omega
  rcases types with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hi
  · exact .inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,p.m0 hp rfl]⟩
  · exact .inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), by nlinarith only [hH,p.m1 hp rfl]⟩)
  · exact .inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,p.m2 hp rfl]⟩))
  · exact .inr (.inr (.inr (.inl ⟨by linarith only [hb], by nlinarith only [hH,p.m3 hp rfl]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,hh4 (by decide)], by nlinarith only [hH,p.m4 hp rfl]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], mul_nonneg (by omega) (hh1 (by decide) (by decide)), by nlinarith only [hH,p.m5 hp rfl]⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨by linarith only [hb], hL0 (by decide), by nlinarith only [hH,(p.m6 hp rfl).1],(p.m6 hp rfl).2⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by nlinarith only [hH,hi,hb],by nlinarith only [hH,p.m7 hp hi]⟩))))))

theorem farCost (hH : 16≤H) (hb : H*b=4*(K-r+w)) (p : Info d m b 0 y z) :
    d.low*H+d.penalty*min 0 (4*(K-r+w))≤H*y := by
  have := p.floor
  have h : min 0 (4*(K-r+w))=H*min 0 b := by
    rw [←hb]
    rcases le_total b 0 with l|l
    · rw [min_eq_right l,min_eq_right (mul_nonpos_of_nonneg_of_nonpos (by omega) l)]
    · rw [min_eq_left l,min_eq_left (mul_nonneg (by omega) l),mul_zero]
  rw [h]
  nlinarith only [this,hH]

def Weight.localPrice (t : Weight) (K r w G e c L X Y z v i b joint : ℤ) : ℤ :=
  t.A*K+t.B*r-t.C*w-t.D*G-t.F*e+t.E*c+t.L*L+t.X*X+(t.V+t.S)*Y+
    t.T*z-t.P*v+t.I*i-t.N*b+t.J*joint

structure Valid (t : Window) (d : Spec) (P : Weight) : Prop where
  zero : ∀ {K r w e v i a H c L X Y b z : ℤ}, Point6435 K r w e v i a H 0 c L X →
    t.bound H → 0≤b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤z → (t=.sp → z=0) →
    H%16=0 → w≤r+i → (w<0 → -w≤K) → (v=1 → e=0 ∧ 2≤r ∧ w≤0 ∧ (w<0 → 1-w≤K)) →
    Zero d H (K-r+w) z L X Y → 0≤P.localPrice K r w 0 e c L X Y z v i b 0
  far : ∀ {K r w G e v i a H c L X Y b z : ℤ}, Point6435 K r w e v i a H G c L X →
    t.bound H → 0≤b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤z → 16∣H → H≤G → w≤r →
    (2*G-i≤r ∨ 2*G+a≤w+r) →
    (4*(K-r+w)≤H ∨ (4*(K-r+w)=2*H ∧ 0≤L) ∨ 3*H≤4*(K-r+w)) →
    d.low*H+d.penalty*min 0 (4*(K-r+w))≤Y →
    0≤P.localPrice K r w G e c L X Y z v i b e
  near : ∀ {K r w G e v i a H c L X Y b z : ℤ}, Point6435 K r w e v i a H G c L X →
    t.bound H → 0≤b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤G ∧ 2*G≤3*c)) →
    K=r-w → 3*w≤2*r+3*i-4*v → (16∣H ∧ (v=1 → 2≤r ∧ e=1)) → 0≤L → -H≤X →
    Near d G H a r w i L X Y → 0≤P.localPrice K r w G e c L X Y z v i b e
  main : ∀ {K r w G e v i a H c L X Y b z : ℤ}, Point6435 K r w e v i a H G c L X →
    t.bound H → 0≤b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤G ∧ 4*H≤c ∧ G-H≤c)) →
    r<w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
    (2*H≤G → d.rest*H≤Y) →
    (G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤L) ∨ 11*H≤4*(K-r+w)) →
    (G=3*H → (4*(K-r+w)≤15*H ∧ (4*(K-r+w)≤14*H ∨ 4*(K-r+w)=15*H)) ∨ (4*(K-r+w)=16*H ∧ 0≤L ∧ -H≤X) ∨ 17*H≤4*(K-r+w)) →
    (G=H → Main d H (K-r+w) L X Y) →
    0≤P.localPrice K r w G e c L X Y z v i b e

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
