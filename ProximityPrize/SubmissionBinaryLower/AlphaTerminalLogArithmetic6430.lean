import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- site data common to all G. i = lowAllowance, b = orderOneCredit.
namespace AstraLog6430
structure Site (i b v K r e w : ℤ) : Prop where
  ii : 0 ≤ i
  bi : b ≤ i
  bn : 0 ≤ b
  vn : 0 ≤ v
  iv : i + v ≤ 1
  en : 0 ≤ e
  eu : e ≤ 1
  er : (r-e)%2 = 0
  rn : 0 ≤ r
  k : -i ≤ K
  so : 4*v-3*i+b ≤ 2*K-w

def gain (i b v K r e w G L : ℤ) : ℤ :=
  15*(K+r)-7*w-5*e-10*G+10*L-32*v+47*i-7*b
variable {i b v K r e w G L a : ℤ}

theorem zero (s : Site i b v K r e w)
    (upper : w ≤ r+i) (neg : w < 0 → -w ≤ K)
    (three : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w<0 → 1-w ≤ K))
    (log : -(K-r+w) ≤ L ∨ K-r+w ≤ L) :
    0 ≤ gain i b v K r e w 0 L := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  unfold gain
  by_cases hv : v=1
  · obtain ⟨_,_,_⟩ := three hv
    by_cases hw : w<0 <;> omega
  · by_cases hw : w<0 <;> omega

theorem far (s : Site i b v K r e w) (g8 : 8 ≤ G)
    (far : G ≤ r) (log : -G ≤ 4*L) :
    0 ≤ gain i b v K r e w G L := by
  unfold gain
  linarith only [s.ii,s.vn,s.iv,s.eu,s.k,s.so,g8,far,log]

theorem near (s : Site i b v K r e w) (three : v=1 → 2 ≤ r)
    (unit : K=r-w) (log : G-L ≤ r+i) :
    0 ≤ gain i b v K r e w G L := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  unfold gain
  by_cases hv : v=1 <;> omega

-- In the main case D=3*r-2*G.
-- badLog is a disjunction obtained from 2h | H, H | G and ord f odd.
-- At G=8h, K-r+w=h*(odd integer) and 3 does not divide G.
theorem mainCase (s : Site i b v K r e w) (g8 : 8 ≤ G)
    (an : 0 ≤ a) (three : v=1 → a=1)
    (we : w=2*G+a-r) (wu : w≤2*r+i-4*v) (pay : 5*w≤4*G+4*r-2*e+5*i+2)
    (badLog : 16*L < -G →
        (8*L = -G ∧ G%3 ≠ 0 ∧ (8*(K-r+w) ≤ 9*G ∨ 11*G ≤ 8*(K-r+w))) ∨
        (L = -2 ∧ (G=8 ∨ G=16 ∨ G=24) ∧ (K-r+w)%4 = 2)) :
    0 ≤ gain i b v K r e w G L := by
  let D := 3*r-2*G
  have dl : a-i+4*v ≤ D := by dsimp [D]; omega
  have au : 5*a ≤ 3*D-2*e+5*i+2 := by dsimp [D]; omega
  have pe : (D-e)%2=0 := by have := s.er; dsimp [D]; omega
  have h6 : 4*G+29*D+3*a-30*e-12*v+147*i+3*b+60*L ≤
      6*gain i b v K r e w G L := by
    unfold gain
    dsimp [D]
    linarith only [we,s.so]
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  by_cases hn : 16*L < -G
  · rcases badLog hn with ⟨lg,m3,low|high⟩ | ⟨lg,gs,km⟩
    · have dc : 5*G+36*a+48*v-36*i+12*b ≤ 20*D := by
        dsimp [D]; linarith only [low,we,so]
      by_cases hi : i=1
      · linarith only [h6,dc,dl,lg,an,hi,eu,bn,vn]
      · have d2 : 2 ≤ D := by omega
        linarith only [h6,dc,d2,lg,an,ii,eu,bn,vn]
    · have h24 : G+416*D-528*a-120*e-768*v+1128*i-168*b ≤
          24*gain i b v K r e w G L := by
        unfold gain
        dsimp [D]
        linarith only [lg,high,we]
      have dn : D ≠ 0 := by dsimp [D]; omega
      by_cases hv : v=1
      · have a1 := three hv
        linarith only [h24,dl,bi,ii,g8,a1,hv,eu]
      · have v0 : v=0 := by omega
        by_cases hi : i=1
        · linarith only [h24,dl,au,bi,hi,v0,g8,an,en]
        · have i0 : i=0 := by omega
          by_cases large : D≥3
          · linarith only [h24,au,bi,i0,v0,g8,en,large]
          · have small : (D=1 ∧ a=0) ∨ (D=2 ∧ a≤1) := by omega
            rcases small with ⟨de,ae⟩|⟨de,ae⟩ <;>
              linarith only [h24,de,ae,bi,i0,v0,g8,eu]
    · by_cases lowSite : i=1
      · linarith only [h6,lg,lowSite,dl,an,eu,bn,g8,vn]
      by_cases highSite : v=1
      · have a1 := three highSite
        linarith only [h6,lg,highSite,dl,a1,eu,bn,g8,ii]
      have i0 : i=0 := by omega
      have v0 : v=0 := by omega
      by_cases large : D≥5
      · linarith only [h6,lg,i0,v0,large,an,eu,bn,g8]
      have small : (G=8 ∧ D=2) ∨ (G=16 ∧ D=1) ∨ (G=24 ∧ D=0) ∨ D≥3 := by
        dsimp [D] at *
        omega
      rcases small with ⟨ge,de⟩|⟨ge,de⟩|⟨ge,de⟩|d3
      · have hr : r = 6 := by dsimp [D] at de; omega
        have ha : a = 0 ∨ a = 1 := by omega
        subst r
        subst G
        rcases ha with rfl | rfl
        · have hw : w = 10 := by omega
          subst w
          unfold gain
          omega
        · have hw : w = 11 := by omega
          subst w
          unfold gain
          omega
      · unfold gain; dsimp [D] at de; omega
      · unfold gain; dsimp [D] at de; omega
      · -- G=8 and D<5 imply D=2.
        have g16 : G≥16 := by dsimp [D] at *; omega
        linarith only [h6,lg,i0,v0,d3,an,eu,bn,g16]
  · by_cases hi : i=1
    · linarith only [h6,hn,hi,dl,an,eu,bn,g8,vn]
    by_cases hv : v=1
    · linarith only [h6,hn,hv,dl,an,eu,bn,g8,ii]
    have i0 : i=0 := by omega
    have v0 : v=0 := by omega
    have de : e ≤ D := by omega
    linarith only [h6,hn,i0,v0,de,an,eu,bn,g8]

-- Residual III at G=8. The fourth-power congruence is essential.
theorem fourthEight (s : Site i b v K r e w) (an : 0≤a) (three : v=1 → a=1)
    (we : w=16+a-r) (wu : w≤2*r+i-4*v) (pay : 5*w≤32+4*r-2*e+5*i+2)
    (km : (K-r+w)%4=0) :
    44*v-52*i ≤ 20*K+15*r-20*w-5*e := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  by_cases large : 11 ≤ r
  · linarith only [so,ii,bn,eu,pay,large,iv]
  have lo : 5 ≤ r := by omega
  have hi : r ≤ 10 := by omega
  have aHi : a ≤ 9 := by omega
  have i01 : i=0 ∨ i=1 := by omega
  have v01 : v=0 ∨ v=1 := by omega
  rcases i01 with rfl | rfl <;> rcases v01 with rfl | rfl <;>
  interval_cases r <;> interval_cases a <;>
    (have hw : w = 16 + _ - _ := we
     subst w
     omega)

theorem pow_two_mod_three (j : ℕ) : ((2 : ℤ)^j) % 3 ≠ 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Int.mul_emod]
    have small : (2 : ℤ)^j % 3 = 1 ∨ (2 : ℤ)^j % 3 = 2 := by omega
    rcases small with h | h <;> rw [h] <;> decide

/-- The only negative logarithmic orders which require the hard-case residues. -/
theorem bad_log_of_powers (j l : ℕ) (G h u d : ℤ)
    (j3 : 3 ≤ j) (hl : l + 3 ≤ j ∨ (j = 3 ∧ l = 1))
    (he : h = (2 : ℤ)^l) (hg : (2 : ℤ)^j ∣ G) (g8 : 8 ≤ G)
    (dl : -(u % 2) ≤ d) (bad : 16 * (h * d) < -G) :
    (8*(h*d) = -G ∧ G%3 ≠ 0 ∧ (8*(h*u) ≤ 9*G ∨ 11*G ≤ 8*(h*u))) ∨
      (h*d = -2 ∧ (G=8 ∨ G=16 ∨ G=24) ∧ (h*u)%4 = 2) := by
  have hp : 0 < h := by rw [he]; positivity
  have dn : d < 0 := by
    by_contra! d0
    have pp := mul_nonneg hp.le d0
    omega
  have de : d = -1 := by omega
  have odd : u % 2 = 1 := by omega
  rw [de, mul_neg_one] at bad ⊢
  rcases hl with hl | ⟨rfl, rfl⟩
  · obtain ⟨q, hq⟩ := hg
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    have size : (2 : ℤ)^(l+3+k) = 8*h*((2 : ℤ)^k) := by
      rw [he, pow_add, pow_add]
      norm_num
      <;> ring
    rw [size] at hq
    have qeq : (2 : ℤ)^k * q = 1 := by
      have eq : G = (8*h)*((2 : ℤ)^k*q) := by rw [hq]; ring
      have lo : 1 ≤ (2 : ℤ)^k*q := by
        by_contra! hn
        rw [eq] at g8
        have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*h by positivity) (show (2 : ℤ)^k*q ≤ 0 by omega)
        omega
      have hi : (2 : ℤ)^k*q < 2 := by
        by_contra! hn
        have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ 8*h by positivity)
        omega
      omega
    have gEq : G=8*h := by calc
      G = (8*h)*((2 : ℤ)^k*q) := by rw [hq]; ring
      _ = 8*h := by rw [qeq, mul_one]
    have gmod : G % 3 ≠ 0 := by
      rw [gEq, he, show (8 : ℤ)=2^3 by decide, ← pow_add]
      exact pow_two_mod_three _
    refine Or.inl ⟨by omega, gmod, ?_⟩
    rw [gEq]
    have hu : u ≤ 9 ∨ 11 ≤ u := by omega
    rcases hu with hu | hu
    · left
      nlinarith only [mul_le_mul_of_nonneg_left hu hp.le]
    · right
      nlinarith only [mul_le_mul_of_nonneg_left hu hp.le]
  · norm_num at he hg
    subst h
    exact Or.inr (by omega)

/-- Round the near-place error order down to an even integer before scaling. -/
theorem near_log_bound {h t C G a w r i d1 L : ℤ}
    (hp : 0 < h) (gdiv : 2*h ∣ G) (hc : 2*C ≤ r+i)
    (cn : 0 ≤ C) (d1n : 0 ≤ d1) (an : 0 ≤ a) (hw : w-G+h ≤ i)
    (log : h*(t-t%2) ≤ L)
    (order : min (a+2*G-w-r) (G+d1-C) ≤ h*t) :
    G-L ≤ r+i := by
  have loss := mul_le_mul_of_nonneg_left (show t%2 ≤ 1 by omega) hp.le
  rw [mul_sub] at log
  rw [mul_one] at loss
  have ht : h*t-h ≤ L := by linarith only [log, loss]
  rcases min_cases (a+2*G-w-r) (G+d1-C) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at order
    linarith only [order, ht, hw, an]
  · rw [hmin] at order
    by_cases ch : h ≤ C
    · linarith only [order, ht, hc, d1n, ch]
    · obtain ⟨k, ke⟩ := gdiv
      have te : 2*k ≤ t := by
        by_contra! lt
        have hh := mul_le_mul_of_nonneg_left (show t ≤ 2*k-1 by omega) hp.le
        rw [mul_sub, mul_one] at hh
        have ee : h*(2*k) = G := by rw [ke]; ring
        omega
      have te' : 2*k ≤ t-t%2 := by omega
      have hh := mul_le_mul_of_nonneg_left te' hp.le
      rw [mul_sub] at hh
      have ee : h*(2*k)=G := by rw [ke]; ring
      linarith only [hh, log, ee, hc, cn]


theorem scale_dvd (j l : ℕ) (hl : l+3 ≤ j ∨ (j=3 ∧ l=1)) :
    4*(2:ℤ)^l ∣ (2:ℤ)^j := by
  have h : l+2 ≤ j := by omega
  rw [← show (2:ℤ)^2=4 by decide, ← pow_add, add_comm 2 l]
  exact pow_dvd_pow _ h

theorem away_log_bound {h z u y d : ℤ} (hp : 0 < h) (zd : 2*h ∣ z)
    (ordEq : h*u=z+y) (log : -(u%2) ≤ d) :
    -y ≤ h*d ∨ y ≤ h*d := by
  obtain ⟨k, ke⟩ := zd
  have dy : y = h*(u-2*k) := by rw [mul_sub, ← mul_assoc, show h*2=2*h by ring, ← ke]; omega
  have hn : -h ≤ h*d := by
    have d1 : -1 ≤ d := by omega
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left d1 hp.le
  by_cases even : u%2=0
  · have d0 : 0 ≤ d := by omega
    have hh := mul_nonneg hp.le d0
    omega
  · by_cases low : u-2*k ≤ -1
    · right
      have hh := mul_le_mul_of_nonneg_left low hp.le
      rw [mul_neg_one, ← dy] at hh
      omega
    · left
      have high : 1 ≤ u-2*k := by omega
      have hh := mul_le_mul_of_nonneg_left high hp.le
      rw [mul_one, ← dy] at hh
      omega

end AstraLog6430
