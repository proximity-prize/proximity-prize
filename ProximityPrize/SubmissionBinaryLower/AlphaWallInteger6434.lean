import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

structure WallPoint6434 (K r w e v i a H G : ℤ) : Prop where
  hH : 16 ≤ H
  ha : 0 ≤ a
  hi : 0 ≤ i ∧ i ≤ 1
  hv : 0 ≤ v ∧ v + i ≤ 1
  he : 0 ≤ e ∧ e ≤ 1
  hr : 0 ≤ r
  hp : (r - e) % 2 = 0
  hK : -i ≤ K
  hshift : 2 * w - r - 6 * i ≤ 4 * K
  hv1 : v = 1 → w + 4 ≤ 2 * K ∧ a = 1 ∧ 1 ≤ r
  hm : 4 ∣ K - r + w
  hG : 0 = G ∨ H ≤ G

variable {K r w e v i a H G L c : ℤ}

theorem WallPoint6434.first (q : WallPoint6434 K r w e v i a H G)
    (h0 : G = 0 → w ≤ r + i ∧ (i = 1 → e = 0))
    (hmain : 0 < G → r < w → (w ≤ 2*r+i-4*v ∧ w-3*i ≤ 2*K) ∨
        (i = 1 ∧ w = r+1 ∧ K = -1 ∧ r ≤ 1)) :
    0 ≤ K + r - 2 * e - w + 2 * v + 2 * i := by
  rcases q with ⟨hH, ha, hi, hv, he, hr, hp, hK, hshift, hv1, hm, hG⟩
  rcases hG with hz|hn
  · obtain ⟨hw,hie⟩ := h0 hz.symm
    by_cases h1 : e = 1 <;> omega
  · by_cases hw : w ≤ r
    · by_cases h1 : e = 1 <;> by_cases h2 : i = 1 <;> omega
    · rcases hmain (by omega) (by omega) with ⟨hw1,hw2⟩|bad
      · by_cases h1 : e = 1 <;> by_cases h2 : i = 1 <;> omega
      · omega

theorem WallPoint6434.zero (q : WallPoint6434 K r w e v i a H 0)
    (wi : w ≤ r + i) (ei : i = 1 → e = 0)
    (neg : w < 0 → -w ≤ K)
    (vh : v = 1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
    (cost : -4*(K-r+w) ≤ L ∨ 4*(K-r+w) ≤ L) :
    18*v - 10*i ≤ 4*K + 12*r - 3*w - 7*e + L := by
  rcases q with ⟨hH, ha, hi, hv, he, hr, hp, hK, hshift, hv1, hm, _⟩
  rcases cost with h|h <;> by_cases h1 : v = 1 <;> by_cases h2 : w < 0 <;>
    by_cases h3 : e = 1 <;> omega

theorem WallPoint6434.near (q : WallPoint6434 K r w e v i a H G)
    (pos : H ≤ G)
    (hc : 0 ≤ c) (hc2 : 2 * H ≤ G → 2 * G ≤ 3 * c)
    (casesG : G = H ∨ 2 * H ≤ G)
    (kr : K = r-w) (hvr : v = 1 → 2 ≤ r)
    (l0 : 0 ≤ L) (l1 : G = H → 2 * H ≤ L)
    (l2 : 4*(2*G-w-r) ≤ L+H ∨ 4*G-2*(r+i) ≤ L+H)
    (l3 : G = H → 4*(2*G-w-r) ≤ 3*H ∨ 4*G-2*(r+i) ≤ 3*H ∨ 6*H ≤ L) :
    18*v - 10*i ≤ 4*K + 12*r - 3*w - 6*G - 7*e + 4*c + L := by
  rcases q with ⟨hH, ha, hi, hv, he, hr, hp, hK, hshift, hv1, hm, _⟩
  rcases casesG with h|h
  · have hh := l1 h
    rcases l3 h with h3|h3|h3 <;> by_cases hvv : v = 1 <;> omega
  · have h2 := hc2 h
    rcases l2 with h3|h3 <;> by_cases hvv : v = 1 <;> omega

theorem WallPoint6434.main (q : WallPoint6434 K r w e v i a H G)
    (size : H = 16 ∨ H = 32 ∨ 64 ≤ H)
    (hc : 0 ≤ c) (hc2 : 2 * H ≤ G → 2 * G ≤ 3 * c ∧ 15 * G + 12 * H ≤ 30 * c)
    (casesG : G = H ∨ 2 * H ≤ G)
    (hwr : r < w) (we : w = 2*G + a-r)
    (w1 : w ≤ 2*r+i-4*v) (w2 : w-3*i ≤ 2*K)
    (w5 : 5*w ≤ 4*G+4*r-2*e+5*i+2) (ei : i = 1 → e = 1)
    (l0 : -H ≤ L)
    (g1 : G = H → 4*(K-r+w) ≤ G ∨ (K-r+w = G ∧ 0 ≤ L) ∨
      4*(K-r+w) = 5*G ∨ 2*G ≤ K-r+w) :
    18*v - 10*i ≤ 4*K + 12*r - 3*w - 6*G - 7*e + 4*c + L := by
  rcases q with ⟨hH, ha, hi, hv, he, hr, hp, hK, hshift, hv1, hm, _⟩
  rcases casesG with h|h
  · rcases g1 h with h3|h3|h3|h3 <;> by_cases hvv : v = 1 <;>
      by_cases h2 : i = 1 <;> first | omega | (rcases size with h4|h4|h4 <;> first | omega | grind only)
  · obtain ⟨hs,ht⟩ := hc2 h
    by_cases hvv : v = 1 <;> by_cases h2 : i = 1 <;> omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
