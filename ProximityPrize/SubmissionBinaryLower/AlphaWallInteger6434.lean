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
    54*v - 53*i ≤ 16*K + 29*r - 2*w - 18*e + 4*L := by
  rcases q with ⟨hH, ha, hi, hv, he, hr, hp, hK, hshift, hv1, hm, _⟩
  have re : e≤ r := by omega
  have kw : -i≤ K+w := by by_cases h : w<0 <;> omega
  rcases cost with low|low
  · by_cases hvv : v=1
    · obtain ⟨r2,wn,_⟩ := vh hvv
      linarith only [low,r2,wn,he.2,hvv,hi.1]
    have vv : v=0 := by omega
    linarith only [low,wi,re,vv,hi.1,he.1]
  · by_cases hvv : v=1
    · obtain ⟨r2,wn,kp⟩ := vh hvv
      have hh := (hv1 hvv).1
      by_cases vv : w=0
      · linarith only [r2,vv,hvv,low,hh,hi.1,he.2]
      have wz : w≤ -1 := by omega
      have big := kp (by omega)
      linarith only [r2,wz,hvv,low,big,hi.1,he.2]
    have vv : v=0 := by omega
    by_cases ii : i=1
    · have h := ei ii
      linarith only [kw,hK,low,vv,h,hr,ii]
    have iz : i=0 := by omega
    by_cases rr : r=1
    · have pos : 1≤ K+w+K := by clear * - hm rr hK kw iz; omega
      linarith only [kw,hK,low,vv,rr,he.2,iz,pos]
    have re2 : 2*e≤ r := by omega
    linarith only [kw,hK,low,vv,iz,he.1,re2]
theorem WallPoint6434.near (q : WallPoint6434 K r w e v i a H G)
    (hd : 16∣H) (so : 4*v-3*i ≤ 2*K-w) (sv : v=1 → e=1)
    (pos : H ≤ G)
    (hc : 0 ≤ c) (hc2 : 2 * H ≤ G → 2 * G ≤ 3 * c)
    (casesG : G = H ∨ 2 * H ≤ G)
    (kr : K = r-w) (hvr : v = 1 → 2 ≤ r)
    (l0 : 0 ≤ L) (l1 : G = H → 2 * H ≤ L)
    (l2 : 4*(2*G-w-r) ≤ L+H ∨ 4*G-2*(r+i) ≤ L+H)
    (l3 : G = H → 4*(2*G-w-r) ≤ 3*H ∨ 4*G-2*(r+i) ≤ 3*H ∨ 6*H ≤ L) :
    54*v - 53*i ≤ 16*K + 29*r - 2*w - 24*G - 18*e + 15*c + 4*L := by
  rcases q with ⟨hH, ha, hi, hv, he, hr, hp, hK, hshift, hv1, hm, _⟩
  have rw : 3*w≤2*r+3*i-4*v := by linarith only [kr,so]
  have re : e+2*v≤ r := by
    clear * - hp hr he hv hi sv hvr
    by_cases x : v=1
    · have := sv x; have := hvr x; omega
    omega
  rcases casesG with h|h
  · have hh := l1 h
    rcases l3 h with h3|h3|h3
    · linarith only [hh,h3,kr,h,rw,hc,re,hH,hv.1,hi.1,he.2]
    · have ev : v≤ e := by by_cases vv:v=1 <;> omega
      have eo : H+2*e≤2*r+4*i := by
        obtain ⟨n,hn⟩ := hd
        clear * - hn hp h3 h he hi
        omega
      obtain ⟨n,hn⟩ := hd
      clear * - hn hp h3 h he hi hv ev eo kr rw hc hh hH
      have split : H=16 ∨ 32≤ H := by omega
      rcases split with hs|hs
      · by_cases rr : 10≤ r
        · linarith only [hs,h,hh,rr,kr,rw,hc,hi.1,hv.1,hv.2,he.2]
        have ra : 7≤ r := by omega
        have : r=7 ∨ r=8 ∨ r=9 := by omega
        rcases this with z|z|z <;> by_cases vv : v=1 <;> by_cases i1 : i=1 <;> omega
      by_cases vv : v=1
      · linarith only [vv,eo,ev,hs,h,hh,kr,rw,hc,hi.1,hv.2,he.2]
      have vv0 : v=0 := by omega
      linarith only [vv0,hs,h,hh,kr,rw,hc,h3,hi.1,he.2,eo]
    · linarith only [h3,kr,h,rw,hc,re,hv.1,hi.1,he.1]
  · have h2 := hc2 h
    rcases l2 with h3|h3
    · linarith only [h3,kr,rw,h2,h,hH,re,hv.1,hv.2,hi.1,he.1,he.2]
    · linarith only [h3,kr,rw,h2,h,hH,re,hv.1,hv.2,hi.1,he.1,he.2]
theorem WallPoint6434.main (q : WallPoint6434 K r w e v i a H G)
    (so : 4*v-3*i ≤ 2*K-w)
    (size : H = 16 ∨ H = 32 ∨ 64 ≤ H) (hd : 16∣H)
    (hc : 0 ≤ c) (hc2 : 2 * H ≤ G → 2 * G ≤ 3 * c ∧ 15 * G + 12 * H ≤ 30 * c)
    (casesG : G = H ∨ 2 * H ≤ G)
    (hwr : r < w) (we : w = 2*G + a-r)
    (w1 : w ≤ 2*r+i-4*v) (w2 : w-3*i ≤ 2*K)
    (w5 : 5*w ≤ 4*G+4*r-2*e+5*i+2) (ei : i = 1 → e = 1)
    (l0 : -H ≤ L)
    (g1 : G = H → 4*(K-r+w) ≤ G ∨ (K-r+w = G ∧ 0 ≤ L) ∨
      4*(K-r+w) = 5*G ∨ 2*G ≤ K-r+w) :
    54*v - 53*i ≤ 16*K + 29*r - 2*w - 24*G - 18*e + 15*c + 4*L := by
  rcases q with ⟨hH, ha, hi, hv, he, hr, hp, hK, hshift, hv1, hm, _⟩
  rcases casesG with h|h
  · rcases g1 h with p|p|p|p
    · linarith only [h,p,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1]
    · linarith only [h,p.1,p.2,so,hc,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1]
    · have low : 7*H+6*a+8*v-6*i ≤ 10*r := by
        linarith only [h,p,we,so]
      have cut : 54*v - 53*i ≤ 63*r - 44*H - 18*a - 18*e := by
        have va : v≤ a := by
          by_cases h1 : v=1
          · have := (hv1 h1).2.1; omega
          omega
        clear * - low va hp hi hv he ha size hd
        by_cases av : a≥1
        · rcases size with hh|hh|hh
          · by_cases hvv : v=1
            · omega
            · have vv : v=0 := by omega
              linarith only [low,he.2,hi.1,av,hh,vv]
          · linarith only [low,va,he.2,hv.1,hi.1,av,hh]
          · linarith only [low,va,he.2,hv.1,hi.1,av,hh]
        have := show a=0 by omega
        by_cases big : 180≤ H
        · linarith only [low,va,he.2,hv.1,hi.1,ha,big]
        obtain ⟨d,hd⟩ := hd
        have dlo : 1 ≤ d := by omega
        have dhi : d ≤ 11 := by omega
        have : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 := by omega
        rcases this with z|z|z|z|z|z|z|z|z|z|z <;> by_cases ee : e=1 <;> by_cases i1 : i=1 <;> omega
      linarith only [cut,h,p,we,hc,l0]
    · linarith only [h,p,hc,l0,he.2,hH,we,hv.2,hi.1,hv.1,he.1,ha,w1,w5]
  · obtain ⟨hs,ht⟩ := hc2 h
    linarith only [h,hs,so,we,w1,hH,ha,l0,he.2,hv.2,hi.1,hv.1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
