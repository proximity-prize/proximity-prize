import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option maxHeartbeats 4200000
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
 ·obtain ⟨hw,hie⟩ := h0 hz.symm
  by_cases h1 : e = 1 <;> omega
 ·by_cases hw : w ≤ r
  ·by_cases h1 : e = 1 <;> by_cases h2 : i = 1 <;> omega
  ·rcases hmain (by omega) (by omega) with ⟨hw1,hw2⟩|bad
   ·by_cases h1 : e = 1 <;> by_cases h2 : i = 1 <;> omega
   ·omega
/-- Fix the common power of two before summing the local inequalities.
The two prices account separately for levels 4 and 5, and for levels ≥ 6. -/
def wallPrice53 (H K r w G e c L i v : ℤ) : Prop :=
 if H ≤ 32 then 98*v-68*i ≤ 24*K+45*r-4*w-36*G-27*e+22*c+6*L
 else 947*v-1030*i ≤ 288*K+501*r-25*w-432*G-310*e+261*c+72*L
theorem WallPoint6434.zero (q : WallPoint6434 K r w e v i a H 0)
  (wi : w ≤ r + i) (ei : i = 1 → e = 0)
  (neg : w < 0 → -w ≤ K)
  (vh : v = 1 → 2 ≤ r ∧ w ≤ 0 ∧ (w < 0 → 1-w ≤ K))
  (cost : -4*(K-r+w) ≤ L ∨ 4*(K-r+w) ≤ L) :
  0 ≤ c → wallPrice53 H K r w 0 e c L i v := by
 intro hc
 rcases q with ⟨hH, ha, hi, hv, he, hr, hp, hK, hshift, hv1, hm, _⟩
 have re : e≤r := by omega
 have kw : -i≤K+w := by by_cases h : w<0 <;> omega
 unfold wallPrice53
 split <;> rcases cost with low|low
 all_goals by_cases hvv : v=1
 all_goals try
  obtain ⟨r2,wn,kp⟩ := vh hvv
  have hh := (hv1 hvv).1
  have re2 : 2+e≤r := by omega
  by_cases z : w=0
  ·linarith only [r2,wn,z,hh,re2,hvv,low,hi.1,he.1,he.2,hc]
  have wz : w≤-1 := by omega
  have big := kp (by omega)
  linarith only [r2,wz,re2,big,hvv,low,hi.1,he.1,he.2,hc]
 all_goals
  have vz : v=0 := by omega
  first
  | linarith only [low,wi,re,vz,hi.1,he.1,hc]
  |by_cases ii : i=1
   ·have := ei ii
    linarith only [kw,hK,low,vz,this,hr,ii,hc]
   have iz : i=0 := by omega
   by_cases rr : r=1
   ·have pos : 1≤K+w+K := by clear * - hm rr hK kw iz; omega
    linarith only [kw,hK,low,vz,rr,he.2,iz,pos,hc]
   have re2 : 2*e≤r := by omega
   linarith only [kw,hK,low,vz,iz,he.1,re2,hc]
theorem WallPoint6434.far53 (q : WallPoint6434 K r w e v i a H G)
  (so : 4*v-3*i ≤ 2*K-w) (hg : H ≤ G) (hr : G ≤ r) (hc : 0≤c)
  (hl : -H≤L) (hh : 2*G≤w+r ∨ 2*G-i≤r) :
  wallPrice53 H K r w G e c L i v := by
 have hu : v≤1 := by linarith only [q.hv.2,q.hi.1]
 unfold wallPrice53
 split <;> rcases hh with h|h <;>
  linarith only [so,hg,hr,hc,hl,h,q.hH,q.hi.1,q.hv.1,hu,q.he.2,q.hK]
theorem WallPoint6434.near (q : WallPoint6434 K r w e v i a H G)
  (hd : 16∣H) (so : 4*v-3*i ≤ 2*K-w) (sv : v=1 → e=1)
  (pos : H ≤ G)
  (hc : 0 ≤ c) (hc2 : 2 * H ≤ G → 2 * G ≤ 3 * c ∧ 15 * G + 12 * H ≤ 30 * c)
  (casesG : G = H ∨ 2 * H ≤ G)
  (kr : K = r-w) (hvr : v = 1 → 2 ≤ r)
  (l0 : 0 ≤ L) (l1 : G = H → 2 * H ≤ L)
  (l2 : 4*(2*G-w-r) ≤ L+H ∨ 4*G-2*(r+i) ≤ L+H)
  (l3 : G = H → 4*(2*G-w-r) ≤ 3*H ∨ 4*G-2*(r+i) ≤ 3*H ∨ 6*H ≤ L)
  (hb : 32<H → 64∣H) (ei:i=1→e=1) :
  wallPrice53 H K r w G e c L i v := by
 rcases q with ⟨hH, ha, hi, hv, he, hr, hp, hK, hshift, hv1, hm, _⟩
 have rw : 3*w≤2*r+3*i-4*v := by linarith only [kr,so]
 have re : e+2*v≤ r := by
  clear * - hp hr he hv hi sv hvr
  by_cases x : v=1
  ·have := sv x; have := hvr x; omega
  omega
 have low : 32<H → 64≤H := by intro h; have := hb h; omega
 have ev : v≤e := by by_cases hh:v=1 <;> omega
 have iva : i+v≤e := by by_cases hh:i=1 <;> omega
 unfold wallPrice53
 rcases casesG with h|h
 ·have hh := l1 h
  rcases l3 h with h3|h3|h3
  ·split
   ·linarith only [hh,h3,kr,h,rw,hc,re,hH,hv.1,hi.1,he.2,hv.2,iva]
   ·have hh64 := low (by omega)
    linarith only [hh,h3,kr,h,rw,hc,re,hh64,hv.1,hi.1,he.2,hv.2,iva]
  ·have eo : H+2*e≤2*r+4*i := by
    obtain ⟨n,hn⟩ := hd
    clear * - hn hp h3 h he hi
    omega
   split
   ·rename_i up
    have opts : H = 16 ∨ H = 32 := by omega
    clear * - opts h hh kr rw hc hi hv he iva hp eo h3
    rcases opts with z|z <;> by_cases vv:v=1 <;> by_cases ii:i=1 <;> by_cases ee:e=1 <;> first | omega | by_cases ra : r=7 <;> by_cases rb : r=9 <;> omega
   ·rename_i up
    have dv := hb (by omega)
    have hh64 := low (by omega)
    clear * - dv hh64 h hh kr rw hc hi hv he iva hp eo h3
    by_cases vv:v=1 <;> by_cases ii:i=1 <;> by_cases ee:e=1 <;> first | omega | by_cases heq : H=64 <;> by_cases ra : r=31 <;> by_cases rb : r=33 <;> omega
  ·split <;> linarith only [h3,kr,h,rw,hc,re,hv.1,hi.1,he.1,ev]
 ·obtain ⟨h2,h4⟩ := hc2 h
  rcases l2 with h3|h3
  ·split
   ·linarith only [h3,kr,rw,h2,h4,h,hH,re,hv.1,hv.2,hi.1,he.1,he.2,iva,l0]
   ·have hh64 := low (by omega)
    linarith only [h3,kr,rw,h2,h4,h,hh64,re,hv.1,hv.2,hi.1,he.1,he.2,iva,l0]
  ·split
   ·linarith only [h3,kr,rw,h2,h4,h,hH,re,hv.1,hv.2,hi.1,he.1,he.2,iva,l0]
   ·have hh64 := low (by omega)
    linarith only [h3,kr,rw,h2,h4,h,hh64,re,hv.1,hv.2,hi.1,he.1,he.2,iva,l0]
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
  wallPrice53 H K r w G e c L i v := by
 rcases q with ⟨hH, ha, hi, hv, he, hr, hp, hK, hshift, hv1, hm, _⟩
 have va : v≤a := by by_cases vv:v=1 <;> omega
 have hu : v≤1 := by omega
 have hh : 32<H → 64≤H := by omega
 unfold wallPrice53
 rcases casesG with h|h
 ·rcases g1 h with p|p|p|p
  ·split <;> linarith only [h,p,so,hc,l0,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,va,hu]
  ·split <;> linarith only [h,p.1,p.2,so,hc,he.1,he.2,ha,hH,we,hv.1,hv.2,hi.1,w1,w5,va,hu]
  ·have low : 7*H+6*a+8*v-6*i ≤ 10*r := by linarith only [h,p,we,so]
   split
   ·rename_i up
    have opt : H=16 ∨ H=32 := by omega
    have cut : 98*v-68*i ≤ 97*r-68*H-28*a-27*e := by
     clear * - opt low va hp hi hv he ha
     rcases opt with ho|ho <;> by_cases vv:v=1 <;> by_cases ii:i=1 <;> by_cases ee:e=1 <;> first | omega | by_cases ax:a≤3
     all_goals first | omega | interval_cases a <;> omega
    linarith only [cut,h,p,we,hc,l0]
   ·have hh64 := hh (by omega)
    have cut : 947*v-1030*i ≤ 1102*r-770*H-313*a-310*e := by
     clear * - low va hp hi hv he ha hd hh64
     by_cases av : a≥1
     ·linarith only [low,va,he.2,hv.1,hi.1,av,hh64]
     have z : a=0 := by omega
     have zv : v=0 := by omega
     by_cases ep : e=0
     ·linarith only [low,z,zv,hi.1,ep,hh64]
     by_cases ii : i=1
     ·linarith only [low,ii,he.2,z,zv,hh64]
     have gap : 7*H+2 ≤ 10*r := by omega
     linarith only [gap,he.2,z,zv,hh64,hi.1]
    linarith only [cut,h,p,we,hc,l0]
  ·split <;> linarith only [h,p,hc,l0,he.2,hH,we,hv.2,hi.1,hv.1,he.1,ha,w1,w5,va,hu]
 ·obtain ⟨hs,ht⟩ := hc2 h
  split
  ·linarith only [h,hs,ht,so,we,w1,hH,ha,l0,he.2,hv.2,hi.1,hv.1,w5,va,hu]
  ·have hh64 := hh (by omega)
   linarith only [h,hs,ht,so,we,w1,hh64,ha,l0,he.2,hv.2,hi.1,hv.1,w5,va,hu]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
