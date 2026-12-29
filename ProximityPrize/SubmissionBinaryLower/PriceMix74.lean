import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ube
open ubf ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucl (uhd)
namespace ubf
theorem ulE {G H c:ℤ} (hd:H∣G) (hc:c=G-H*((G/H)%2)) (hg:H≤G) (hh:16≤H) :
 (G=0∧c=0)∨(G=H∧c=0)∨(G=2*H∧c=2*H)∨(G=3*H∧c=2*H)∨(G=4*H∧c=4*H)∨(5*H≤G∧(c=G∨c=G-H)):=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have mp:1≤m:=le_of_mul_le_mul_left (by simpa using hg: H*1≤H*m) (by omega:H>0)
 by_cases ml:m≤4
 ·interval_cases m <;> norm_num at hc ⊢ <;> omega
 have ge:=mul_le_mul_of_nonneg_left (by omega:5≤m) (by omega:0≤H)
 have h:m%2=0∨m%2=1:=by omega
 rcases h with hi|hi <;> rw[hi] at hc <;> simp only[mul_zero,mul_one] at hc <;> omega
theorem sep85 (x n:ℤ):(-n)+x≤0∨n+1+(-1)*x≤0:=by omega
theorem ubK (x:ℤ):x≤0∨1+(-1)*x≤0:=by omega
theorem hrA {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):4*v+(-3)*i+b+(-2)*k+w≤0:=by
 have h_0:=h.so;clear * - h_0;omega
theorem hrB {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+i+v≤0:=by
 have h_0:=h.q.hv.2;clear * - h_0;omega
theorem hrC {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*i≤0:=by
 have h_0:=h.q.hi;clear * - h_0;omega
theorem hrD {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*T+2*u≤0:=by
 have ht:=h.pay.pole
 clear * - ht;omega
theorem hrE {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):v+(-1)*a≤0:=by
 have h_0:=h.q.hv.1;have h_1:=h.q.hv.2;have h_2:=h.q.hi;have h_3:=h.q.hv1;have h_4:=h.q.ha;have h_5:=h.q.hr;clear * - h_0 h_1 h_2 h_3 h_4 h_5;omega
theorem hrF {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*v≤0:=by
 have h_0:=h.q.hv.1;clear * - h_0;omega
theorem hrG {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):b+(-1)*i≤0:=by
 have h_0:=h.bi;clear * - h_0;omega
theorem hrH {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*T≤0:=by
 have ht:=h.pay.pole
 clear * - ht;omega
theorem hrI {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+e≤0:=by
 have h_0:=h.q.he.2;clear * - h_0;omega
theorem hrJ {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+u+v≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - uv;omega
theorem hrK {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*b≤0:=by
 have h_0:=h.b0;clear * - h_0;omega
theorem hrL {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*H+(-1)*L≤0:=by
 have h_0:=h.q.hL;clear * - h_0;omega
theorem hrM {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*u≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - un;omega
theorem hrN {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):3*u+(-1)*a≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have h_1:=h.q.hv.1;clear * - av h_1;omega
theorem hrO {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*z≤0:=by
 have h_0:=h.cz;clear * - h_0;omega
theorem hrP {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*p≤0:=by
 have h_0:=h.pay.pos;clear * - h_0;omega
theorem hrQ {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-2)*H+(-1)*xT≤0:=by
 have h_0:=h.q.hX;clear * - h_0;omega
theorem hrR {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*e≤0:=by
 have h_0:=h.q.he.1;clear * - h_0;omega
theorem hrS {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*k+(-1)*i≤0:=by
 have h_0:=h.q.hK;clear * - h_0;omega
theorem hrT {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):e+(-1)*r≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - re;omega
theorem hrU {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*c≤0:=by
 have h_0:=h.q.hc;clear * - h_0;omega
theorem hrV {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):2*u+(-1)*r+(-1)*i≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - ur;omega
theorem hrW {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):u+(-1)*k+(-1)*i≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - um uk;omega
theorem hrX {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):v+(-1)*r≤0:=by
 have h_0:=h.q.hv.1;have h_1:=h.q.hv.2;have h_2:=h.q.hi;have h_3:=h.q.hv1;have h_4:=h.q.ha;have h_5:=h.q.hr;clear * - h_0 h_1 h_2 h_3 h_4 h_5;omega
theorem hrY {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*a≤0:=by
 have h_0:=h.q.ha;clear * - h_0;omega
theorem hrZ {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+u≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - um uk;omega
theorem hra {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):2*w+(-1)*r+(-6)*i+(-4)*k≤0:=by
 have h_0:=h.q.hs;clear * - h_0;omega
theorem hrb {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+a+(-2)*r+(-1)*i≤0:=by
 have h_0:=h.limit;clear * - h_0;omega
theorem hrc {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*r≤0:=by
 have h_0:=h.q.hr;clear * - h_0;omega
theorem hrd {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧(1+(-1)*a≤0∧4+w+(-2)*k≤0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hre {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨(((-1)+a≤0∧1+(-1)*a≤0)∧(4+w+(-2)*k≤0∧1+(-1)*r≤0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrf {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(T≤0∨v≤0):=by
 have ht:=h.pay.pole
 clear * - ht;omega
theorem hrg {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧(4+w+(-2)*k≤0∧1+(-1)*r≤0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrh {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧4+w+(-2)*k≤0))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hri {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧1+(-1)*r≤0))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrj {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧1+(-1)*a≤0))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrk {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧(1+(-1)*a≤0∧1+(-1)*r≤0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrl {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨(-1)+a≤0)):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
-- === BEGIN AG_BIN5 PRICERATE_V3 HELPERS ===
abbrev _prB := @Int.add_one_le_of_lt
theorem _prEa2 (a : ℤ) : a - a % 2 = 2 * (a / 2) := by omega

theorem _prUbJ16 {H : ℤ} (h : ubJ 16 H) : H = 16 := h
theorem _prUbJ32 {H : ℤ} (h : ubJ 32 H) : H = 32 := h
theorem _prUbJ64 {H : ℤ} (h : ubJ 64 H) : H = 64 := h
theorem _prUbJ128 {H : ℤ} (h : ubJ 128 H) : H = 128 := h
theorem _prUbJ256 {H : ℤ} (h : ubJ 256 H) : H = 256 := h
theorem _prUbJ512 {H : ℤ} (h : ubJ 512 H) : H = 512 := h
theorem _prUbJ1024 {H : ℤ} (h : ubJ 1024 H) : H = 1024 := h
theorem _prLe0 {x : ℤ} (h : x < 0 → False) : 0 ≤ x := by by_contra hn; exact h (by omega)

theorem _prC0 {c : ℤ} (h : c = 0) : (-1) * c ≤ 0 := by omega
theorem _prC0Z : (-1) * (0 : ℤ) + 2 * (0 : ℤ) ≤ 0 := by decide
theorem _prC0k {c : ℤ} (h : c = 0) (a b : ℤ) :
    c + (-1) * (0 : ℤ) + a * (0 : ℤ) + b * (0 : ℤ) ≤ 0 := by omega

theorem _prCut0 (x : ℤ) : 1 + x ≤ 0 ∨ (-1) * x ≤ 0 := by omega
theorem _prCut1 {a b : ℤ} (h : a + b = 1) (x : ℤ) : a + x ≤ 0 ∨ b + (-1) * x ≤ 0 := by omega

theorem _prFl1 {a G w r i M : ℤ}
    (h0 : 4 * (a + 2 * G - w - r) ≤ M ∨ 4 * G - 2 * (r + i) ≤ M) :
    4 * a + 8 * G + (-4) * w + (-4) * r + (-1) * M ≤ 0 ∨
    4 * G + (-2) * r + (-2) * i + (-1) * M ≤ 0 := by omega

theorem _prFl2 {a G w r i u0 u1 : ℤ}
    (h0 : 4 * (a + 2 * G - w - r) ≤ u0 ∨ 4 * G - 2 * (r + i) ≤ u0)
    (h1 : 4 * (a + 2 * G - w - r) ≤ u1 ∨ 4 * G - 2 * (r + i) ≤ u1) :
    4 * a + 8 * G + (-4) * w + (-4) * r + (-1) * min u0 u1 ≤ 0 ∨
    4 * G + (-2) * r + (-2) * i + (-1) * min u0 u1 ≤ 0 := by omega

theorem _prFl3 {a G w r i u0 u1 u2 : ℤ}
    (h0 : 4 * (a + 2 * G - w - r) ≤ u0 ∨ 4 * G - 2 * (r + i) ≤ u0)
    (h1 : 4 * (a + 2 * G - w - r) ≤ u1 ∨ 4 * G - 2 * (r + i) ≤ u1)
    (h2 : 4 * (a + 2 * G - w - r) ≤ u2 ∨ 4 * G - 2 * (r + i) ≤ u2) :
    4 * a + 8 * G + (-4) * w + (-4) * r + (-1) * min (min u0 u1) u2 ≤ 0 ∨
    4 * G + (-2) * r + (-2) * i + (-1) * min (min u0 u1) u2 ≤ 0 := by omega

theorem _prMa1 {H nH L u0 : ℤ} (hh : nH = -H) (h0 : u0 - H ≤ L) :
    nH + u0 + (-1) * L ≤ 0 := by omega
theorem _prMa2 {H nH L u0 u1 : ℤ} (hh : nH = -H) (h0 : u0 - H ≤ L) (_h1 : u1 - H ≤ L) :
    nH + min u0 u1 + (-1) * L ≤ 0 := by omega
theorem _prMa3 {H nH L u0 u1 u2 : ℤ} (hh : nH = -H) (h0 : u0 - H ≤ L) (_h1 : u1 - H ≤ L) (_h2 : u2 - H ≤ L) :
    nH + min (min u0 u1) u2 + (-1) * L ≤ 0 := by omega

theorem _prMb1 {H n2H xT u0 : ℤ} (hh : n2H = -(2 * H)) (h0 : u0 - 2 * H ≤ xT) :
    n2H + u0 + (-1) * xT ≤ 0 := by omega
theorem _prMb2 {H n2H xT u0 u1 : ℤ} (hh : n2H = -(2 * H)) (h0 : u0 - 2 * H ≤ xT) (_h1 : u1 - 2 * H ≤ xT) :
    n2H + min u0 u1 + (-1) * xT ≤ 0 := by omega
theorem _prMb3 {H n2H xT u0 u1 u2 : ℤ} (hh : n2H = -(2 * H)) (h0 : u0 - 2 * H ≤ xT) (_h1 : u1 - 2 * H ≤ xT) (_h2 : u2 - 2 * H ≤ xT) :
    n2H + min (min u0 u1) u2 + (-1) * xT ≤ 0 := by omega

theorem _prMc1 {H G L u0 : ℤ}
    (h0 : 4 * G - H < u0 → 4 * G ≤ L ∧ 4 * G ≤ u0) :
    H + (-4) * G + u0 ≤ 0 ∨ (4 * G + (-1) * L ≤ 0 ∧ 4 * G + (-1) * u0 ≤ 0) := by
  by_cases h : 4 * G - H < u0
  · right; have := h0 h; omega
  · left; omega

theorem _prMc2 {H G L u0 u1 : ℤ}
    (h0 : 4 * G - H < u0 → 4 * G ≤ L ∧ 4 * G ≤ u0)
    (h1 : 4 * G - H < u1 → 4 * G ≤ L ∧ 4 * G ≤ u1) :
    H + (-4) * G + min u0 u1 ≤ 0 ∨ (4 * G + (-1) * L ≤ 0 ∧ 4 * G + (-1) * min u0 u1 ≤ 0) := by
  by_cases h : 4 * G - H < min u0 u1
  · right; have a0 := h0 (by omega); have a1 := h1 (by omega); omega
  · left; omega

theorem _prMc3 {H G L u0 u1 u2 : ℤ}
    (h0 : 4 * G - H < u0 → 4 * G ≤ L ∧ 4 * G ≤ u0)
    (h1 : 4 * G - H < u1 → 4 * G ≤ L ∧ 4 * G ≤ u1)
    (h2 : 4 * G - H < u2 → 4 * G ≤ L ∧ 4 * G ≤ u2) :
    H + (-4) * G + min (min u0 u1) u2 ≤ 0 ∨ (4 * G + (-1) * L ≤ 0 ∧ 4 * G + (-1) * min (min u0 u1) u2 ≤ 0) := by
  by_cases h : 4 * G - H < min (min u0 u1) u2
  · right; have a0 := h0 (by omega); have a1 := h1 (by omega); have a2 := h2 (by omega); omega
  · left; omega

theorem _prMvP {d : Spec} {H G u M yV nH cH cM : ℤ}
    (h1 : nH = -H) (h2 : cH = d.rest * H) (h3 : cM = d.multi) (hm : 0 ≤ d.multi)
    (hM : M ≤ u) (h : G ≠ H → d.rest * H + d.multi * u ≤ yV) :
    nH + G ≤ 0 ∨ cH + cM * M + (-1) * yV ≤ 0 := by
  by_cases hG : G ≤ H
  · left; omega
  · right; have hne := h (by omega); have hmul := mul_le_mul_of_nonneg_left hM hm; rw [h2, h3]; linarith

theorem _prMvZ {d : Spec} {H G u yV nH cH : ℤ}
    (h1 : nH = -H) (h2 : cH = d.rest * H) (hm : d.multi = 0)
    (h : G ≠ H → d.rest * H + d.multi * u ≤ yV) :
    nH + G ≤ 0 ∨ cH + (-1) * yV ≤ 0 := by
  by_cases hG : G ≤ H
  · left; omega
  · right; have hne := h (by omega); rw [hm, zero_mul, add_zero] at hne; rw [h2]; omega

theorem _prRuleT {d : Spec} {H G yV n2H cH : ℤ}
    (h1 : n2H = 1 - 2 * H) (h2 : cH = d.rest * H)
    (h : 2 * H ≤ G → d.rest * H ≤ yV) :
    n2H + G ≤ 0 ∨ cH + (-1) * yV ≤ 0 := by
  by_cases hG : 2 * H ≤ G
  · right; have := h hG; rw [h2]; omega
  · left; omega

theorem _prBin2 {H G k r w L p1 n1 a9 a10 a11 : ℤ}
    (hp1 : p1 = 2 * H + 1) (hn1 : n1 = 1 - 2 * H)
    (h9 : 4 * a9 = -(9 * H)) (h10 : 4 * a10 = -(10 * H)) (h11 : 4 * a11 = 11 * H)
    (h : G = 2 * H → 4 * (k - r + w) ≤ 9 * H ∨ (4 * (k - r + w) = 10 * H ∧ 0 ≤ L) ∨ 11 * H ≤ 4 * (k - r + w)) :
    (p1 + (-1) * G ≤ 0 ∨ n1 + G ≤ 0) ∨
    (a9 + k + (-1) * r + w ≤ 0 ∨ ((a10 + k + (-1) * r + w ≤ 0 ∧ (-1) * L ≤ 0) ∨ a11 + (-1) * k + r + (-1) * w ≤ 0)) := by
  by_cases hG : G = 2 * H
  · right; rcases h hG with h1 | ⟨h1, h2⟩ | h1
    · left; omega
    · right; left; omega
    · right; right; omega
  · left; omega

theorem _prBin2Eq {H G k r w L p1 n1 a9 a10 b10 a11 : ℤ}
    (hp1 : p1 = 2 * H + 1) (hn1 : n1 = 1 - 2 * H)
    (h9 : 4 * a9 = -(9 * H)) (h10 : 4 * a10 = -(10 * H)) (hb10 : b10 = -a10) (h11 : 4 * a11 = 11 * H)
    (h : G = 2 * H → 4 * (k - r + w) ≤ 9 * H ∨ (4 * (k - r + w) = 10 * H ∧ 0 ≤ L) ∨ 11 * H ≤ 4 * (k - r + w)) :
    (p1 + (-1) * G ≤ 0 ∨ n1 + G ≤ 0) ∨
    (a9 + k + (-1) * r + w ≤ 0 ∨ ((a10 + k + (-1) * r + w ≤ 0 ∧ (b10 + (-1) * k + r + (-1) * w ≤ 0 ∧ (-1) * L ≤ 0)) ∨ a11 + (-1) * k + r + (-1) * w ≤ 0)) := by
  by_cases hG : G = 2 * H
  · right; rcases h hG with h1 | ⟨h1, h2⟩ | h1
    · left; omega
    · right; left; omega
    · right; right; omega
  · left; omega

theorem _prBin3L {H G k r w L xT p1 n1 a15 a16 b16 a17 : ℤ}
    (hp1 : p1 = 3 * H + 1) (hn1 : n1 = 1 - 3 * H)
    (h15 : 4 * a15 = -(15 * H)) (h16 : 4 * a16 = -(16 * H)) (hb16 : b16 = -a16) (h17 : 4 * a17 = 17 * H)
    (h : G = 3 * H → 4 * (k - r + w) ≤ 15 * H ∨ (4 * (k - r + w) = 16 * H ∧ 0 ≤ L ∧ -H ≤ xT) ∨ 17 * H ≤ 4 * (k - r + w)) :
    (p1 + (-1) * G ≤ 0 ∨ n1 + G ≤ 0) ∨
    (a15 + k + (-1) * r + w ≤ 0 ∨ ((a16 + k + (-1) * r + w ≤ 0 ∧ (b16 + (-1) * k + r + (-1) * w ≤ 0 ∧ (-1) * L ≤ 0)) ∨ a17 + (-1) * k + r + (-1) * w ≤ 0)) := by
  by_cases hG : G = 3 * H
  · right; rcases h hG with h1 | ⟨h1, h2, _⟩ | h1
    · left; omega
    · right; left; omega
    · right; right; omega
  · left; omega

theorem _prBin3LX {H G k r w L xT p1 n1 a15 a16 b16 nH a17 : ℤ}
    (hp1 : p1 = 3 * H + 1) (hn1 : n1 = 1 - 3 * H)
    (h15 : 4 * a15 = -(15 * H)) (h16 : 4 * a16 = -(16 * H)) (hb16 : b16 = -a16) (hnH : nH = -H) (h17 : 4 * a17 = 17 * H)
    (h : G = 3 * H → 4 * (k - r + w) ≤ 15 * H ∨ (4 * (k - r + w) = 16 * H ∧ 0 ≤ L ∧ -H ≤ xT) ∨ 17 * H ≤ 4 * (k - r + w)) :
    (p1 + (-1) * G ≤ 0 ∨ n1 + G ≤ 0) ∨
    (a15 + k + (-1) * r + w ≤ 0 ∨ (((a16 + k + (-1) * r + w ≤ 0 ∧ b16 + (-1) * k + r + (-1) * w ≤ 0) ∧ ((-1) * L ≤ 0 ∧ nH + (-1) * xT ≤ 0)) ∨ a17 + (-1) * k + r + (-1) * w ≤ 0)) := by
  by_cases hG : G = 3 * H
  · right; rcases h hG with h1 | ⟨h1, h2, h3⟩ | h1
    · left; omega
    · right; left; omega
    · right; right; omega
  · left; omega

theorem _apAuxA1 (a : ℤ) :
    let x : ℤ := if a ≠ 1 then 10 else 0
    ((a≤0∧10+(-1)*x≤0)∨((2+(-1)*a≤0∧10+(-1)*x≤0)∨(1+(-1)*a≤0∧((-1)+a≤0∧(-1)*x≤0)))) := by
  intro x; dsimp only [x]
  by_cases h : a = 1
  · subst h; right; right; omega
  · rw [if_pos h]
    rcases lt_or_gt_of_ne h with hl | hg
    · left; omega
    · right; left; omega

theorem _apLitH1 {k r w a e i v p T G : ℤ}
    (h0 : 0 < G → r < w → w = 2*G+a-r → T = 0 → uct.SH k r w a e i v p)
    (hg : 0 < G) (hw : r < w) (hw1 : w = 2*G+a-r) :
    ((1+(-1)*T≤0∨1+T≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*(max (2*r-w+1+e-a) (3*e+v-2*i))+(if a≠1 then (10:ℤ) else 0)+(-2)*p≤0∧(-2)*r+w+(-1)*e+a≤0)∨(((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*(max (2*r-w+1+e-a) (3*e+v-2*i))+(if a≠1 then (10:ℤ) else 0)+(-2)*p≤0∧2+(-3)*e+(-1)*v+2*i≤0)∨((-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*(max (2*r-w+1+e-a) (3*e+v-2*i))+(if a≠1 then (10:ℤ) else 0)+(-2)*p≤0∧(-25)+40*k+(-20)*w+5*a+40*e+(-21)*i+(-1)*p≤0)))) := by
  by_cases hT : T = 0
  · right
    obtain ⟨h1, h2, _⟩ := h0 hg hw hw1 hT
    change 5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*(max (2*r-w+1+e-a) (3*e+v-2*i))+(if a≠1 then (10:ℤ) else 0) ≤ 2*p at h1
    have h1' : (-31)+40*k+(-20)*w+(-10)*a+20*e+(-42)*i+(-20)*(max (2*r-w+1+e-a) (3*e+v-2*i))+(if a≠1 then (10:ℤ) else 0)+(-2)*p ≤ 0 := by linarith only [h1]
    by_cases hA : 2*r-w+e-a < 0
    · by_cases hB : 3*e+v-2*i ≤ 1
      · right; right; exact ⟨h1', by have := h2 hA hB; linarith only [this]⟩
      · right; left; exact ⟨h1', by omega⟩
    · left; exact ⟨h1', by omega⟩
  · left; omega

theorem _apLitH2 {k r w a e i v p T G : ℤ}
    (h0 : 0 < G → r < w → w = 2*G+a-r → T = 0 → uct.SH k r w a e i v p)
    (hg : 0 < G) (hw : r < w) (hw1 : w = 2*G+a-r) :
    (((1+(-1)*T≤0∨1+T≤0)∨(2+(-1)*e≤0∨e≤0))∨((1+(-1)*i≤0∨1+i≤0)∨((-1)+a≤0∨((-2)*r+w+a≤0∨(-152)+80*k+5*w+40*a+(-4)*p+(-90)*r≤0)))) := by
  by_cases hT : T = 0
  · by_cases he : e = 1
    · by_cases hi : i = 0
      · by_cases ha : 1 < a
        · by_cases hrw : 2*r - w < a
          · right; right; right; right
            obtain ⟨_, _, h3⟩ := h0 hg hw hw1 hT
            have := h3 he hi ha hrw
            linarith only [this]
          · right; right; right; left; omega
        · right; right; left; omega
      · right; left; omega
    · left; right; omega
  · left; left; omega
-- === END AG_BIN5 PRICERATE_V3 HELPERS ===
-- === BEGIN AG_BIN5 PRICERATE_V4 HELPERS ===
theorem _prL {a x c : ℤ} (hc : c = -a) (h : x ≤ a) : c + x ≤ 0 := by omega
theorem _prG {a x c : ℤ} (hc : c = a) (h : a ≤ x) : c + (-1) * x ≤ 0 := by omega
theorem _prGLe {a b x c : ℤ} (hc : c = b) (hle : b ≤ a) (h : a ≤ x) : c + (-1) * x ≤ 0 := by omega
theorem _prG0 {x : ℤ} (h : 0 ≤ x) : (-1) * x ≤ 0 := by omega
theorem _prG0Le {a x : ℤ} (h0 : 0 ≤ a) (h : a ≤ x) : (-1) * x ≤ 0 := by omega

theorem _prT0 {k r w H : ℤ} (h : 4 * (k - r + w) = 0 * H) : k + (-1) * r + w ≤ 0 := by omega
theorem _prT0G {k r w H : ℤ} (h : 4 * (k - r + w) = 0 * H) : (-1) * k + r + (-1) * w ≤ 0 := by omega
theorem _prTL {k r w H m c : ℤ} (hc : 4 * c = -(m * H)) (h : 4 * (k - r + w) = m * H) :
    c + k + (-1) * r + w ≤ 0 := by omega
theorem _prTG {k r w H m c : ℤ} (hc : 4 * c = m * H) (h : 4 * (k - r + w) = m * H) :
    c + (-1) * k + r + (-1) * w ≤ 0 := by omega
theorem _prTG7 {k r w H c : ℤ} (hc : 4 * c = 7 * H) (h : 7 * H ≤ 4 * (k - r + w)) :
    c + (-1) * k + r + (-1) * w ≤ 0 := by omega

theorem _prMxBase {d : Spec} {G H u M L xT yV nH pH : ℤ}
    (hnH : nH = 1 - H) (hpH : pH = H + 1) (hM : M ≤ u)
    (h : G = H → (u ≤ H ∧ d.near1 * H ≤ yV) ∨
      (u ≤ 2 * H ∧ 2 * H ≤ L ∧ 0 ≤ xT ∧ d.near2 * H ≤ yV) ∨
      (u ≤ 3 * H ∧ 2 * H ≤ L ∧ H ≤ xT ∧ d.near3 * H ≤ yV) ∨
      (4 * H ≤ L ∧ 3 * H ≤ xT ∧ d.near4 * H ≤ yV))
    {P1 P2 P3 P4 : Prop}
    (hp1 : M ≤ H → d.near1 * H ≤ yV → P1)
    (hp2 : M ≤ 2 * H → 2 * H ≤ L → 0 ≤ xT → d.near2 * H ≤ yV → P2)
    (hp3 : M ≤ 3 * H → 2 * H ≤ L → H ≤ xT → d.near3 * H ≤ yV → P3)
    (hp4 : 4 * H ≤ L → 3 * H ≤ xT → d.near4 * H ≤ yV → P4) :
    ((nH + G ≤ 0 ∨ (pH + (-1) * G ≤ 0 ∨ P1)) ∨ (P2 ∨ (P3 ∨ P4))) := by
  by_cases hG : G = H
  · rcases h hG with ⟨a, b⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c⟩
    · exact .inl (.inr (.inr (hp1 (hM.trans a) b)))
    · exact .inr (.inl (hp2 (hM.trans a) b c e))
    · exact .inr (.inr (.inl (hp3 (hM.trans a) b c e)))
    · exact .inr (.inr (.inr (hp4 a b c)))
  · by_cases hlt : G < H
    · exact .inl (.inl (by omega))
    · exact .inl (.inr (.inl (by omega)))

theorem _prMainBase {d : Spec} {G H k r w L xT yT nH pH : ℤ}
    (hnH : nH = 1 - H) (hpH : pH = H + 1)
    (h : G = H → Main d H (k - r + w) L xT yT)
    {P0 P1 P2 P3 P4 P5 P6 P7 : Prop}
    (h0 : 4 * (k - r + w) = 0 * H → 0 ≤ L → -H ≤ xT → d.main0 * H ≤ yT → P0)
    (h1 : 4 * (k - r + w) = 1 * H → 0 ≤ xT → d.main1 * H ≤ yT → P1)
    (h2 : 4 * (k - r + w) = 2 * H → 0 ≤ L → d.main2 * H ≤ yT → P2)
    (h3 : 4 * (k - r + w) = 3 * H → d.main3 * H ≤ yT → P3)
    (h4 : 4 * (k - r + w) = 4 * H → 0 ≤ L → -H ≤ xT → d.main4 * H ≤ yT → P4)
    (h5 : 4 * (k - r + w) = 5 * H → 0 ≤ xT → d.main5 * H ≤ yT → P5)
    (h6 : 4 * (k - r + w) = 6 * H → 0 ≤ L → d.main6 * H ≤ yT → P6)
    (h7 : 7 * H ≤ 4 * (k - r + w) → d.main7 * H ≤ yT → P7) :
    (((nH + G ≤ 0 ∨ pH + (-1) * G ≤ 0) ∨ (P0 ∨ (P1 ∨ P2))) ∨ ((P3 ∨ P4) ∨ (P5 ∨ (P7 ∨ P6)))) := by
  by_cases hG : G = H
  · rcases h hG with ⟨a, b, c, e⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c⟩ | ⟨a, b, c, _⟩ | ⟨a, b⟩
    · exact .inl (.inr (.inl (h0 a b c e)))
    · exact .inl (.inr (.inr (.inl (h1 a b c))))
    · exact .inl (.inr (.inr (.inr (h2 a b c))))
    · exact .inr (.inl (.inl (h3 a b)))
    · exact .inr (.inl (.inr (h4 a b c e)))
    · exact .inr (.inr (.inl (h5 a b c)))
    · exact .inr (.inr (.inr (.inr (h6 a b c))))
    · exact .inr (.inr (.inr (.inl (h7 a b))))
  · by_cases hlt : G < H
    · exact .inl (.inl (.inl (by omega)))
    · exact .inl (.inl (.inr (by omega)))
-- === END AG_BIN5 PRICERATE_V4 HELPERS ===





-- BEGIN_PR_V5_HELPERS
theorem _p5Hg {H G:ℤ} (hg:H≤G) : H+(-1)*G≤0 := by omega
theorem _p5Gm1 {H nH G:ℤ} (hn:nH=-H) (heq:H∣G) : G+nH*(G/H)≤0 := by
 subst hn; obtain ⟨m,rfl⟩:=heq; by_cases h0:H=0 <;> simp_all
theorem _p5Gm2 {H G:ℤ} (heq:H∣G) : (-1)*G+H*(G/H)≤0 := by
 obtain ⟨m,rfl⟩:=heq; by_cases h0:H=0 <;> simp_all
theorem _p5Re1 {r e:ℤ} (hp:(r-e)%2=0) : r+(-1)*e+(-2)*((r-e)/2)≤0 := by omega
theorem _p5Re2 {r e:ℤ} (hp:(r-e)%2=0) : (-1)*r+e+2*((r-e)/2)≤0 := by omega
theorem _p5HGc1 {H nH G c:ℤ} (hn:nH=-H) (hh:16≤H) (hc:c=G-H*((G/H)%2)) : nH+G+(-1)*c≤0 := by
 subst hn; have hm:(G/H)%2≤1:=by omega
 nlinarith only[hc,hh,hm]
theorem _p5H2cG {H nH G c:ℤ} (hn:nH=-H) (hh:16≤H) (hg:H≤G) (hc:c=G-H*((G/H)%2)) (heq:H∣G) : nH+(-2)*c+G≤0 := by
 subst hn; obtain ⟨m,rfl⟩:=heq
 rw [Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hm1:1≤m:=le_of_mul_le_mul_left (by simpa using hg: H*1≤H*m) (by omega:0<H)
 have hm2:0≤m-2*(m%2)+1:=by omega
 nlinarith only[hc,hh,hm2]
theorem _p5Cm1 {H n2H G c:ℤ} (hn2:n2H=-2*H) (hc:c=G-H*((G/H)%2)) : c+(-1)*G+H*(G/H)+n2H*((G/H)/2)≤0 := by
 subst hn2; have hdiv:(G/H)=2*((G/H)/2)+(G/H)%2:=by omega
 have hm:H*(G/H)=H*(2*((G/H)/2)+(G/H)%2):=congrArg (H*·) hdiv
 linarith
theorem _p5Cm2 {H nH t2H G c:ℤ} (hn:nH=-H) (ht2:t2H=2*H) (hc:c=G-H*((G/H)%2)) : (-1)*c+G+nH*(G/H)+t2H*((G/H)/2)≤0 := by
 subst hn; subst ht2; have hdiv:(G/H)=2*((G/H)/2)+(G/H)%2:=by omega
 have hm:H*(G/H)=H*(2*((G/H)/2)+(G/H)%2):=congrArg (H*·) hdiv
 linarith
theorem _p5Mg2 (x:ℤ) : (-1)+x+(-2)*(x/2)≤0 := by omega
theorem _p5Mg1 {H G:ℤ} (hh:16≤H) (hg:H≤G) : 1+(-1)*(G/H)≤0 := by
 have h1:1≤G/H:=Int.le_ediv_of_mul_le (by omega:0<H) (by linarith)
 omega
theorem _p5Riw {w r i:ℤ} (hw:w≤r+i) : (-1)*r+(-1)*i+w≤0 := by omega
theorem _p5Wrie {e v r w i:ℤ} (hv:0≤v) (erz:e+2*v≤r-w+i) : w+(-1)*r+(-1)*i+e≤0 := by omega
theorem _p5Eiv {e i v:ℤ} (ez:e+i+v≤1) : (-1)+e+i+v≤0 := by omega
theorem _p5Rev {u e v r:ℤ} (un:0≤u) (ezr:e+2*v+2*u≤r) : (-1)*r+e+2*v≤0 := by omega
theorem _p5Wk2 {k r e w v i H:ℤ} (hK:-i≤k) (hv:0≤v∧i+v≤1) (hsrc:i=1→e=0) (hneg:w<0→-w≤k)
    (hp:(r-e)%2=0) (hd:16∣H) (hb:H∣2*(k-r+w)) : (-1)*w+(-1)*k≤0 := by
 obtain ⟨q,rfl⟩:=hd; obtain ⟨m,hm⟩:=hb
 have hev:2∣(k-r+w):=⟨4*q*m, by linarith⟩
 omega
theorem _p5Wk4 {k r e w v i H:ℤ} (hK:-i≤k) (hv:0≤v∧i+v≤1) (hsrc:i=1→e=0) (hneg:w<0→-w≤k)
    (hp:(r-e)%2=0) (hd:16∣H) (hb:H∣4*(k-r+w)) : (-1)*w+(-1)*k≤0 := by
 obtain ⟨q,rfl⟩:=hd; obtain ⟨m,hm⟩:=hb
 have hev:2∣(k-r+w):=⟨2*q*m, by linarith⟩
 omega
theorem _p5Tq1 {T u v a k r i:ℤ}
    (ht:0≤T∧T%2=0∧(T>0→v=0)∧(u=0∨(u=1∧3≤a∧1≤k+i∧2≤r+i))∧(u=1→T%4=2)∧(u=0→T%4=0)) :
    T+(-4)*(T/4)+(-2)*u≤0 := by omega
theorem _p5Tq2 {T u v a k r i:ℤ}
    (ht:0≤T∧T%2=0∧(T>0→v=0)∧(u=0∨(u=1∧3≤a∧1≤k+i∧2≤r+i))∧(u=1→T%4=2)∧(u=0→T%4=0)) :
    (-1)*T+4*(T/4)+2*u≤0 := by omega
theorem _p5Qt0 {T u v a k r i:ℤ}
    (ht:0≤T∧T%2=0∧(T>0→v=0)∧(u=0∨(u=1∧3≤a∧1≤k+i∧2≤r+i))∧(u=1→T%4=2)∧(u=0→T%4=0)) :
    (-1)*(T/4)≤0 := by omega
theorem _p5Qd2 {k r w H nK:ℤ} (hn:2*nK=-H) (hh:16≤H) (hb:H∣2*(k-r+w)) :
    k+(-1)*r+w+nK*(2*(k-r+w)/H)≤0 := by
 obtain ⟨m,hm⟩:=hb
 rw [hm, Int.mul_ediv_cancel_left m (by omega:H≠0)]
 have h1:2*nK*m=(-H)*m:=congrArg (·*m) hn
 linarith
theorem _p5Qd4 {k r w H nK:ℤ} (hn:4*nK=-H) (hh:16≤H) (hb:H∣4*(k-r+w)) :
    k+(-1)*r+w+nK*(4*(k-r+w)/H)≤0 := by
 obtain ⟨m,hm⟩:=hb
 rw [hm, Int.mul_ediv_cancel_left m (by omega:H≠0)]
 have h1:4*nK*m=(-H)*m:=congrArg (·*m) hn
 linarith
-- END_PR_V5_HELPERS

end ubf
end ProximityPrize.SubmissionBinaryLower.ube
