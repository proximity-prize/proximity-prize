import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTNormalize47
import ProximityPrize.SubmissionBinaryLower.GroupOfGBook45
import ProximityPrize.SubmissionBinaryLower.GroupOfHasseCap41
import ProximityPrize.SubmissionBinaryLower.GroupOfJMass46
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetNative44
import ProximityPrize.SubmissionBinaryLower.GroupOfGGlobal45
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436

-- Source unit FourthTPriceApply47.lean
section UnitOfFourthTPriceApply47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary



private theorem charge4 {H G c : ℤ} (hH : 16 ≤ H) (hd : H ∣ G)
    (hc : c = G - H*((G/H)%2)) (hg : 4*H ≤ G) : 4*H ≤ c := by
  obtain ⟨m,rfl⟩ := hd
  rw [Int.mul_ediv_cancel_left m (by omega : H≠0)] at hc
  have hp : 4 ≤ m := by by_contra! h; nlinarith only [h,hg,hH]
  have mm : 4 ≤ m - m%2 := by omega
  nlinarith only [mm,hH,hc]

private theorem bucket15 {H b t : ℤ} (hH : 16 ≤ H) (ht : H*b = 4*t)
    (le : 4*t ≤ 15*H) : 4*t ≤ 14*H ∨ 4*t = 15*H := by
  by_cases hb : b ≤ 14
  · left; nlinarith only [hb,hH,ht]
  right
  nlinarith only [le,ht,hH,hb]


theorem TPoint47.price {kind:TerminalSiteKind} {n:TerminalPointNumbers} {d B m:ℤ}
    (raw:TPoint47 d kind n B m) (pr:TerminalPointRows kind n) : MovePrice47 0 d kind n := by
  intro j hj b Λ h c t bc V S P pzero val plus range bc0 bci bcz so hsp
  intro H r₀ w₀ δ v G K₀ e hGdiv hzdiv hc hb₀ hL hL0 hh hh0 hh4 hh1 fresh hnear
  let r:=r₀-3*d+d%2
  let w:=w₀-d+d%2
  let K:=K₀-2*d
  let a:=n.leading-4*d+2*(d%2)
  have sh:=raw.normalize pr
  have v0 : v=0 := raw.three
  have hb : H*b=4*(n.secondDenominator+K-r+w) := by
    unfold K r w
    linarith only [hb₀]
  suffices hh : 0 ≤ P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
      (if 0< G then e else 0) (H*S) by
    have le:=mul_nonneg (sub_nonneg.mpr plus.2.2)
      (show 0≤ d-d%2 by have :=raw.pos; omega)
    unfold Weight.score K r w at hh
    unfold Weight.score
    linarith only [le,hh]
  let spec := gSpec45
  let τ := S
  have eq : P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
      (if 0< G then e else 0) (H*S) = P.localPrice K r w G e c Λ (H*h) (H*τ)
      n.secondDenominator v δ bc (if 0< G then e else 0) := by
    unfold Weight.score Weight.localPrice τ
    rw [pzero]
    ring
  rw [eq]
  obtain ⟨hH,h16,_,_⟩ := H_properties j hj
  obtain ⟨hc0,hGcase,hG2⟩ := charge_properties H G c hH pr.second_numerator_nonneg hGdiv hc

  have ⟨hr0,hK,hs⟩:=sh.basic pr.second_numerator_nonneg
  have he : e=0 ∨ e=1 := pr.second_source_simple
  have hi : δ=0 ∨ δ=1 := sh.low
  have hi' : 0 ≤ δ := by omega
  have hz : 0 ≤ n.secondDenominator := pr.second_denominator_nonneg
  have hX : -2*H ≤ H*h := by nlinarith only [hH,hh]
  have v1 : v=1 → False := by omega
  have q : Point6435 K r w e v δ a H G c Λ (H*h) :=
    ⟨hH,hc0,hL,hX,by clear * - he; omega,hi',by clear * - v0 hi; omega,hr0,sh.lead,hK,hs,
      fun h => (v1 h).elim,fun _ => by have par:=sh.parity; clear * - par he hr0; omega, sh.parity⟩
  have so' : 4*v-3*δ+bc ≤ 2*K-w := raw.so pr bc bci bcz
  rcases hGcase with h0|hg
  · obtain ⟨hw,gap,hn⟩ := sh.atZero h0
    rw [h0] at q fresh ⊢
    rw [ite_eq_right (lt_irrefl (0:ℤ))]
    have zz := zero45 (K-r+w) hH hz hzdiv
      (by linarith only [hb]) hL0 (hh0 h0) fresh
    have mod16 : H%16=0 := Int.emod_eq_zero_of_dvd h16

    exact val.zero q range bc0 bci so' (sh.zero h0) hz hsp mod16 hw gap hn (fun h => (v1 h).elim) zz
  have gp : 0 < G := by clear * - hH hg; omega
  have zz : n.secondDenominator=0 := by rcases pr.coprime_second with h|h <;> clear * - h gp <;> omega
  have hgh : H ≤ G := by clear * - hH hg; omega
  have mg : 1≤ G/H := (Int.le_ediv_iff_mul_le (by omega : 0< H)).mpr (by rw [one_mul]; exact hgh)
  have hm := charge37 hH hGdiv hc hgh
  rw [ite_eq_left gp]

  have he' := sh.pos gp
  have ve44 : v=1 → e=1 := fun h => (v1 h).elim
  have far : w≤ r → (2*G-δ≤ r ∨ 2*G+a≤ w+r) →
      0 ≤ P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e := by
    intro hw ca
    have py := far_parity6438 (K:=K) (r:=r) (w:=w) hH (by linarith only [hb,zz]) hL0
    exact val.far q range bc0 bci so' he' ve44 hz h16 hgh (by clear * - hH hm; omega) hw ca py
      (far45 hH (by linarith only [hb,zz]) mg fresh)
  by_cases hcG : n.secondNumerator ≤ n.crossPolynomial

  · obtain ⟨h2g,hw⟩ := sh.atFar gp hcG
    exact far hw (Or.inl h2g)
  have hLs:= (wall1_caseB_lt pr gp (lt_of_not_ge hcG)).2.2.2.1
  by_cases hLf : 0 < a+2*G-w-r
  · have eq : n.leading+2*G-w₀-r₀=a+2*G-w-r := by unfold a w r; ring
    rw [eq] at hnear
    obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩ := hnear gp hLf hLs
    have hkw : K = r-w := by rw [hb0,zz] at hb; linarith only [hb]
    have h3w : 3*w ≤ 2*r+3*δ-4*v := by
      rw [v0,mul_zero,sub_zero]
      exact sh.atNear gp (lt_of_not_ge hcG) hkw
    have hwit : 4*(a+2*G-w-r) ≤ H*ν ∨ 4*G-2*(r+δ) ≤ H*ν := by
      have := pr.first_denominator_nonneg
      have := sh.first
      rcases min_cases (a+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
      · rw [h.1] at hMin
        exact Or.inl hMin
      rw [h.1] at hMin
      right
      linarith only [sh.first,pr.first_denominator_nonneg,sh.pay,hMin]
    have hhL : 0 ≤ Λ := hL0 (by rw [hb0]; decide)
    have hhX : -H ≤ H*h := by nlinarith only [hH,hh4 (by rw [hb0]; exact dvd_zero 4)]
    have haG : G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤ G ∧ 2*G≤3*c) := by
      rcases hm with hs'|hs'|hs'|hs'
      · exact .inl hs'
      · exact .inr (.inl hs')
      · exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
      · exact .inr (.inr ⟨by clear * - hs' hH; omega, by clear * - hs' hH; omega⟩)
    have nw := nearCost hH hGdiv hg (gInfo45 mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4

    exact val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h => (v1 h).elim⟩ hhL hhX nw
  by_cases hw : w ≤ r
  · exact far hw (Or.inr (by clear * - hLf; omega))
  obtain ⟨hwr,h2r₀,h5⟩:=sh.atMain (hH.trans hgh) (lt_of_not_ge hcG) (le_of_not_gt hLf) (lt_of_not_ge hw)
  have h2r : w≤2*r+δ-4*v := by rw [v0,mul_zero,sub_zero]; exact h2r₀
  · have ht : H*b = 4*(K-r+w) := by linarith only [zz,hb]
    have hw' : r < w := lt_of_not_ge hw
    have ht0 : 0 ≤ K-r+w := by clear * - hw' hK hi; omega
    have tm := costMainMult37 hH ht hL0 hh4
    have bt : 0 ≤ b := by by_contra! h'; nlinarith only [ht,ht0,h',hH]
    have lp := gInfo45 mg bt (by omega) fresh
    rw [min_eq_left bt] at lp
    have m2 : 2*H≤ G → spec.rest*H ≤ H*τ := by
      intro mg
      have mt : 2 ≤ G/H := (Int.le_ediv_iff_mul_le (by clear * - hH; omega : 0< H)).mpr mg
      nlinarith only [lp.mult mt bt,hH]
    have ch : G-H ≤ c := by
      have m0 : (G/H)%2≤1 := by clear * - hH; omega
      nlinarith only [hc,hH,m0]
    have hm' : G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*H≤ c ∧ G-H≤ c) := by
      rcases hm with hs'|hs'|hs'|hs'
      · exact .inl hs'
      · exact .inr (.inl hs')
      · exact .inr (.inr (.inl hs'))
      · exact .inr (.inr (.inr ⟨hs'.1,charge4 hH hGdiv hc hs'.1,ch⟩))
    refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _ => tm.1)
      (fun _ => tm.2.imp (fun le => ⟨le,bucket15 hH ht le⟩) id)
      (fun hq => mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_
    intro hq seven
    have bg : 7≤ b := by by_contra! h'; nlinarith only [ht,h',hH,seven]
    rcases eq_or_lt_of_le bg with b7|b8
    · have hp : G/H=1 := by rw [hq,Int.ediv_self (by omega : H≠0)]
      have py := (fresh.2.2.1 hp).2.2.2.2.2.2.1 b7.symm
      exact .inl ⟨by rw [←b7] at ht; omega,by nlinarith only [hH,py]⟩
    exact .inr (by nlinarith only [ht,hH,show 8≤ b by omega])

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTPriceApply47

-- Source unit FourthTOrders47.lean
section UnitOfFourthTOrders47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary




set_option maxHeartbeats 210000
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

def TOrd47 (x:F) (a:E) (d:ℤ) : Prop := a≠0 → d≤ ord x a

namespace TOrd47
variable {x : F} {a b v : FractionRing F[X]} {m n:ℤ}

theorem mk {d : ℤ} (h:a=0 ∨ d≤ ord x a) : TOrd47 x a d :=
  fun hn=>h.resolve_left hn

theorem ws (h:TOrd47 x a m) : a=0 ∨ m≤ ord x a := or_iff_not_imp_left.mpr h

theorem here (x:F) (a:E) : TOrd47 x a (ord x a) := fun _=>le_rfl

theorem we (h:TOrd47 x a m) (l:n≤ m) : TOrd47 x a n := fun hn=>l.trans (h hn)

theorem mul (ha:TOrd47 x a m) (hb:TOrd47 x b n) : TOrd47 x (a*b) (m+n) := by
  intro hn
  obtain ⟨an,bn⟩:=mul_ne_zero_iff.mp hn
  rw [ord_mul x an bn]
  exact add_le_add (ha an) (hb bn)

theorem add (ha:TOrd47 x a m) (hb:TOrd47 x b n) : TOrd47 x (a+b) (min m n) :=
  fun hn=>general_ord_add_lower x hn ha.ws hb.ws

theorem pow (h:TOrd47 x a m) (i:ℕ) (z:i≠0 := by decide) : TOrd47 x (a^i) (i*m) := by
  intro hn
  have an : a≠0 := by intro az;rw [az,zero_pow z] at hn;exact hn rfl
  rw [ord_pow x an]
  exact mul_le_mul_of_nonneg_left (h an) (by positivity)

theorem root (h:TOrd47 x a m) (e:rationalDerivative a=b^2) : TOrd47 x b (m/2) :=
  mk (terminal_wronskian_order_bound x e _ h.ws)

theorem quotient (h:TOrd47 x a m) (bn:b≠0) : TOrd47 x (a/b) (m-ord x b) := by
  intro hn
  have an : a≠0 := by intro z; rw [z,zero_div] at hn;exact hn rfl
  rw [ord_div x an bn]
  have :=h an; omega
  
theorem numerator (h:TOrd47 x (a^2*v) n) (ha:TOrd47 x a m)
    {r:ℤ} (d:0≤ r) (pr:0< r → v≠0 ∧ ord x v= -r) (ar:n≤2*m) :
    TOrd47 x a ((r+n+1)/2) := by
  intro an
  rcases eq_or_lt_of_le d with z|p
  · have :=ha an
    omega
  obtain ⟨vn,ov⟩:=pr p
  have e:=h (mul_ne_zero (pow_ne_zero _ an) vn)
  rw [ord_mul x (pow_ne_zero _ an) vn,ord_pow x an,ov] at e
  omega

end TOrd47

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTOrders47

-- Source unit FourthTWr47.lean
section UnitOfFourthTWr47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary




open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

structure TWr47 (x:F) (a b c p q r: E) (d B m:ℤ) : Prop where
  p0:TOrd47 x p (max (2*d+d%2) ((m+3*d+d%2+max (d%2) B+1)/2))
  q0:3*d+d%2≤ ord x q
  r0:TOrd47 x r (max (d+d%2) ((m+d+d%2+max (d%2) B+1)/2))
  p1:TOrd47 x p ((ord x a+max (d%2) B)/2)
  q1:m+5*d+2*(d%2)≤2*ord x q
  r1:TOrd47 x r ((ord x b+max (d%2) B)/2)

theorem twr47 (x:F) {a b c p q r v m₂ m₁ m₀: E} (qn:q≠0)
    {d B m:ℤ} (dp:1≤ d) (b0:0≤ B) (b1:B≤1)
    (fa:4*d+d%2≤ ord x a) (fb:2*d+d%2≤ ord x b) (fc:TOrd47 x c (max (d%2) B))
    (f₂:TOrd47 x m₂ (3*d+d%2)) (f₁:TOrd47 x m₁ (d+d%2)) (f₀:TOrd47 x m₀ 0)
    (m0:0≤ m) (mv:0< m → v≠0 ∧ ord x v= -m)
    (pd:rationalDerivative (a*c)=p^2) (qd:rationalDerivative (a*b)=q^2)
    (rd:rationalDerivative (b*c)=r^2)
    (pv:p^2*v=a*m₀+c*m₂) (qv:q^2*v=a*m₁+b*m₂) (rv:r^2*v=b*m₀+c*m₁) :
    TWr47 x a b c p q r d B m := by
  have oa:=TOrd47.here x a
  have ob:=TOrd47.here x b
  have ap:=(oa.mul fc).root pd
  have aq:=((oa.mul ob).root qd) qn
  have ar:=(ob.mul fc).root rd
  have ha:=oa.we fa
  have hb:=ob.we fb
  have ep : TOrd47 x (p^2*v) (3*d+d%2+max (d%2) B) := by
    rw [pv]
    exact ((ha.mul f₀).add (fc.mul f₂)).we (by omega)
  have eq : TOrd47 x (q^2*v) (5*d+2*(d%2)) := by
    rw [qv]
    exact ((ha.mul f₁).add (hb.mul f₂)).we (by omega)
  have er : TOrd47 x (r^2*v) (d+d%2+max (d%2) B) := by
    rw [rv]
    exact ((hb.mul f₀).add (fc.mul f₁)).we (by omega)
  have a0 : TOrd47 x p (2*d+d%2) := ap.we (by omega)
  have q0 : 3*d+d%2≤ ord x q := by omega
  have b2 : TOrd47 x r (d+d%2) := ar.we (by omega)
  have cp:=ep.numerator a0 m0 mv (by omega)
  have cq:=eq.numerator ((TOrd47.here x q).we q0) m0 mv (by omega) qn
  have cr:=er.numerator b2 m0 mv (by omega)
  refine ⟨?_,q0,?_,ap,by omega,ar⟩
  · intro hn
    have :=cp hn
    exact max_le (a0 hn) (by omega)
  · intro hn
    have :=cr hn
    exact max_le (b2 hn) (by omega)

theorem TWr47.det {x:F} {a b c p q r M k: E} {d B m:ℤ} (h:TWr47 x a b c p q r d B m)
    (qn:q≠0) (Mn:M≠0) (kn:k≠0) (eq:M^2*k=p^2+q*r) (b1:B≤1) :
    4*d+2*(d%2)≤ ord x k+2*ord x M ∧ m+3*d+d%2+B≤ ord x k+2*ord x M ∧
    min (ord x a-1+max (d%2) B) (ord x q+(ord x b+max (d%2) B)/2)≤ ord x k+2*ord x M := by
  have f (u:ℤ) (pc:p≠0 → u≤2*ord x p) (rc:r≠0 → u≤ ord x q+ord x r) :
      u≤ ord x k+2*ord x M := by
    have :=terminal_determinant_order_lower x qn Mn kn eq u
      (or_iff_not_imp_left.mpr pc) (or_iff_not_imp_left.mpr rc)
    omega
  have q0:=h.q0
  have q1:=h.q1
  refine ⟨f _ ?_ ?_,f _ ?_ ?_,f _ ?_ ?_⟩
  · intro hn;have :=h.p0 hn;omega
  · intro hn;have :=h.r0 hn;omega
  · intro hn;have :=h.p0 hn;omega
  · intro hn;have :=h.r0 hn;omega
  · intro hn;have :=h.p1 hn;omega
  · intro hn;have :=h.r1 hn;omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTWr47

-- Source unit FourthTShift47.lean
section UnitOfFourthTShift47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary




open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

theorem TWr47.shift {x:F} {a b c p q r M v U: E} {d B m:ℤ} (h:TWr47 x a b c p q r d B m)
    (Mn:M≠0) (Un:U≠0) (eq:U=(r+q*v^2)/M^2)
    (vo:TOrd47 x v (-m)) :
    -ord x U≤ max (-d-d%2) (2*m-ord x q)+2*ord x M := by
  have z:=((h.r0.add ((TOrd47.here x q).mul (vo.pow 2))).quotient (pow_ne_zero 2 Mn))
  rw [←eq,ord_pow x Mn] at z
  have :=z Un
  omega

private theorem odd_scaled_quotient (x : F) {a p q : E}
    (an : a≠0) (qn : q≠0) {v : ℤ}
    (pad : p=0 ∨ v≤ ord x p) :
    rationalOdd (a*p/q)=0 ∨ (ord x a+v-ord x q)/2≤ ord x (rationalOdd (a*p/q)) := by
  apply alpha_odd_order_regular
  by_cases pz : p=0
  · exact Or.inl (by rw [pz,mul_zero,zero_div])
  rw [ord_div x (mul_ne_zero an pz) qn,ord_mul x an pz]
  exact Or.inr (by have h := pad.resolve_left pz; omega)

private theorem odd_contact (x : F) (u : E) (h : ℤ)
    (reg : rationalDerivative u=0 ∨ 2*h≤ ord x (rationalDerivative u)) :
    rationalOdd u=0 ∨ h≤ ord x (rationalOdd u) := by
  by_cases z : rationalOdd u=0
  · exact Or.inl z
  have dn : rationalDerivative u≠0 := pow_ne_zero _ z
  have e := reg.resolve_left dn
  change 2*h≤ ord x ((rationalOdd u)^2) at e
  rw [ord_pow x z] at e
  change 2*h≤2*ord x (rationalOdd u) at e
  exact Or.inr (by omega)


theorem TWr47.middle {x:F} {a b c p q r g R M gamma P v: E} {d B m:ℤ}
    (h:TWr47 x a b c p q r d B m)
    (bn : b≠0) (qn : q≠0) (Mn : M≠0) (gn : g≠0) (γn : gamma≠0)
    (Rn : R≠0) (pn : P≠0) (γ0 : ord x gamma=0)
    (bEq : rationalOdd (b*v)=rationalOdd (b*p/q)+gamma*M*R/g*P)
    (bD:TOrd47 x (rationalDerivative (b*v)) (d+d%2)) :
    ord x g-ord x M-ord x R+min ((d+1)/2)
      ((ord x b+max (2*d) ((m+3*d+2*(d%2)+1)/2)-ord x q)/2)≤ ord x P := by
  let term := gamma*M*R/g*P
  have termN : term≠0 := mul_ne_zero
    (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn
  have left := odd_contact x (b*v) ((d+1)/2) (bD.we (by omega)).ws
  have right := odd_scaled_quotient x bn qn (h.p0.we
    (show max (2*d) ((m+3*d+2*(d%2)+1)/2)≤_ from by omega)).ws
  have sum : term=rationalOdd (b*v)+rationalOdd (b*p/q) := by
    have bb : rationalOdd (b*v)=rationalOdd (b*p/q)+term := bEq
    rw [bb,add_comm (rationalOdd (b*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have z := general_ord_add_lower x (sum ▸ termN) left right
  rw [←sum] at z
  unfold term at z
  rw [ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn,
    ord_div x (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn,
    ord_mul x (mul_ne_zero γn Mn) Rn,ord_mul x γn Mn,γ0,zero_add] at z
  omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTShift47

-- Source unit FourthTSlope47.lean
section UnitOfFourthTSlope47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary




open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

theorem t_slope47 (x:F) {a b c v M gamma Y₁ U H g R: E}
    (an:a≠0) (Mn:M≠0) (γn:gamma≠0) (γ0:ord x gamma=0) (yn:Y₁≠0)
    (Un:U≠0) (gn:g≠0)
    (slope:H=gamma^4*a*M^3*Y₁*U^4)
    (form:H=a*v^4+b*v^2+c) (re:R=g*U)
    {m k:ℤ} (vo:TOrd47 x v (-m)) (co:TOrd47 x c k) :
    4*(ord x g-ord x R) ≤ ord x Y₁ +
      max (ord x a+3*ord x M-k)
        (max (4*m+3*ord x M) (2*m+ord x a+3*ord x M-ord x b)) := by
  have hn : H≠0 := slope.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un)
  have f:=(((TOrd47.here x a).mul (vo.pow 4)).add
    ((TOrd47.here x b).mul (vo.pow 2))).add co
  rw [←form] at f
  have l:=f hn
  rw [slope,ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an)
    (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un),
    ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn,
    ord_mul x (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn),
    ord_mul x (pow_ne_zero 4 γn) an,ord_pow x γn,ord_pow x Mn,ord_pow x Un,γ0] at l
  rw [re,ord_mul x gn Un]
  omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTSlope47

-- Source unit FourthTInput47.lean
section UnitOfFourthTInput47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary



open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK


open B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47 B6407ExteriorNative
open B6407ExteriorHasse
attribute [local irreducible] Ndom
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}



structure TInput47 (D:KerD45Data) (t:K[X]) : Prop where
  tn:t≠0
  charges:t^3∣Mi D 2 ∧ t∣Mi D 1 ∧ ∃A B:K[X], D.gj 2=t^4*A ∧ D.gj 1=t^2*B ∧ t∣t.derivative*A ∧
    t∣t.derivative*B ∧ t∣t.derivative*D.gj 0
  clear:∀i,2≤ D.k i→ t.eval (BinaryIRSProfile.domain i)≠0

namespace TInput47
variable {t:K[X]} (f:TInput47 D t)

theorem at_node {i:I} (hi:D.k i=1) {x:L} (xi:x=jK (BinaryIRSProfile.domain i))
    (d:0< ord x (ext (planeMap t))) (f:TInput47 D t) :
    TOrd47 x (ext (planeMap (D.gj 0))) 1 := by
  rw [xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at d
  have tx: t.eval (BinaryIRSProfile.domain i)=0:=
    (rootMultiplicity_pos f.tn).mp (by omega)
  obtain ⟨_,_,a,b,ea,eb,_⟩:=f.charges
  have h:=native_shifted_slope_contact (D:=D) i
  rw [hi,show 2*1-1=1 by decide,pow_one,native_quartic_at_scalar,ea,eb] at h
  have e:=(dvd_iff_isRoot.mp h)
  simp only [IsRoot,eval_add,eval_mul,eval_pow,tx,zero_pow (by decide : (4:ℕ)≠0),
    zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add] at e
  intro ne
  have nn:D.gj 0≠0 := by intro z; rw [z,map_zero,map_zero] at ne; exact ne rfl
  have one:=(rootMultiplicity_pos nn).mpr e
  rw [xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
  omega

theorem at_site {x:L} {kind:TerminalSiteKind} (site:TerminalSiteAt D x kind)
    (d:0< ord x (ext (planeMap t))) (f:TInput47 D t) :
    kind.isNode=kind.lowAllowance ∧ kind.threeCredit=0 ∧
    ∃ B:ℤ,0≤ B ∧ B≤ kind.lowAllowance ∧ (kind=.one → B=1) ∧
      TOrd47 x (ext (planeMap (D.gj 0))) B := by
  have nh (i:I) (xi:x=jK (BinaryIRSProfile.domain i)) (hk:2≤ D.k i) : False := by
    rw [xi,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at d
    exact f.clear i hk ((rootMultiplicity_pos f.tn).mp (by omega))
  have c0:TOrd47 x (ext (planeMap (D.gj 0))) 0 :=
    fun _=>by rw [extended_polynomial_order]; positivity
  cases site with
  | high i xi hi _ => exact (nh i xi hi.ge).elim
  | exception i xi ex => exact (nh i xi ex.1.ge).elim
  | three i xi hi => exact (nh i xi (by omega)).elim
  | one i xi hi => exact ⟨rfl,rfl,1,by decide,by decide,fun _=>rfl,f.at_node hi xi d⟩
  | zero i xi hi => exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩
  | exterior h => exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩

end TInput47

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTInput47

-- Source unit FourthTNativeWr47.lean
section UnitOfFourthTNativeWr47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary



open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK


open B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47 B6407ExteriorNative
open B6407ExteriorHasse
attribute [local irreducible] Ndom
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}



namespace TInput47

theorem nz {u:K[X]} (pn:u≠0) : planeMap u≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr pn

theorem nzL {u:K[X]} (pn:u≠0) : ext (planeMap u)≠0 :=
  (_root_.map_ne_zero ext).mpr (nz pn)

theorem nL : ext (planeMap Ndom)≠0 := nzL (fun z=>by
  have h:=locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem wrD (D:KerD45Data) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative) :
    rationalDerivative (ext (planeMap (D.gj i))*ext (planeMap (D.gj j)))=ext (planeMap z)^2 := by
  rw [←map_mul,←map_mul,rationalDerivative_extend,rationalDerivative_algebraMap,
    ←e,map_pow,map_pow]

theorem wrV (s:KerD45Syzygy D) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative) :
    ext (planeMap z)^2*ext (planeValue s)=
      ext (planeMap (D.gj i))*ext (planeMap (Mi D j))+
      ext (planeMap (D.gj j))*ext (planeMap (Mi D i)) := by
  have h:=congrArg ext (native_plane_wronskian_product s i j)
  rw [←e] at h
  simpa only [Mi,map_add,map_mul,map_pow] using h

noncomputable def mpole (x:L) (v:EL) : ℤ := max 0 (-ord x v)

theorem mreg (x:L) (v:EL) : TOrd47 x v (-mpole x v) := by
  intro vn
  unfold mpole
  omega

theorem mp (x:L) (v:EL) (pos:0< mpole x v) : v≠0 ∧ ord x v= -mpole x v := by
  unfold mpole at pos ⊢
  refine ⟨?_,by omega⟩
  intro z
  rw [z,general_ord_zero] at pos
  omega

theorem wr47 {t:K[X]} (f:TInput47 D t) (s:KerD45Syzygy D) (bn:D.gj 1≠0) (qn:q≠0)
    (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
    (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (B:ℤ)
    (dp:0< ord x (ext (planeMap t))) (b0:0≤ B) (b1:B≤1)
    (fb:TOrd47 x (ext (planeMap (D.gj 0))) B) :
    let d:=ord x (ext (planeMap t))
    4*d+d%2≤ ord x (ext (planeMap (D.gj 2))) ∧
    2*d+d%2≤ ord x (ext (planeMap (D.gj 1))) ∧
    TOrd47 x (ext (planeMap (D.gj 0))) (max (d%2) B) ∧
    TOrd47 x (rationalDerivative (ext (planeMap (D.gj 1))*ext (planeValue s))) (d+d%2) ∧
    TWr47 x (ext (planeMap (D.gj 2))) (ext (planeMap (D.gj 1))) (ext (planeMap (D.gj 0)))
      (ext (planeMap p)) (ext (planeMap q)) (ext (planeMap r)) d B (mpole x (ext (planeValue s))) := by
  intro d
  obtain ⟨fa,fb',fc,fd,fe⟩:=tval47 x f.tn D.g2_ne_zero bn
    (miEven47 D x 2) (miEven47 D x 1) f.charges
  have mul {u:K[X]} {n:ℤ} (h:u=0 ∨ n≤ ord x (ext (planeMap u))) : TOrd47 x (ext (planeMap u)) n := by
    intro hn
    exact h.resolve_left (by intro z;rw [z,map_zero,map_zero] at hn;exact hn rfl)
  have f0:TOrd47 x (ext (planeMap (D.gj 0))) (max (d%2) B):=fun hn=>max_le (mul fc hn) (fb hn)
  refine ⟨fa,fb',f0,?_,?_⟩
  · rw [←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative]
    exact mul fe
  · exact twr47 x (nzL qn) dp b0 b1 fa fb' f0 (mul fd) (mul fe)
      (fun _=>by rw [extended_polynomial_order]; positivity) (le_max_left _ _) (mp x _)
      (wrD D 2 0 p p2) (wrD D 2 1 q q2) (wrD D 1 0 r r2)
      (wrV s 2 0 p p2) (wrV s 2 1 q q2) (wrV s 1 0 r r2)

end TInput47

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTNativeWr47

-- Source unit FourthTNative47.lean
section UnitOfFourthTNative47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary



open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK


open B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47 B6407ExteriorNative
open B6407ExteriorHasse
attribute [local irreducible] Ndom
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}



namespace TInput47

theorem price {t:K[X]} (f:TInput47 D t) (data:A.TerminalData B r) (p0:s.P0≠0)
    (bn:D.gj 1≠0) (qn:q≠0)
    (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
    (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (m:ℤ) (kind:TerminalSiteKind)
    (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)) :
    MovePrice47 0 (ord x (ext (planeMap t))) kind (data.pointNumbers x m) := by
  let d:=ord x (ext (planeMap t))
  have dn:0≤ d := by unfold d; rw [extended_polynomial_order]; positivity
  rcases eq_or_lt_of_le dn with dz|dp
  · unfold d at dz
    rw [←dz]
    exact MovePrice47.free pr
  obtain ⟨low,three,l,l0,li,one,cl⟩:=f.at_site site dp
  have l1:l≤1 := li.trans (by cases kind <;> decide)
  obtain ⟨aa,bb,cc,bd,h⟩:=f.wr47 s bn qn p2 q2 r2 x l dp l0 l1 cl
  let a:=ext (planeMap (D.gj 2))
  let b:=ext (planeMap (D.gj 1))
  let c:=ext (planeMap (D.gj 0))
  let q₀:=ext (planeMap q)
  let p₀:=ext (planeMap p)
  let r₀:=ext (planeMap r)
  let v:=ext (planeValue s)
  let k:=ext (nativeDeterminantValue p q r)
  let M:=ext (planeMap Ndom)
  let γ:=ext (planeMap (C A.gamma))
  let Y₁:=ext (planeMap (alphaY (C A.eta) B.num B.den))
  let U:=ext data.direction
  let H:=ext ((D.f1.map planeMap).eval (planeValue s))
  let n:=data.pointNumbers x m
  have Mn:M≠0:=nL
  have qn':q₀≠0:=nzL qn
  have kn:k≠0:=(_root_.map_ne_zero ext).mpr data.det_ne
  have kn' : M^2*k=p₀^2+q₀*r₀ := by
    unfold k nativeDeterminantValue
    rw [map_div₀,map_add,map_pow,map_mul,map_pow]
    exact mul_div_cancel₀ _ (pow_ne_zero _ Mn)
  have me:ord x M=kind.lowAllowance := site.site_values.1.trans low
  obtain ⟨k0,km,ka⟩:=h.det qn' Mn kn kn' l1
  have ke:ord x k=2*n.determinantRoot := pr.det_eq
  have γn:γ≠0 := nzL (C_ne_zero.mpr A.gamma_ne)
  have γz : ord x γ=0 := extended_constant_order x _
  have un:U≠0:=(_root_.map_ne_zero ext).mpr data.direction_ne
  have gn:ext (planeMap (A.secondG B))≠0:=nzL data.secondG_ne
  have yn:Y₁≠0:=nzL (alphaY_separable B.coprime).ne_zero
  have sl:H=γ^4*a*M^3*Y₁*U^4 := by
    simpa only [H,γ,a,M,Y₁,U,map_mul,map_pow] using congrArg ext data.slope_eq
  have form:H=a*v^4+b*v^2+c := by
    unfold H
    rw [(mapped_native_contact_forms s).1]
    simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
    rfl
  have re : ext R=ext (planeMap (A.secondG B))*U := by simpa only [U,map_mul] using congrArg ext data.R_eq
  have sp:=t_slope47 x (nzL D.g2_ne_zero) Mn γn γz yn un gn sl form re (mreg x v) cc
  have sh:=(native_shifted_quotient_nonzero s p0 q r q2 r2)
  have us:=h.shift Mn ((_root_.map_ne_zero ext).mpr sh) (by
    simp only [nativeShiftedQuotient,M,v,map_div₀,map_add,map_mul,map_pow]) (mreg x v)

  have pn:A.P≠0:=by
    intro z
    have eq:=A.cross_eq B
    rw [z] at eq
    exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.cross_ne)) eq.symm
  have gne:ext (planeMap A.G)≠0:=by
    have e:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
    intro z
    apply qn'
    unfold q₀
    rw [e,map_mul,map_pow,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
  have bd' : rationalOdd (b*v)=rationalOdd (b*p₀/q₀)+γ*M*ext R/ext (planeMap A.G)*ext A.P := by
    have bo:=congrArg ext (A.shifted_odd_plane_equations qn 0).2.1
    rw [mul_div_assoc b p₀ q₀]
    simpa only [b,v,p₀,q₀,γ,M,map_add,map_zero,mul_zero,add_zero,map_mul,map_div₀,←rationalOdd_extend] using bo
  have md:=h.middle (nzL bn) qn' Mn gne γn ((_root_.map_ne_zero ext).mpr data.R_ne)
    ((_root_.map_ne_zero ext).mpr pn) γz bd' bd
  have br:n.middle+kind.lowAllowance=ord x b := by
    change ord x b-ord x M+kind.lowAllowance=_
    rw [me,sub_add_cancel]
  have ad:ord x a=n.leading:=rfl
  have qd:ord x q₀=n.wronskianOrder:=rfl
  change 4*d+d%2≤ ord x a at aa
  change 2*d+d%2≤ ord x b at bb
  change 4*d+2*(d%2)≤ ord x k+2*ord x M at k0
  change _≤ ord x k+2*ord x M at km ka
  have pt:TPoint47 d kind n l (mpole x v):=by
    refine ⟨low,three,l0,li,one,dp,aa,?_,le_max_left _ _,h.q0,h.q1,?_,?_,?_,?_,?_,?_⟩
    · rw [br]; exact bb
    · rw [ke,me] at k0;omega
    · rw [ke,me] at km;exact km
    · rw [ke,me] at ka;rw [br];exact ka
    · change 4*(n.secondNumerator-n.firstDirection)≤ n.finalSource+
        max (n.leading+3*ord x M-max (d%2) l) (max (4*mpole x v+3*ord x M)
          (2*mpole x v+n.leading+3*ord x M-ord x b)) at sp
      rw [me,←br,show ∀z:ℤ, z+3*kind.lowAllowance-(n.middle+kind.lowAllowance)=
        z+2*kind.lowAllowance-n.middle from fun z=>by ring] at sp
      exact sp
    · rw [me] at us;exact us
    · rw [br]
      rw [me] at md;exact md
  exact pt.price pr

end TInput47

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthTNative47

-- Source unit FourthMoveEnvelope47.lean
section UnitOfFourthMoveEnvelope47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false

inductive GrowsMove47 (db dt degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop where
  | low0 (b0 : 4*zDen+32 ≤ degY)
      (row : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | low1 (b0 : 4*zDen+32 ≤ degY)
      (row : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | skip (b0 : 4*zDen+64 ≤ degY)
      (row : 572*524288-32*zDen+300*degY+1164*nThree ≤ 194*degK+600*degU+444*degR+1312*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | P4316ZOpenm0 (b0 : 4*zDen+32 ≤ degY)
      (row : 1189089024+1424*zDen+1006*degY+4684*nThree+5192*nOne ≤ 822*degK+2312*degU+580*degR+10388*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g0m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 444679378432+273996*zDen+346373*degY+1770984*nThree+1941420*nOne ≤ 326100*(degK-4*db-2*dt)+830532*(degU-db-dt)+404928*(degR-db)+3883560*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g0m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row : 444679378432-328212*zDen+346373*degY+1770984*nThree+1941420*nOne ≤ 476652*(degK-4*db-2*dt)+529428*(degU-db-dt)+103824*(degR-db)+3883560*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g1m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 28554916096+12916*zDen+88413*degY+142000*nThree+129428*nOne ≤ 21650*(degK-4*db-2*dt)+55512*(degU-db-dt)+24952*(degR-db)+207856*nLow)
      (row2 : 57258688768+20452*zDen+175410*degY+219400*nThree+238288*nOne ≤ 42418*(degK-4*db-2*dt)+112800*(degU-db-dt)+53448*(degR-db)+476572*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g1m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row : 28554916096-34316*zDen+88413*degY+142000*nThree+129428*nOne ≤ 33458*(degK-4*db-2*dt)+31896*(degU-db-dt)+1336*(degR-db)+207856*nLow)
      (row2 : 57258688768-79100*zDen+175410*degY+219400*nThree+238288*nOne ≤ 67306*(degK-4*db-2*dt)+63024*(degU-db-dt)+3672*(degR-db)+476572*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g2m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 88454650368+35100*zDen+76141*degY+592800*nThree+388284*nOne ≤ 63246*(degK-4*db-2*dt)+170280*(degU-db-dt)+85524*(degR-db)+605136*nLow)
      (row2 : 443571500544+154332*zDen+376766*degY+1645500*nThree+1787160*nOne ≤ 325590*(degK-4*db-2*dt)+831192*(degU-db-dt)+418056*(degR-db)+3574392*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g2m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row : 88454650368-106884*zDen+76141*degY+592800*nThree+388284*nOne ≤ 98742*(degK-4*db-2*dt)+99288*(degU-db-dt)+14532*(degR-db)+605136*nLow)
      (row2 : 443571500544-583236*zDen+376766*degY+1645500*nThree+1787160*nOne ≤ 509982*(degK-4*db-2*dt)+462408*(degU-db-dt)+49272*(degR-db)+3574392*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g3m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 28909408256+12500*zDen+88140*degY+197600*nThree+129428*nOne ≤ 20890*(degK-4*db-2*dt)+57264*(degU-db-dt)+27244*(degR-db)+201832*nLow)
      (row2 : 58039018496+22980*zDen+175670*degY+219400*nThree+238288*nOne ≤ 43008*(degK-4*db-2*dt)+111708*(degU-db-dt)+53204*(degR-db)+476660*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g3m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row : 28909408256-34348*zDen+88140*degY+197600*nThree+129428*nOne ≤ 32602*(degK-4*db-2*dt)+33840*(degU-db-dt)+3820*(degR-db)+201832*nLow)
      (row2 : 58039018496-74460*zDen+175670*degY+219400*nThree+238288*nOne ≤ 67368*(degK-4*db-2*dt)+62988*(degU-db-dt)+4484*(degR-db)+476660*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g4m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 5874804080800+2142800*zDen+2504852*degY+39520000*nThree+25885600*nOne ≤ 4361200*(degK-4*db-2*dt)+11062000*(degU-db-dt)+5412400*(degR-db)+40342400*nLow)
      (row2 : 5912807045600+2421600*zDen+4911116*degY+21940000*nThree+23828800*nOne ≤ 4361000*(degK-4*db-2*dt)+11050400*(degU-db-dt)+5380400*(degR-db)+47666000*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g4m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row : 5874804080800-7754800*zDen+2504852*degY+39520000*nThree+25885600*nOne ≤ 6835600*(degK-4*db-2*dt)+6113200*(degU-db-dt)+463600*(degR-db)+40342400*nLow)
      (row2 : 5912807045600-7168800*zDen+4911116*degY+21940000*nThree+23828800*nOne ≤ 6758600*(degK-4*db-2*dt)+6255200*(degU-db-dt)+585200*(degR-db)+47666000*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g5m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 29020726784+11148*zDen+87749*degY+197600*nThree+129428*nOne ≤ 21698*(degK-4*db-2*dt)+55528*(degU-db-dt)+26428*(degR-db)+201712*nLow)
      (row2 : 58582557696+24140*zDen+175701*degY+219400*nThree+238288*nOne ≤ 43250*(degK-4*db-2*dt)+111136*(degU-db-dt)+53352*(degR-db)+476572*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g5m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row : 29020726784-38100*zDen+87749*degY+197600*nThree+129428*nOne ≤ 34010*(degK-4*db-2*dt)+30904*(degU-db-dt)+1804*(degR-db)+201712*nLow)
      (row2 : 58582557696-72148*zDen+175701*degY+219400*nThree+238288*nOne ≤ 67322*(degK-4*db-2*dt)+62992*(degU-db-dt)+5208*(degR-db)+476572*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g6m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 29511638048+11512*zDen+87606*degY+197600*nThree+129428*nOne ≤ 21768*(degK-4*db-2*dt)+55388*(degU-db-dt)+27024*(degR-db)+201712*nLow)
      (row2 : 59069540540+23200*zDen+175234*degY+219400*nThree+238288*nOne ≤ 43490*(degK-4*db-2*dt)+110688*(degU-db-dt)+54048*(degR-db)+476604*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g6m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row : 29511638048-37064*zDen+87606*degY+197600*nThree+129428*nOne ≤ 33912*(degK-4*db-2*dt)+31100*(degU-db-dt)+2736*(degR-db)+201712*nLow)
      (row2 : 59069540540-73856*zDen+175234*degY+219400*nThree+238288*nOne ≤ 67754*(degK-4*db-2*dt)+62160*(degU-db-dt)+5520*(degR-db)+476604*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g7m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29499748864+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*(degK-4*db-2*dt)+55540*(degU-db-dt)+27112*(degR-db)+201656*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g7m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29499748864-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*(degK-4*db-2*dt)+31396*(degU-db-dt)+2968*(degR-db)+201656*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g8m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 29454975872+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*(degK-4*db-2*dt)+55540*(degU-db-dt)+27112*(degR-db)+201656*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g8m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row : 29454975872-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*(degK-4*db-2*dt)+31396*(degU-db-dt)+2968*(degR-db)+201656*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g9m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 29404097472+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*(degK-4*db-2*dt)+55540*(degU-db-dt)+27112*(degR-db)+201656*nLow)
      (row2 : 58881405312+24804*zDen+175659*degY+219400*nThree+238288*nOne ≤ 43336*(degK-4*db-2*dt)+110996*(degU-db-dt)+53812*(degR-db)+476604*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g9m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row : 29404097472-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*(degK-4*db-2*dt)+31396*(degU-db-dt)+2968*(degR-db)+201656*nLow)
      (row2 : 58881405312-70716*zDen+175659*degY+219400*nThree+238288*nOne ≤ 67216*(degK-4*db-2*dt)+63236*(degU-db-dt)+6052*(degR-db)+476604*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g10m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 29312516352+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*(degK-4*db-2*dt)+55540*(degU-db-dt)+27112*(degR-db)+201656*nLow)
      (row2 : 58768399872+24804*zDen+175659*degY+219400*nThree+238288*nOne ≤ 43336*(degK-4*db-2*dt)+110996*(degU-db-dt)+53812*(degR-db)+476604*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g10m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row : 29312516352-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*(degK-4*db-2*dt)+31396*(degU-db-dt)+2968*(degR-db)+201656*nLow)
      (row2 : 58768399872-70716*zDen+175659*degY+219400*nThree+238288*nOne ≤ 67216*(degK-4*db-2*dt)+63236*(degU-db-dt)+6052*(degR-db)+476604*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g11m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 29323094016+12068*zDen+87835*degY+189824*nThree+129428*nOne ≤ 21622*(degK-4*db-2*dt)+55624*(degU-db-dt)+26776*(degR-db)+207256*nLow)
      (row2 : 58782542848+25140*zDen+175856*degY+219400*nThree+238288*nOne ≤ 43256*(degK-4*db-2*dt)+111100*(degU-db-dt)+53420*(degR-db)+476548*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g11m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 29323094016-36028*zDen+87835*degY+189824*nThree+129428*nOne ≤ 33646*(degK-4*db-2*dt)+31576*(degU-db-dt)+2728*(degR-db)+207256*nLow)
      (row2 : 58782542848-70188*zDen+175856*degY+219400*nThree+238288*nOne ≤ 67088*(degK-4*db-2*dt)+63436*(degU-db-dt)+5756*(degR-db)+476548*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g12m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29501926432+12404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 21748*(degK-4*db-2*dt)+55372*(degU-db-dt)+26776*(degR-db)+201656*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g12m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row : 29501926432-35404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 33700*(degK-4*db-2*dt)+31468*(degU-db-dt)+2872*(degR-db)+201656*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g13m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 29451538432+12404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 21748*(degK-4*db-2*dt)+55372*(degU-db-dt)+26776*(degR-db)+201656*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g13m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 29451538432-35404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 33700*(degK-4*db-2*dt)+31468*(degU-db-dt)+2872*(degR-db)+201656*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g14m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 29452983328+11908*zDen+87734*degY+197600*nThree+129428*nOne ≤ 21744*(degK-4*db-2*dt)+55348*(degU-db-dt)+26824*(degR-db)+201624*nLow)
      (row2 : 29453040332+11908*zDen+87734*degY+109700*nThree+119144*nOne ≤ 21744*(degK-4*db-2*dt)+55348*(degU-db-dt)+26824*(degR-db)+238304*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g14m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row : 29452983328-36476*zDen+87734*degY+197600*nThree+129428*nOne ≤ 33840*(degK-4*db-2*dt)+31156*(degU-db-dt)+2632*(degR-db)+201624*nLow)
      (row2 : 29453040332-36476*zDen+87734*degY+109700*nThree+119144*nOne ≤ 33840*(degK-4*db-2*dt)+31156*(degU-db-dt)+2632*(degR-db)+238304*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g15m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 29304926208+11792*zDen+87775*degY+197600*nThree+129428*nOne ≤ 21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+201712*nLow)
      (row2 : 29365751808+11924*zDen+87779*degY+109700*nThree+119144*nOne ≤ 21718*(degK-4*db-2*dt)+55432*(degU-db-dt)+26748*(degR-db)+238336*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree
  | g15m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row : 29304926208-36688*zDen+87775*degY+197600*nThree+129428*nOne ≤ 33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+201712*nLow)
      (row2 : 29365751808-36460*zDen+87779*degY+109700*nThree+119144*nOne ≤ 33814*(degK-4*db-2*dt)+31240*(degU-db-dt)+2556*(degR-db)+238336*nLow) : GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthMoveEnvelope47

-- Source unit FourthMoveBook47.lean
section UnitOfFourthMoveBook47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

theorem move47_of_scores (t : Window) (d : FifthJet.Branch) (k : FifthJet.Trial)
    (db dt H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold : ℤ)
    (hk : 2*K=degK)
    (hc : 4*c ≤ 4*zDen+degY)
    (hl : Λ ≤ -H)
    (hx : 4*xT ≤ 8*zDen+degY)
    (hv : V ≤ FifthJet.Price d zDen degY)
    (hi : low ≤ nLow)
    (hzz : 0 ≤ zDen)
    (hs41 : 4*S ≤ 21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
    (h : Retained43 t d k → 0 ≤ (table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
      nThree low nOne joint Sold)
    (skip41 : t≠.h16 → d≠.z → k=.skip → 572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤ 194*degK+600*degU+444*degR+1312*nLow+0*256)
    (range : t.bound H) (hrange : t=.h512 → H=512 ∨ 1024≤ H)
    (minY : 4*zDen+2*H≤ degY)
    (caps : B6444Jet.Caps46 H zDen degY joint)
    (zscore : d=.z → 0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
    (all : ∀ (t' : ℤ) (P : Weight), Range43 t' H → (t'= -512 → zDen=0) → P.V=0 → 0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B →
      Valid45 t' gSpec45 P → 0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S) :
    GrowsMove47 db dt degR zDen degK degU degY nLow nOne nThree := by
  have hH : 16≤ H := by
    clear * - range
    cases t <;> simp only [Window.bound] at range <;> omega
  have hzeta : 4*zDen+32 ≤ degY := by linarith only [hH,minY]
  by_cases z : d=.z
  · have amount : 1189089024+1424*zDen+1006*degY+4684*nThree+5192*nOne ≤ 822*degK+2312*degU+580*degR+10388*nLow := by
      linarith only [hk,hc,hl,hx,hi,hH,zscore z]
    exact .P4316ZOpenm0 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
  by_cases t16 : t=.h16
  · specialize h ⟨z,t16⟩
    subst t
    cases d
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤ 240*degK+516*degU+292*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .low0 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
    · simp only [selected43,table,Weight.score] at h
      simp only [FifthJet.Price] at hv
      have amount : 568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤ 240*degK+508*degU+304*degR+2608*nLow := by
        linarith only [hk,hc,hl,hx,hi,hH,hzz,hv,h]
      exact .low1 (by exact_mod_cast hzeta) (by exact_mod_cast amount)
    · exact (z rfl).elim
  have h32 : 32≤ H := by
    clear * - range t16
    cases t <;> simp [Window.bound] at range t16 <;> omega
  by_cases ks : k=.skip
  · have amount : 572*524288-32*zDen+300*degY+1164*nThree ≤ 194*degK+600*degU+444*degR+1312*nLow := by linarith only [skip41 t16 z ks]
    have b : 4*zDen+64 ≤ degY := by linarith only [minY,h32]
    exact .skip (by exact_mod_cast b) (by exact_mod_cast amount)
  have sizes : H=32 ∨ H=64 ∨ H=128 ∨ H=256 ∨ H=512 ∨ 1024≤ H := by
    clear * - range h32 hrange
    cases t <;> simp [Window.bound] at range hrange <;> omega
  have high44 : (H=512 ∨ 1024≤ H) →
      (H=512 ∧ degY=1024 ∧ zDen=0 ∧ joint≤1) ∨
      (H=512 ∧ degY=2048 ∧ zDen=0 ∧ joint≤256) ∨
      (H=1024 ∧ degY=2048 ∧ zDen=0 ∧ joint≤1) ∨ 3072≤ degY := by
    clear * - caps minY hzz
    rintro (hh|hh)
    · have := caps.level512 hh
      omega
    by_cases h : H=1024
    · have := caps.level1024 h
      omega
    have := caps.pow (by omega)
    omega
  rcases sizes with hh|hh|hh|hh|hg
  · by_cases dy : degY≤15104
    · have cm := caps.level32 hh dy
      have paid := all 32 ⟨54350,69211,33744,39658,123500,6658,5220,0,0,0,147582,323630,161785,245980,2091⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4532Mid
      simp only [Weight.score] at paid
      have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 15104 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 444679378432+273996*zDen+346373*degY+1770984*nThree+1941420*nOne ≤ 326100*(degK-4*db-2*dt)+830532*(degU-db-dt)+404928*(degR-db)+3883560*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g0m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 444679378432-328212*zDen+346373*degY+1770984*nThree+1941420*nOne ≤ 476652*(degK-4*db-2*dt)+529428*(degU-db-dt)+103824*(degR-db)+3883560*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g0m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount)
    have dy : 15104≤ degY := le_of_not_ge dy
    have paid := all 32 ⟨10825,13878,6238,7378,24700,55,738,0,0,0,35500,51964,32357,0,492⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4532Big
    simp only [Weight.score] at paid
    have paidZ := all 32 ⟨21209,28200,13362,13941,49400,413,1154,0,0,0,54850,119143,59572,0,1037⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validGZ4732Big
    simp only [Weight.score] at paidZ
    have b0 : 4*zDen+64 ≤ degY := by linarith only [minY,hh]
    have b1 : 15104 ≤ degY := by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount : 28554916096+12916*zDen+88413*degY+142000*nThree+129428*nOne ≤ 21650*(degK-4*db-2*dt)+55512*(degU-db-dt)+24952*(degR-db)+207856*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      have amountZ : 57258688768+20452*zDen+175410*degY+219400*nThree+238288*nOne ≤ 42418*(degK-4*db-2*dt)+112800*(degU-db-dt)+53448*(degR-db)+476572*nLow := by
        linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh]
      exact .g1m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
    · rw [max_eq_right cut] at hs41
      have amount : 28554916096-34316*zDen+88413*degY+142000*nThree+129428*nOne ≤ 33458*(degK-4*db-2*dt)+31896*(degU-db-dt)+1336*(degR-db)+207856*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      have amountZ : 57258688768-79100*zDen+175410*degY+219400*nThree+238288*nOne ≤ 67306*(degK-4*db-2*dt)+63024*(degU-db-dt)+3672*(degR-db)+476572*nLow := by
        linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh]
      exact .g1m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
  · by_cases dy : degY≤8320 ∧ 3*joint≤8448+degY
    · obtain ⟨dy,cm⟩ := dy
      have paid := all 64 ⟨10541,14190,7127,7063,17266,912,662,0,0,0,49400,50428,32357,24314,493⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4564Mid
      simp only [Weight.score] at paid
      have paidZ := all 64 ⟨54265,69266,34838,36313,86161,4509,3322,0,0,0,137125,297866,148930,120574,2561⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validGZ4764Mid
      simp only [Weight.score] at paidZ
      have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 8320 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 88454650368+35100*zDen+76141*degY+592800*nThree+388284*nOne ≤ 63246*(degK-4*db-2*dt)+170280*(degU-db-dt)+85524*(degR-db)+605136*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 443571500544+154332*zDen+376766*degY+1645500*nThree+1787160*nOne ≤ 325590*(degK-4*db-2*dt)+831192*(degU-db-dt)+418056*(degR-db)+3574392*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g2m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
      · rw [max_eq_right cut] at hs41
        have amount : 88454650368-106884*zDen+76141*degY+592800*nThree+388284*nOne ≤ 98742*(degK-4*db-2*dt)+99288*(degU-db-dt)+14532*(degR-db)+605136*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 443571500544-583236*zDen+376766*degY+1645500*nThree+1787160*nOne ≤ 509982*(degK-4*db-2*dt)+462408*(degU-db-dt)+49272*(degR-db)+3574392*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g2m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
    have dy : 65536+zDen≤8*degY := (caps.level64_46 hh).resolve_left dy
    have paid := all 64 ⟨10445,14316,6811,6974,24700,412,656,0,0,0,49400,50458,32357,0,488⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG4564Big
    simp only [Weight.score] at paid
    have paidZ := all 64 ⟨21504,27927,13301,14374,49400,615,1316,0,0,0,54850,119165,59572,0,1015⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validGZ4764Big
    simp only [Weight.score] at paidZ
    have b0 : 4*zDen+128 ≤ degY := by linarith only [minY,hh]
    have b1 : 65536+zDen ≤ 8*degY := by exact dy
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    · rw [max_eq_left cut] at hs41
      have amount : 28909408256+12500*zDen+88140*degY+197600*nThree+129428*nOne ≤ 20890*(degK-4*db-2*dt)+57264*(degU-db-dt)+27244*(degR-db)+201832*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      have amountZ : 58039018496+22980*zDen+175670*degY+219400*nThree+238288*nOne ≤ 43008*(degK-4*db-2*dt)+111708*(degU-db-dt)+53204*(degR-db)+476660*nLow := by
        linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh]
      exact .g3m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
    · rw [max_eq_right cut] at hs41
      have amount : 28909408256-34348*zDen+88140*degY+197600*nThree+129428*nOne ≤ 32602*(degK-4*db-2*dt)+33840*(degU-db-dt)+3820*(degR-db)+201832*nLow := by
        linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
      have amountZ : 58039018496-74460*zDen+175670*degY+219400*nThree+238288*nOne ≤ 67368*(degK-4*db-2*dt)+62988*(degU-db-dt)+4484*(degR-db)+476660*nLow := by
        linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh]
      exact .g3m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
  · rcases caps.level128_46 hh with ⟨dy,cm⟩|dy
    · have paid := all 128 ⟨21806,27655,13531,14534,49400,1057,1324,0,0,0,98800,100856,64714,63493,1031⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45128Mid
      simp only [Weight.score] at paid
      have paidZ := all 128 ⟨21805,27626,13451,14787,49400,1205,1455,0,0,0,54850,119165,59572,53519,999⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validGZ47128Mid
      simp only [Weight.score] at paidZ
      have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
      have b1 : degY ≤ 4352 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 5874804080800+2142800*zDen+2504852*degY+39520000*nThree+25885600*nOne ≤ 4361200*(degK-4*db-2*dt)+11062000*(degU-db-dt)+5412400*(degR-db)+40342400*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 5912807045600+2421600*zDen+4911116*degY+21940000*nThree+23828800*nOne ≤ 4361000*(degK-4*db-2*dt)+11050400*(degU-db-dt)+5380400*(degR-db)+47666000*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g4m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
      · rw [max_eq_right cut] at hs41
        have amount : 5874804080800-7754800*zDen+2504852*degY+39520000*nThree+25885600*nOne ≤ 6835600*(degK-4*db-2*dt)+6113200*(degU-db-dt)+463600*(degR-db)+40342400*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 5912807045600-7168800*zDen+4911116*degY+21940000*nThree+23828800*nOne ≤ 6758600*(degK-4*db-2*dt)+6255200*(degU-db-dt)+585200*(degR-db)+47666000*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g4m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
    · have paid := all 128 ⟨10849,13882,6607,7231,24700,278,659,0,0,0,49400,50428,32357,0,513⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45128Big
      simp only [Weight.score] at paid
      have paidZ := all 128 ⟨21625,27784,13338,14596,49400,836,1394,0,0,0,54850,119143,59572,0,1003⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validGZ47128Big
      simp only [Weight.score] at paidZ
      have b0 : 4*zDen+256 ≤ degY := by linarith only [minY,hh]
      have b1 : 4608 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 29020726784+11148*zDen+87749*degY+197600*nThree+129428*nOne ≤ 21698*(degK-4*db-2*dt)+55528*(degU-db-dt)+26428*(degR-db)+201712*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        have amountZ : 58582557696+24140*zDen+175701*degY+219400*nThree+238288*nOne ≤ 43250*(degK-4*db-2*dt)+111136*(degU-db-dt)+53352*(degR-db)+476572*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh]
        exact .g5m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
      · rw [max_eq_right cut] at hs41
        have amount : 29020726784-38100*zDen+87749*degY+197600*nThree+129428*nOne ≤ 34010*(degK-4*db-2*dt)+30904*(degU-db-dt)+1804*(degR-db)+201712*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        have amountZ : 58582557696-72148*zDen+175701*degY+219400*nThree+238288*nOne ≤ 67322*(degK-4*db-2*dt)+62992*(degU-db-dt)+5208*(degR-db)+476572*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh]
        exact .g5m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
  · rcases caps.level256 hh with ⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,zz,cm⟩|⟨dy,cm⟩|⟨dy,zz,cm⟩|dy
    · have paid := all 256 ⟨10884,13847,6756,7316,24700,568,696,0,0,0,49400,50428,32357,49400,506⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45256One
      simp only [Weight.score] at paid
      have paidZ := all 256 ⟨21745,27672,13512,14654,49400,1135,1392,0,0,0,54850,119151,59572,67025,1011⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validGZ47256One
      simp only [Weight.score] at paidZ
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=512 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 29511638048+11512*zDen+87606*degY+197600*nThree+129428*nOne ≤ 21768*(degK-4*db-2*dt)+55388*(degU-db-dt)+27024*(degR-db)+201712*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 59069540540+23200*zDen+175234*degY+219400*nThree+238288*nOne ≤ 43490*(degK-4*db-2*dt)+110688*(degU-db-dt)+54048*(degR-db)+476604*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g6m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
      · rw [max_eq_right cut] at hs41
        have amount : 29511638048-37064*zDen+87606*degY+197600*nThree+129428*nOne ≤ 33912*(degK-4*db-2*dt)+31100*(degU-db-dt)+2736*(degR-db)+201712*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 59069540540-73856*zDen+175234*degY+219400*nThree+238288*nOne ≤ 67754*(degK-4*db-2*dt)+62160*(degU-db-dt)+5520*(degR-db)+476604*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g6m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
    · have paid := all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45256Two
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1024 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 29499748864+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*(degK-4*db-2*dt)+55540*(degU-db-dt)+27112*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g7m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 29499748864-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*(degK-4*db-2*dt)+31396*(degU-db-dt)+2968*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g7m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45256Three
      simp only [Weight.score] at paid
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1536 := by exact dy
      have b2 : zDen=256 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 29454975872+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*(degK-4*db-2*dt)+55540*(degU-db-dt)+27112*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g8m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 29454975872-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*(degK-4*db-2*dt)+31396*(degU-db-dt)+2968*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g8m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45256Four
      simp only [Weight.score] at paid
      have paidZ := all 256 ⟨21668,27749,13453,14689,49400,1046,1437,0,0,0,54850,119151,59572,39238,995⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validGZ47256Four
      simp only [Weight.score] at paidZ
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 29404097472+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*(degK-4*db-2*dt)+55540*(degU-db-dt)+27112*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 58881405312+24804*zDen+175659*degY+219400*nThree+238288*nOne ≤ 43336*(degK-4*db-2*dt)+110996*(degU-db-dt)+53812*(degR-db)+476604*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g9m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
      · rw [max_eq_right cut] at hs41
        have amount : 29404097472-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*(degK-4*db-2*dt)+31396*(degU-db-dt)+2968*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 58881405312-70716*zDen+175659*degY+219400*nThree+238288*nOne ≤ 67216*(degK-4*db-2*dt)+63236*(degU-db-dt)+6052*(degR-db)+476604*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g9m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
    · have paid := all 256 ⟨10832,13885,6778,7296,24700,569,696,0,0,0,49400,50414,32357,31799,503⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45256Five
      simp only [Weight.score] at paid
      have paidZ := all 256 ⟨21668,27749,13453,14689,49400,1046,1437,0,0,0,54850,119151,59572,39238,995⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validGZ47256Five
      simp only [Weight.score] at paidZ
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2560 := by exact dy
      have b2 : zDen=512 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 29312516352+11768*zDen+87668*degY+197600*nThree+129428*nOne ≤ 21664*(degK-4*db-2*dt)+55540*(degU-db-dt)+27112*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 58768399872+24804*zDen+175659*degY+219400*nThree+238288*nOne ≤ 43336*(degK-4*db-2*dt)+110996*(degU-db-dt)+53812*(degR-db)+476604*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g10m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
      · rw [max_eq_right cut] at hs41
        have amount : 29312516352-36520*zDen+87668*degY+197600*nThree+129428*nOne ≤ 33736*(degK-4*db-2*dt)+31396*(degU-db-dt)+2968*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 58768399872-70716*zDen+175659*degY+219400*nThree+238288*nOne ≤ 67216*(degK-4*db-2*dt)+63236*(degU-db-dt)+6052*(degR-db)+476604*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g10m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
    · have paid := all 256 ⟨10811,13906,6694,7288,24700,444,698,0,0,0,47456,51814,32357,0,501⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG45256Big
      simp only [Weight.score] at paid
      have paidZ := all 256 ⟨21628,27775,13355,14674,49400,891,1435,0,0,0,54850,119137,59572,0,993⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validGZ47256Big
      simp only [Weight.score] at paidZ
      have b0 : 4*zDen+512 ≤ degY := by linarith only [minY,hh]
      have b1 : 3072 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 29323094016+12068*zDen+87835*degY+189824*nThree+129428*nOne ≤ 21622*(degK-4*db-2*dt)+55624*(degU-db-dt)+26776*(degR-db)+207256*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        have amountZ : 58782542848+25140*zDen+175856*degY+219400*nThree+238288*nOne ≤ 43256*(degK-4*db-2*dt)+111100*(degU-db-dt)+53420*(degR-db)+476548*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh]
        exact .g11m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
      · rw [max_eq_right cut] at hs41
        have amount : 29323094016-36028*zDen+87835*degY+189824*nThree+129428*nOne ≤ 33646*(degK-4*db-2*dt)+31576*(degU-db-dt)+2728*(degR-db)+207256*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        have amountZ : 58782542848-70188*zDen+175856*degY+219400*nThree+238288*nOne ≤ 67088*(degK-4*db-2*dt)+63436*(degU-db-dt)+5756*(degR-db)+476548*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh]
        exact .g11m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
  · rcases high44 hg with ⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|⟨hh,dy,zz,cm⟩|dy
    · have paid := all (-512) ⟨10874,13843,6694,7373,24700,508,726,0,0,0,49400,50414,32357,49400,498⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl (by decide) validG45512One
      simp only [Weight.score] at paid
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=1024 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 29501926432+12404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 21748*(degK-4*db-2*dt)+55372*(degU-db-dt)+26776*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g12m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 29501926432-35404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 33700*(degK-4*db-2*dt)+31468*(degU-db-dt)+2872*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g12m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all (-512) ⟨10874,13843,6694,7373,24700,508,726,0,0,0,49400,50414,32357,49400,498⟩ (by simpa [Range43] using hh) (fun _ => zz) rfl (by decide) validG45512Two
      simp only [Weight.score] at paid
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 29451538432+12404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 21748*(degK-4*db-2*dt)+55372*(degU-db-dt)+26776*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g13m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
      · rw [max_eq_right cut] at hs41
        have amount : 29451538432-35404*zDen+87834*degY+197600*nThree+129428*nOne ≤ 33700*(degK-4*db-2*dt)+31468*(degU-db-dt)+2872*(degR-db)+201656*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        exact .g13m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount)
    · have paid := all 1024 ⟨10872,13837,6706,7337,24700,482,702,0,0,0,49400,50406,32357,49400,504⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validG451024One
      simp only [Weight.score] at paid
      have paidZ := all 1024 ⟨10872,13837,6706,7337,24700,482,702,0,0,0,27425,59576,29786,35149,504⟩ (by simpa [Range43] using hh) (fun h => by omega) rfl (by decide) validGZ471024One
      simp only [Weight.score] at paidZ
      have b0 : 4*zDen+2048 ≤ degY := by linarith only [minY,hh]
      have b1 : degY=2048 := by exact dy
      have b2 : zDen=0 := by exact zz
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 29452983328+11908*zDen+87734*degY+197600*nThree+129428*nOne ≤ 21744*(degK-4*db-2*dt)+55348*(degU-db-dt)+26824*(degR-db)+201624*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 29453040332+11908*zDen+87734*degY+109700*nThree+119144*nOne ≤ 21744*(degK-4*db-2*dt)+55348*(degU-db-dt)+26824*(degR-db)+238304*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g14m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
      · rw [max_eq_right cut] at hs41
        have amount : 29452983328-36476*zDen+87734*degY+197600*nThree+129428*nOne ≤ 33840*(degK-4*db-2*dt)+31156*(degU-db-dt)+2632*(degR-db)+201624*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh,cm]
        have amountZ : 29453040332-36476*zDen+87734*degY+109700*nThree+119144*nOne ≤ 33840*(degK-4*db-2*dt)+31156*(degU-db-dt)+2632*(degR-db)+238304*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh,cm]
        exact .g14m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast b2) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
    · have hh : 512≤ H := by clear * - hg;omega
      have paid := all 0 ⟨10857,13874,6677,7296,24700,420,694,0,0,0,49400,50428,32357,0,505⟩ (by simpa [Range43] using hg) (fun h => by omega) rfl (by decide) validG45512Big
      simp only [Weight.score] at paid
      have paidZ := all 0 ⟨10859,13858,6687,7315,24700,437,698,0,0,0,27425,59584,29786,0,504⟩ (by simpa [Range43] using hg) (fun h => by omega) rfl (by decide) validGZ47512Big
      simp only [Weight.score] at paidZ
      have b0 : 4*zDen+1024 ≤ degY := by linarith only [minY,hh]
      have b1 : 3072 ≤ degY := by exact dy
      rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
      · rw [max_eq_left cut] at hs41
        have amount : 29304926208+11792*zDen+87775*degY+197600*nThree+129428*nOne ≤ 21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+201712*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        have amountZ : 29365751808+11924*zDen+87779*degY+109700*nThree+119144*nOne ≤ 21718*(degK-4*db-2*dt)+55432*(degU-db-dt)+26748*(degR-db)+238336*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh]
        exact .g15m0 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)
      · rw [max_eq_right cut] at hs41
        have amount : 29304926208-36688*zDen+87775*degY+197600*nThree+129428*nOne ≤ 33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+201712*nLow := by
          linarith only [hk,hc,hl,hx,hi,paid,hs41,hh]
        have amountZ : 29365751808-36460*zDen+87779*degY+109700*nThree+119144*nOne ≤ 33814*(degK-4*db-2*dt)+31240*(degU-db-dt)+2556*(degR-db)+238336*nLow := by
          linarith only [hk,hc,hl,hx,hi,paidZ,hs41,hh]
        exact .g15m1 (by exact_mod_cast b0) (by exact_mod_cast b1) (by exact_mod_cast amount) (by exact_mod_cast amountZ)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitOfFourthMoveBook47

-- Source unit FourthMoveCharge47.lean
section UnitOfFourthMoveCharge47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary



def MoveCharge47 (db dt:ℤ) (kind:TerminalSiteKind) (n:TerminalPointNumbers) : Prop := ∀
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (t : ℤ) (bc : ℤ) (V : ℤ)
    (S : ℤ) (P : Weight) (pzero : P.V=0) (val : Valid45 t gSpec45 P) (plus:0≤ P.A ∧ 0≤ P.B ∧ P.C≤ P.B)
    (range : Range43 t ((2^j : ℕ) : ℤ)) (bc0 : 0 ≤ bc) (bci : bc ≤ kind.lowAllowance) (bcz:kind=.zero → bc=0)
    (so : 4*kind.threeCredit-3*kind.lowAllowance+bc ≤ n.resultantDirection)
    (hsp : t= -512 → n.secondDenominator=0),
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    let G := n.secondNumerator
    let K := n.determinantRoot
    let e := n.finalSource
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    -H ≤ Λ → (b % 2 = 0 → 0 ≤ Λ) →
    -2 ≤ h → (G = 0 → 4 ∣ b → 0 ≤ h) → (4 ∣ b → -1 ≤ h) →
    (G = H → 0 < b → b % 4 = 1 → 0 ≤ h) →
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
    0 ≤ P.score (K-2*db-dt) (r-db-dt) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)


theorem MovePrice47.charge {db dt:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (pr:MovePrice47 db dt kind n) : MoveCharge47 db (2*dt) kind n := by
  intro j hj b Λ h c t bc V S P pzero val plus range bc0 bci bcz so hsp
  simpa only [mul_add,sub_add_eq_sub_sub] using
    pr j hj b Λ h c t bc V S P pzero val plus range bc0 bci bcz so hsp

theorem Point39.move_full47 {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (db:ℤ) (raw:MoveRaw47 db kind n)
    (j : ℕ) (hj : 4 ≤ j)
    (b Λ h c : ℤ) (t : ℤ) (bc : ℤ) (V : ℤ)
    (S : ℤ) (P : Weight) (pzero : P.V=0) (val : Valid45 t gSpec45 P) (plus:0≤ P.A ∧ 0≤ P.B)
    (range : Range43 t ((2^j : ℕ) : ℤ)) (bc0 : 0 ≤ bc) (bci : bc ≤ kind.lowAllowance)
    (so : 4*kind.threeCredit-3*kind.lowAllowance+bc ≤ n.resultantDirection)
    (hsp : t= -512 → n.secondDenominator=0) :
    let H : ℤ := ((2 ^ j : ℕ) : ℤ)
    let r := 2 * n.terminalDenominator + n.finalSource
    let w := n.secondNumerator - n.firstDirection
    let δ := kind.lowAllowance
    let v := kind.threeCredit
    let G := n.secondNumerator
    let K := n.determinantRoot
    let e := n.finalSource
    H ∣ G → H ∣ n.secondDenominator →
    c = G - H * ((G / H) % 2) →
    H * b = 4 * (n.secondDenominator + K - r + w) →
    -H ≤ Λ → (b % 2 = 0 → 0 ≤ Λ) →
    -2 ≤ h → (G = 0 → 4 ∣ b → 0 ≤ h) → (4 ∣ b → -1 ≤ h) →
    (G = H → 0 < b → b % 4 = 1 → 0 ≤ h) →
    FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b (min 0 b) S →
    (0 < G → 0 < n.leading + 2 * G - w - r → 0 < G + n.firstDenominator - n.crossPolynomial →
      b = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
        4 * min (n.leading + 2 * G - w - r) (G + n.firstDenominator - n.crossPolynomial) ≤ H * ν ∧
        H * (ν - ν % 2) ≤ Λ ∧ ν - 2 ≤ h ∧ (4 ≤ ν → 3 ≤ h) ∧
        FifthJet.Trial.Table45 (G/H) (n.secondDenominator/H) b ν S) →
    0 ≤ P.score (K-2*db-n.leading) (r-db-n.leading) (w+db) G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S) := by
  intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear

  obtain ⟨dK,dr,dw,de⟩:=raw.paid pr
  change K-2*db=_ at dK
  change r-db=_ at dr
  change w+db=_ at dw
  change e=0 at de
  have d0 : δ=0 := raw.low
  have v0 : v=0 := raw.three
  have g0 : G=0 := raw.noG
  have i0 : bc=0 := by change bc≤δ at bci;omega
  have h0 := hh0 g0
  rw [g0] at fresh hc
  rw [dK,dr,dw,g0,de,d0,v0,i0]
  have hzd:=pr.second_denominator_nonneg
  obtain ⟨hH,h16,_,_⟩:=H_properties j hj
  change 16≤ H at hH
  change 16∣H at h16
  have c0 : c=0 := by simpa using hc
  have hX : -2*H≤ H*h := by nlinarith only [hH,hh]
  have q : Point6435 0 0 0 0 0 0 0 H 0 c Λ (H*h) :=
    ⟨hH,c0.ge,hL,hX,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide⟩
  have zz:=zero45 (0-0+0) hH hzd hzdiv
    (by linarith only [hb,dK,dr,dw]) hL0 h0 fresh
  have v := val.zero (b:=0) q range (by decide) (by decide) (by decide)
    (by decide) hzd hsp (Int.emod_eq_zero_of_dvd h16) (by decide) (by decide)
    (by decide) (by decide) zz

  simp only [Weight.score,Weight.localPrice,pzero,ite_self,mul_zero,zero_mul,zero_add,sub_self] at v ⊢
  linarith only [v]

theorem MoveRaw47.charge {db:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    (raw:MoveRaw47 db kind n) (pr:TerminalPointRows kind n) : MoveCharge47 db n.leading kind n := by
  intro j hj b Λ h c t bc V S P pzero val plus range bc0 bci bcz so hsp
  exact Point39.move_full47 pr db raw j hj b Λ h c t bc V S P pzero val
    ⟨plus.1,plus.2.1⟩ range bc0 bci so hsp

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}


def ChargeSupport47 (data:A.TerminalData B r) (cut pole:K[X]) : Prop :=
  ∀ (x:L) (m:ℤ) (kind:TerminalSiteKind), TerminalSiteAt D x kind →
    TerminalPointRows kind (data.pointNumbers x m) →
    MoveCharge47 (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole))) kind (data.pointNumbers x m)


end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthMoveCharge47

-- Source unit FourthMoveGlobal47.lean
section UnitOfFourthMoveGlobal47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

private lemma nzK (f : K[X]) (h : f ≠ 0) : planeMap f ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem native_terminal_window_move47
    (data : A.TerminalData B r) (cut pole:K[X]) (cn:cut≠0) (pn:pole≠0) (moved:ChargeSupport47 data cut pole) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 469000)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0) (df : (J * e).derivative ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (C₄ root : EL) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : wall1NormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
    (hdr : rationalDerivative root ≠ 0)
    (hRn : hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom ≠ 0)
    (t : Point39.Window) (range : t.bound ((2^j:ℕ):ℤ))
    (tnsp : t≠.sp)
    (hrange : t=.h512 → ((2^j:ℕ):ℤ)=512 ∨ 1024≤((2^j:ℕ):ℤ))
    (nonzero45 : ¬ FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root) :
    let degR : ℚ := spatialDegree R
    let zDen : ℚ := (B.den.natDegree : ℤ)
    let degK : ℚ := spatialDegree (nativeDeterminantValue p q r)
    let degY : ℚ := ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
    let degU : ℚ := (spatialDegree A.P : ℚ) + (spatialDegree B.next : ℚ) + degY
    let nLow : ℚ := ((D.n0 + D.n1 : ℕ) : ℤ)
    let nOne : ℚ := (D.n1 : ℤ)
    let nThree : ℚ := (D.n3 : ℤ)
    GrowsMove47 (cut.natDegree:ℚ) (pole.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree := by
  let H : ℤ := ((2 ^ j : ℕ) : ℤ)
  let JL := J.map jK
  let eL := e.map jK
  let P := (ratModel root).num
  let Q := (ratModel root).denom
  let Rexpr := hasseR JL eL P Q
  let log := rationalDerivative root / root
  have hjK : Function.Injective jK := (algebraMap K L).injective
  have hJnL : JL ≠ 0 := (Polynomial.map_ne_zero_iff hjK).mpr Jn
  have lift (w : E) (wn : w ≠ 0) : ext w ≠ 0 := (_root_.map_ne_zero ext).mpr wn
  have rn : root ≠ 0 := fun hz => hdr (by
    rw [hz, ← map_zero (algebraMap L[X] EL), rationalDerivative_algebraMap, derivative_zero, map_zero])
  have hr1 : root + 1 ≠ 0 := fun hz => hdr (by
    have h1 : root = 1 := (eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
    rw [h1, ← map_one (algebraMap L[X] EL), rationalDerivative_algebraMap, derivative_one, map_zero])
  obtain ⟨hPn, hQn, hcopPQ, hord_root, hlog_rel, _, rootPlus⟩ := ratModel_root_relations root rn
  obtain ⟨hWn, hord_log⟩ := hlog_rel hdr
  let gV := ext (planeMap (A.secondG B))
  let rV := ext R
  let kV := ext A.terminalK
  let dV := ext (A.terminalD B)
  let yV := ext (A.terminalY B)
  let zV := ext (planeMap B.den)
  have hHpos : 0 < H := by unfold H; positivity
  have henL : eL ≠ 0 := (Polynomial.map_ne_zero_iff hjK).mpr en
  have dfL : (JL * eL).derivative ≠ 0 := by
    unfold JL eL
    rw [← Polynomial.map_mul, derivative_map]
    exact (Polynomial.map_ne_zero_iff hjK).mpr df
  have copL (x : L) (hx : (JL.rootMultiplicity x : ℤ)=1) : (eL.rootMultiplicity x : ℤ)=0 := by
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    have hg : (data.pointNumbers x m).secondNumerator = H * (JL.rootMultiplicity x : ℤ) := by
      change ord x (ext (planeMap (A.secondG B))) = _
      rw [gPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ Jn)), extended_polynomial_order]
    have he : (data.pointNumbers x m).secondDenominator = H * (eL.rootMultiplicity x : ℤ) := by
      change ord x (ext (planeMap B.den)) = _
      rw [dPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ en)), extended_polynomial_order]
    rw [hx,mul_one] at hg
    have nz : (data.pointNumbers x m).secondNumerator ≠ 0 := by omega
    have h0 : (data.pointNumbers x m).secondDenominator = 0 := by
      rcases pr.coprime_second with h|h <;> omega
    rw [h0] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
  have denL : (B.den.natDegree : ℤ) = H*(eL.natDegree:ℤ) := by
    unfold eL H
    rw [dPow, natDegree_pow, natDegree_map_eq_of_injective hjK, Nat.cast_mul]
  have minY43 : 2*2^j + 4 * B.den.natDegree ≤ (alphaY (C A.eta) B.num B.den).natDegree := by
    have hj := A.locator_height_le_6422 B bn width j J e gPow dPow
    obtain ⟨low, high, ld, _, split⟩ := native_locator_exact_split j hj
    have deg := A.locator_degree_exact_6422 B j J e gPow dPow low high ld split
    rw [deg]
    exact le_max_left _ _
  have minY : 4 * B.den.natDegree ≤ (alphaY (C A.eta) B.num B.den).natDegree :=
    (Nat.le_add_left _ _).trans minY43
  let Y41 := ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
  have Y41n : 0 ≤ Y41 := by clear * - minY Y41;unfold Y41;omega
  have capsL (i : ℕ) :
      4*H*((eL*hasseDeriv i JL + JL*hasseDeriv i eL).natDegree:ℤ) ≤
      8*(B.den.natDegree:ℤ)+Y41 := by
    change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ) ≤ _
    rw [hasseD_map,natDegree_map_eq_of_injective hjK]
    have h := Int.ofNat_le.mpr (second_ratio_hasseD_cap41 A B j J e gPow dPow i minY)
    simp only [Nat.cast_add,Nat.cast_mul] at h
    unfold H Y41
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have hdeg39 : eL.natDegree ≤ JL.natDegree := by
    unfold eL JL
    rw [natDegree_map_eq_of_injective hjK, natDegree_map_eq_of_injective hjK]
    have dg := (A.second_G_degree B bn width).2
    rw [gPow, dPow, natDegree_pow, natDegree_pow] at dg
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ j)
    omega
  obtain ⟨mode,jet,jetNZ,jetCap0,jetLocal,sel,W,Wn,capW,atW,R2,R2nz,cap20,at2⟩ :=
    FifthJet.Trial.native_certificate41 JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
      Y41 hHpos denL Y41n capsL hdeg39
  obtain ⟨Wg,Wgn,capG,atG⟩ :=
    (FifthJet.Trial.native_certificate45 JL eL hJnL henL dfL copL root rn hr1 H (B.den.natDegree:ℤ)
      Y41 hHpos denL Y41n capsL hdeg39).resolve_left nonzero45
  have jetCap : H*spatialDegree jet ≤ FifthJet.Price mode (B.den.natDegree:ℤ)
      ((alphaY (C A.eta) B.num B.den).natDegree:ℤ) := by
    refine jetCap0.trans ?_
    clear * - mode Y41
    unfold Y41
    cases mode <;> simp only [FifthJet.Price] <;> omega
  have cap2 : 4*H*spatialDegree R2 ≤ 3*(8*(B.den.natDegree:ℤ)+
      ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) := by
    refine cap20.trans ?_
    clear * - Y41
    unfold Y41
    omega
  let dp := ext (planeMap pole)
  let dc := ext (planeMap cut)
  let sites : Finset L :=
    terminalSupport dp ∪ terminalSupport dc ∪
    terminalSupport zV ∪
    ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
    ((terminalSupport yV ∪ terminalSupport log) ∪ ((terminalSupport Rexpr ∪ terminalSupport root) ∪ alphaThreeSites D)) ∪
    orderOneSites D ∪ terminalSupport jet ∪ terminalSupport W ∪ terminalSupport R2 ∪ terminalSupport Wg
  have hsub_dp : terminalSupport dp ⊆ sites := by intro x hx; simp [sites,hx]
  have hdP : spatialDegree dp = (pole.natDegree:ℤ) := by
    unfold dp
    rw [spatialDegree_extend _ _ (nzK _ pn),spatialDegree_algebraMap]
  have hsub_dc : terminalSupport dc ⊆ sites := by intro x hx; simp [sites,hx]
  have hdC : spatialDegree dc = (cut.natDegree:ℤ) := by
    unfold dc
    rw [spatialDegree_extend _ _ (nzK _ cn),spatialDegree_algebraMap]
  have hsub_Wg : terminalSupport Wg ⊆ sites := by intro x hx; simp [sites,hx]
  have hsub_2 : terminalSupport R2 ⊆ sites := by intro x hx; simp [sites,hx]
  have hsub_W : terminalSupport W ⊆ sites := by intro x hx; simp [sites,hx]
  have hsub_z : terminalSupport zV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_g : terminalSupport gV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_r : terminalSupport rV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_k : terminalSupport kV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_d : terminalSupport dV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_y : terminalSupport yV ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_log : terminalSupport log ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_R : terminalSupport Rexpr ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_root : terminalSupport root ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_th : alphaThreeSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_jet : terminalSupport jet ⊆ sites := by intro x hx; simp [sites, hx]
  have hsub_one : orderOneSites D ⊆ sites := by intro x hx; simp [sites, hx]
  have hpoint : ∀ x ∈ sites,
      (Point39.Retained43 t mode sel → 0 ≤ (Point39.table t mode (Point39.selected43 t)).score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x W)) ∧
      (mode=.z →
        0 ≤ 411*(ord x kV)+578*(2 * ord x dV + ord x yV)-145*(ord x gV - ord x rV)-
          422*(ord x gV)-299*(ord x yV)+169*(terminalDerivativeCharge j J x)+60*(H * ord x log)+
          21*(H * (ord x Rexpr - |ord x root|))-1171*(alphaThreeCredit D x)+
          2597*(squarePolarAllowance D x)-1298*(orderOneCredit D x)) ∧
      (∀ (t' : ℤ) (P' : Point39.Weight), Point39.Range43 t' H → (t'= -512 → (B.den.natDegree:ℤ)=0) →
        P'.V=0 → 0≤ P'.A ∧ 0≤ P'.B ∧ P'.C≤ P'.B → Point39.Valid45 t' Point39.gSpec45 P' →
      0 ≤ P'.score (ord x kV-2*ord x dc-ord x dp) (2 * ord x dV + ord x yV-ord x dc-ord x dp) (ord x gV - ord x rV+ord x dc)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)) ∧
      (t≠.h16 → mode≠.z → sel=.skip →
      0 ≤ Point39.twoWeight.score (ord x kV) (2 * ord x dV + ord x yV) (ord x gV - ord x rV)
        (ord x gV) (ord x yV) (terminalDerivativeCharge j J x) (H * ord x log)
        (H * (ord x Rexpr - |ord x root|)) (H * ord x jet) (ord x zV) (alphaThreeCredit D x)
        (squarePolarAllowance D x) (orderOneCredit D x) (if 0< ord x gV then ord x yV else 0) (H*ord x R2)) := by
    intro x _
    obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D cap x
    obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
    obtain ⟨_, hδ_eq, hv_eq⟩ := atSite.site_values
    rw [hδ_eq, hv_eq]
    have hpowG := terminal_power_order j J Jn x
    have hpowE := terminal_power_order j e en x
    dsimp only at hpowG hpowE
    rw [← gPow] at hpowG
    rw [← dPow] at hpowE
    have hGdiv : H ∣ (data.pointNumbers x m).secondNumerator :=
      Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
    have hzdiv : H ∣ (data.pointNumbers x m).secondDenominator :=
      Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
    have hc_eq : terminalDerivativeCharge j J x =
        (data.pointNumbers x m).secondNumerator - H * ((data.pointNumbers x m).secondNumerator / H % 2) := by
      change terminalDerivativeCharge j J x =
        ord x (ext (planeMap (A.secondG B))) - H * (ord x (ext (planeMap (A.secondG B))) / H % 2)
      have hGdiv' : ((2 ^ j : ℕ) : ℤ) ∣ ord x (ext (planeMap (A.secondG B))) := hGdiv
      dsimp only [H]
      rw [hpowG.2.2.1, mul_sub, Int.mul_ediv_cancel' hGdiv']
    have hb_eq := wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
    have hlog_bounds := hasse_log_local_bounds x hPn hQn hcopPQ hWn
    have hΛ_lo : -H ≤ H * ord x log := by
      rw [hord_log x, hord_root x]
      have h1 := hlog_bounds.1; nlinarith only [h1, hHpos]
    have hΛ_ev : ord x root % 2 = 0 → 0 ≤ H * ord x log := by
      intro hev
      rw [hord_log x, hord_root x]
      have h2 := hlog_bounds.2 (by rwa [← hord_root x]); nlinarith only [h2, hHpos]
    have hh_lo : -2 ≤ ord x Rexpr - |ord x root| := by
      rw [hord_root x]; exact hasse_h_always x hJnL hPn hQn hcopPQ hRn
    have hJmult : (data.pointNumbers x m).secondNumerator = H * (JL.rootMultiplicity x : ℤ) := by
      change ord x (ext (planeMap (A.secondG B))) = _
      rw [gPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ Jn)), extended_polynomial_order]
    have hh_unit : (data.pointNumbers x m).secondNumerator = 0 → 4 ∣ ord x root →
        0 ≤ ord x Rexpr - |ord x root| := by
      intro hG0 h4b
      have hJ0 : JL.rootMultiplicity x = 0 := by
        rw [hG0] at hJmult
        have : (JL.rootMultiplicity x : ℤ) = 0 := by nlinarith only [hJmult, hHpos]
        omega
      rw [hord_root x] at h4b ⊢
      exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
    have hh_pole : (data.pointNumbers x m).secondNumerator = 0 → ord x root = -1 →
        -1 ≤ ord x Rexpr - |ord x root| := by
      intro hG0 hb
      have hJ0 : JL.rootMultiplicity x = 0 := by
        rw [hG0] at hJmult
        have : (JL.rootMultiplicity x : ℤ) = 0 := by nlinarith only [hJmult, hHpos]
        omega
      rw [hord_root x] at hb ⊢
      exact hasse_h_simple_pole x hJnL hPn hQn hcopPQ hRn hJ0 hb
    have hh_4 : 4 ∣ ord x root → -1 ≤ ord x Rexpr - |ord x root| := by
      intro h4b
      rw [hord_root x] at h4b ⊢
      exact (hasse_h_four_dvd x hJnL hPn hQn hcopPQ hRn h4b).1
    have hh_mod1 : (data.pointNumbers x m).secondNumerator = H → 0 < ord x root →
        ord x root % 4 = 1 → 0 ≤ ord x Rexpr - |ord x root| := by
      intro hGH hbpos hbmod1
      have hJ1 : JL.rootMultiplicity x = 1 := by
        rw [hGH] at hJmult
        have : (JL.rootMultiplicity x : ℤ) = 1 := by nlinarith only [hJmult, hHpos]
        omega
      rw [hord_root x] at hbpos hbmod1 ⊢
      exact hasse_h_simple_J_mod1 x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
    have jloc : FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
        (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet) := by
      rw [hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
      exact (jetLocal x).1
    have pole : 0 < (data.pointNumbers x m).secondDenominator → 0 ≤ ord x jet := by
      intro hx
      apply (jetLocal x).2
      have he : (data.pointNumbers x m).secondDenominator = H * (eL.rootMultiplicity x : ℤ) := by
        change ord x (ext (planeMap B.den)) = _
        rw [dPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ en)), extended_polynomial_order]
      by_contra ht
      have ht' : (eL.rootMultiplicity x : ℤ) = 0 := by omega
      rw [ht',mul_zero] at he
      omega
    have gloc : FifthJet.Trial.Table45 ((data.pointNumbers x m).secondNumerator/H)
        ((data.pointNumbers x m).secondDenominator/H) (ord x root) (ord x (root+1)) (ord x Wg) := by
      have he : (data.pointNumbers x m).secondDenominator = H * (eL.rootMultiplicity x : ℤ) := by
        change ord x (ext (planeMap B.den)) = _
        rw [dPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ en)), extended_polynomial_order]
      rw [hJmult,he,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
      exact atG x
    have lowg : min 0 (ord x root) ≤ ord x (root+1) := by
      rw [min_comm]
      have hv := (FifthJet.finite x).add rn one_ne_zero hr1
      rw [FifthJet.Trial.one_zero] at hv
      exact hv
    have wloc : FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H)
        (ord x root) (ord x (root+1)) (ord x W) := by
      rw [hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
      exact (atW x).1
    have strongPole : sel=.psi → (data.pointNumbers x m).secondNumerator/H=0 →
        0 < (data.pointNumbers x m).secondDenominator → min 0 (ord x root) ≤ ord x W := by
      rw [hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
      intro hsel hz0 hpole
      refine (atW x).2 hsel hz0 ?_
      have he : (data.pointNumbers x m).secondDenominator = H * (eL.rootMultiplicity x : ℤ) := by
        change ord x (ext (planeMap B.den)) = _
        rw [dPow, map_pow, map_pow, ord_pow x (lift _ (nzK _ en)), extended_polynomial_order]
      by_contra ht
      have ht' : (eL.rootMultiplicity x : ℤ) = 0 := by omega
      rw [ht',mul_zero] at he
      omega
    have tloc (hm : mode≠.z) (hk : sel=.skip) :
        FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
          (ord x root) (ord x (root+1)) (ord x R2) := by
      rw [hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
      exact at2 hm hk x
    have hnearAll : 0 < (data.pointNumbers x m).secondNumerator →
        0 < (data.pointNumbers x m).leading + 2 * (data.pointNumbers x m).secondNumerator -
          ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection) -
          (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource) →
        0 < (data.pointNumbers x m).secondNumerator + (data.pointNumbers x m).firstDenominator -
          (data.pointNumbers x m).crossPolynomial →
        ord x root = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
          4 * min ((data.pointNumbers x m).leading + 2 * (data.pointNumbers x m).secondNumerator -
              ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection) -
              (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource))
            ((data.pointNumbers x m).secondNumerator + (data.pointNumbers x m).firstDenominator -
              (data.pointNumbers x m).crossPolynomial) ≤ H * ν ∧
          H * (ν - ν % 2) ≤ H * ord x log ∧ ν - 2 ≤ ord x Rexpr - |ord x root| ∧
          (4 ≤ ν → 3 ≤ ord x Rexpr - |ord x root|) ∧
          FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
            ν ((H*ord x log)/H) (ord x jet) ∧
          FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W) ∧
          FifthJet.Trial.Table45 ((data.pointNumbers x m).secondNumerator/H)
             ((data.pointNumbers x m).secondDenominator/H) (ord x root) ν (ord x Wg) ∧
          (mode≠.z → sel=.skip → FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
              (ord x root) ν (ord x R2)) := by
      intro hGpos hLF hLS
      have hz0 : (data.pointNumbers x m).secondDenominator = 0 := by
        rcases pr.coprime_second with h' | h' <;> omega
      obtain ⟨hb0, hνpos, hHν⟩ :=
        wall1_fourth_error_near data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
      have hνpos' : 0 < (P + Q).rootMultiplicity x := hνpos
      refine ⟨hb0, ((P + Q).rootMultiplicity x : ℤ), by exact_mod_cast hνpos', hHν, ?_, ?_, ?_, ?_⟩
      · rw [hord_log x, hb0, abs_zero, sub_zero]
        have hne := hasse_log_near_even x hWn
        nlinarith only [hne, hHpos]
      · rw [hb0, abs_zero, sub_zero]
        have hb0' : (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) = 0 := by
          rw [← hord_root x]; exact hb0
        exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
      · intro hν4
        rw [hb0, abs_zero, sub_zero]
        have hb0' : (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) = 0 := by
          rw [← hord_root x]; exact hb0
        exact (hasse_h_near_nu x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
      · rw [rootPlus hr1 x hb0] at jloc wloc gloc
        refine ⟨jloc,wloc,gloc,?_⟩
        intro hm hk
        have h := tloc hm hk
        rw [rootPlus hr1 x hb0] at h
        exact h
    have hnear : 0 < (data.pointNumbers x m).secondNumerator →
        0 < (data.pointNumbers x m).leading + 2 * (data.pointNumbers x m).secondNumerator -
          ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection) -
          (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource) →
        0 < (data.pointNumbers x m).secondNumerator + (data.pointNumbers x m).firstDenominator -
          (data.pointNumbers x m).crossPolynomial →
        ord x root = 0 ∧ ∃ ν : ℤ, 0 < ν ∧
          4 * min ((data.pointNumbers x m).leading + 2 * (data.pointNumbers x m).secondNumerator -
              ((data.pointNumbers x m).secondNumerator - (data.pointNumbers x m).firstDirection) -
              (2 * (data.pointNumbers x m).terminalDenominator + (data.pointNumbers x m).finalSource))
            ((data.pointNumbers x m).secondNumerator + (data.pointNumbers x m).firstDenominator -
              (data.pointNumbers x m).crossPolynomial) ≤ H * ν ∧
          H * (ν - ν % 2) ≤ H * ord x log ∧ ν - 2 ≤ ord x Rexpr - |ord x root| ∧
          (4 ≤ ν → 3 ≤ ord x Rexpr - |ord x root|) ∧
          FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
            ν ((H*ord x log)/H) (ord x jet) ∧
          FifthJet.Trial.Higher42 sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W) := by
      intro a b c
      obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩ := hnearAll a b c
      exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
    have one := one_le_allowance_6436 (D:=D) x
    have one0 : 0 ≤ orderOneCredit D x := by unfold orderOneCredit; split <;> decide
    have hs := data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
    rw [hδ_eq] at one
    rw [hδ_eq,hv_eq] at hs
    have zd : t=.sp → (data.pointNumbers x m).secondDenominator = 0 :=
      fun h => (tnsp h).elim
    constructor
    · intro retained
      exact Point39.apply39 pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t (orderOneCredit D x) mode (ord x jet)
        (Point39.selected43 t) sel (ord x W) (Point39.ready43 t mode sel retained)
        range one0 one hs zd hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
        jloc.forget pole wloc.forget strongPole hnear
    constructor
    · intro isZ
      subst mode
      refine local_z43 pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) (orderOneCredit D x)
        (ord x jet) one0 one hs hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1 hh_pole
        jloc.forget ?_
      intro h1 h2 h3
      obtain ⟨hb0,ν,hν,boundν,hlν,hhν,hnν,vν,_⟩ := hnear h1 h2 h3
      exact ⟨hb0,ν,hν,boundν,hlν,hhν,hnν,vν⟩
    constructor
    · intro t' P' rg sp vz plus val
      have zv : t'= -512 → (data.pointNumbers x m).secondDenominator = 0 := by
        intro h
        exact extended_constant_zero_6436 x B.den (by exact_mod_cast sp h)
      refine moved x m kind atSite pr j level (ord x root) (H * ord x log)
        (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t' (orderOneCredit D x)
        (ord x jet) (ord x Wg) P' vz val plus rg one0 one (fun eq => zero_site47 (eq ▸ atSite)) hs zv hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
        hh_lo hh_unit hh_4 hh_mod1 (Point39.condense45 gloc lowg) ?_
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩ := hnearAll h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
    intro n16 md ks
    have high : ∀ Hh, t.bound Hh → 32≤ Hh := by
      intro Hh bound
      clear * - n16 bound
      cases t <;> simp only [Point39.Window.bound] at bound <;> first | omega | contradiction
    refine Point39.apply41 pr j level (ord x root) (H * ord x log)
      (ord x Rexpr - |ord x root|) (terminalDerivativeCharge j J x) t (orderOneCredit D x)
      (ord x jet) (ord x R2) high range one0 one hs zd hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit
      hh_4 hh_mod1 hh_pole ?_ ?_ ?_
    · rw [ks] at wloc
      exact wloc.2
    · obtain ⟨a,b,c⟩ := tloc md ks
      exact ⟨a,b,fun p => ⟨(c p).1,(c p).2.1,fun _ => by omega⟩⟩
    · intro a b c
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,_,extra⟩ := hnearAll a b c
      exact ⟨w,z,wt,jt,yt,xt,uv,extra md ks⟩
  have hone_sum := sum_one_credit D sites hsub_one
  have hth_sum := sum_three_credit D cap sites hsub_th
  have hlow_sum := sum_allowance_le D sites
  have hc_cap := second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
  have hR_cap := native_hasseR_global_divisor_cap A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
  have hlog_deg : spatialDegree log ≤ -1 := terminal_log_degree rn hdr
  have hlog_le0 : H * spatialDegree log ≤ -H := by nlinarith only [hlog_deg, hHpos]
  obtain ⟨hdG, hdK, hdY, hdR, hdD⟩ := wall1_global_degrees data bn qn q2 width
  have hsum_R_mul :
      4 * (H * (∑ x ∈ sites, ord x Rexpr - ∑ x ∈ sites, |ord x root|)) ≤
        8 * (B.den.natDegree : ℤ) + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    simpa only [mul_assoc] using hR_cap
  have hdZ : spatialDegree zV = (B.den.natDegree : ℤ) := by
    unfold zV
    rw [spatialDegree_extend _ _ (nzK _ B.den_ne), spatialDegree_algebraMap]
  have hroot_sum :
      H*spatialDegree root = 4*((B.den.natDegree:ℤ)+spatialDegree kV -
        (2*spatialDegree dV+spatialDegree yV)+(spatialDegree gV-spatialDegree rV)) := by
    have hx : ∀ x ∈ sites, H * ord x root = 4 * (ord x zV + ord x kV -
        (2 * ord x dV + ord x yV) + (ord x gV - ord x rV)) := by
      intro x _
      obtain ⟨kind, site⟩ := exists_terminalSiteAt D cap x
      obtain ⟨m, pr⟩ := data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
      exact wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
    have eq := Finset.sum_congr (rfl : sites=sites) hx
    simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      terminal_sum_degree root sites hsub_root,terminal_sum_degree zV sites hsub_z,hdZ,
      terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,
      terminal_sum_degree gV sites hsub_g,terminal_sum_degree yV sites hsub_y,
      terminal_sum_degree rV sites hsub_r] using eq
  have numL : H*(JL.natDegree:ℤ) = 524288+(B.den.natDegree:ℤ) := by
    have dg := (A.second_G_degree B bn width).2
    rw [gPow, natDegree_pow] at dg
    unfold H JL
    rw [natDegree_map_eq_of_injective hjK]
    exact_mod_cast dg
  let U : ℤ := spatialDegree A.P + spatialDegree B.next + ((alphaY (C A.eta) B.num B.den).natDegree : ℤ)
  have heq : H*(spatialDegree root - 4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ))) =
      8*(B.den.natDegree:ℤ)+2*spatialDegree (nativeDeterminantValue p q r)-4*U-4*spatialDegree R := by
    unfold U
    unfold kV dV yV gV rV at hroot_sum
    linarith only [hroot_sum,numL,denL,hdK,hdD,hdR,hdY,hdG]
  rw [heq] at capG
  rw [mul_assoc] at capG
  have num43 : 2^j * J.natDegree = 524288+B.den.natDegree := by
    have d := (A.second_G_degree B bn width).2
    rw [gPow,natDegree_pow] at d
    exact d
  have caps44 := B6444Jet.caps46 A B j J e Jn en gPow dPow num43 sites
  have min43 : 4*(B.den.natDegree:ℤ)+2*H≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ) := by
    unfold H
    rw [add_comm]
    exact_mod_cast minY43
  have paid := Point39.move47_of_scores t mode sel (cut.natDegree:ℤ) (pole.natDegree:ℤ) H (spatialDegree R) (B.den.natDegree:ℤ)
      (spatialDegree (nativeDeterminantValue p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
      ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ _ hdK hc_cap hlog_le0 hsum_R_mul jetCap hlow_sum
      (by positivity) capG (fun ret => by
        have hsum := Finset.sum_le_sum (fun x hx => (hpoint x hx).1 ret)
        simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum,
          terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
          terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
          terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree W sites hsub_W,
          hone_sum,hth_sum,hdZ] at hsum
        rw [hdG,hdY,hdR,hdD] at hsum
        exact hsum) (fun n16 md ks => by
        have sum41 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.2 n16 md ks)
        simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum,
          terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
          terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
          terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree R2 sites hsub_2,
          hone_sum,hth_sum,hdZ] at sum41
        rw [hdG,hdY,hdR,hdD] at sum41
        simp only [Point39.twoWeight] at sum41
        unfold U
        linarith only [sum41,hdK,hc_cap,hlow_sum,cap2])
      range hrange min43 caps44 (fun isZ => by
        have sum43 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.1 isZ)
        simp only [Finset.sum_const_zero,Finset.sum_sub_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum,
          terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
          terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
          terminal_sum_degree log sites hsub_log,
          hone_sum,hth_sum] at sum43
        rw [hdG,hdY,hdR,hdD] at sum43
        exact sum43)
      (fun t' P' rg sp vz plus val => by
        have sum43 := Finset.sum_le_sum (fun x hx => (hpoint x hx).2.2.1 t' P' rg sp vz plus val)
        simp only [Point39.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
          Finset.sum_add_distrib,← Finset.mul_sum,
          terminal_sum_degree zV sites hsub_z,terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
          terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,terminal_sum_degree yV sites hsub_y,
          terminal_sum_degree jet sites hsub_jet,terminal_sum_degree log sites hsub_log,terminal_sum_degree Wg sites hsub_Wg,terminal_sum_degree dc sites hsub_dc,hdC,terminal_sum_degree dp sites hsub_dp,hdP,
          hone_sum,hth_sum,hdZ] at sum43
        rw [hdG,hdY,hdR,hdD] at sum43
        exact sum43)
  dsimp only
  unfold U at paid
  push_cast at paid ⊢
  exact paid

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfFourthMoveGlobal47
