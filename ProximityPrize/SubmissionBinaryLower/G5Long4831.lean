import ProximityPrize.SubmissionBinaryLower.TMoveAt69
/-!
# G5Long4831 — Exact `l = 3` (`j ≥ 6`) `u4n` Bill Closing `LongProof74L4831` (`uCeM`)

Standalone Lean 4.36.0 verification against frozen `#978` (`TMoveAt69`).
Proves that `u4n_l3 := ⟨13, 20, -33, 0, -20, 50, -36, 20, 0⟩` at `price = 2` (`b = 2`,
i.e., `2 * (cash + 2 * dp)`) holds at EVERY terminal site for ALL `l = 3, j ≥ 6`
(`l + 3 ≤ j`), using `uct.Meter` (`db = 0, dp = 0`) and `qiz` (`db = 0, dp > 0`) on
the ONLY three sites where raw `floor` falls short:
  1. `g = 0, i = 1, v = 0, e = 0, r = 0, w = 0, k = 8` (`Meter` gives `cash ≥ 81`, `poleCredit` gives `cash' ≥ 4`)
  2. `g = 0, i = 1, v = 0, e = 0, r = 0, w = 1, k = 7` (`Meter` gives `cash ≥ 51`, `poleCredit` gives `cash' ≥ 16`)
  3. `g = 64, i = 0, v = 0, e = 1, r = 43, w = 85, k = 46, a = 0` (`q = 43, d = 2, O = 3`, `Meter` gives `cash ≥ 40`, `poleCredit` gives `cash' ≥ 16`)

This single bill closes `LongProof74L4831` (`uCeM`, the SOLE remaining open goal out of `57,133`)
to `dual` in `solve4` (`w4.wsystem(r4831, True)`), with ZERO bump to `wdA.volume` or `Fits60.volume`.
-/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.G5Long4831
open T60 ugh ube ubQ ucl Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
def u4n_l3:ueU:=⟨13,20,-33,0,-20,50,-36,20,0⟩
def Bonus3 (i v k r e w g a cash:ℤ):Prop:=
 ((i=1/\v=0/\e=0/\g=0/\r=0/\w=0/\k=8)\/
  (i=1/\v=0/\e=0/\g=0/\r=0/\w=1/\k=7)\/
  (i=0/\v=0/\e=1/\g=64/\r=43/\w=85/\k=46/\a=0))->
 10<=cash
def zDW_l3 (a:ueU) (p:ℤ) (j l:ℕ):Prop:=
 0<=a.d/\0<=p/\4*p<=a.r+a.w/\
 ∀ {i b v k r e w g lead z u n D:ℤ},
  Frame j l i b v k r e w g lead z u n D->
  (g=0->(i=1\/v=1)->e=0)->
  (g=0->r=1->w=1->k<=1)->
  ∀ cash:ℤ,0 ≤ cash->8*k-4*w-34-31*i ≤ cash->
  Bonus3 i v k r e w g lead cash->
  0<=a.value k r e w g i v ((2:ℤ) ^ l*D)+p*cash
private theorem u4V_l3 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) :
 let h:ℤ:=2 ^ l
 let d:=h*D
 let t:=k-r+w
 0 < h/\-h<=d/\8*h ∣ g/\h ∣ d/\h ∣ t/\
 (t<=-h\/h<=t\/t=0)/\
 (d < 0->(t<=-3*h\/3*h<=t\/t=h\/t=-h)/\2*h ∣ t-h):=by
 let h:ℤ:=2 ^ l
 have hp:0 < h:=by unfold h;positivity
 have hd:8*h ∣ (2:ℤ) ^ j:=by
  change (2:ℤ) ^ 3*2 ^ l ∣ _
  rw [mul_comm,<- pow_add];exact pow_dvd_pow _ lj
 have zz:h ∣ z:=(show h ∣ 8*h from dvd_mul_left _ _).trans (hd.trans ft.zd)
 obtain ⟨v₀,hz⟩:=zz
 have hc:h*(u-v₀)=k-r+w:=by
  rw [mul_sub,<- hz];have ho:=ft.ord;change h*u=_ at ho;omega
 have lo : -h<=h*D:=by
  have h₁ : D>=-1:=by have:=ft.lo;omega
  simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left h₁ hp.le
 refine ⟨hp,lo,hd.trans ft.gd,dvd_mul_right _ _,⟨u-v₀,hc.symm⟩,?_,?_⟩
 ·rw [<- hc]
  rcases lt_trichotomy (u-v₀) 0 with h0 | h0 | h0
  ·left;simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left (show u-v₀<=-1 by omega) hp.le
  ·right;right;rw [h0,mul_zero]
  ·right;left;simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1<=u-v₀ by omega) hp.le
 ·intro neg
  have nd:D < 0:=lt_of_not_ge (fun dn => not_lt.mpr (mul_nonneg hp.le dn) neg)
  have hmod:u % 2=1:=by have:=ft.lo;omega
  obtain ⟨b₀,hb⟩:=hd.trans ft.zd
  have ev:v₀=8*b₀:=by
   apply mul_left_cancel₀ hp.ne'
   rw [<- hz,hb,mul_assoc,mul_left_comm]
  rw [<- hc]
  constructor
  ·rcases (show u-v₀<=-3\/3<=u-v₀\/u-v₀=1\/u-v₀=-1 by omega) with h0 | h0 | h0 | h0
   ·left;simpa only [mul_comm h (-3)] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;left;simpa only [mul_comm h 3] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;right;left;rw [h0,mul_one]
   ·right;right;right;rw [h0,mul_neg_one]
  ·have he:2 ∣ u-v₀ - 1:=by omega
   rw [mul_comm 2]
   simpa only [mul_sub,mul_one] using mul_dvd_mul_left h he
theorem u4n_l3_good {j l:ℕ} (lj:l+3<=j) (hl:l=3) :
 zDW_l3 u4n_l3 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus3
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V_l3 ft lj
 have hP:(2:ℤ) ^ l=8:=by rw [hl];decide
 rw [hP] at lo gg dd tt stp ng ⊢
 have gd:(64:ℤ) ∣ g:=by simpa only [show (8:ℤ)*8=64 by decide] using gg
 have hg64:0 < g->g=64\/128<=g:=by
  intro gp
  obtain ⟨m,hm⟩:=gd
  have hm1:1<=m:=by omega
  rcases (show m=1\/2<=m by omega) with rfl | hm2
  ·left;omega
  ·right;omega
 have hpar:8*D < 0->16 ∣ (k-r+w)-8:=by
  intro neg
  simpa only [show (2:ℤ)*8=16 by decide] using (ng neg).2
 have hpar9:8*D < 0->k-r+w<=72\/88<=k-r+w:=by
  intro neg
  obtain ⟨m,hm⟩:=hpar neg
  rcases (show m<=4\/5<=m by omega) with hm4 | hm5
  ·left;omega
  ·right;omega
 have hneg_d:8*D < 0->8*D=-8:=by
  intro neg;omega
 have mov (hn:8*D < 0):=(ng hn).1
 have cs:=ft.cases
 have an:=ft.an
 have hord_ft:=ft.ord
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 rw [hP] at cs hord_ft
 clear ft ng gg dd
 simp only [ueU.value,u4n_l3,zero_mul,add_zero]
 simp only [Bool.cond_true] at cs
 have hi01:i=0\/i=1:=by omega
 have hv01:v=0\/v=1:=by omega
 have he01:e=0\/e=1:=by omega
 obtain ⟨q8,hq8⟩:=tt
 rcases cs with ⟨g0,wi,zero,z3,zl⟩ | ⟨ge,zz,ve,ht⟩
 · -- Case 0: g = 0
   have nd:=node g0
   have sh:=sharp g0
   by_cases hneg:8*D < 0
   ·have hd8:8*D=-8:=hneg_d hneg
    have hm:=mov hneg
    have h16:=hpar hneg
    obtain ⟨m16,hm16⟩:=h16
    by_cases hb1:i=1/\v=0/\e=0/\r=0/\w=0/\k=8
    ·obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩:=hb1
     have hc:=bonus3 (Or.inl ⟨rfl,rfl,rfl,g0,rfl,rfl,rfl⟩)
     omega
    by_cases hb2:i=1/\v=0/\e=0/\r=0/\w=1/\k=7
    ·obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩:=hb2
     have hc:=bonus3 (Or.inr (Or.inl ⟨rfl,rfl,rfl,g0,rfl,rfl,rfl⟩))
     omega
    rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
     (by_cases hw0:w=0 <;> omega)
   ·rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
     (by_cases hr2:r<=2 <;> omega)
 · -- Cases 1, 2, 3: g ≥ 64
   have hg8':=hg64 (by omega)
   rcases ht with ⟨gr,far,fd,wf,wc⟩ | ⟨kn,lg,vr,un,np,nv0⟩ | ⟨wm,wv,wp,va⟩
   · -- Case 1: g ≤ r
     rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;> omega
   · -- Case 2: u = 0
     have hord:k-r+w=0:=by omega
     have h3w:3*w<=2*r+3*i-4*v:=by omega
     have hDg:g-r-i<=8*D:=by omega
     have hr0:0<=r:=by omega
     rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
      (by_cases hr12:r<=12
       ·interval_cases r <;> omega
       ·linarith)
   · -- Case 3: w = 2*g + a - r
     by_cases hneg:8*D < 0
     ·have hd8:8*D=-8:=hneg_d hneg
      have hp9:=hpar9 hneg
      obtain ⟨m16,hm16⟩:=hpar hneg
      by_cases hb3:i=0/\v=0/\e=1/\g=64/\r=43/\w=85/\k=46/\a=0
      ·obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=hb3
       have hc:=bonus3 (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩))
       omega
      rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
       rcases hg8' with h64 | h128 <;> rcases hp9 with h72 | h88 <;> omega
     ·rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
       rcases hg8' with h64 | h128 <;> omega
theorem bonus3_from_meter {kind:TerminalSiteKind} {s:TerminalPointNumbers} {cash:ℤ}
 (pr:TerminalPointRows kind s) (hit:uct.Meter kind s cash) :
 Bonus3 kind.lowAllowance kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource
  (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading cash:=by
 have st:0<=kind.isNode/\kind.isNode<=1:=by cases kind <;> decide
 have ha0:=pr.leading_nonneg
 have hmid:=pr.middle_lower
 have hui:=pr.uiX
 have hfn:=pr.first_numerator_nonneg
 have hcp:=pr.cross_polynomial_nonneg
 have hfs:=pr.first_source_simple
 have hss:=pr.second_source_simple
 have hff:=pr.first_factor
 have hsf:=pr.second_factor
 have hwr:=pr.wronskian
 have hde:=pr.D_eq
 have hpe:=pr.polar_eq
 have hpt:=pr.polar_triangle
 have hst:=pr.shift_triangle
 have hwe:=pr.w_eq
 have hph:=pr.phi_eq
 intro hcase
 rcases hcase with ⟨hi,hv,he,hg,hr,hw,hk⟩ | ⟨hi,hv,he,hg,hr,hw,hk⟩ | ⟨hi,hv,he,hg,hr,hw,hk,ha⟩
 · -- Site 1: i=1, v=0, e=0, g=0, r=0, w=0, k=8 -> O = 2*N + 2
   have hwq:s.wronskianOrder=2*s.leading:=by omega
   have lm:uct.Limits s kind.isNode (2*kind.isNode+2):=by
    unfold uct.Limits;dsimp only;omega
   have b:=(hit _ lm (by omega)).1
   split_ifs at b <;> omega
 · -- Site 2: i=1, v=0, e=0, g=0, r=0, w=1, k=7 -> O = 2*N + 2
   have hwq:s.wronskianOrder=2*s.leading-2:=by omega
   have lm:uct.Limits s kind.isNode (2*kind.isNode+2):=by
    unfold uct.Limits;dsimp only;omega
   have b:=(hit _ lm (by omega)).1
   split_ifs at b <;> omega
 · -- Site 3: i=0, v=0, e=1, g=64, r=43, w=85, k=46, a=0 -> N=1, q=43, d=2, O=3!
   have hN1:kind.isNode=1:=by
    by_contra hN
    have hN0:kind.isNode=0:=by omega
    have:=pr.exteriorY1 hN0 (by omega)
    omega
   have hq43:s.wronskianOrder=43:=by omega
   have lm:uct.Limits s kind.isNode 3:=by
    unfold uct.Limits;dsimp only;omega
   have b:=(hit _ lm (by omega)).1
   split_ifs at b <;> omega
theorem Flu_l3 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ}
 (q:ueU) (p:ℤ) (rate:zDW_l3 q p j l) (hl:1<=l) {db dp dt b u n D:ℤ}
 (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
 {cash:ℤ} (pos:0<=cash)
 (floor:8*(s.determinantRoot-2*db-dp)-4*(s.secondNumerator-s.firstDirection+db) -
  34-31*kind.lowAllowance<=cash)
 (credit:db=0->dp=0->uct.Meter kind s cash)
 (poleCredit:db=0->0 < dp->
  40*(s.determinantRoot-dp)-20*(s.secondNumerator-s.firstDirection) +
   5*s.leading+5*s.finalSource-4*dp-28-7*kind.lowAllowance<=cash)
 (fj:l+3<=j)
 (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
  (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
  s.secondNumerator s.leading s.secondDenominator u n D)
 (node:s.secondNumerator=0->(kind.lowAllowance=1\/kind.threeCredit=1)->s.finalSource=0)
 (sharp:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1->
  s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
 (near:0 < s.secondNumerator->s.crossPolynomial < s.secondNumerator->
  0 < s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection) -
   (2*s.terminalDenominator+s.finalSource)->
  u=0/\n-n % 2<=D/\min (s.leading+2*s.secondNumerator -
   (s.secondNumerator-s.firstDirection)-(2*s.terminalDenominator+s.finalSource))
   s.logSecond<=(2:ℤ) ^ l*n) :
 q.due db dp<=q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator kind.lowAllowance
  kind.threeCredit ((2:ℤ) ^ l*D)+p*(cash+2*dp):=by
 have ord:=ft.ord
 obtain ⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩ | ⟨rfl,_,raw⟩ | ⟨rfl,rfl,B,m,raw⟩
 ·simpa only [ueU.due,mul_zero,add_zero] using
   cost ft node sharp cash pos (by simpa using floor) (bonus3_from_meter pr (credit rfl rfl))
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have h2:(2:ℤ)*2 ^ l ∣ 2 ^ j:=by
   rw [mul_comm,<- pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans ft.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ) ^ l ≠ 0 by positivity)
   rw [ord,hz];linear_combination k-r+w
  have hd0:=ft.lo
  have hD:0<=D:=by omega
  have plus:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2 ^ l by positivity) hD)
  unfold ueU.due ueU.value
  rw [raw.low,raw.three]
  have no:=raw.noG
  rw [if_neg (by omega : ¬ 0 < s.secondNumerator)]
  have pos2:0<=cash+2*s.leading:=by have:=pr.leading_nonneg;omega
  linear_combination mul_nonneg hp0 pos2+plus-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 ·have ss:=raw.normalize pr
  have cop:0 < s.secondNumerator->s.secondDenominator=0:=fun h =>
   pr.coprime_second.resolve_left (by omega)
  have so:=raw.so pr 0 (by cases kind <;> decide) (by simp)
  have cc:0<=kind.lowAllowance:=by cases kind <;> decide
  have fs:=FIj (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw;have:=raw.three;omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
  obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn;omega)
  have adj:0<=dt-dt % 2:=by have:=raw.pos;omega
  have dtp:=raw.pos
  have bonus3_mv:Bonus3 kind.lowAllowance 0 (s.determinantRoot-2*dt)
   (2*s.terminalDenominator+s.finalSource-3*dt+dt % 2) s.finalSource
   (s.secondNumerator-s.firstDirection-dt+dt % 2) s.secondNumerator
   (s.leading-4*dt+2*(dt % 2))
   (cash+2*(2*dt)+4*(dt-dt % 2)):=by
   have pc:=poleCredit rfl (by clear * - dtp;omega)
   have ha0:=pr.leading_nonneg
   have hss:=pr.second_source_simple
   intro hcase
   by_cases hdt2:2<=dt
   ·omega
   ·have hdt1:dt=1:=by omega
    rcases hcase with ⟨hi,_,he,hg,hr,hw,hk⟩ | ⟨hi,_,he,hg,hr,hw,hk⟩ | ⟨hi,_,he,hg,hr,hw,hk,ha⟩ <;> omega
  have h:=cost fr ns sh (cash+2*(2*dt)+4*(dt-dt % 2))
   (by omega) (by clear * - floor dtp;omega) bonus3_mv
  have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
  rw [raw.three]
  unfold ueU.value at h ⊢
  unfold ueU.due
  linear_combination h+extra
section SiteTheorem
variable {D : ubN} {s : ubh D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem uA8R_l3 {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
 (x:F) {Bf:FractionRing F[X]} (Bn:Bf ≠ 0) (dB:rationalDerivative Bf ≠ 0)
 (ne:Bf+1 ≠ 0) (unit:ord x Bf=0) :
 ord x (Bf+1)-ord x (Bf+1) % 2<=ord x (rationalDerivative Bf / Bf):=by
 have d:rationalDerivative (Bf+1)=rationalDerivative Bf:=by
  rw [ufR,<- map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw [ord_div x dB Bn,unit,sub_zero,<- d]
 have lo:=ugV x ne (d.symm ▸ dB)
 omega
private theorem uAlL_l3 (data:A.TerminalData B r) (x:L) {f:EL}
 (df:rationalDerivative f ≠ 0) {l:ℕ} (hf:rho data=f ^ (2 ^ l))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
 (hz:(data.pointNumbers x m).secondDenominator=0)
 (hF:0 < (data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
  ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
  (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
 (hS:0 < (data.pointNumbers x m).logSecond) :
 let n:=data.pointNumbers x m
 ord x f=0/\f+1 ≠ 0/\
  min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection) -
   (2*n.terminalDenominator+n.finalSource)) n.logSecond<=
  ((2 ^ l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.pointNumbers x m
 have h1:f+1 ≠ 0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply df
  rw [e,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have hp:rho data+1=(f+1) ^ (2 ^ l):=by rw [hf,add_pow_char_pow _ _ 2 l,one_pow]
 have ea:ext (rhoErrorA data) ≠ 0:=extend_ne
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
   (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (rhoErrorB A B) ≠ 0:=extend_ne
  (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
 have es:ext (rhoErrorA data)+ext (rhoErrorB A B) ≠ 0:=by
  rw [<- uwA data,hp];exact pow_ne_zero _ h1
 have hm:=ulG x ea eb es
 rw [<- uwA data,hp,ord_pow x h1] at hm
 have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (rhoErrorA data))=n.secondDenominator+n.leading +
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (rhoErrorB A B))=n.logSecond at ob
 have oa' : ord x (ext (rhoErrorA data))=n.leading+2*n.secondNumerator -
  (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only [oa,hz,pr.V_eq,pr.S_eq,pr.det_eq]
 rw [oa',ob] at hm
 have hn:0 < ord x (f+1):=by
  have hmin:=lt_min hF hS
  have hpos:(0:ℤ) < ((2 ^ l:ℕ):ℤ):=by positivity
  by_contra! he
  have:=mul_nonpos_of_nonneg_of_nonpos hpos.le he
  linarith only [hm,hmin,this]
 have eq:(1:EL)+(f+1)=f:=by
  rw [add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hunit:=uiJ x (one_ne_zero:(1:EL) ≠ 0) h1 (by simpa only [ord_one] using hn)
 rw [eq,ord_one] at hunit
 exact ⟨hunit.2,h1,hm⟩
private theorem FRo_l3 (data:A.TerminalData B r) (x:L)
 {l:ℕ} {f:EL} (df:rationalDerivative f ≠ 0) (hf:rho data=f ^ ((2:ℕ) ^ l))
 {kind:TerminalSiteKind} {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m)) :
 let s:=data.pointNumbers x m
 0 < s.secondNumerator->s.crossPolynomial < s.secondNumerator->
  0 < s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection) -
   (2*s.terminalDenominator+s.finalSource)->
  ord x f=0/\ord x (f+1)-ord x (f+1) % 2<=ord x (rationalDerivative f / f)/\
   min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection) -
    (2*s.terminalDenominator+s.finalSource)) s.logSecond<=(2:ℤ) ^ l*ord x (f+1):=by
 intro s gp cg lf
 have hz:=pr.coprime_second.resolve_left (ne_of_gt gp)
 have hS:0 < s.logSecond:=by
  unfold TerminalPointNumbers.logSecond
  exact sub_pos.mpr (lt_of_lt_of_le cg (le_add_of_nonneg_right pr.first_denominator_nonneg))
 have fn:f ≠ 0:=by intro hn;exact rho_ne data (by rw [hf,hn,zero_pow (by positivity)])
 obtain ⟨un,plus,pm⟩:=uAlL_l3 data x df (l:=l) hf pr hz lf hS
 refine ⟨un,uA8R_l3 x fn df plus un,?_⟩
 simpa only [Nat.cast_pow,Nat.cast_ofNat] using pm
private theorem qiz_l3 (data:A.TerminalData B r) (input:NativeInputs A r)
 (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} {m:ℤ}
 (site:TerminalSiteAt D x kind)
 (pr:TerminalPointRows kind (data.pointNumbers x m))
 (hc:ord x (ext (planeMap cut))=0) (hp:0 < ord x (ext (planeMap pole))) :
 let n:=data.pointNumbers x m
 let dp:=ord x (ext (planeMap pole))
 40*(n.determinantRoot-dp)-20*(n.secondNumerator-n.firstDirection) +
  5*n.leading+5*n.finalSource-4*dp-28-7*kind.lowAllowance<=(uhB D cut pole x:ℤ):=by
 let n:=data.pointNumbers x m
 let Rn:=(D.ResY.map (algebraMap K L)).rootMultiplicity x
 let dp:=(pole.map (algebraMap K L)).rootMultiplicity x
 rw [ucj] at hc hp
 have cutZero:(cut.map (algebraMap K L)).rootMultiplicity x=0:=by exact_mod_cast hc
 have polePos:0 < dp:=by exact_mod_cast hp
 have mult:(Rn:ℤ)=11*kind.isNode+8*n.determinantRoot -
  4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource:=by
  have ro:=data.resultant_order input.p2 input.q2 input.r2 x
  have node:=site.site_values.1
  have shift:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=pr.S_eq
  have det:n.determinant=2*n.determinantRoot:=pr.det_eq
  rw [node,ucj] at ro
  change (Rn:ℤ)=11*kind.isNode+n.leading+n.finalSource+4*n.resultantDirection at ro
  rw [shift,det] at ro
  linarith only [ro]
 have inon:0<=kind.lowAllowance:=by cases kind <;> decide
 have nodeNon:0<=kind.isNode:=by cases kind <;> decide
 have pay:(u02 Rn 0 dp kind.lowAllowance.toNat:ℤ)<=(uhB D cut pole x:ℤ):=by
  apply Int.ofNat_le.mpr
  unfold uhB
  rw [cutZero,site.site_values.2.1]
  have nonzero:(pole.map (algebraMap K L)).rootMultiplicity x ≠ 0:=polePos.ne'
  rw [if_neg (fun h => nonzero h.2.1)]
  exact le_trans (le_max_left _ _) (le_max_right _ _)
 have cashFloor:5*(Rn:ℤ)-44*(dp:ℤ)-28-7*kind.lowAllowance<=
  (u02 Rn 0 dp kind.lowAllowance.toNat:ℤ):=by
  unfold u02
  rw [if_neg polePos.ne']
  have cap:=min_le_right (14*dp) 28
  omega
 dsimp only
 rw [ucj]
 linarith only [mult,pay,cashFloor,nodeNon]
theorem qN9_u4n_l3 (data:A.TerminalData B r) (input:NativeInputs A r)
 (cut pole T₀ : K[X]) (hs:um0 data cut pole T₀)
 (j:ℕ) (hj:3+3<=j) (J e:K[X]) (Jn:J ≠ 0) (en:e ≠ 0)
 (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
 (f:EL) (df:rationalDerivative f ≠ 0) (hf:rho data=f ^ ((2:ℕ) ^ 3)) (x:L) :
 let g:=ord x (ext (planeMap (A.secondG B)))
 let y:=ord x (ext (A.terminalY B))
 u4n_l3.due (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))<=
 u4n_l3.value (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+y) y
  (g-ord x (ext R)) g (ucY D x) (udQ D x)
  ((2:ℤ) ^ 3*ord x (rationalDerivative f / f))+2*((uhB D cut pole x:ℤ)+2*ord x (ext (planeMap pole))):=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have ft:=at_frame data input j 3 (by omega) (.inl hj) J e Jn en gPow dPow f df hf x
 have node:=u26 data input x
 rw [ai,av] at ft node
 dsimp only
 rw [ai,av]
 have sh:=uAB1 data input x
 have floor:=data.u7y input.p2 input.q2 input.r2 cut pole x site pr
 have val:=Flu_l3 (j:=j) (l:=3) (b:=uem D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f / f)) u4n_l3 2 (u4n_l3_good hj rfl)
  (by decide) pr (hs x m kind site pr) (Int.natCast_nonneg _) floor
  (by
   intro hc ht
   rw [ucj] at hc ht
   exact uct.income data input.bn input.qn input.p2 input.q2 input.r2 cut pole site pr
    (by exact_mod_cast hc) (by exact_mod_cast ht))
  (qiz_l3 data input cut pole x site pr) hj
  ft node sh (FRo_l3 data x df hf pr)
 dsimp only [NativeAlphaData.TerminalData.pointNumbers] at val
 exact val
end SiteTheorem
end ProximityPrize.SubmissionBinaryLower.G5Long4831
