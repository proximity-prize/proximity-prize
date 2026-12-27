import ProximityPrize.SubmissionBinaryLower.UnitDiagonal72
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
/-- Tables record the lower diagonal and a t-dependent ceiling for the
main diagonal together. The second regime uses a large returned credit. -/
def UnitChain72 (a w:ℤ) (B:ℕ) (lo:ℤ):Prop:=
 ∀z:ℤ,lo≤z → z≤16500 →
  ∃ (N:ℕ),2097152≤(N:ℤ)+z ∧ ∃ (s d m e:ℤ) (x y p:ℝ),m≤765000∧s≤516∧2*d+z≤872794 ∧
   1000*w+1000*s+2726*z≤m*1000∧10000*s≤e+7*z ∧
   10*a-18*z≤10000*s ∧
   Sphere51.level (B-7651) d ((e:ℝ)/10000) m x y p N
def UnitOffer72 (l c B:ℕ):Prop:=
 ∃ (a:ℤ) (r:ℕ),l≤r ∧ 8100000*(l:ℤ)+10000*a≤2420250*(c:ℤ) ∧
 UnitChain72 (456000-a) (502802+2*r) B c ∧
 UnitChain72 (458300-a) (498156+2*r) B c
def UnitCoupon72 (l c B:ℕ):Prop:=
 (∃B'≤B,Coupon54 l c B') ∧ (c≤16500 → UnitOffer72 l c B)
theorem unitEnd72 {a w:ℤ} {B:ℕ}:UnitChain72 a w B 16501:=by
 intro z l h; omega
theorem unitShrink72 {a w c c':ℤ} {B:ℕ} (lo:c≤c') (t:UnitChain72 a w B c):UnitChain72 a w B c':=
 fun z l h=>t z (lo.trans l) h
def unitCheck72 (N:ℕ) (a w:ℤ) (B:ℕ) (lo hi s d m e x y p:ℤ):Bool :=
 let c4:=2*x*10000-e
 let c3:=(x^2+2*y+p)*10000-2*x*e
 let c2:=2*x*y*10000-e*(x^2+2*y)+p*c4
 let c1:=y^2*10000-2*x*y*e+p*c3
 decide (2097152≤(N:ℤ)+lo∧m≤765000∧s≤516∧2*d+hi≤872794 ∧
  1000*w+1000*s+2726*hi≤m*1000∧10000*s≤e+7*lo ∧
  10*a-18*lo≤10000*s ∧
  0<d∧0≤e∧0≤m∧0≤x∧0≤y∧((N:ℤ)+2)*p≤3*d^2 ∧
  0≤c4∧0≤c3∧0≤c2∧0≤c1 ∧
  (N:ℤ)*(m*(m^2+x*m+y)^2)*10000<((B-7651:ℕ):ℤ)*(c2*d^2-(N:ℤ)*e*y^2))
set_option maxHeartbeats 3500000 in
theorem unitStep72 {a w:ℤ} {B:ℕ} {lo:ℤ} (N:ℕ) (hi s d m e x y p:ℤ)
  (v:unitCheck72 N a w B lo hi s d m e x y p=true) (t:UnitChain72 a w B (hi+1)):UnitChain72 a w B lo:=by
 intro z hz zu
 by_cases h:z≤hi
 case neg=>exact t z (by omega) zu
 simp only[unitCheck72,decide_eq_true_eq] at v
 obtain ⟨u0,u1,u2,u3,u4,u5,u6,dt,en,mn,xn,yn,pp,c4,c3,c2,c1,top⟩:=v
 refine ⟨N,by omega,s,d,m,e,x,y,p,u1,u2,by omega,by omega,by omega,by clear * - hz u6;omega,?_⟩
 unfold Sphere51.level Sphere51.cap Sphere51.c1 Sphere51.c2 Sphere51.c3 Sphere51.c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast dt
 ·exact div_nonneg (by exact_mod_cast en) (by norm_num)
 ·exact_mod_cast mn
 ·exact_mod_cast xn
 ·exact_mod_cast yn
 ·exact_mod_cast pp
 ·have hc:=Int.cast_nonneg (R:=ℝ) c4
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) c3
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) c2
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) c1
  push_cast at hc
  linarith only[hc]
 ·have hc:=(Int.cast_lt (R:=ℝ)).mpr top
  push_cast at hc
  linarith only[hc]
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
