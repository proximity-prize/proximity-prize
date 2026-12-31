import ProximityPrize.SubmissionBinaryLower.UnitDiagonal72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
/-- Tables record the lower diagonal and a t-dependent ceiling for the
main diagonal together. The second regime uses a large returned credit. -/
def ulC (a w:ℤ) (B:ℕ) (lo:ℤ):Prop:=
 ∀z:ℤ,lo≤z → z≤16500 →
  ∃ (N:ℕ),2097152≤(N:ℤ)+z ∧ ∃ (s d m e:ℤ) (x y p:ℝ),m≤765000∧s≤483∧2*d+z≤873230 ∧
   1000*w+1000*s+2726*z≤m*1000∧10000*s≤e+7*z ∧
   10*a-18*z≤10000*s ∧
   umd.level (B-7651) d ((e:ℝ)/10000) m x y p N
def uAot (l c B:ℕ):Prop:=
 ∃ (a:ℤ) (r:ℕ),l≤r ∧ 8100000*(l:ℤ)+10000*a≤2420250*(c:ℤ) ∧
 ulC (453770-a) (507297+2*r) B c ∧
 ulC (453950-a) (507035+2*r) B c ∧
 ulC (454198-a) (506670+2*r) B c ∧
 ulC (454542-a) (506166+2*r) B c ∧
 ulC (454885-a) (505468+2*r) B c ∧
 ulC (455362-a) (504772+2*r) B c ∧
 ulC (455892-a) (503804+2*r) B c ∧
 ulC (456514-a) (502729+2*r) B c ∧
 ulC (457232-a) (501467+2*r) B c ∧
 ulC (457960-a) (500010+2*r) B c ∧
 ulC (458300-a) (498532+2*r) B c
def uvC (l c B:ℕ):Prop:=
 (∃B'≤B,uBRB l c B') ∧ (c≤16500 → uAot l c B)
theorem unZ {a w:ℤ} {B:ℕ}:ulC a w B 16501:=by
 intro z l h; omega
theorem una {a w c c':ℤ} {B:ℕ} (lo:c≤c') (t:ulC a w B c):ulC a w B c':=
 fun z l h=>t z (lo.trans l) h
def uBPq (N:ℕ) (a w:ℤ) (B:ℕ) (lo hi s d m e x y p:ℤ):Bool :=
 let c4:=2*x*10000-e
 let c3:=(x^2+2*y+p)*10000-2*x*e
 let c2:=2*x*y*10000-e*(x^2+2*y)+p*c4
 let c1:=y^2*10000-2*x*y*e+p*c3
 decide (2097152≤(N:ℤ)+lo∧m≤765000∧s≤483∧2*d+hi≤873230 ∧
  1000*w+1000*s+2726*hi≤m*1000∧10000*s≤e+7*lo ∧
  10*a-18*lo≤10000*s ∧
  0<d∧0≤e∧0≤m∧0≤x∧0≤y∧((N:ℤ)+2)*p≤3*d^2 ∧
  0≤c4∧0≤c3∧0≤c2∧0≤c1 ∧
  (N:ℤ)*(m*(m^2+x*m+y)^2)*10000<((B-7651:ℕ):ℤ)*(c2*d^2-(N:ℤ)*e*y^2))
set_option maxHeartbeats 3500000 in
theorem udZ {a w:ℤ} {B:ℕ} {lo:ℤ} (N:ℕ) (hi s d m e x y p:ℤ)
  (v:uBPq N a w B lo hi s d m e x y p=true) (t:ulC a w B (hi+1)):ulC a w B lo:=by
 intro z hz zu
 by_cases h:z≤hi
 case neg=>exact t z (by omega) zu
 simp only[uBPq,decide_eq_true_eq] at v
 obtain ⟨u0,u1,u2,u3,u4,u5,u6,dt,en,mn,xn,yn,pp,c4,c3,c2,c1,top⟩:=v
 refine ⟨N,by omega,s,d,m,e,x,y,p,u1,u2,by omega,by omega,by omega,by clear * - hz u6;omega,?_⟩
 unfold umd.level umd.cap umd.c1 umd.c2 umd.c3 umd.c4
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

theorem unroll77 {a w:ℤ} {B:ℕ} {lo:ℤ} (hi s x y:ℤ)
  (t:ulC a w B (hi+1))
  (v:let N:ℕ:=2097152-lo.toNat
     let d:ℤ:=(873230-hi)/2
     let m:=w+s+(2726*hi+999)/1000
     let e:=10000*s-7*lo
     let p:=3*d^2/((N:ℤ)+2)
     uBPq N a w B lo hi s d m e x y p=true:=by decide +kernel):
  ulC a w B lo:=
 udZ (2097152-lo.toNat) hi s ((873230-hi)/2) (w+s+(2726*hi+999)/1000)
  (10000*s-7*lo) x y (3*((873230-hi)/2)^2/(((2097152-lo.toNat:ℕ):ℤ)+2)) v t
end ProximityPrize.SubmissionBinaryLower.ucD.uc3
