import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.P8Pay74x1
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.JointU73
import ProximityPrize.SubmissionBinaryLower.NoSmall73
import ProximityPrize.SubmissionBinaryLower.TCommon73
import ProximityPrize.SubmissionBinaryLower.TLocalThin369
import ProximityPrize.SubmissionBinaryLower.ZhPaySd73
import ProximityPrize.SubmissionBinaryLower.ZhPayFst73
import ProximityPrize.SubmissionBinaryLower.HPayNon73
import ProximityPrize.SubmissionBinaryLower.OuterH73
import ProximityPrize.SubmissionBinaryLower.HPayNo73
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogSum72
import ProximityPrize.SubmissionBinaryLower.FlatSum72
import ProximityPrize.SubmissionBinaryLower.FlatNilSum72
import ProximityPrize.SubmissionBinaryLower.CrossPrelude76
set_option Elab.async false
set_option linter.all false
section JetK6Geometry
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.T60.JetK6
open Polynomial ubQ
section
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree

private theorem addScaled6 {a b:E} {k m:ℤ} (hk:0≤k)
    (aa:a≠0 → k*deg a≤m) (bb:b≠0 → k*deg b≤m) (hn:a+b≠0) :
    k*deg (a+b)≤m:=by
 by_cases an:a=0
 ·rw[an,zero_add] at hn ⊢
  exact bb hn
 by_cases bn:b=0
 ·rw[bn,add_zero] at hn ⊢
  exact aa hn
 have hu:=mul_le_mul_of_nonneg_left (ukm hn) hk
 rcases le_total (deg a) (deg b) with h|h
 ·rw[max_eq_right h] at hu
  exact hu.trans (bb bn)
 ·rw[max_eq_left h] at hu
  exact hu.trans (aa an)

/-- A power in the derivative of Y₀*f provides an upper bound for
the derivative of an independent root of Y₀²*f'. -/
theorem top6 (t:ℕ) (Y₀ f U T P W:E)
 (yn:Y₀≠0) (fn:f≠0) (dn:∂ Y₀≠0) (mn:∂ (Y₀*f)≠0)
 (split:Y₀=U*∂ Y₀+T^(2^t))
 (small:deg U < (2:ℤ)^t)
 (high:∂ T≠0 → (2:ℤ)^t*deg (∂ T)≤deg (∂ Y₀))
 (pwr:∂ (Y₀*f)=P^(2^t)) (fixed:∂ P=0)
 (root:Y₀^2*∂ f=W^(2^t)) (dw:∂ W≠0) :
 (2:ℤ)^t*deg (∂ W)≤deg Y₀+deg (∂ Y₀)+deg f:=by
 let V:=W+T*P
 have pn:P≠0:=by
  intro h
  apply mn
  rw[pwr,h,zero_pow (by positivity)]
 have pm:=ujh _ mn
 rw[uc8 yn fn] at pm
 have form:V^(2^t)=∂ Y₀*(Y₀*f+U*∂ (Y₀*f)):=by
  unfold V
  rw[add_pow_char_pow _ _ 2 t,←root,mul_pow,←pwr]
  have h:T^(2^t)=Y₀+U*∂ Y₀:=by
   conv_rhs => lhs;rw[split]
   rw[add_comm (U*∂ Y₀),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[h,ugO Y₀ f]
  linear_combination (Y₀^2*∂ f)*CharTwo.two_eq_zero (R:=E)
 have splitD:∂ W=∂ V+∂ T*P:=by
  unfold V
  rw[ufR,ugO,fixed,mul_zero,add_zero,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rw[splitD] at dw ⊢
 apply addScaled6 (by positivity) _ _ dw
 ·intro nv
  have vn:V≠0:=by
   intro h
   apply nv
   exact (uh9 _).mpr ⟨0,by rw[h];simp⟩
  have sub:Y₀*f+U*∂ (Y₀*f)≠0:=by
   suffices hh:∂ Y₀*(Y₀*f+U*∂ (Y₀*f))≠0 from right_ne_zero_of_mul hh
   rw[←form]
   exact pow_ne_zero _ vn
  have ub:deg (Y₀*f+U*∂ (Y₀*f))≤deg Y₀+deg f+(2:ℤ)^t:=by
   apply ucs.cap_add _ _ sub
   ·intro _
    rw[uc8 yn fn]
    exact le_add_of_nonneg_right (by positivity)
   ·intro hu
    rw[uc8 (left_ne_zero_of_mul hu) mn]
    omega
  have dv:=congrArg spatialDegree form
  rw[udA vn,uc8 dn sub,Nat.cast_pow,Nat.cast_ofNat] at dv
  have h:=mul_le_mul_of_nonneg_left (ujh V nv) (show 0≤(2:ℤ)^t by positivity)
  rw[mul_sub,mul_one] at h
  omega
 ·intro ne
  have ht:=high (left_ne_zero_of_mul ne)
  rw[uc8 (left_ne_zero_of_mul ne) pn,mul_add]
  rw[pwr,udA pn,Nat.cast_pow,Nat.cast_ofNat] at pm
  omega
end
end ProximityPrize.SubmissionBinaryLower.T60.JetK6
namespace ProximityPrize.SubmissionBinaryLower.T60.JetK6
open ucl Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
local notation "jK" => algebraMap K L
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem locDeg6 (p:K[X]) (pn:p≠0) :
 deg (ext (planeMap p))=↑p.natDegree:=by
 have n:planeMap p≠0:=(_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr pn
 rw[uec jK _ n]
 exact spatialDegree_algebraMap p

theorem split6 {j t:ℕ} (tp:0<t) (tj:t≤j) (J e:K[X]) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) :
 let y₀:=ext (A.terminalY B)
 ∃ U V:EL, y₀=U*∂ y₀+V^(2^t) ∧ deg U < (2:ℤ)^t ∧
  (∂ V≠0 → (2:ℤ)^t*deg (∂ V)≤deg (∂ y₀)):=by
 intro y₀
 obtain ⟨low,high,pos,sm,dh,split⟩:=usP t tp
 have ln:low≠0:=by intro hz;rw[hz,natDegree_zero] at pos;omega
 let a₀:=ext (planeMap (C A.gamma))
 have an:a₀≠0:=extN5 (C_ne_zero.mpr A.gamma_ne)
 have ad:deg a₀=0:=by
  dsimp only[a₀]
  rw[locDeg6 _ (C_ne_zero.mpr A.gamma_ne),natDegree_C,Nat.cast_zero]
 obtain ⟨r₀,hr⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^t) (by positivity)
 let c:=algebraMap L[X] EL (C r₀)
 have hc:c^(2^t)=a₀^4:=by
  change (algebraMap L[X] EL (C r₀))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
  rw[extend_algebraMap,Polynomial.map_C,←map_pow,←map_pow,hr,map_pow,map_pow]
 have cn:c≠0:=by
  intro h
  apply pow_ne_zero 4 an
  rw[←hc,h,zero_pow (by positivity)]
 have dc:∂ c=0:=by dsimp only[c];rw[ufU,derivative_C,map_zero]
 have cd:deg c=0:=by dsimp only[c];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 let P₀:EL:=(ext (planeMap J)^(2^(j-t)))^4
 let E₀:EL:=(ext (planeMap e)^(2^(j-t)))^4
 have ep:E₀≠0:=pow_ne_zero _ (pow_ne_zero _ (extN5 en))
 have shift (p:K[X]):((ext (planeMap p)^(2^(j-t)))^4)^(2^t)=(ext (planeMap p)^(2^j))^4:=by
  simp only[←pow_mul]
  congr 1
  calc
   _ = (2^(j-t)*2^t)*4:=by ring
   _ = _:=by rw[←pow_add,Nat.sub_add_cancel tj]
 have de:∂ y₀=E₀^(2^t):=by
  dsimp only[y₀,E₀]
  rw[z5dy67,dPow,map_pow,map_pow,shift]
 let U:=ext (planeMap low)/a₀^4
 let V:=(ext (planeMap high)*E₀+P₀)/c
 refine ⟨U,V,?_,?_,?_⟩
 ·have loc:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  rw[gPow,show B.den^4=(e^(2^j))^4 by rw[dPow]] at loc
  have loc6:=(congrArg (fun p:K[X]=>p*(e^(2^j))^4) split.symm).trans loc
  have eq:=congrArg (fun p:K[X]=>ext (planeMap p)) loc6
  simp only[map_mul,map_pow,map_add] at eq
  change (ext (planeMap low)+ext (planeMap high)^(2^t))*(ext (planeMap e)^(2^j))^4=
    a₀^4*y₀+(ext (planeMap J)^(2^j))^4 at eq
  rw[←shift e,←shift J] at eq
  change (ext (planeMap low)+ext (planeMap high)^(2^t))*E₀^(2^t)=a₀^4*y₀+P₀^(2^t) at eq
  dsimp only[U,V]
  rw[de,div_pow,hc,add_pow_char_pow _ _ 2 t,mul_pow,div_mul_eq_mul_div,←add_div,
     eq_div_iff (pow_ne_zero 4 an),←add_assoc,←add_mul,eq,add_assoc,
     CharTwo.add_self_eq_zero,add_zero,mul_comm]
 ·dsimp only[U]
  rw[ufz (extN5 ln) (pow_ne_zero 4 an),udA an,ad,locDeg6 _ ln,mul_zero,sub_zero]
  exact_mod_cast sm
 ·intro dv
  have id:∂ V=∂ (ext (planeMap high))*E₀/c:=by
   dsimp only[V]
   rw[uv7 _ _ cn,dc,mul_zero,add_zero,ufR,ugO,show ∂ E₀=0 from u5L _,
      show ∂ P₀=0 from u5L _,mul_zero,add_zero,add_zero,pow_two,mul_div_mul_right _ _ cn]
  rw[id] at dv ⊢
  have nn:=left_ne_zero_of_mul (div_ne_zero_iff.mp dv).1
  have hi:deg (∂ (ext (planeMap high)))≤0:=by
   change deg (∂ (ext (algebraMap K[X] E high)))≤0
   change ∂ (ext (algebraMap K[X] E high))≠0 at nn
   rw[uh8,ufU] at nn ⊢
   have dn:high.derivative≠0:=by
    intro h;apply nn;rw[h,map_zero,map_zero]
   change deg (ext (planeMap high.derivative))≤0
   rw[locDeg6 _ dn]
   exact_mod_cast dh
  rw[ufz (mul_ne_zero nn ep) cn,uc8 nn ep,cd,sub_zero,de,udA ep,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
theorem jump6 {v d:ℤ} (dv:d∣2*v) (k:ℤ) :
 2*v≤k*d ∨ (k+1)*d≤2*v:=by
 by_cases h:2*v≤k*d
 ·exact Or.inl h
 have b:=Int.le_of_dvd (show 0<2*v-k*d by omega) (dvd_sub dv (dvd_mul_left d k))
 rw[add_mul,one_mul]
 omega

private theorem next6 {j v a p:ℤ} (hp:v-p≤j)
 (hj:2*p∣j) (ha:2*p∣a) : a≤j ∨ 2*v-a≤j:=by
 by_cases h:a≤j
 ·exact Or.inl h
 have b:=Int.le_of_dvd (show 0<a-j by omega) (dvd_sub ha hj)
 omega

theorem branch6 {j l:ℕ} (lj:l<j) (J e:K[X]) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 {f R₁:EL} (df:∂ f≠0)
 (dm:∂ (ext (A.terminalY B)*f)≠0)
 (form:∂ (ext (A.terminalY B)*f)=R₁^(2^l)) :
 let y₀:=ext (A.terminalY B)
 let d:=(2:ℤ)^l
 let v (x:L):=2*ord x y₀+ord x f+ord x (∂ f/f)
 ∃ F₀:EL,deg F₀≤0 ∧ (5≤l →
   (∀ x:L,d∣2*v x) ∨
   ∀ (x:L) (g:ℤ),d∣g →
     let jj:=ord x F₀+ord x y₀+4*ord x (ext (planeMap B.den))+ord x f
     4*v x≤4*jj+d ∧ (0≤jj ∨ 2*v x≤jj) ∧ (g+d≤jj ∨ 2*v x-g-d≤jj)):=by
 intro y₀ d v
 by_cases big:5≤l
 ·have yn:y₀≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B)
  have fn:=u3X.nz df
  have dy:∂ y₀=(ext (planeMap B.den))^4:=z5dy67
  have dn:∂ y₀≠0:=by rw[dy];exact pow_ne_zero _ (extN5 B.den_ne)
  have eq (x:L):ord x (y₀^2*∂ f)=v x:=by
   dsimp only[v]
   rw[ord_mul x (pow_ne_zero _ yn) df,ord_pow x yn,ord_div x df fn,Nat.cast_ofNat]
   omega
  rcases u84 (y₀^2*∂ f) (l-1) with ⟨W,root⟩|⟨t,lt,W,dw,root⟩
  ·refine ⟨1,by simp[spatialDegree],fun _ => Or.inl ?_⟩
   intro x
   have wn:W≠0:=by
    intro z
    apply mul_ne_zero (pow_ne_zero 2 yn) df
    rw[root,z,zero_pow (by positivity)]
   rw[←eq,root,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤l)]
   exact dvd_mul_right _ _
  have tp:0<t:=by
   by_contra! h
   have tz:t=0:=by omega
   rw[tz,pow_zero,pow_one] at root
   apply dw
   rw[←root,show ∂ f=(rationalOdd f)^2 from rfl,←mul_pow,uhJ]
  obtain ⟨U,V,split,sm,cap⟩:=split6 tp (by omega : t≤j) J e en gPow dPow
  let P:=R₁^(2^(l-t))
  have pm:∂ (y₀*f)=P^(2^t):=by
   dsimp only[P]
   rw[←pow_mul,←pow_add,Nat.sub_add_cancel (by omega : t≤l)]
   exact form
  have fixed:∂ P=0:=by
   dsimp only[P]
   rw[show l-t=l-t-1+1 by omega,pow_succ,pow_mul,uhJ]
  have top:=top6 t y₀ f U V P W yn fn dn dm split sm cap pm fixed root dw
  let F₀:=(∂ W)^(2^t)/(y₀*∂ y₀*f)
  refine ⟨F₀,?_,fun _ => Or.inr ?_⟩
  ·dsimp only[F₀]
   rw[ufz (pow_ne_zero _ dw) (mul_ne_zero (mul_ne_zero yn dn) fn),uc8 (mul_ne_zero yn dn) fn,
      uc8 yn dn,udA dw,Nat.cast_pow,Nat.cast_ofNat]
   omega
  intro x g gd jj
  let p₀:ℤ:=2^t
  have je:jj=p₀*ord x (∂ W):=by
   dsimp only[jj,F₀,p₀]
   rw[ord_div x (pow_ne_zero _ dw) (mul_ne_zero (mul_ne_zero yn dn) fn),
      ord_mul x (mul_ne_zero yn dn) fn,ord_mul x yn dn,ord_pow x dw,Nat.cast_pow,Nat.cast_ofNat,
      dy,ord_pow x (extN5 B.den_ne),Nat.cast_ofNat]
   omega
  have bd:v x-p₀≤jj:=by
   have wn:=u3X.nz dw
   have low:=ugV x wn dw
   have lh:ord x W-1≤ord x (∂ W):=by omega
   rw[←eq,root,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat,je]
   dsimp only[p₀]
   simpa only[mul_sub,mul_one] using mul_le_mul_of_nonneg_left lh (show 0≤(2:ℤ)^t by positivity)
  have step:2*p₀∣d:=by
   dsimp only[p₀,d]
   rw[←pow_succ']
   exact pow_dvd_pow _ (by omega)
  have scale:4*p₀≤d:=by
   dsimp only[p₀,d]
   rw[show (4:ℤ)=2^2 by decide,←pow_add]
   exact pow_le_pow_right₀ (by decide) (by omega)
  have even:2*p₀∣jj:=by
   have rn:rationalOdd W≠0:=by intro h;apply dw;rw[rationalDerivative,h,zero_pow (by decide)]
   rw[je,rationalDerivative,ord_pow x rn,Nat.cast_ofNat,mul_comm (2:ℤ) p₀]
   exact mul_dvd_mul_left _ (dvd_mul_right _ _)
  exact ⟨by omega,by simpa only [sub_zero] using next6 bd even (dvd_zero (2*p₀)),by
     have z:=next6 bd even (dvd_add (dvd_trans step gd) step)
     omega⟩
 ·exact ⟨1,by simp[spatialDegree],fun h=>False.elim (big h)⟩
end
end ProximityPrize.SubmissionBinaryLower.T60.JetK6
end JetK6Geometry
namespace ProximityPrize.SubmissionBinaryLower.CutSum76G
open Int.Internal.Linear
open Lean (RArray)
abbrev Vec := ℕ → ℤ
abbrev LinearForm := Vec → ℤ
def tailS (x : Vec) : Vec := fun i => x (i + 1)
inductive Fits (base : ℤ) : ℤ → ℤ → LinearForm → Prop
  | done {r : ℤ} (h : 0 ≤ r) : Fits base 0 r (fun _ => 0)
  | put {p r : ℤ} {f : LinearForm} (a : ℤ) (ha : |a| ≤ r) (h : Fits base p r f) :
      Fits base (a + base * p) r (fun x => a * x 0 + f (tailS x))
theorem Fits.weaken {base p r s f} (u : Fits base p r f) (h : r ≤ s) : Fits base p s f := by
  induction u with
  | done hn => exact .done (hn.trans h)
  | put a ha _ ih => exact .put a (ha.trans h) (ih h)
theorem Fits.total {base p q r t f g} (u : Fits base p r f) (v : Fits base q t g) :
    Fits base (p + q) (r + t) (fun x => f x + g x) := by
  induction u generalizing q g t with
  | done h =>
    simp only [zero_add]
    exact v.weaken (le_add_of_nonneg_left h)
  | @put p r f a ha u ih =>
    cases v with
    | done ht =>
      simp only [add_zero]
      exact (Fits.put a ha u).weaken (le_add_of_nonneg_right ht)
    | @put q t g b hb v =>
      have h := Fits.put (a + b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
      rw [show a + base * p + (b + base * q) = a + b + base * (p + q) by ring]
      convert h using 1
      funext x
      ring
theorem Fits.scale {base p r f} (k : ℤ) (u : Fits base p r f) :
    Fits base (k * p) (|k| * r) (fun x => k * f x) := by
  induction u with
  | done h =>
    simp only [mul_zero]
    exact .done (mul_nonneg (abs_nonneg _) h)
  | @put p r f a ha _ ih =>
    have h := Fits.put (k * a) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
    rw [show k * (a + base * p) = k * a + base * (k * p) by ring]
    convert h using 1
    funext x
    ring
theorem Fits.zero {base p r f} (hb : 0 < base) (u : Fits base p r f)
    (bound : r < base) (balance : p = 0) (x : Vec) : f x = 0 := by
  induction u generalizing x with
  | done => rfl
  | @put p r f a ha _ ih =>
    have t := abs_lt.mp (lt_of_le_of_lt ha bound)
    have hp : p = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : p ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ p := by omega
        nlinarith
    have ha0 : a = 0 := by rw [hp, mul_zero, add_zero] at balance; exact balance
    simp only [ha0, zero_mul, zero_add]
    exact ih bound hp _
structure Code where
  val : ℤ
  rad : ℤ
def coeff (base : ℤ) (i : ℕ) : Code := ⟨base ^ i, 1⟩
def inc (u v : Code) : Code := ⟨u.val + v.val, u.rad + v.rad⟩
def mul (a : ℤ) (u : Code) : Code := ⟨a * u.val, |a| * u.rad⟩
def atom (n : ℤ) : Code := ⟨n, |n|⟩
def diff (u v : Code) : Code := ⟨u.val - v.val, u.rad + v.rad⟩
abbrev HasCode (base : ℤ) (q : Code) (f : LinearForm) := Fits base q.val q.rad f
theorem coeff_ok (base : ℤ) (i : ℕ) : HasCode base (coeff base i) (fun x => x i) := by
  induction i with
  | zero =>
    have a := Fits.put (base := base) 1 (show |(1 : ℤ)| ≤ 1 by decide) (.done (by decide))
    simpa [HasCode, coeff] using a
  | succ i ih =>
    have a := Fits.put (base := base) 0 (show |(0 : ℤ)| ≤ (coeff base i).rad by simp [coeff]) ih
    simpa [HasCode, coeff, tailS, pow_succ'] using a
theorem atom_ok (base : ℤ) (n : ℤ) : HasCode base (atom n) (fun x => n * x 0) := by
  have a := Fits.put (base := base) n (le_refl |n|) (.done (abs_nonneg n))
  simpa [HasCode, atom] using a
theorem inc_ok {base u v f g} (a : HasCode base u f) (b : HasCode base v g) :
    HasCode base (inc u v) (fun x => f x + g x) := a.total b
theorem mul_ok {base u f} (k : ℤ) (a : HasCode base u f) :
    HasCode base (mul k u) (fun x => k * f x) := a.scale k
theorem diff_ok {base u v f g} (a : HasCode base u f) (b : HasCode base v g) :
    HasCode base (diff u v) (fun x => f x - g x) := by
  have c := a.total (b.scale (-1))
  simpa [HasCode, diff, sub_eq_add_neg] using c
def form (e : Expr) : LinearForm
  | x => match e with
    | .num k => k * x 0
    | .var i => x (i + 1)
    | .add a b => form a x + form b x
    | .sub a b => form a x - form b x
    | .neg a => -form a x
    | .mulL k a => k * form a x
    | .mulR a k => k * form a x
def encode (base : ℤ) : Expr → Code
  | .num k => atom k
  | .var i => coeff base (i + 1)
  | .add a b => inc (encode base a) (encode base b)
  | .sub a b => diff (encode base a) (encode base b)
  | .neg a => mul (-1) (encode base a)
  | .mulL k a => mul k (encode base a)
  | .mulR a k => mul k (encode base a)
theorem encode_ok (base : ℤ) (e : Expr) : HasCode base (encode base e) (form e) := by
  induction e with
  | num k => exact atom_ok base k
  | var i => exact coeff_ok base (i + 1)
  | add a b p q => exact inc_ok p q
  | sub a b p q => exact diff_ok p q
  | neg a p => simpa [encode, form] using mul_ok (-1) p
  | mulL k a p => exact mul_ok k p
  | mulR a k p => exact mul_ok k p
def point (c : Context) : Vec
  | 0 => 1
  | i + 1 => c.get i
theorem denote_eq (c : Context) (e : Expr) : form e (point c) = e.denote c := by
  induction e with
  | num k => simp [form, point, Expr.denote]
  | var i => rfl
  | add a b p q => simp [form, Expr.denote, p, q]
  | sub a b p q => simp [form, Expr.denote, p, q]
  | neg a p => simp [form, Expr.denote, p]
  | mulL k a p => simp [form, Expr.denote, p]
  | mulR a k p => simp [form, Expr.denote, p, mul_comm]
inductive Formula where
  | le : Expr → Expr → Formula
  | lt : Expr → Expr → Formula
  | alt : Formula → Formula → Formula
  | both : Formula → Formula → Formula
def seen (c : Context) : Formula → Prop
  | .le a b => a.denote c ≤ b.denote c
  | .lt a b => a.denote c < b.denote c
  | .alt a b => seen c a ∨ seen c b
  | .both a b => seen c a ∧ seen c b
def present (c : Context) : RArray Formula → Prop
  | .leaf f => seen c f
  | .branch _ a b => present c a ∧ present c b
def Can (base : ℤ) (c : Context) (q : Code) : Prop :=
  ∃ f : LinearForm, HasCode base q f ∧ f (point c) ≤ 0
theorem zero_ok (base : ℤ) (c : Context) : Can base c ⟨0, 0⟩ :=
  ⟨fun _ => 0, .done (le_refl 0), le_refl 0⟩
theorem combine {base : ℤ} {c : Context} {u v : Code} (m : ℕ) (p : Can base c u) (q : Can base c v) :
    Can base c (inc (mul (m : ℤ) u) v) := by
  obtain ⟨f, a, s⟩ := p
  obtain ⟨g, b, t⟩ := q
  exact ⟨_, (a.scale (m : ℤ)).total b,
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) s) t⟩
theorem excess {base : ℤ} {c : Context} {x : Code} (hb : 0 < base) (p : Can base c x)
    (h1 : 0 < x.val) (h2 : x.rad + x.val < base) : False := by
  obtain ⟨f, a, u⟩ := p
  have d := diff_ok a (atom_ok base x.val)
  have small : (diff x (atom x.val)).rad < base := by
    simpa [diff, atom, abs_of_pos h1] using h2
  have eq : (diff x (atom x.val)).val = 0 := by simp [diff, atom]
  have z := d.zero hb small eq (point c)
  have m : f (point c) = x.val := by
    have : f (point c) - x.val * 1 = 0 := by simpa [point] using z
    omega
  omega
structure N3 where
  p : Nat
  n : Nat
  r : Nat
structure NCode where
  neg : Bool
  mag : Nat
  rad : Nat
inductive EncF where
  | atom : NCode → EncF
  | alt  : EncF → EncF → EncF
  | both : EncF → EncF → EncF
inductive UProof where
  | vsum  : Nat → Nat → UProof
  | sum2  : Nat → Nat → UProof
  | stepU : Nat → UProof → UProof → UProof
  | unpU  : Nat → UProof → UProof
  | cutVU : Nat → Int → UProof → UProof → UProof
  | cutEU : Expr → Int → UProof → UProof → UProof
noncomputable def encExpr (shift : Nat) (e : Expr) : N3 :=
  @Expr.rec (fun _ => N3)
    (fun k => @Int.casesOn (fun _ => N3) k
      (fun m => ⟨m, 0, m⟩)
      (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩))
    (fun i => ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ i)), 0, 1⟩)
    (fun _ _ x y => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      @N3.casesOn (fun _ => N3) y fun yp yn yr =>
        ⟨Nat.add xp yp, Nat.add xn yn, Nat.add xr yr⟩)
    (fun _ _ x y => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      @N3.casesOn (fun _ => N3) y fun yp yn yr =>
        ⟨Nat.add xp yn, Nat.add xn yp, Nat.add xr yr⟩)
    (fun _ x => @N3.casesOn (fun _ => N3) x fun xp xn xr => ⟨xn, xp, xr⟩)
    (fun k _ x => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m xp, Nat.mul m xn, Nat.mul m xr⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m' xn, Nat.mul m' xp, Nat.mul m' xr⟩))
    (fun _ k x => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m xp, Nat.mul m xn, Nat.mul m xr⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m' xn, Nat.mul m' xp, Nat.mul m' xr⟩))
    e
noncomputable def normN3 (p n r : Nat) : NCode :=
  @Bool.casesOn (fun _ => NCode) (Nat.ble n p)
    ⟨true, Nat.sub n p, r⟩
    ⟨false, Nat.sub p n, r⟩
noncomputable def scaleN3 (k : Int) (x : N3) : N3 :=
  @Int.casesOn (fun _ => N3) k
    (fun m => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      ⟨Nat.mul m xp, Nat.mul m xn, Nat.mul m xr⟩)
    (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      ⟨Nat.mul m' xn, Nat.mul m' xp, Nat.mul m' xr⟩)
noncomputable def subN3Code (a b : N3) : NCode :=
  @N3.casesOn (fun _ => NCode) a fun ap an ar =>
    @N3.casesOn (fun _ => NCode) b fun bp bn br =>
      normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)
noncomputable def encInt (k : Int) : N3 :=
  @Int.casesOn (fun _ => N3) k
    (fun m => ⟨m, 0, m⟩)
    (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩)
noncomputable def encFormula (shift : Nat) (f : Formula) : EncF :=
  @Formula.rec (fun _ => EncF)
    (fun a b => .atom (subN3Code (encExpr shift a) (encExpr shift b)))
    (fun a b => @N3.casesOn (fun _ => EncF) (encExpr shift a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encExpr shift b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    (fun _ _ il ir => .alt il ir)
    (fun _ _ il ir => .both il ir)
    f
noncomputable def encTree (shift : Nat) (t : RArray Formula) : RArray EncF :=
  @RArray.rec Formula (fun _ => RArray EncF)
    (fun f => .leaf (encFormula shift f))
    (fun k _ _ il ir => .branch k il ir)
    t
noncomputable def rget {α : Type} (t : RArray α) (i : Nat) : α :=
  @RArray.rec α (fun _ => α)
    (fun x => x)
    (fun k _ _ il ir => @Bool.casesOn (fun _ => α) (Nat.blt i k) ir il)
    t
noncomputable def rgetC {α : Type} (t : RArray α) (i : Nat) : α :=
  @Nat.casesOn (fun _ => α) i (rget t 0) (fun j => rget t (Nat.succ j))
noncomputable def rset {α : Type} (t : RArray α) (i : Nat) (v : α) : RArray α :=
  @RArray.rec α (fun _ => RArray α)
    (fun _ => .leaf v)
    (fun k a b il ir => @Bool.casesOn (fun _ => RArray α) (Nat.blt i k) (.branch k a ir) (.branch k il b))
    t
noncomputable def pickEnc (s : Bool) (ef : EncF) : EncF :=
  @EncF.casesOn (fun _ => EncF) ef
    (fun v => .atom v)
    (fun l r => @Bool.casesOn (fun _ => EncF) s l r)
    (fun l r => .both l r)
noncomputable def projAtom (ef : EncF) : NCode :=
  @EncF.casesOn (fun _ => NCode) ef
    (fun v => v)
    (fun _ _ => ⟨false, 0, 0⟩)
    (fun _ _ => ⟨false, 0, 0⟩)
noncomputable def overNat (baseN p neg r : Nat) : Bool :=
  Nat.ble (Nat.succ neg) p && Nat.ble (Nat.succ (Nat.add r p)) (Nat.add neg baseN)
noncomputable def insertUnp (ef : EncF) : RArray EncF → Nat → Nat → RArray EncF × Nat :=
  @EncF.rec (fun _ => RArray EncF → Nat → Nat → RArray EncF × Nat)
    (fun v cur slot nf => (rset cur slot (.atom v), nf))
    (fun l r _ _ cur slot nf => (rset cur slot (.alt l r), nf))
    (fun _ _ ihl ihr cur slot nf =>
      @Prod.casesOn (RArray EncF) Nat (fun _ => RArray EncF × Nat)
        (ihl cur slot (Nat.add nf 1)) fun cur1 nf1 =>
        ihr cur1 nf nf1)
    ef
noncomputable def check2 (baseN : Nat) (cur : RArray EncF) (i j : Nat) : Bool :=
  @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur i)) fun n1 m1 r1 =>
    @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur j)) fun n2 m2 r2 =>
      @Bool.casesOn (fun _ => Bool) n1
        (@Bool.casesOn (fun _ => Bool) n2
          (overNat baseN (Nat.add m1 m2) 0 (Nat.add r1 r2))
          (overNat baseN m1 m2 (Nat.add r1 r2)))
        (@Bool.casesOn (fun _ => Bool) n2
          (overNat baseN m2 m1 (Nat.add r1 r2))
          false)
noncomputable def payLoopV (baseN : Nat) (cur : RArray EncF) (n : Nat) :
    Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ p neg r => overNat baseN p neg r)
    (fun _ ih rem p neg r =>
      let idx := Nat.land rem 127
      @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land rem 128) 0)
        (let nb := Nat.land (Nat.shiftRight rem 8) 63
         let sh := Nat.mul nb 8
         let r1 := Nat.shiftRight rem 14
         let a := Nat.land r1 (Nat.sub (Nat.shiftLeft 1 sh) 1)
         let rem' := Nat.shiftRight r1 sh
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (ih rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (let a := Nat.land (Nat.shiftRight rem 8) 255
         let rem' := Nat.shiftRight rem 16
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (ih rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))))
    n
noncomputable def validU (shift baseN : Nat) (p : UProof) :
    RArray EncF → Nat → Bool :=
  @UProof.rec (fun _ => RArray EncF → Nat → Bool)
    (fun n k cur _ => payLoopV baseN cur n k 0 0 0)
    (fun i j cur _ => check2 baseN cur i j)
    (fun i _ _ ihl ihr cur nf =>
      let old := rgetC cur i
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc false old) cur i nf) fun cL nL => ihl cL nL) &&
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc true old) cur i nf) fun cR nR => ihr cR nR))
    (fun i _ ih cur nf =>
      let old := rgetC cur i
      @Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp old cur i nf) fun c1 n1 => ih c1 n1)
    (fun v k _ _ ihl ihr cur nf =>
      let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ v)), 0, 1⟩
      let nf1 := Nat.add nf 1
      ihl (rset cur nf (.atom (subN3Code ev (encInt k)))) nf1 &&
      ihr (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) nf1)
    (fun e k _ _ ihl ihr cur nf =>
      let ev := encExpr shift e
      let nf1 := Nat.add nf 1
      ihl (rset cur nf (.atom (subN3Code ev (encInt k)))) nf1 &&
      ihr (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) nf1)
    p
def ncodeToCode (v : NCode) : Code :=
  ⟨if v.neg then -(v.mag : Int) else (v.mag : Int), (v.rad : Int)⟩
def n3ToCode (x : N3) : Code :=
  ⟨(x.p : Int) - (x.n : Int), (x.r : Int)⟩
def seenEnc (base : ℤ) (c : Context) : EncF → Prop
  | .atom v => Can base c (ncodeToCode v)
  | .alt l r => seenEnc base c l ∨ seenEnc base c r
  | .both l r => seenEnc base c l ∧ seenEnc base c r
def presentEnc (base : ℤ) (c : Context) : RArray EncF → Prop
  | .leaf v => seenEnc base c v
  | .branch _ a b => presentEnc base c a ∧ presentEnc base c b
theorem normN3_spec (p n r : Nat) : ncodeToCode (normN3 p n r) = ⟨(p : Int) - (n : Int), (r : Int)⟩ := by
  unfold normN3 ncodeToCode
  by_cases h : n ≤ p
  · have hb : Nat.ble n p = true := Nat.ble_eq.mpr h
    rw [hb]; simp; omega
  · have hb : Nat.ble n p = false := by
      cases hc : Nat.ble n p with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp hc) h
    rw [hb]; simp; omega
theorem subN3Code_spec (a b : N3) :
    ncodeToCode (subN3Code a b) = diff (n3ToCode a) (n3ToCode b) := by
  cases a with
  | mk ap an ar =>
    cases b with
    | mk bp bn br =>
      change ncodeToCode (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)) = _
      rw [normN3_spec]
      simp only [diff, n3ToCode, Nat.add_eq, Nat.cast_add]
      congr 1 <;> ring
theorem encInt_spec (k : Int) : n3ToCode (encInt k) = atom k := by
  cases k with
  | ofNat m => simp [encInt, n3ToCode, atom]
  | negSucc m =>
    simp only [encInt, n3ToCode, atom, Nat.cast_zero, zero_sub]
    rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
    congr 1 <;> (push_cast; ring)
theorem scaleN3_spec (k : Int) (x : N3) : n3ToCode (scaleN3 k x) = mul k (n3ToCode x) := by
  cases x with
  | mk xp xn xr =>
    cases k with
    | ofNat m =>
      simp only [scaleN3, n3ToCode, mul, Nat.mul_eq, Nat.cast_mul, Int.ofNat_eq_coe,
        abs_of_nonneg (Int.natCast_nonneg m)]
      congr 1 <;> ring
    | negSucc m =>
      simp only [scaleN3, n3ToCode, mul, Nat.mul_eq, Nat.cast_mul]
      rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
      congr 1 <;> (push_cast; ring)
theorem shiftLeft_one_eq_pow (k : Nat) : ((Nat.shiftLeft 1 k : Nat) : Int) = (2 : Int) ^ k := by
  change (((1 <<< k : Nat) : Int)) = (2 : Int) ^ k
  rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow]; rfl
theorem encExpr_spec (shift : Nat) : ∀ (e : Expr), n3ToCode (encExpr shift e) = encode ((2 : Int) ^ shift) e
  | .num k => encInt_spec k
  | .var i => by
    change n3ToCode ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ i)), 0, 1⟩ = _
    simp only [n3ToCode, encode, coeff, Nat.cast_zero, sub_zero]
    congr 1
    rw [shiftLeft_one_eq_pow, ← pow_mul]; rfl
  | .add a b => by
    have ha := encExpr_spec shift a; have hb := encExpr_spec shift b
    change n3ToCode (@N3.casesOn (fun _ => N3) (encExpr shift a) fun ap an ar =>
      @N3.casesOn (fun _ => N3) (encExpr shift b) fun bp bn br =>
        ⟨Nat.add ap bp, Nat.add an bn, Nat.add ar br⟩) = _
    cases h1 : encExpr shift a; cases h2 : encExpr shift b
    rw [h1] at ha; rw [h2] at hb
    simp only [encode, inc, n3ToCode, Nat.add_eq, Nat.cast_add] at ha hb ⊢
    rw [← ha, ← hb]; congr 1 <;> ring
  | .sub a b => by
    have ha := encExpr_spec shift a; have hb := encExpr_spec shift b
    change n3ToCode (@N3.casesOn (fun _ => N3) (encExpr shift a) fun ap an ar =>
      @N3.casesOn (fun _ => N3) (encExpr shift b) fun bp bn br =>
        ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br⟩) = _
    cases h1 : encExpr shift a; cases h2 : encExpr shift b
    rw [h1] at ha; rw [h2] at hb
    simp only [encode, diff, n3ToCode, Nat.add_eq, Nat.cast_add] at ha hb ⊢
    rw [← ha, ← hb]; congr 1 <;> ring
  | .neg a => by
    have ha := encExpr_spec shift a
    change n3ToCode (@N3.casesOn (fun _ => N3) (encExpr shift a) fun ap an ar => ⟨an, ap, ar⟩) = _
    cases h1 : encExpr shift a; rw [h1] at ha
    simp only [encode, mul, n3ToCode, abs_neg, abs_one, one_mul, neg_one_mul] at ha ⊢
    rw [← ha]; congr 1 <;> ring
  | .mulL k a => by
    change n3ToCode (scaleN3 k (encExpr shift a)) = _
    rw [scaleN3_spec, encExpr_spec shift a]; rfl
  | .mulR a k => by
    change n3ToCode (scaleN3 k (encExpr shift a)) = _
    rw [scaleN3_spec, encExpr_spec shift a]; rfl
theorem encFormula_sound (shift : Nat) {c : Context} :
    ∀ {f : Formula}, seen c f → seenEnc ((2 : Int) ^ shift) c (encFormula shift f)
  | .le a b, h => by
    change Can ((2 : Int) ^ shift) c (ncodeToCode (subN3Code (encExpr shift a) (encExpr shift b)))
    rw [subN3Code_spec, encExpr_spec, encExpr_spec]
    refine ⟨_, diff_ok (encode_ok _ a) (encode_ok _ b), ?_⟩
    rw [denote_eq, denote_eq]; exact sub_nonpos.mpr h
  | .lt a b, h => by
    have ha := encExpr_spec shift a; have hb := encExpr_spec shift b
    show seenEnc ((2 : Int) ^ shift) c (@N3.casesOn (fun _ => EncF) (encExpr shift a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encExpr shift b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    cases h1 : encExpr shift a with
    | mk ap an ar =>
      cases h2 : encExpr shift b with
      | mk bp bn br =>
        rw [h1] at ha; rw [h2] at hb
        change Can ((2 : Int) ^ shift) c (ncodeToCode (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
        rw [normN3_spec]
        have hd : HasCode ((2 : Int) ^ shift) (inc (diff (encode ((2 : Int) ^ shift) a) (encode ((2 : Int) ^ shift) b)) (atom 1))
            (fun x => (form a x - form b x) + 1 * x 0) :=
          inc_ok (diff_ok (encode_ok _ a) (encode_ok _ b)) (atom_ok _ 1)
        refine ⟨fun x => (form a x - form b x) + 1 * x 0, ?_, ?_⟩
        · convert hd using 1
          rw [← ha, ← hb]
          simp only [inc, diff, atom, n3ToCode, Nat.add_eq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
          have h1' : |(1 : Int)| = 1 := by decide
          congr 1 <;> linarith [h1']
        · simp only [point, mul_one, denote_eq]
          have : a.denote c < b.denote c := h
          omega
  | .alt l r, h => h.imp (encFormula_sound shift) (encFormula_sound shift)
  | .both l r, h => ⟨encFormula_sound shift h.1, encFormula_sound shift h.2⟩
theorem encTree_present (shift : Nat) {c : Context} :
    ∀ {t : RArray Formula}, present c t → presentEnc ((2 : Int) ^ shift) c (encTree shift t)
  | .leaf f, h => encFormula_sound shift h
  | .branch _ a b, h => ⟨encTree_present shift h.1, encTree_present shift h.2⟩
theorem rget_present {base : ℤ} {c : Context} : ∀ {t : RArray EncF}, presentEnc base c t → ∀ i, seenEnc base c (rget t i)
  | .leaf _, h, _ => h
  | .branch _ _ _, h, i => by
    show seenEnc base c (@Bool.casesOn (fun _ => EncF) (Nat.blt i _) (rget _ i) (rget _ i))
    cases Nat.blt i _
    · exact rget_present h.2 i
    · exact rget_present h.1 i
theorem rgetC_present {base : ℤ} {c : Context} {t : RArray EncF} (h : presentEnc base c t) (i : Nat) :
    seenEnc base c (rgetC t i) := by
  cases i <;> exact rget_present h _
theorem rset_present {base : ℤ} {c : Context} : ∀ {t : RArray EncF}, presentEnc base c t →
    ∀ (i : Nat) {v : EncF}, seenEnc base c v → presentEnc base c (rset t i v)
  | .leaf _, _, _, _, hv => hv
  | .branch k a b, h, i, v, hv => by
    show presentEnc base c (@Bool.casesOn (fun _ => RArray EncF) (Nat.blt i k) (.branch k a (rset b i v)) (.branch k (rset a i v) b))
    cases Nat.blt i k
    · exact ⟨h.1, rset_present h.2 i hv⟩
    · exact ⟨rset_present h.1 i hv, h.2⟩
theorem pickEnc_sound {base : ℤ} {c : Context} {ef : EncF} (h : seenEnc base c ef) :
    seenEnc base c (pickEnc false ef) ∨ seenEnc base c (pickEnc true ef) := by
  cases ef with
  | atom _ => exact Or.inl h
  | alt _ _ => exact h
  | both _ _ => exact Or.inl h
theorem projAtom_sound {base : ℤ} {c : Context} {ef : EncF} (h : seenEnc base c ef) :
    Can base c (ncodeToCode (projAtom ef)) := by
  cases ef with
  | atom _ => exact h
  | alt _ _ => exact zero_ok base c
  | both _ _ => exact zero_ok base c
theorem cut_sound {base : ℤ} (c : Context) (ev : N3) (fe : LinearForm) (hfe : HasCode base (n3ToCode ev) fe) (k : Int) :
    Can base c (ncodeToCode (subN3Code ev (encInt k))) ∨
    Can base c (ncodeToCode (subN3Code (encInt (Int.add k 1)) ev)) := by
  rw [subN3Code_spec, subN3Code_spec, encInt_spec, encInt_spec]
  rcases le_or_gt (fe (point c)) k with h | h
  · left
    refine ⟨_, diff_ok hfe (atom_ok base k), ?_⟩
    simp only [point, mul_one]; omega
  · right
    refine ⟨_, diff_ok (atom_ok base (Int.add k 1)) hfe, ?_⟩
    simp only [point, mul_one]; change (k + 1) - fe (point c) ≤ 0; omega
theorem overNat_sound {baseN : Nat} {c : Context} {p neg r : Nat}
    (hb : 0 < (baseN : ℤ)) (hc : Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩)
    (ho : overNat baseN p neg r = true) : False := by
  unfold overNat at ho
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at ho
  apply excess hb hc
  · dsimp only; omega
  · dsimp only; omega
theorem combine_ncode {base : ℤ} {c : Context} {p neg r a : Nat} {v : NCode}
    (hc : Can base c ⟨(p : Int) - neg, r⟩) (hv : Can base c (ncodeToCode v)) :
    (v.neg = false → Can base c ⟨((Nat.add p (Nat.mul a v.mag) : Nat) : Int) - neg, (Nat.add r (Nat.mul a v.rad) : Nat)⟩) ∧
    (v.neg = true → Can base c ⟨(p : Int) - (Nat.add neg (Nat.mul a v.mag) : Nat), (Nat.add r (Nat.mul a v.rad) : Nat)⟩) := by
  have hcomb := combine a hv hc
  constructor
  · intro hf
    convert hcomb using 1
    simp only [inc, mul, ncodeToCode, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq,
      Nat.cast_add, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring
  · intro ht
    convert hcomb using 1
    simp only [inc, mul, ncodeToCode, ht, ↓reduceIte, Nat.add_eq, Nat.mul_eq,
      Nat.cast_add, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring
theorem insertUnp_present {base : ℤ} {c : Context} :
    ∀ (ef : EncF) (cur : RArray EncF) (slot nf : Nat),
      presentEnc base c cur → seenEnc base c ef → presentEnc base c (insertUnp ef cur slot nf).1
  | .atom _, cur, slot, _, h1, h => rset_present h1 slot h
  | .alt _ _, cur, slot, _, h1, h => rset_present h1 slot h
  | .both a b, cur, slot, nf, h1, h => by
    change presentEnc base c
      (@Prod.casesOn (RArray EncF) Nat (fun _ => RArray EncF × Nat)
        (insertUnp a cur slot (Nat.add nf 1)) fun cur1 nf1 =>
        insertUnp b cur1 nf nf1).1
    have ha := insertUnp_present a cur slot (Nat.add nf 1) h1 h.1
    cases heq : insertUnp a cur slot (Nat.add nf 1) with
    | mk cur1 nf1 =>
      rw [heq] at ha
      exact insertUnp_present b cur1 nf nf1 ha h.2
theorem check2_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (hb : 0 < (baseN : ℤ)) (h1 : presentEnc (baseN : ℤ) c cur) (i j : Nat)
    (h : check2 baseN cur i j = true) : False := by
  have hi := projAtom_sound (rgetC_present h1 i)
  have hj := projAtom_sound (rgetC_present h1 j)
  unfold check2 at h
  cases hvi : projAtom (rgetC cur i) with
  | mk n1 m1 r1 =>
    cases hvj : projAtom (rgetC cur j) with
    | mk n2 m2 r2 =>
      rw [hvi] at hi h
      rw [hvj] at hj h
      have hcomb := combine 1 hj (combine 1 hi (zero_ok (baseN : ℤ) c))
      cases n1 with
      | false =>
        cases n2 with
        | false =>
          have hc : Can (baseN : ℤ) c ⟨((Nat.add m1 m2 : Nat) : Int) - (0 : Nat), (Nat.add r1 r2 : Nat)⟩ := by
            convert hcomb using 1
            simp only [inc, mul, ncodeToCode, Bool.false_eq_true, ↓reduceIte, Nat.add_eq,
              Nat.cast_add, Nat.cast_zero, abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact overNat_sound hb hc h
        | true =>
          have hc : Can (baseN : ℤ) c ⟨(m1 : Int) - (m2 : Nat), (Nat.add r1 r2 : Nat)⟩ := by
            convert hcomb using 1
            simp only [inc, mul, ncodeToCode, Bool.false_eq_true, ↓reduceIte, Nat.add_eq,
              Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact overNat_sound hb hc h
      | true =>
        cases n2 with
        | false =>
          have hc : Can (baseN : ℤ) c ⟨(m2 : Int) - (m1 : Nat), (Nat.add r1 r2 : Nat)⟩ := by
            convert hcomb using 1
            simp only [inc, mul, ncodeToCode, Bool.false_eq_true, ↓reduceIte, Nat.add_eq,
              Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact overNat_sound hb hc h
        | true => cases h
theorem payStepV_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (n rem' p neg r a : Nat) (ef : EncF)
    (hef : seenEnc (baseN : ℤ) c ef) (hc : Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩)
    (ih : ∀ (rem0 p0 neg0 r0 : Nat), Can (baseN : ℤ) c ⟨(p0 : Int) - neg0, r0⟩ →
      payLoopV baseN cur n rem0 p0 neg0 r0 = true → False)
    (h : (@NCode.casesOn (fun _ => Bool) (projAtom ef) fun vn vm vr =>
      @Bool.casesOn (fun _ => Bool) vn
        (payLoopV baseN cur n rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
        (payLoopV baseN cur n rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) = true) :
    False := by
  have hp := projAtom_sound hef
  have hcomb := @combine_ncode (baseN : ℤ) c p neg r a (projAtom ef) hc hp
  cases hv : projAtom ef with
  | mk vn vm vr =>
    rw [hv] at h hcomb
    cases vn with
    | false => exact ih _ _ _ _ (hcomb.1 rfl) h
    | true => exact ih _ _ _ _ (hcomb.2 rfl) h
theorem payLoopV_succ (baseN : Nat) (cur : RArray EncF) (n rem p neg r : Nat) :
    payLoopV baseN cur (n + 1) rem p neg r =
      let idx := Nat.land rem 127
      @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land rem 128) 0)
        (let nb := Nat.land (Nat.shiftRight rem 8) 63
         let sh := Nat.mul nb 8
         let r1 := Nat.shiftRight rem 14
         let a := Nat.land r1 (Nat.sub (Nat.shiftLeft 1 sh) 1)
         let rem' := Nat.shiftRight r1 sh
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (payLoopV baseN cur n rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (payLoopV baseN cur n rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (let a := Nat.land (Nat.shiftRight rem 8) 255
         let rem' := Nat.shiftRight rem 16
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (payLoopV baseN cur n rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (payLoopV baseN cur n rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) := rfl
theorem payLoopV_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (hb : 0 < (baseN : ℤ)) (h1 : presentEnc (baseN : ℤ) c cur) :
    ∀ (n rem p neg r : Nat), Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩ →
      payLoopV baseN cur n rem p neg r = true → False
  | 0, _, p, neg, r, hc, h => overNat_sound hb hc h
  | n + 1, rem, p, neg, r, hc, h => by
    rw [payLoopV_succ] at h
    cases hflg : Nat.beq (Nat.land rem 128) 0 with
    | false =>
      rw [hflg] at h
      exact payStepV_sound n _ p neg r _ (rgetC cur (Nat.land rem 127))
        (rgetC_present h1 _) hc (payLoopV_sound hb h1 n) h
    | true =>
      rw [hflg] at h
      exact payStepV_sound n _ p neg r _ (rgetC cur (Nat.land rem 127))
        (rgetC_present h1 _) hc (payLoopV_sound hb h1 n) h
theorem validU_sound (shift baseN : Nat) (heq : (baseN : ℤ) = (2 : Int) ^ shift)
    {c : Context} :
    ∀ (p : UProof) (cur : RArray EncF) (nf : Nat),
      presentEnc (baseN : ℤ) c cur → validU shift baseN p cur nf = true → False
  | .vsum n k, cur, _, h1, h => by
    have hb : 0 < (baseN : ℤ) := by rw [heq]; positivity
    exact payLoopV_sound hb h1 n k 0 0 0 (zero_ok _ c) h
  | .sum2 i j, cur, _, h1, h => by
    have hb : 0 < (baseN : ℤ) := by rw [heq]; positivity
    exact check2_sound hb h1 i j h
  | .stepU i l r, cur, nf, h1, h => by
    change ((@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc false (rgetC cur i)) cur i nf) fun cL nL => validU shift baseN l cL nL) &&
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc true (rgetC cur i)) cur i nf) fun cR nR => validU shift baseN r cR nR)) = true at h
    rw [Bool.and_eq_true] at h
    rcases pickEnc_sound (rgetC_present h1 i) with hl | hr
    · have hp := insertUnp_present (pickEnc false (rgetC cur i)) cur i nf h1 hl
      cases hq : insertUnp (pickEnc false (rgetC cur i)) cur i nf with
      | mk cL nL =>
        rw [hq] at hp h
        exact validU_sound shift baseN heq l cL nL hp h.1
    · have hp := insertUnp_present (pickEnc true (rgetC cur i)) cur i nf h1 hr
      cases hq : insertUnp (pickEnc true (rgetC cur i)) cur i nf with
      | mk cR nR =>
        rw [hq] at hp h
        exact validU_sound shift baseN heq r cR nR hp h.2
  | .unpU i p, cur, nf, h1, h => by
    change (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (rgetC cur i) cur i nf) fun c1 n1 => validU shift baseN p c1 n1) = true at h
    have hp := insertUnp_present (rgetC cur i) cur i nf h1 (rgetC_present h1 i)
    cases hq : insertUnp (rgetC cur i) cur i nf with
    | mk c1 n1 =>
      rw [hq] at hp h
      exact validU_sound shift baseN heq p c1 n1 hp h
  | .cutVU v k l r, cur, nf, h1, h => by
    let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ v)), 0, 1⟩
    have hfe : HasCode (baseN : ℤ) (n3ToCode ev) (form (.var v)) := by
      rw [heq]
      change HasCode ((2 : Int) ^ shift) (n3ToCode (encExpr shift (.var v))) (form (.var v))
      rw [encExpr_spec]; exact encode_ok _ (.var v)
    change (validU shift baseN l (rset cur nf (.atom (subN3Code ev (encInt k)))) (Nat.add nf 1) &&
      validU shift baseN r (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) (Nat.add nf 1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c ev (form (.var v)) hfe k with hl | hr
    · exact validU_sound shift baseN heq l _ _ (rset_present h1 nf (v := .atom _) hl) h.1
    · exact validU_sound shift baseN heq r _ _ (rset_present h1 nf (v := .atom _) hr) h.2
  | .cutEU e k l r, cur, nf, h1, h => by
    have hfe : HasCode (baseN : ℤ) (n3ToCode (encExpr shift e)) (form e) := by
      rw [heq, encExpr_spec]; exact encode_ok _ e
    change (validU shift baseN l (rset cur nf (.atom (subN3Code (encExpr shift e) (encInt k)))) (Nat.add nf 1) &&
      validU shift baseN r (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) (encExpr shift e)))) (Nat.add nf 1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c (encExpr shift e) (form e) hfe k with hl | hr
    · exact validU_sound shift baseN heq l _ _ (rset_present h1 nf (v := .atom _) hl) h.1
    · exact validU_sound shift baseN heq r _ _ (rset_present h1 nf (v := .atom _) hr) h.2
theorem _go (shift : Nat) (c : Context) (t : RArray Formula)
    (p : UProof) (nf : Nat) (h : present c t)
    (cert : validU shift (Nat.shiftLeft 1 shift) p (encTree shift t) nf = true) : False := by
  have heq : ((Nat.shiftLeft 1 shift : Nat) : ℤ) = (2 : Int) ^ shift := shiftLeft_one_eq_pow shift
  exact validU_sound shift (Nat.shiftLeft 1 shift) heq p (encTree shift t) nf
    (by rw [heq]; exact encTree_present shift h) cert
noncomputable section
abbrev _L {α : Type} := @RArray.leaf α
abbrev _B {α : Type} := @RArray.branch α
abbrev _n := Expr.num
abbrev _v := Expr.var
abbrev _a := Expr.add
abbrev _s := Expr.sub
abbrev _m := Expr.mulL
abbrev _r := Expr.mulR
abbrev _g := Expr.neg
abbrev _le := Formula.le
abbrev _lt := Formula.lt
abbrev _p (e : Expr) : Formula := .le (.num 0) e
abbrev _al := Formula.alt
abbrev _bo := Formula.both
abbrev _V := UProof.vsum
abbrev _Z := UProof.sum2
abbrev _J := UProof.stepU
abbrev _U := UProof.unpU
abbrev _C := UProof.cutVU
abbrev _E := UProof.cutEU
abbrev _F := Formula
abbrev _0 : Formula := .le (.num 0) (.num 0)
theorem _r0 {c : Context} : seen c _0 := le_refl 0
abbrev _v0 := Expr.var 0
abbrev _v1 := Expr.var 1
abbrev _v2 := Expr.var 2
abbrev _v3 := Expr.var 3
abbrev _v4 := Expr.var 4
abbrev _v5 := Expr.var 5
abbrev _v6 := Expr.var 6
abbrev _v7 := Expr.var 7
abbrev _v8 := Expr.var 8
abbrev _v9 := Expr.var 9
abbrev _v10 := Expr.var 10
abbrev _v11 := Expr.var 11
abbrev _v12 := Expr.var 12
abbrev _v13 := Expr.var 13
abbrev _v14 := Expr.var 14
abbrev _v15 := Expr.var 15
abbrev _v16 := Expr.var 16
abbrev _v17 := Expr.var 17
abbrev _v18 := Expr.var 18
abbrev _v19 := Expr.var 19
abbrev _v20 := Expr.var 20
abbrev _v21 := Expr.var 21
abbrev _v22 := Expr.var 22
abbrev _v23 := Expr.var 23
abbrev _v24 := Expr.var 24
abbrev _v25 := Expr.var 25
abbrev _v26 := Expr.var 26
abbrev _v27 := Expr.var 27
abbrev _v28 := Expr.var 28
abbrev _v29 := Expr.var 29
abbrev _v30 := Expr.var 30
abbrev _v31 := Expr.var 31
end
-- AG_BIN2_TJOIN_DIET77_V3
section
noncomputable section
private abbrev _P {α : Type} (i : Nat) (x0 x1 : α) : RArray α :=
  .branch (Nat.add i 1) (.leaf x0) (.leaf x1)
private abbrev _Y {α : Type} (i : Nat) (x0 x1 x2 : α) : RArray α :=
  .branch (Nat.add i 1) (.leaf x0) (_P (Nat.add i 1) x1 x2)
private abbrev _Q {α : Type} (i : Nat) (x0 x1 x2 x3 : α) : RArray α :=
  .branch (Nat.add i 2) (_P i x0 x1) (_P (Nat.add i 2) x2 x3)
private abbrev _H {α : Type} (i : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 : α) : RArray α :=
  .branch (Nat.add i 4) (_Q i x0 x1 x2 x3) (_Q (Nat.add i 4) x4 x5 x6 x7)
private abbrev _W {α : Type} (i : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : α) : RArray α :=
  .branch (Nat.add i 8) (_H i x0 x1 x2 x3 x4 x5 x6 x7) (_H (Nat.add i 8) x8 x9 x10 x11 x12 x13 x14 x15)

private def fc {α : Type} (x : Nat) (f : Nat → α) : α :=
  @Nat.rec (fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) x
private def fc3 {α : Type} (x y z : Nat) (f : Nat → Nat → Nat → α) : α :=
  fc x fun x' => fc y fun y' => fc z fun z' => f x' y' z'
private theorem fc_eq {α : Type} (x : Nat) (f : Nat → α) : fc x f = f x := by cases x <;> rfl
private theorem fc3_eq {α : Type} (x y z : Nat) (f : Nat → Nat → Nat → α) : fc3 x y z f = f x y z := by
  simp only [fc3, fc_eq]

private def B48 : Nat := 281474976710656
private def H48 : Nat := 140737488355328
private def M48 : Nat := 281474976710655

private theorem b48_eq : ((B48 : Nat) : ℤ) = (2 : Int) ^ 48 := by norm_num [B48]
private theorem b48_pos : (0 : ℤ) < (B48 : Nat) := by rw [b48_eq]; positivity

private def toCsF : ugQ.Formula → Formula
  | .le a b => .le a b
  | .lt a b => .lt a b
  | .alt a b => .alt (toCsF a) (toCsF b)
  | .both a b => .both (toCsF a) (toCsF b)

private theorem toCsF_seen {c : Context} : ∀ {f : ugQ.Formula}, ugQ.seen c f → seen c (toCsF f)
  | .le _ _, h => h
  | .lt _ _, h => h
  | .alt _ _, h => h.imp toCsF_seen toCsF_seen
  | .both _ _, h => ⟨toCsF_seen h.1, toCsF_seen h.2⟩

private theorem toCsF_seen_rev {c : Context} : ∀ {f : ugQ.Formula}, seen c (toCsF f) → ugQ.seen c f
  | .le _ _, h => h
  | .lt _ _, h => h
  | .alt _ _, h => h.imp toCsF_seen_rev toCsF_seen_rev
  | .both _ _, h => ⟨toCsF_seen_rev h.1, toCsF_seen_rev h.2⟩

private def toCsT (t : RArray ugQ.Formula) : RArray Formula :=
  @RArray.rec ugQ.Formula (fun _ => RArray Formula)
    (fun f => .leaf (toCsF f)) (fun m _ _ l r => .branch m l r) t

private theorem toCsT_present {c : Context} : ∀ {t : RArray ugQ.Formula}, ugQ.present c t → present c (toCsT t)
  | .leaf _, h => toCsF_seen h
  | .branch _ _ _, h => ⟨toCsT_present h.1, toCsT_present h.2⟩

private def rgetA {α : Type} (t : RArray α) (i : Nat) : α :=
  @RArray.rec α (fun _ => α) (fun x => x)
    (fun mid _ _ l r => @Bool.casesOn (fun _ => α) (Nat.blt i mid) r l) t

private def stepEnc48 (s : Bool) (i : Nat) (t : RArray EncF) : RArray EncF :=
  rset t i (pickEnc s (rget t i))

private theorem stepEnc48_sound {base : ℤ} {c : Context} {t : RArray EncF} (h : presentEnc base c t) (i : Nat) :
    presentEnc base c (stepEnc48 false i t) ∨ presentEnc base c (stepEnc48 true i t) :=
  (pickEnc_sound (rget_present h i)).imp (rset_present h i) (rset_present h i)

private def projSide (s : Bool) (ef : EncF) : NCode :=
  @EncF.casesOn (fun _ => NCode) ef
    (fun v => v)
    (fun _ _ => ⟨false, 0, 0⟩)
    (fun l r =>
      @EncF.casesOn (fun _ => NCode) (@Bool.casesOn (fun _ => EncF) s l r)
        (fun v => v)
        (fun _ _ => ⟨false, 0, 0⟩)
        (fun _ _ => ⟨false, 0, 0⟩))

private theorem projSide_sound {base : ℤ} {c : Context} (s : Bool) :
    ∀ {ef : EncF}, seenEnc base c ef → Can base c (ncodeToCode (projSide s ef))
  | .atom _, h => h
  | .alt _ _, _ => zero_ok base c
  | .both l r, h => by
    cases s <;> dsimp only [projSide]
    · cases l with
      | atom _ => exact h.1
      | alt _ _ => exact zero_ok base c
      | both _ _ => exact zero_ok base c
    · cases r with
      | atom _ => exact h.2
      | alt _ _ => exact zero_ok base c
      | both _ _ => exact zero_ok base c

private def tautAlt48 (f : Formula) : Bool :=
  match f with
  | .alt (.le a b) (.le c d) =>
    @NCode.casesOn (fun _ => Bool) (projSide false (encFormula 48 (.lt b a))) fun n1 m1 r1 =>
    @NCode.casesOn (fun _ => Bool) (projSide false (encFormula 48 (.lt d c))) fun n2 m2 r2 =>
      let p1 := @Bool.casesOn (fun _ => Nat) n1 m1 0
      let g1 := @Bool.casesOn (fun _ => Nat) n1 0 m1
      let p2 := @Bool.casesOn (fun _ => Nat) n2 m2 0
      let g2 := @Bool.casesOn (fun _ => Nat) n2 0 m2
      overNat B48 (Nat.add p1 p2) (Nat.add g1 g2) (Nat.add r1 r2)
  | _ => false

private theorem tautAlt48_sound {c : Context} {f : Formula} (ok : tautAlt48 f = true) : seen c f := by
  cases f with
  | le _ _ | lt _ _ | both _ _ => cases ok
  | alt f1 f2 =>
    cases f1 with
    | lt _ _ | alt _ _ | both _ _ => cases ok
    | le a b =>
      cases f2 with
      | lt _ _ | alt _ _ | both _ _ => cases ok
      | le d1 d2 =>
        change a.denote c ≤ b.denote c ∨ d1.denote c ≤ d2.denote c
        by_contra hnot
        have h1 : seen c (.lt b a) := by change b.denote c < a.denote c; omega
        have h2 : seen c (.lt d2 d1) := by change d2.denote c < d1.denote c; omega
        have he1 : Can (B48 : ℤ) c (ncodeToCode (projSide false (encFormula 48 (.lt b a)))) := by
          rw [b48_eq]; exact projSide_sound false (encFormula_sound 48 h1)
        have he2 : Can (B48 : ℤ) c (ncodeToCode (projSide false (encFormula 48 (.lt d2 d1)))) := by
          rw [b48_eq]; exact projSide_sound false (encFormula_sound 48 h2)
        dsimp only [tautAlt48] at ok
        cases hp1 : projSide false (encFormula 48 (.lt b a)) with
        | mk n1 m1 r1 =>
          cases hp2 : projSide false (encFormula 48 (.lt d2 d1)) with
          | mk n2 m2 r2 =>
            rw [hp1] at he1 ok; rw [hp2] at he2 ok; dsimp only at ok
            have hc1 := @combine_ncode (B48 : ℤ) c 0 0 0 1 ⟨n1, m1, r1⟩ (zero_ok (B48 : ℤ) c) he1
            cases n1 <;> cases n2 <;> simp only [Nat.add_eq, Nat.zero_add, Nat.add_zero] at ok
            · have ha := hc1.1 rfl
              simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_add, Nat.one_mul] at ha
              have hb := (@combine_ncode (B48 : ℤ) c m1 0 r1 1 ⟨false, m2, r2⟩ ha he2).1 rfl
              simp only [Nat.add_eq, Nat.mul_eq, Nat.one_mul] at hb
              exact overNat_sound b48_pos hb ok
            · have ha := hc1.1 rfl
              simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_add, Nat.one_mul] at ha
              have hb := (@combine_ncode (B48 : ℤ) c m1 0 r1 1 ⟨true, m2, r2⟩ ha he2).2 rfl
              simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_add, Nat.one_mul] at hb
              exact overNat_sound b48_pos hb ok
            · have ha := hc1.2 rfl
              simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_add, Nat.one_mul] at ha
              have hb := (@combine_ncode (B48 : ℤ) c 0 m1 r1 1 ⟨false, m2, r2⟩ ha he2).1 rfl
              simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_add, Nat.one_mul] at hb
              exact overNat_sound b48_pos hb ok
            · have ha := hc1.2 rfl
              simp only [Nat.add_eq, Nat.mul_eq, Nat.zero_add, Nat.one_mul] at ha
              have hb := (@combine_ncode (B48 : ℤ) c 0 m1 r1 1 ⟨true, m2, r2⟩ ha he2).2 rfl
              simp only [Nat.add_eq, Nat.mul_eq, Nat.one_mul] at hb
              exact overNat_sound b48_pos hb ok

private abbrev _Tu {c : Context} {f : ugQ.Formula} (ok : tautAlt48 (toCsF f) = true := by rfl) : ugQ.seen c f :=
  toCsF_seen_rev (tautAlt48_sound ok)

private def extractTag48 (neg : Bool) (u v : Nat) : Nat :=
  let sh := Nat.mul 48 (Nat.add v 1)
  let borrow := Nat.land (Nat.shiftRight u (Nat.sub sh 1)) 1
  let d := Nat.add (Nat.land (Nat.shiftRight u sh) M48) borrow
  @Bool.casesOn (fun _ => Nat) (Nat.beq d B48)
    (@Bool.casesOn (fun _ => Nat) (Nat.blt d H48)
      (Nat.add (Nat.shiftLeft (Nat.sub B48 d) 1) (@Bool.casesOn (fun _ => Nat) neg 1 0))
      (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _ => Nat) neg 0 1)))
    0

private def peelFast48 (p neg v rSign rmg : Nat) (rn : Bool) (rm : Nat) : Nat :=
  let accNeg := Nat.blt p neg
  let accU := @Bool.casesOn (fun _ => Nat) accNeg (Nat.sub p neg) (Nat.sub neg p)
  let ta := extractTag48 accNeg accU v
  @Bool.casesOn (fun _ => Nat) (Nat.beq rmg 1)
    (@Bool.casesOn (fun _ => Nat) (Nat.beq rmg 0)
      (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land ta 1) rSign)
        (Nat.div (Nat.shiftRight ta 1) rmg) 0)
      (let tr := extractTag48 rn rm v
       let rm2 := Nat.shiftRight tr 1
       @Bool.casesOn (fun _ => Nat) (Nat.beq rm2 0)
         (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land ta 1) (Nat.land tr 1))
           (Nat.div (Nat.shiftRight ta 1) rm2) 0) 0))
    (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land ta 1) rSign)
      (Nat.shiftRight ta 1) 0)

private def execSymP (cur : RArray EncF) (gRule gTerm nRules : Nat) :
    Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Bool) → Bool)
    (fun _ _ _ _ _ => false)
    (fun _ ih sid p neg r cont =>
      @Bool.casesOn (fun _ => Bool) (Nat.blt sid nRules)
        (let tv := Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
         let idx := Nat.land tv 255
         let sd := Nat.beq (Nat.land (Nat.shiftRight tv 8) 1) 1
         let v := Nat.land (Nat.shiftRight tv 9) 63
         let rSign := Nat.land (Nat.shiftRight tv 15) 1
         let rmg := Nat.shiftRight tv 16
         @NCode.casesOn (fun _ => Bool) (projSide sd (rget cur idx)) fun vn vm vr =>
           let a := peelFast48 p neg v rSign rmg vn vm
           @Bool.casesOn (fun _ => Bool) vn
             (fc3 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) cont)
             (fc3 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) cont))
        (let pr := Nat.land (Nat.shiftRight gRule (Nat.mul sid 24)) 16777215
         ih (Nat.land pr 4095) p neg r fun p1 n1 r1 =>
         ih (Nat.shiftRight pr 12) p1 n1 r1 cont))

private def readSymP (u : Nat) (k : Nat → Nat → Bool) : Bool :=
  @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 1) 0)
    (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 2) 0)
      (k (Nat.land (Nat.shiftRight u 2) 4095) (Nat.shiftRight u 14))
      (k (Nat.add 64 (Nat.land (Nat.shiftRight u 2) 255)) (Nat.shiftRight u 10)))
    (k (Nat.land (Nat.shiftRight u 1) 63) (Nat.shiftRight u 7))

private def runSymsP (cur : RArray EncF) (gRule gTerm nRules : Nat) :
    Nat → Nat → Nat → Nat → Nat → (Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → (Nat → Bool) → Bool)
    (fun p neg r u cont => overNat B48 p neg r && cont u)
    (fun _ ih p neg r u cont =>
      readSymP u fun sid u' =>
      execSymP cur gRule gTerm nRules 32 sid p neg r fun p' n' r' =>
      ih p' n' r' u' cont)

private def readWP (u : Nat) (k : Nat → Nat → Bool) : Bool :=
  @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 1) 0)
    (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 2) 0)
      (let wb := Nat.land (Nat.shiftRight u 2) 63
       let u1 := Nat.shiftRight u 8
       k (Nat.add 1 (Nat.land u1 (Nat.sub (Nat.shiftLeft 1 wb) 1))) (Nat.shiftRight u1 wb))
      (k (Nat.add 2 (Nat.land (Nat.shiftRight u 2) 15)) (Nat.shiftRight u 6)))
    (k 1 (Nat.shiftRight u 1))

private def runSeedsP (cur : RArray EncF) (gRule gTerm nRules np : Nat) :
    Nat → Nat → Nat → Nat → Nat → (Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → (Nat → Bool) → Bool)
    (fun p neg r u cont => runSymsP cur gRule gTerm nRules np p neg r u cont)
    (fun _ ih p neg r u cont =>
      let idx := Nat.land u 255
      let sd := Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1
      readWP (Nat.shiftRight u 9) fun w u' =>
      @NCode.casesOn (fun _ => Bool) (projSide sd (rget cur idx)) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (fc3 (Nat.add p (Nat.mul w vm)) neg (Nat.add r (Nat.mul w vr)) fun p' n' r' => ih p' n' r' u' cont)
          (fc3 p (Nat.add neg (Nat.mul w vm)) (Nat.add r (Nat.mul w vr)) fun p' n' r' => ih p' n' r' u' cont))

private def evalLeafP (cur : RArray EncF) (gRule gTerm nRules u : Nat) (cont : Nat → Bool) : Bool :=
  runSeedsP cur gRule gTerm nRules (Nat.land (Nat.shiftRight u 4) 63) (Nat.land u 15) 0 0 0 (Nat.shiftRight u 10) cont

private def evalTreeP (gRule gTerm nRules : Nat) (zLD : RArray Nat) :
    Nat → RArray EncF → Nat → (Nat → Bool) → Bool :=
  @Nat.rec (fun _ => RArray EncF → Nat → (Nat → Bool) → Bool)
    (fun _ _ _ => false)
    (fun _ ih cur u cont =>
      let tag := Nat.land u 3
      let u1 := Nat.shiftRight u 2
      @Bool.casesOn (fun _ => Bool) (Nat.beq tag 0)
        (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 1)
          (evalLeafP cur gRule gTerm nRules u1 cont)
          (ih cur (rgetA zLD (Nat.land u1 4095)) (fun _ => cont (Nat.shiftRight u1 12))))
        (let idx := Nat.land u1 255
         ih (stepEnc48 false idx cur) (Nat.shiftRight u1 8) (fun uR => ih (stepEnc48 true idx cur) uR cont)))

private def validStreamP (gRule gTerm nRules : Nat) (zLD : RArray Nat) (cur : RArray EncF) (u : Nat) : Bool :=
  evalTreeP gRule gTerm nRules zLD 256 cur u (fun _ => true)

private theorem execSymP_succ (cur : RArray EncF) (gRule gTerm nRules fuel sid p neg r : Nat)
    (cont : Nat → Nat → Nat → Bool) :
    execSymP cur gRule gTerm nRules (fuel + 1) sid p neg r cont =
    @Bool.casesOn (fun _ => Bool) (Nat.blt sid nRules)
      (let tv := Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
       let idx := Nat.land tv 255
       let sd := Nat.beq (Nat.land (Nat.shiftRight tv 8) 1) 1
       let v := Nat.land (Nat.shiftRight tv 9) 63
       let rSign := Nat.land (Nat.shiftRight tv 15) 1
       let rmg := Nat.shiftRight tv 16
       @NCode.casesOn (fun _ => Bool) (projSide sd (rget cur idx)) fun vn vm vr =>
         let a := peelFast48 p neg v rSign rmg vn vm
         @Bool.casesOn (fun _ => Bool) vn
           (fc3 (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)) cont)
           (fc3 p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)) cont))
      (let pr := Nat.land (Nat.shiftRight gRule (Nat.mul sid 24)) 16777215
       execSymP cur gRule gTerm nRules fuel (Nat.land pr 4095) p neg r fun p1 n1 r1 =>
       execSymP cur gRule gTerm nRules fuel (Nat.shiftRight pr 12) p1 n1 r1 cont) := rfl

private theorem execSymP_false {c : Context} {cur : RArray EncF} (hcur : presentEnc (B48 : ℤ) c cur)
    (gRule gTerm nRules : Nat) (fuel : Nat) :
    ∀ (sid p neg r : Nat) (cont : Nat → Nat → Nat → Bool),
    Can (B48 : ℤ) c ⟨(p : Int) - neg, r⟩ →
    (∀ (p' n' r' : Nat), Can (B48 : ℤ) c ⟨(p' : Int) - n', r'⟩ → cont p' n' r' = false) →
    execSymP cur gRule gTerm nRules fuel sid p neg r cont = false := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro sid p neg r cont hc hcont
    rw [execSymP_succ]
    cases Nat.blt sid nRules <;> dsimp only
    · set tv := Nat.land (Nat.shiftRight gTerm (Nat.mul (Nat.sub sid nRules) 21)) 2097151
      set idx := Nat.land tv 255
      set sd := Nat.beq (Nat.land (Nat.shiftRight tv 8) 1) 1
      have hnc := projSide_sound sd (rget_present hcur idx)
      cases hpr : projSide sd (rget cur idx) with
      | mk vn vm vr =>
        rw [hpr] at hnc; dsimp only
        have hcomb := @combine_ncode (B48 : ℤ) c p neg r (peelFast48 p neg (Nat.land (Nat.shiftRight tv 9) 63) (Nat.land (Nat.shiftRight tv 15) 1) (Nat.shiftRight tv 16) vn vm) ⟨vn, vm, vr⟩ hc hnc
        cases vn <;> dsimp only <;> rw [fc3_eq]
        · exact hcont _ _ _ (hcomb.1 rfl)
        · exact hcont _ _ _ (hcomb.2 rfl)
    · exact ih _ p neg r _ hc fun p1 n1 r1 hc1 => ih _ p1 n1 r1 cont hc1 hcont

private theorem execSymP_cont_false (cur : RArray EncF) (gRule gTerm nRules : Nat) (fuel : Nat) :
    ∀ (sid p neg r : Nat) (cont : Nat → Nat → Nat → Bool),
    (∀ (p' n' r' : Nat), cont p' n' r' = false) →
    execSymP cur gRule gTerm nRules fuel sid p neg r cont = false := by
  induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro sid p neg r cont hcont
    rw [execSymP_succ]
    cases Nat.blt sid nRules <;> dsimp only
    · cases projSide _ (rget cur _) with
      | mk vn vm vr => dsimp only; cases vn <;> dsimp only <;> rw [fc3_eq] <;> exact hcont _ _ _
    · exact ih _ p neg r _ fun p1 n1 r1 => ih _ p1 n1 r1 cont hcont

private theorem readSymP_false (u : Nat) (k : Nat → Nat → Bool) (h : ∀ s u', k s u' = false) : readSymP u k = false := by
  unfold readSymP; cases Nat.beq (Nat.land u 1) 0 <;> dsimp only
  · cases Nat.beq (Nat.land u 2) 0 <;> exact h _ _
  · exact h _ _

private theorem readWP_false (u : Nat) (k : Nat → Nat → Bool) (h : ∀ w u', k w u' = false) : readWP u k = false := by
  unfold readWP; cases Nat.beq (Nat.land u 1) 0 <;> dsimp only
  · cases Nat.beq (Nat.land u 2) 0 <;> exact h _ _
  · exact h _ _

private theorem runSymsP_succ (cur : RArray EncF) (gRule gTerm nRules np p neg r u : Nat)
    (cont : Nat → Bool) :
    runSymsP cur gRule gTerm nRules (np + 1) p neg r u cont =
    readSymP u (fun sid u' =>
      execSymP cur gRule gTerm nRules 32 sid p neg r fun p' n' r' =>
      runSymsP cur gRule gTerm nRules np p' n' r' u' cont) := rfl

private theorem runSymsP_false {c : Context} {cur : RArray EncF} (hcur : presentEnc (B48 : ℤ) c cur)
    (gRule gTerm nRules : Nat) (np : Nat) :
    ∀ (p neg r u : Nat) (cont : Nat → Bool), Can (B48 : ℤ) c ⟨(p : Int) - neg, r⟩ →
    runSymsP cur gRule gTerm nRules np p neg r u cont = false := by
  induction np with
  | zero =>
    intro p neg r u cont hc
    change (overNat B48 p neg r && cont u) = false
    cases ho : overNat B48 p neg r
    · rfl
    · exact False.elim (overNat_sound b48_pos hc ho)
  | succ np ih =>
    intro p neg r u cont hc
    rw [runSymsP_succ]
    apply readSymP_false; intro sid u'
    exact execSymP_false hcur gRule gTerm nRules 32 sid p neg r _ hc fun p' n' r' hc' => ih p' n' r' u' cont hc'

private theorem runSymsP_cont_false (cur : RArray EncF) (gRule gTerm nRules : Nat) (np : Nat) :
    ∀ (p neg r u : Nat) (cont : Nat → Bool), (∀ (u' : Nat), cont u' = false) →
    runSymsP cur gRule gTerm nRules np p neg r u cont = false := by
  induction np with
  | zero =>
    intro p neg r u cont hc
    change (overNat B48 p neg r && cont u) = false
    rw [hc]; cases overNat B48 p neg r <;> rfl
  | succ np ih =>
    intro p neg r u cont hc
    rw [runSymsP_succ]
    apply readSymP_false; intro sid u'
    exact execSymP_cont_false cur gRule gTerm nRules 32 sid p neg r _ fun p' n' r' => ih p' n' r' u' cont hc

private theorem runSeedsP_succ (cur : RArray EncF) (gRule gTerm nRules np ns p neg r u : Nat)
    (cont : Nat → Bool) :
    runSeedsP cur gRule gTerm nRules np (ns + 1) p neg r u cont =
    readWP (Nat.shiftRight u 9) (fun w u' =>
      @NCode.casesOn (fun _ => Bool) (projSide (Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1) (rget cur (Nat.land u 255))) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (fc3 (Nat.add p (Nat.mul w vm)) neg (Nat.add r (Nat.mul w vr)) fun p' n' r' =>
            runSeedsP cur gRule gTerm nRules np ns p' n' r' u' cont)
          (fc3 p (Nat.add neg (Nat.mul w vm)) (Nat.add r (Nat.mul w vr)) fun p' n' r' =>
            runSeedsP cur gRule gTerm nRules np ns p' n' r' u' cont)) := rfl

private theorem runSeedsP_false {c : Context} {cur : RArray EncF} (hcur : presentEnc (B48 : ℤ) c cur)
    (gRule gTerm nRules np : Nat) (ns : Nat) :
    ∀ (p neg r u : Nat) (cont : Nat → Bool), Can (B48 : ℤ) c ⟨(p : Int) - neg, r⟩ →
    runSeedsP cur gRule gTerm nRules np ns p neg r u cont = false := by
  induction ns with
  | zero => intro p neg r u cont hc; exact runSymsP_false hcur gRule gTerm nRules np p neg r u cont hc
  | succ ns ih =>
    intro p neg r u cont hc
    rw [runSeedsP_succ]
    apply readWP_false; intro w u'
    have hnc := projSide_sound (Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1) (rget_present hcur (Nat.land u 255))
    cases hpr : projSide (Nat.beq (Nat.land (Nat.shiftRight u 8) 1) 1) (rget cur (Nat.land u 255)) with
    | mk vn vm vr =>
      rw [hpr] at hnc; dsimp only
      have hcomb := @combine_ncode (B48 : ℤ) c p neg r w ⟨vn, vm, vr⟩ hc hnc
      cases vn <;> dsimp only <;> rw [fc3_eq]
      · exact ih _ _ _ _ _ (hcomb.1 rfl)
      · exact ih _ _ _ _ _ (hcomb.2 rfl)

private theorem runSeedsP_cont_false (cur : RArray EncF) (gRule gTerm nRules np : Nat) (ns : Nat) :
    ∀ (p neg r u : Nat) (cont : Nat → Bool), (∀ (u' : Nat), cont u' = false) →
    runSeedsP cur gRule gTerm nRules np ns p neg r u cont = false := by
  induction ns with
  | zero => intro p neg r u cont hc; exact runSymsP_cont_false cur gRule gTerm nRules np p neg r u cont hc
  | succ ns ih =>
    intro p neg r u cont hc
    rw [runSeedsP_succ]
    apply readWP_false; intro w u'
    cases projSide _ (rget cur _) with
    | mk vn vm vr => dsimp only; cases vn <;> dsimp only <;> rw [fc3_eq] <;> exact ih _ _ _ _ _ hc

private theorem evalTreeP_succ (gRule gTerm nRules : Nat) (zLD : RArray Nat)
    (depth : Nat) (cur : RArray EncF) (u : Nat) (cont : Nat → Bool) :
    evalTreeP gRule gTerm nRules zLD (depth + 1) cur u cont =
    (let tag := Nat.land u 3
     let u1 := Nat.shiftRight u 2
     @Bool.casesOn (fun _ => Bool) (Nat.beq tag 0)
       (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 1)
         (evalLeafP cur gRule gTerm nRules u1 cont)
         (evalTreeP gRule gTerm nRules zLD depth cur (rgetA zLD (Nat.land u1 4095)) (fun _ => cont (Nat.shiftRight u1 12))))
       (let idx := Nat.land u1 255
        evalTreeP gRule gTerm nRules zLD depth (stepEnc48 false idx cur) (Nat.shiftRight u1 8)
          (fun uR => evalTreeP gRule gTerm nRules zLD depth (stepEnc48 true idx cur) uR cont))) := rfl

private theorem evalTreeP_cont_false (gRule gTerm nRules : Nat) (zLD : RArray Nat) (depth : Nat) :
    ∀ (cur : RArray EncF) (u : Nat) (cont : Nat → Bool), (∀ (u' : Nat), cont u' = false) →
    evalTreeP gRule gTerm nRules zLD depth cur u cont = false := by
  induction depth with
  | zero => intro _ _ _ _; rfl
  | succ depth ih =>
    intro cur u cont hc
    rw [evalTreeP_succ]; dsimp only
    cases Nat.beq (Nat.land u 3) 0 <;> dsimp only
    · cases Nat.beq (Nat.land u 3) 1 <;> dsimp only
      · unfold evalLeafP
        exact runSeedsP_cont_false cur gRule gTerm nRules _ _ 0 0 0 _ cont hc
      · exact ih cur _ _ fun _ => hc _
    · exact ih _ _ _ fun _ => ih _ _ _ hc

private theorem evalTreeP_false {c : Context} (gRule gTerm nRules : Nat) (zLD : RArray Nat) (depth : Nat) :
    ∀ (cur : RArray EncF) (u : Nat) (cont : Nat → Bool), presentEnc (B48 : ℤ) c cur →
    evalTreeP gRule gTerm nRules zLD depth cur u cont = false := by
  induction depth with
  | zero => intro _ _ _ _; rfl
  | succ depth ih =>
    intro cur u cont hcur
    rw [evalTreeP_succ]; dsimp only
    cases Nat.beq (Nat.land u 3) 0 <;> dsimp only
    · cases Nat.beq (Nat.land u 3) 1 <;> dsimp only
      · unfold evalLeafP
        exact runSeedsP_false hcur gRule gTerm nRules _ _ 0 0 0 _ cont (zero_ok (B48 : ℤ) c)
      · exact ih cur _ _ hcur
    · cases stepEnc48_sound hcur (Nat.land (Nat.shiftRight u 2) 255) with
      | inl hL => exact ih _ _ _ hL
      | inr hR => exact evalTreeP_cont_false gRule gTerm nRules zLD depth _ _ _ fun _ => ih _ _ _ hR

private inductive UTree where
  | d (i : Nat) (l r : UTree)
  | c (u : Nat)

private def validUTreeP (gRule gTerm nRules : Nat) (zLD : RArray Nat) : UTree → RArray EncF → Bool :=
  @UTree.rec (fun _ => RArray EncF → Bool)
    (fun i _ _ ihl ihr cur => ihl (stepEnc48 false i cur) && ihr (stepEnc48 true i cur))
    (fun u cur => validStreamP gRule gTerm nRules zLD cur u)

private theorem validUTreeP_false {c : Context} (gRule gTerm nRules : Nat) (zLD : RArray Nat) :
    ∀ (tr : UTree) (cur : RArray EncF), presentEnc (B48 : ℤ) c cur →
      validUTreeP gRule gTerm nRules zLD tr cur = false
  | .d i l r, cur, hcur => by
    change (validUTreeP gRule gTerm nRules zLD l (stepEnc48 false i cur) &&
      validUTreeP gRule gTerm nRules zLD r (stepEnc48 true i cur)) = false
    cases stepEnc48_sound hcur i with
    | inl hL => rw [validUTreeP_false gRule gTerm nRules zLD l _ hL]; rfl
    | inr hR => rw [validUTreeP_false gRule gTerm nRules zLD r _ hR]; cases validUTreeP gRule gTerm nRules zLD l _ <;> rfl
  | .c u, cur, hcur => evalTreeP_false gRule gTerm nRules zLD 256 cur u (fun _ => true) hcur

private theorem ugQPeel (gRule gTerm nRules : Nat) (zLD : RArray Nat)
    (c : Context) (t : RArray ugQ.Formula) (tr : UTree)
    (h : ugQ.present c t)
    (ok : validUTreeP gRule gTerm nRules zLD tr (encTree 48 (toCsT t)) = true) : False := by
  have hcur : presentEnc (B48 : ℤ) c (encTree 48 (toCsT t)) := by
    rw [b48_eq]; exact encTree_present 48 (toCsT_present h)
  have hf := validUTreeP_false gRule gTerm nRules zLD tr (encTree 48 (toCsT t)) hcur
  rw [hf] at ok; exact Bool.false_ne_true ok

private def decZZ (z : Nat) : Int :=
  @Bool.casesOn (fun _ => Int) (Nat.beq (Nat.land z 1) 0)
    (Int.negSucc (Nat.shiftRight z 1))
    (Int.ofNat (Nat.shiftRight z 1))

private def readK (u : Nat) (f : Int → Nat → Bool) : Bool :=
  @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 1) 0)
    (f (decZZ (Nat.land (Nat.shiftRight u 1) 4095)) (Nat.shiftRight u 13))
    (f (decZZ (Nat.land (Nat.shiftRight u 1) 63)) (Nat.shiftRight u 7))

private theorem readK_false (u : Nat) (f : Int → Nat → Bool) (h : ∀ k u', f k u' = false) : readK u f = false := by
  unfold readK; cases Nat.beq (Nat.land u 1) 0 <;> exact h _ _

private def evalPStream (gRule gTerm nRules : Nat) (eA : RArray Expr) :
    Nat → RArray EncF → Nat → Nat → (Nat → Bool) → Bool :=
  @Nat.rec (fun _ => RArray EncF → Nat → Nat → (Nat → Bool) → Bool)
    (fun _ _ _ _ => false)
    (fun _ ih cur nf u cont =>
      let tag := Nat.land u 3
      let u1 := Nat.shiftRight u 2
      @Bool.casesOn (fun _ => Bool) (Nat.beq tag 0)
        (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 1)
          (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 2)
            (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u1 1) 0)
              (check2 B48 cur (Nat.land (Nat.shiftRight u1 1) 255) (Nat.land (Nat.shiftRight u1 9) 255) && cont (Nat.shiftRight u1 17))
              (evalLeafP cur gRule gTerm nRules (Nat.shiftRight u1 1) cont))
            (let e := rgetA eA (Nat.land u1 63)
             readK (Nat.shiftRight u1 6) fun k u2 =>
               let ev := encExpr 48 e
               ih (rset cur nf (.atom (subN3Code ev (encInt k)))) (Nat.add nf 1) u2 fun uR =>
                 ih (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) (Nat.add nf 1) uR cont))
          (let v := Nat.land u1 63
           readK (Nat.shiftRight u1 6) fun k u2 =>
             let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul 48 (Nat.succ v)), 0, 1⟩
             ih (rset cur nf (.atom (subN3Code ev (encInt k)))) (Nat.add nf 1) u2 fun uR =>
               ih (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) (Nat.add nf 1) uR cont))
        (let idx := Nat.land u1 255
         @Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
           (insertUnp (pickEnc false (rgetC cur idx)) cur idx nf) fun cL nL =>
           ih cL nL (Nat.shiftRight u1 8) fun uR =>
             @Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
               (insertUnp (pickEnc true (rgetC cur idx)) cur idx nf) fun cR nR =>
               ih cR nR uR cont))

private theorem evalPStream_succ (gRule gTerm nRules : Nat) (eA : RArray Expr)
    (depth : Nat) (cur : RArray EncF) (nf u : Nat) (cont : Nat → Bool) :
    evalPStream gRule gTerm nRules eA (depth + 1) cur nf u cont =
    (let tag := Nat.land u 3
     let u1 := Nat.shiftRight u 2
     @Bool.casesOn (fun _ => Bool) (Nat.beq tag 0)
       (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 1)
         (@Bool.casesOn (fun _ => Bool) (Nat.beq tag 2)
           (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u1 1) 0)
             (check2 B48 cur (Nat.land (Nat.shiftRight u1 1) 255) (Nat.land (Nat.shiftRight u1 9) 255) && cont (Nat.shiftRight u1 17))
             (evalLeafP cur gRule gTerm nRules (Nat.shiftRight u1 1) cont))
           (let e := rgetA eA (Nat.land u1 63)
            readK (Nat.shiftRight u1 6) fun k u2 =>
              let ev := encExpr 48 e
              evalPStream gRule gTerm nRules eA depth (rset cur nf (.atom (subN3Code ev (encInt k)))) (Nat.add nf 1) u2 fun uR =>
                evalPStream gRule gTerm nRules eA depth (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) (Nat.add nf 1) uR cont))
         (let v := Nat.land u1 63
          readK (Nat.shiftRight u1 6) fun k u2 =>
            let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul 48 (Nat.succ v)), 0, 1⟩
            evalPStream gRule gTerm nRules eA depth (rset cur nf (.atom (subN3Code ev (encInt k)))) (Nat.add nf 1) u2 fun uR =>
              evalPStream gRule gTerm nRules eA depth (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) (Nat.add nf 1) uR cont))
       (let idx := Nat.land u1 255
        @Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
          (insertUnp (pickEnc false (rgetC cur idx)) cur idx nf) fun cL nL =>
          evalPStream gRule gTerm nRules eA depth cL nL (Nat.shiftRight u1 8) fun uR =>
            @Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
              (insertUnp (pickEnc true (rgetC cur idx)) cur idx nf) fun cR nR =>
              evalPStream gRule gTerm nRules eA depth cR nR uR cont)) := rfl

private theorem evalPStream_cont_false (gRule gTerm nRules : Nat) (eA : RArray Expr) (depth : Nat) :
    ∀ (cur : RArray EncF) (nf u : Nat) (cont : Nat → Bool), (∀ (u' : Nat), cont u' = false) →
    evalPStream gRule gTerm nRules eA depth cur nf u cont = false := by
  induction depth with
  | zero => intro _ _ _ _ _; rfl
  | succ depth ih =>
    intro cur nf u cont hc
    rw [evalPStream_succ]; dsimp only
    cases Nat.beq (Nat.land u 3) 0 <;> dsimp only
    · cases Nat.beq (Nat.land u 3) 1 <;> dsimp only
      · cases Nat.beq (Nat.land u 3) 2 <;> dsimp only
        · cases Nat.beq (Nat.land (Nat.shiftRight u 2) 1) 0 <;> dsimp only
          · rw [hc]; cases check2 B48 cur _ _ <;> rfl
          · unfold evalLeafP; exact runSeedsP_cont_false cur gRule gTerm nRules _ _ 0 0 0 _ cont hc
        · apply readK_false; intro k u2; exact ih _ _ u2 _ fun uR => ih _ _ uR cont hc
      · apply readK_false; intro k u2; exact ih _ _ u2 _ fun uR => ih _ _ uR cont hc
    · cases insertUnp (pickEnc false (rgetC cur (Nat.land (Nat.shiftRight u 2) 255))) cur (Nat.land (Nat.shiftRight u 2) 255) nf with
      | mk cL nL =>
        dsimp only
        exact ih cL nL _ _ fun uR => by
          cases insertUnp (pickEnc true (rgetC cur (Nat.land (Nat.shiftRight u 2) 255))) cur (Nat.land (Nat.shiftRight u 2) 255) nf with
          | mk cR nR => dsimp only; exact ih cR nR uR cont hc

private theorem evalPStream_false {c : Context} (gRule gTerm nRules : Nat) (eA : RArray Expr) (depth : Nat) :
    ∀ (cur : RArray EncF) (nf u : Nat) (cont : Nat → Bool), presentEnc (B48 : ℤ) c cur →
    evalPStream gRule gTerm nRules eA depth cur nf u cont = false := by
  induction depth with
  | zero => intro _ _ _ _ _; rfl
  | succ depth ih =>
    intro cur nf u cont hcur
    rw [evalPStream_succ]; dsimp only
    cases Nat.beq (Nat.land u 3) 0 <;> dsimp only
    · cases Nat.beq (Nat.land u 3) 1 <;> dsimp only
      · cases Nat.beq (Nat.land u 3) 2 <;> dsimp only
        · cases Nat.beq (Nat.land (Nat.shiftRight u 2) 1) 0 <;> dsimp only
          · cases ho : check2 B48 cur (Nat.land (Nat.shiftRight (Nat.shiftRight u 2) 1) 255) (Nat.land (Nat.shiftRight (Nat.shiftRight u 2) 9) 255)
            · rfl
            · exact False.elim (check2_sound b48_pos hcur _ _ ho)
          · unfold evalLeafP; exact runSeedsP_false hcur gRule gTerm nRules _ _ 0 0 0 _ cont (zero_ok (B48 : ℤ) c)
        · apply readK_false; intro k u2
          set e := rgetA eA (Nat.land (Nat.shiftRight u 2) 63)
          have hfe : HasCode (B48 : ℤ) (n3ToCode (encExpr 48 e)) (form e) := by
            rw [b48_eq, encExpr_spec]; exact encode_ok _ e
          rcases cut_sound c (encExpr 48 e) (form e) hfe k with hL | hR
          · exact ih _ _ u2 _ (rset_present hcur nf (v := .atom _) hL)
          · exact evalPStream_cont_false gRule gTerm nRules eA depth _ _ u2 _ fun uR =>
              ih _ _ uR cont (rset_present hcur nf (v := .atom _) hR)
      · apply readK_false; intro k u2
        set v := Nat.land (Nat.shiftRight u 2) 63
        let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul 48 (Nat.succ v)), 0, 1⟩
        have hfe : HasCode (B48 : ℤ) (n3ToCode ev) (form (.var v)) := by
          rw [b48_eq]; change HasCode ((2 : Int) ^ 48) (n3ToCode (encExpr 48 (.var v))) (form (.var v))
          rw [encExpr_spec]; exact encode_ok _ (.var v)
        rcases cut_sound c ev (form (.var v)) hfe k with hL | hR
        · exact ih _ _ u2 _ (rset_present hcur nf (v := .atom _) hL)
        · exact evalPStream_cont_false gRule gTerm nRules eA depth _ _ u2 _ fun uR =>
            ih _ _ uR cont (rset_present hcur nf (v := .atom _) hR)
    · set idx := Nat.land (Nat.shiftRight u 2) 255
      rcases pickEnc_sound (rgetC_present hcur idx) with hL | hR
      · have hp := insertUnp_present (pickEnc false (rgetC cur idx)) cur idx nf hcur hL
        cases hq : insertUnp (pickEnc false (rgetC cur idx)) cur idx nf with
        | mk cL nL => rw [hq] at hp; dsimp only; exact ih cL nL _ _ hp
      · have hp := insertUnp_present (pickEnc true (rgetC cur idx)) cur idx nf hcur hR
        cases insertUnp (pickEnc false (rgetC cur idx)) cur idx nf with
        | mk cL nL =>
          dsimp only
          exact evalPStream_cont_false gRule gTerm nRules eA depth cL nL _ _ fun uR => by
            cases hq : insertUnp (pickEnc true (rgetC cur idx)) cur idx nf with
            | mk cR nR => rw [hq] at hp; dsimp only; exact ih cR nR uR cont hp

private inductive PProof where
  | s  : Nat → PProof
  | z  : Nat → Nat → PProof
  | j  : Nat → PProof → PProof → PProof
  | u  : Nat → PProof → PProof
  | c  : Nat → Int → PProof → PProof → PProof
  | e  : Expr → Int → PProof → PProof → PProof

private def validP (gRule gTerm nRules : Nat) (eA : RArray Expr) (p : PProof) :
    RArray EncF → Nat → Bool :=
  @PProof.rec (fun _ => RArray EncF → Nat → Bool)
    (fun u cur nf => evalPStream gRule gTerm nRules eA 256 cur nf u (fun _ => true))
    (fun i j cur _ => check2 B48 cur i j)
    (fun i _ _ ihl ihr cur nf =>
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc false (rgetC cur i)) cur i nf) fun cL nL => ihl cL nL) &&
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc true (rgetC cur i)) cur i nf) fun cR nR => ihr cR nR))
    (fun i _ ih cur nf =>
      @Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (rgetC cur i) cur i nf) fun c1 n1 => ih c1 n1)
    (fun v k _ _ ihl ihr cur nf =>
      let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul 48 (Nat.succ v)), 0, 1⟩
      ihl (rset cur nf (.atom (subN3Code ev (encInt k)))) (Nat.add nf 1) &&
      ihr (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) (Nat.add nf 1))
    (fun e k _ _ ihl ihr cur nf =>
      let ev := encExpr 48 e
      ihl (rset cur nf (.atom (subN3Code ev (encInt k)))) (Nat.add nf 1) &&
      ihr (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) (Nat.add nf 1))
    p

private theorem validP_sound (gRule gTerm nRules : Nat) (eA : RArray Expr) {c : Context} :
    ∀ (p : PProof) (cur : RArray EncF) (nf : Nat),
      presentEnc (B48 : ℤ) c cur → validP gRule gTerm nRules eA p cur nf = true → False
  | .s u, cur, nf, h1, h => by
    have hf := evalPStream_false gRule gTerm nRules eA 256 cur nf u (fun _ => true) h1
    change evalPStream gRule gTerm nRules eA 256 cur nf u (fun _ => true) = true at h
    rw [hf] at h; exact Bool.false_ne_true h
  | .z i j, cur, _, h1, h => check2_sound b48_pos h1 i j h
  | .j i l r, cur, nf, h1, h => by
    change ((@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc false (rgetC cur i)) cur i nf) fun cL nL => validP gRule gTerm nRules eA l cL nL) &&
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc true (rgetC cur i)) cur i nf) fun cR nR => validP gRule gTerm nRules eA r cR nR)) = true at h
    rw [Bool.and_eq_true] at h
    rcases pickEnc_sound (rgetC_present h1 i) with hl | hr
    · have hp := insertUnp_present (pickEnc false (rgetC cur i)) cur i nf h1 hl
      cases hq : insertUnp (pickEnc false (rgetC cur i)) cur i nf with
      | mk cL nL => rw [hq] at hp h; exact validP_sound gRule gTerm nRules eA l cL nL hp h.1
    · have hp := insertUnp_present (pickEnc true (rgetC cur i)) cur i nf h1 hr
      cases hq : insertUnp (pickEnc true (rgetC cur i)) cur i nf with
      | mk cR nR => rw [hq] at hp h; exact validP_sound gRule gTerm nRules eA r cR nR hp h.2
  | .u i p, cur, nf, h1, h => by
    change (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (rgetC cur i) cur i nf) fun c1 n1 => validP gRule gTerm nRules eA p c1 n1) = true at h
    have hp := insertUnp_present (rgetC cur i) cur i nf h1 (rgetC_present h1 i)
    cases hq : insertUnp (rgetC cur i) cur i nf with
    | mk c1 n1 => rw [hq] at hp h; exact validP_sound gRule gTerm nRules eA p c1 n1 hp h
  | .c v k l r, cur, nf, h1, h => by
    let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul 48 (Nat.succ v)), 0, 1⟩
    have hfe : HasCode (B48 : ℤ) (n3ToCode ev) (form (.var v)) := by
      rw [b48_eq]; change HasCode ((2 : Int) ^ 48) (n3ToCode (encExpr 48 (.var v))) (form (.var v))
      rw [encExpr_spec]; exact encode_ok _ (.var v)
    change (validP gRule gTerm nRules eA l (rset cur nf (.atom (subN3Code ev (encInt k)))) (Nat.add nf 1) &&
      validP gRule gTerm nRules eA r (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) (Nat.add nf 1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c ev (form (.var v)) hfe k with hl | hr
    · exact validP_sound gRule gTerm nRules eA l _ _ (rset_present h1 nf (v := .atom _) hl) h.1
    · exact validP_sound gRule gTerm nRules eA r _ _ (rset_present h1 nf (v := .atom _) hr) h.2
  | .e e k l r, cur, nf, h1, h => by
    have hfe : HasCode (B48 : ℤ) (n3ToCode (encExpr 48 e)) (form e) := by
      rw [b48_eq, encExpr_spec]; exact encode_ok _ e
    change (validP gRule gTerm nRules eA l (rset cur nf (.atom (subN3Code (encExpr 48 e) (encInt k)))) (Nat.add nf 1) &&
      validP gRule gTerm nRules eA r (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) (encExpr 48 e)))) (Nat.add nf 1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c (encExpr 48 e) (form e) hfe k with hl | hr
    · exact validP_sound gRule gTerm nRules eA l _ _ (rset_present h1 nf (v := .atom _) hl) h.1
    · exact validP_sound gRule gTerm nRules eA r _ _ (rset_present h1 nf (v := .atom _) hr) h.2

private theorem goPeel (gRule gTerm nRules : Nat) (eA : RArray Expr) (c : Context) (t : RArray Formula)
    (p : PProof) (nf : Nat) (h : present c t)
    (cert : validP gRule gTerm nRules eA p (encTree 48 t) nf = true) : False :=
  validP_sound gRule gTerm nRules eA p (encTree 48 t) nf (by rw [b48_eq]; exact encTree_present 48 h) cert

private abbrev _Ud := UTree.d
private abbrev _Uc := UTree.c
private abbrev _Ps := PProof.s
private abbrev _ul := ugQ.Formula.le
private abbrev _up (e : Expr) : ugQ.Formula := .le (.num 0) e
private abbrev _ud := ugQ.Formula.alt
private abbrev _ub := ugQ.Formula.both

private def _gR : Nat := 0x6f9fc8fc7fc63f97ff5b73695aa5abfc4fc3c17481ff9449f6747c49058261284947260084d50b3b06a94c83cea613ea363ab438f415a9577556e4088bf6f7324406fe3fe2fe1fe06264436884a77064a76cd4a74b672faa5fddfdcfdbfcb9ce3f9d803c585f37c54ee8e94c3d058532740532365263a3ec4ae38cf173ff3b4808ff01ed3505913ac568e614df4e81a9adaff314956a02299195440142a4d43476820776251246d44665c556192644b6d43f43df33a707008023fe59449e45e65d64148333d03d4401ffc6a535e479d4842f746fc2fd682aa3233d3f7ea83f743b6e356846a437449fbd6f833b50547e5163e95cf4e449afd03b63b585b4023f9480fe43f458c4664d539f6634d74ba4053bf04b3775148b54863de431ff05c301b3ef3df5424a148c48a5933bc95600001956489245f3e4409032bc542c66b3ce06440734339bfcc561a9e3854fc14842fab404b4fb52348629f43e60251833742055c35349f572f4ff4b8f19d43424220165ae5c34c4718af80226bb7608774b452e60239d52a59d33961444e7b79c43263d071445f00affac400035a44c961bac70cd4c648648155b68bfef5c03db0563fb6f7b621ec43246a5c3fe794450268139c96a5783cd466cc0cc052b3723e90b35707d58fefde3e1b464a0ff74488ff4dc55d4dbba74a745106334e3e952d3de6fa6b701d45f3f75556f93218c14c43af3ae3cc3cb3f73ab4273aa0b539943a3973703843e938172c38007136e45c36d17d36c3e836b38336a4b635b6b534b23a34a59334139633f49c32a4f22a437f2a304c2411021b33e539e85914e0b3127bb80b70b608637107a0071e73820586023865ea00fb4f01c3a80fd4090ca3d00ca51b01500200a4c80041260114af646398c5272b45600145f39a3e9468727af77263a93f517e59706250345063affe3d4ffd3d456261245471e3f8569ec676f4ba56808754d94983834053609f3fb32393e75f40c36f452a9f65e3883e2fd2fd1fea4477b94c45f54413485487b54d1fc5a8e0674fba1365657862885a4844304234c942253d4113eb4213ed4a6414408626fc248a5be39d5174304403f85df3e043904d3e74df3e729e3d04763f7fc0fbf3e04a53d055b4b53ce9e83ce3f45767734138524183dc41814b42050c3ef0d167a00a42540d3e50003ed03b5564c83e43ca3fd0013e64c53e6a643e617c3f952c3df1f25705bc3e10203de34952b6f63dd40f51545f67c5084dcff9c4044c35dfcafc93ef40a3f8638ff985ffc44a741b3c76af3c66f937e3c937d36037b178329ffa2a23682400d0125a8538932809e6c338705829d45332207307848907700005758e0744a90214e83ad23b00c45400c0710043e30043d800b439f424d478307972c6e44563e23e96053e943056e4ea69a14c63d02a5508e73d43e15243d084b09949571b8c33d36653955909fafef33e5000cc68b021ab81b260a61b42d55f8ac3c875a44443348765efd8a9d0294513d065afce8949554d15324fce7a41b29e3e0d4542c5b74c33d24048833d388ccf47274148414e71f158135a46550757a6133eee8c3ce65f3ce7f24184234181784298773e800640749341717b4060843e401d3e441353f0593f8cc04dd3d13dfa8a53d6804a1cbffbc0b340f3fe40e4d10285885ee56e41143de3e56e0723ce45441e60768b0554f53e75c3ff4d6a42f5043c49fd3c34273a74153a57873943933663673590781b141f33566b1e944833342b03a58703979109a3581a94322373d003235706202000a45f00446bf42b2d5f600056e00a4124b88d16c88cd43553a3463d542a4343a693e70b54cd46510437433a2d43270a6be4ca45140254a37afcfa9792e924a924505a80564318934fb17a4fad4a42c75640479b3d35e255f43d46d05546501a4405bd5796254e450a3f74063ce4c844d2a14205b045a5d7fbe3f63ed34e3e60024244bd44214d4498db48c45a3d13cd48b0030650034306570e90003d641a45b815d944020b20024c8d935c334da224d57bd3eb3d80073d634c4d6fd6ab4bb33c24273924a43913cd3653553560713453231af8520cf4120b4e8c23bfda387fd938745203408405700301b58e02d7204cc3c0b1f14c66b97163754d4d75669460eb53802e3fb0003fb6bf6be4144517c94861f074f0024315cf47045f4274f14845ca42f3cd3d34264a63c13da3e04bf6413ce75f3ce48044d0083ebfeb3e63d244c3ea6ac3fd3f91b047f73a52b3fb3db35c3fa49283400347374f93e60f3ce4bf4bb60751000356e0ca3d5cf438601d3be6ee3bd0ff3903763793243445d623f42339e6101ae3e81ad04d23a0311e848a14a6a203300208314b06255e0163e30114a55055b8460843e41b5f3d43dc95c4153fb33c4d50ea8a51014c53fa409466685775628d8542ffd742f4ca414523465fc19bf3787983f23efe173eb0083d640746a5705fa3d04490035156954cb0033cf6ac4a33d948c0023d849f5694ca42a4243f28b138e58b36462a2a04f43894091ac3bb0ce3d81e80001778d409869001c0cb0831793ff375bed71dff243571b3a47186633d54d54b461040c1224874793e24b24785484a7a954234275a542979b4313e76cf3ce5fe4293a34373f242500852d3e157201d3cf0103cf3f63fd0103d636047f5023ea49957034f3cd3f74b70633f50e7681ffb4d64084734633adfd4fd377e3b910023945e14a23e1776932374380fd6e30150080047141e44af5b8f825293ba85f3b7c400114123b863738d4797084d11ef3d84c140941d40900641141e4f801a3d20034406695305cf42e45f4e31e63eb00044c0844243d03ea4736500013cf4a87733d05423de3d80b24d442f82afed66254d37350823d3fa3353621e95ae09a2390383f500c0cb0313d601141e4974ba7291ab47345c54efe9fe83744524386befcc74d1e63d87584223a2cf15734653d93d23cd46c5263d033879106648e4da3eb0103e37734611eb3e44b33b26343e175b510fd71216be479d4f69a35447c35242d34242d5aa75a4fc4314074ea6fe4045e8419af03ce6343fe09744405d3cf52d3e60713d64383d15794db56607554b3ce9d492562e1473e45025373b302623c0071236de29d4880cc00007207100a3d20193fa40135151f3d24844996b75cf6250023cebb83ce90548e3365590073eb0003e4d6b3e13df4dc48b43300045f5c380f4014d554e59149200d0023cffe61e43a13a065a38b3d038808307446a23736149e4495ed68b5004884d75119453e941f76389835d4315344310004401ee73a01040048444a8b62360073cf3e9507f1743700348c3e2014443333ace0997131e548a5056e3401ff556cbb38490714c809d43c4d54930ca3fc5aa5350b245250e45c41c74aff142657243f4bf3cd0003cf41a0153cf3de3d041d4563e75363fc5573f15908473d849b3d01aa1e61e70ff12204c2380020233e54f568648676074a8bd4650023d20cb50c3e54df0e73ea5883e13cf3e158e00b0113d800340f0023d60314fa38a07609c01746056f4b17333e04033cd44000c3d04ed3e14583344896be4d74473f74493e96f45ca35c41c02d00b4520194240023e34a932200223883c2360004da42c3f54646393d35200003d809852b3b004b80573c43040f3d2411e9094c84e4cbfff7893e345f0144d44e33e20004009551ea42f3f500b4d70855705b56de44c4240023e450057341a09b0000043254f544e6be3f16be4044e70053d25604cc00245f4ac3ff4833855e0038ff643dfec76701651ffd5a9d4d54850009c7fcd35f69506240b3e30020310734d73e53ed00553d0020973d029c3f04094653d55cc3b13cd3d26223e54ec0fe4ba401bb34863d83fb6bf0fd3e03dd4211e43ac7c76e04ab4047ada125614ca4293d04a50083cf0004304b85d23d051e3eb3e44274050e8fdf3e33cf4965133325680024004a94263e440700048c41144c43053d1203d54711e572d568485d2bcc06be62d8983de3eb3d940b42b4093e6400fee236ff85264d502d0113e43da72d3cd3e30003e30003d23cd4303de3e43d94a13d93e63e352d3d93cd
private def _gT : Nat := 0x6d9583387c19c3a14e0b8a989c2142801e252561a86910842858124420c70f861004a182a11c1a2470a86e0d4264822b83409d239600742609e2b83515d1b84e92051c3623a39158070688503482a1a6160d40b86a07c2545e1a41b0d30e06a074364aa1325509d2c04b0f51581a13a460d20e869878570502ba2920a0808b84857c501322d0960a22b02c348381a61d0d10c86906834c361b01f20a0788b84453c3411c2a08b1384804421c3419e1b08f0f86014c314ac21c210d82b069164308ba1045d0030a04c970270b6130560c028062944214a2100500dc2706a154250aa1a8570942b8629402709c188500d62b04b158358a812c5408428082900308821a84e0d92804c940370a01b65109b2886c154260aa1385024720064164364b0110590992c04b15c30ca8106540962904213434c9a19a4a0d12184207c000281944b2c020062928250a01b85309c298020503109e1b85c09c2e04492c264b618c580862c06c9342109e1324d10e11860158360b41905d0d42f84a17c360be1305f0d43086d180250c2134600832e083910210a81a65c0932e06d164350b0134590da2b84a160300b41005a6c60a84115c300b81005c0cd26062130308b41a6590c526049964218ac084150852a8a5910368a6134530992892d03c300981845108228842938308a010450093270621205580e1a6500c22784113c24c98c202a2501504692033490388470c0240838202349a38e541872a1a9154320ae1105708d220e614c338a43185308e290c61402389e11a42087260c612c5349411c4908f2286610c23086318410cc1f8468f8334801863f3121e8418fc530203983a18c1d12809c32c681003308710844884244361921d086108418a8248561a43109218820898208121161408615862834354721983c08c1e04b0ec3387e18e3e08e1f8438f82107a180380801c046100300741003a08c1d8ab0ac31c8a19c440872286390c238881a64408c2284991031c8210e410d61f8650fc24c7a1143f0d3200661043308e19c4508c2386392021c9011c450ce2184391031c8411c430872104b0e0934361a23b0c60f04a0e81345e220231510f8480e4248421ac390961c889890330701943408a1a044034304621163408f120688e8244741143908d1b04585434c681101608b180430b83306c126370c2188410c430460102300d0180608bc2045e1002d00b140658e022c70108390811592705c2484c1202408e1106887434c5c106160c013802094200521223008a1886d13c2689e1a44b0982484c11c318621303f0921c84599c22ccc1b45509a2a86b18c250c8128620d62f84a180358ba1ac5c0d91d06b96c364b21b4520c52984593022c9601a382161b04592822c901a43210e1c06785c2403018a0e0d5108498882544210e0f097258648cf1146e112350c91b04912023c8c1081d091118450205101e20e0e0cc058a58343301020e0d08a0b0858bc348741243a0d21d8490ec3243c20e131430984489c324382a21208d270669c030cdc1066e1050a8619b030cd61966d08b368419ac248d4186670923306194c30cc61966408b3204918830cc2106610c32d06197c32cc0116600922e04196832ca811654092292e78b093c381900e0c32604193052c56124410d0200481002487e1863b0831d8850a83082e1201b0840204704513c2c110090890306684021c4810e260ca1586691c22854288170842186910093c3c124400901f8668e43207410a340881d10787c2444a12424085010a68182080e1180d0c60e98607c5101a11e1d14b0904785c2303a1221e0890a0600383142431c260d65186ba882594612ea20cf50847a8435d301ae9c0964e86ba7c33d4011ea00974f06ba6825d3412e990cb1b869a5c22c6e1942c0d34b04b254251261ae900c24706ba3c1086612e8f70d1986b228355121aa8c0954604aa2433ccc19e670cf340691a433cd61a46c0cf370691bc33ce21a4720cf3a0691d433cee1a4780cf3d0691ec33cfa1a47e0cf4006920433d061a4840cf4306921c2490e1a28508f430492102450a1a28208f41849204245041a27f08f400491f8244fe1a27c08f3e8491ec244f81a27908f3d0491e0244f21a27608f3b8491d4244ec1a27308f3a0491c8244e61a27008f388491bc244e01a26d08f370491b0244da1a26a08f358491a4244d411e6808f338479987384e19e560cf2d04897c248b61225c0912c84795823caa124530912a049140244a21244d09127049128244902a82b150078a38c09545c206170c80780207c2102e4881d0c815064178060b21082708113867d7023cb812c4f09d1c84e0e03049612a4c0d3128229642583a0204015b2286d8f03147c1ba4a09d2504b930254581302e1570906f8d427c6a21a1e0c41106212c210961945b08aad84a94c2582c10229081260698a8220541343f0422c06d0fc260761b21f0990f8604942684212c1e0d91b08e9209147c238470c41308d8882687411e1e0c215846cf02685020e2f0192d064098222be188640cdb20828703589c4881c0960ac2c9802207c1ac3d0981c04d0742583619f4108f2084a8b42605e1043d0041d86f0bc3744c13c2f09d1384a8dc3545412a2a09a16060028508601302b2470d8060f03586c12e370961b06989021048180240c11986b05c3643012c170990c04687425c321160b24b078ab82c3644c1aa2309511863094208481b42709a1386b88825c4413020e041386a890254481ae260ca1506a8942544a1301f1440b04007030432180100810c84585c3104208a1a0c00890105430842104212830c0850383241c1060f08c0c86107c2003c10204083090488bc204581002a84e080a88603202a29e180c5110460902003a1182100b1108803c2406a10a310c50e0a482c02c3c21c0b087090230785281229c0d0ca0c842048200460082415007048074340201a0490902486811024088186420832106310421882106402440d06383492418118130c619a22044218660062608d160878380104229e0c08f0e00688432c4811e190d01004589023044124590d92e06e16c364ac13256085280a388c11c281ac570d62906a14025ca81b85209927048924364b612e4e085218a787c34cbc1265e0c02c06d170214001345c1c00d06a170250b8086140520a04d958368a8128560d72c84b964250b41ae570d32d84d96024caa1a6580c22b849960200981224a0d42984a14c350a41285208327042935140501904708d29866950230a219c4f0ce248c60f83206e1803324d0b0490a4210581861e0c4150460b05342410a12085070670f42387a19c3b0ce21047108238801a63d0961f8671042388210e4008c208660e431c7e10e3f0c01b8638e821c740282f0c41b0460e03185c2a6250490cc2503403c3422017014168898a021864124230901b86b0d424c6818a330d3198640c03205a1a6350c41c8660dc2306e11833090180498ac30456112252520f8470b024c5e1262e00b148020a44142618a0f1090606b1342589a228100d82386c92034450128440d81f86c1a8260d41a8640d43104b18c350c012c5f0962e84b17025cb61a65a0cb2508a8e032c901961a0ce0a0878543688e19e46089180020dc93c364141b086028a88249402619a0f0ca0512786082830196260cc0f84487832c6a1121d0d01a0498e434866118230c2179068c430cde1066c0d235065944348cc1066708b3406595430cac196570d23104198c30cb21065f0d22e04595420cac1a45208329849114348821a43f0d31d0498e834036194080cc0684284c31086106410d01f8680e02407010e22089078a58585481c19c1108e09044828330121980a09210060014224121ac9d0974f84ba7025d301ae940d44984b22833cc811e640d6308650bc358c01aa380cf2a86916c33cba1a25f0922f068970248b011e570d42784a13c33c461201e0422c80c964310a21ac4f0dd1c84092c2643c1043311c14067d0c3708e1ae4c09c150410e0334be11b5f0d529867d6831852108290c12606406c25c40100250031f0650d857e7a12a260861a867d74562be1b85709c2b8451485103610c1f08813060098b00381ae1c087048e0014568321b2350cd2284d8d84343e1b8490df1884f8c42706811a410c2190410c837c601083820a0708286c32046108230d81a84c0d42202628e190951a0440c425c5010e080d70c842855f1434132260950f04d0802003e116180cc0b06401030c440841a0c20f0420843043018a1e0ca0b06187420c3a1161c0ca0b84606a1240a48a1308a0a06588ca182c1a22f0cb1004008420816182230821310101054434218091060a8670d82346420e170d2160490b02444e404050c60988502051c1c11e2108e1006184832c4e118250cd218689143447c1223e0c61d0430e94182228e11210108608745181c104420911e84c94c270a4180390dc2a86d95c30cb81305a0d42c84d16c208b6134570d42d06d174268ba18c560932d84283c314aa1a6561022684b14c34c9c29c200932804b14434c98120330cc288e391031c981004800b1606181e130242920c092168648442387610e4308c1f8a30683386e1003708712846040218621a637093198408c4200681183508b178640d034c56008280d3108618b03005249e300d22604912c53848108300992406a110a18301283c0d82c04c160350bc1285e0932d065924268a412a4f0830a84c8e84404019c160d7258a983fa2c6e1a4480d22184c8ec2487c114240901a0478d83349c196690cb3406199432cb61865d0cb0886389030c7a186410831e8a904830c6641c140d210068878304001980c0c909867a6c23d36126970c14904ba4025d1a19e6508f328479883343e580150cf2b86793032c581142b08f260a189424040110100ce1204888021840020590842884e95c2205213a440d90f06b87c308661363c0cf1286a8c8354aa12a551590b06d08492c222ae0d15a0e0ae51c5769211436f841a84082c20856130320c69ea8c0d75146a1a21a0cf1404814c91c3810c260992004c13441c32138330952586d0742186e13a361c00586c0ac3287c18a070811984c09c3240c2ac0a0c2120410a4368404041608c0d8470743083a1040c84a0584608030c3410c0f0830d06302821820192150c80c0610883001e184260c10904301024044106210840282287a4283d01a1908f198618bc3444c1941e0c5014260314181c1141708a0d0428a81144819a460c3200480f451032106390c01806604c02c4c18e190451084014c208a41a6530c32506c948258aa380190802b040160368b6128590d42b06c16432098126560d629883920314821864e2442404908883c38a0a120d2168a28641184c18e2c0951c8438e021c6c12a35004178671002307210e3c08e1b86301c5142c180310c01a0660d434c6289a130d31828284c32850112200801386c1243487212e3d0992c84195c260a2196500d52784594032c981964b1070d86a104348561a840094200a802c3302a19e360833784199420cba1165708b2884193c2409a19a3e20f0e8698f824c7c188350911b86002030c2a20e0c1070584b24435d1a19a880cf3104b180348bc1a2590d2298689502488e122420d32084990423050196130c81404309c374881084a0981d06b07425c3e11a250851384790c2285a1ae3008e1c84796830ab24b4210841a86b8803106e111390d52a04797430c4c2bb6515c1886a8383382412e1c08b060630dc26c741b6320d91c04d0e4370681883d08516843090308401aa340d21086a834560181a2110d20906984c568281961884c0886481450c061181c08d0d841008318221802a0870e0228743144011c2300c1104386c3100611e220830c8480b0518241063608d1a8618d03406212031083190638942145c118260c22904994c34ca2132520932686116035cb41845b0db2c04c164308501884d0d6288090b0710942180e0c30c0438b031c7018e360c71a8438d43286410c2d0c71e8470f05182c1a632080188660c823c5e5801b0cb178088a03406412635087198498c424c601a4282501008686c2489821c2514f1004b907a2c6c116490851a8648a42687012a410d91d86482424866116690832c841918228501861c0cc0a0669103446e1a6360c70806386c2081a196120c707042844200041ac951470984123823cc612c610cf1d06790c348a019e520d12884794823c7810a1f0840800607c34c5018c280c01406e15825ca012e3b08d0d0ad06c3286a48e1d0c5178440b4258a0132430d2148478c8208b21b04f0c21286a0ac2187c1b64909c1b84d8dc5344211c210d513047090368501382d0d0298420c44746a1881f09c2884b138320901104809d1b863820308682b62308a1804c8e036858106350c41c06308c3205610a242860da2b030564281a6220c8029250383543c018270830d8a503c2302c186230831186405c3181c194130c3128428202344211a1e0cb0d8468d02485c2940d0901584889821c2c20c0e0850586711c2388e18648083240630e02204f09c1e0c3190688b420c60110250800d06189c3304c180510942706b95033470194060120a04b96825ca419e450cd151080982141849e1d0d00c8460a40384c086260c71e0438a03005e1802d0ce190670ac344621ae3d0c80406a07832c561a2350c22504185c2245e2a00c0ca110600ac324481165b0c32806193c52c581864658f1586911433476196310c7110418cc43c3e11a1608a0a86704024d2c12e940d648869a2c348b01a44d0d1270498fc9102a10e1d0ca0486686020c5019a600841a0ae0a45745412a321c0050060d8264a8190290c8208468bc26c9c120580c60e06b07822c1a2ac0c0d50786c0c83545e1943808d1d8469882104c50c1c1580684503c344261a4140d30a86b06c4143c18a2b08d158628984704e13829088088450d49281e186350d01484308c560261b22d084190a30642143c10a160c70506107030c422860e0cd190650742143a1862d0c00c0670943281618a1d0c9078678fc3485e5801a0880d8618d83144e188270831a0480b4208101882c0d929806050358aa136570d72906995430088024150d42a049948200301082d0d2150610dc2387410e3908e1c0638dc2386211c34145078a483435c821803b0d41e0868d82486e130540942686005c2688e122360822506d0e04346e108180d21f0648c4330581982a0d31e04205832c2a120210cf0a8438802052419e631440a06892c24888308300c41004190c3084612e300d92a0a68b425ca21b8610c80a0630f8234bc21a200861e90106c254a81b8420841704e594320be1002f0c4158421105642a108490db1d0450b84407c4140d0d91c86b8dc32048110240840c86c08030c360161a0c5098468642202e2a41d0881106809820036190130cd0e0440702143611c362860c8640882348c122450cd1e0478fc3407a18a1f0c80e0430e0a183411c3314a050678c422842188250cc158628942088a10051093288621503341429c2209a2a06610034ca4128540030a8640840403e00a2600b178470f831c7219c3814e0a8470c82386019c34093190660c0318361182e093168638c42508c1ac45096228e00203509a12843094208648b8338781921f0832806590c3409a2142b0931e0600c82142e1960908c0b88707440c4819e490971a042884200641903f09b2686a09835458136311440e0620d03706c1083309cb08668cc20c88180230952686f8cc57c481b82d09f150060d42203c12e4f08d1804d930274861364708d150640f83546612e310851306d0e43144618a2d0991c86a8c055c261801f0870cc268643002829413082080a40482144420e1408d1386687830c221a227090128450700303c1182d00d120618dc20c6e19a350c7118488b0310081a02f0c8128478ac41c481a2100972b9e6854a143428a06004130640cc21c7a10e3714d098460bc21c4e1003b0ce1884a0fc32c8e1142708a130c605c8082e28c0f0cf0b04706035c681982f0c70f0678f0518201855a098270630f42207e11a3308d1684e0d8340381b6310ca1686c0b83748a136490971e06a9343403a18a3508e1a86407436c9811e2e0852e0650b825466108282590984d8c823c460183b0c81886c09c2282410e0b0c5080438282405c18a210811186188032c321861f0830f86608031c3411c2708d218468f0328461242f0870f0400c031c4218c1608d140418943181610a250d9270639182088e1a64f0891412c8342185822a270c7140640b821c6450a1b0961d0601142485418a2c24e1704591c22c86116320830e0458c423c40388310912586b0f83281a380090c613841168200801ac501070d06889431c1219c130901f0410dc27c662b1390d52b06e194334c210a2f0971c8a68a02287411a170821a08e8ac3746c180210c30806b8a0254601881084d0686606a13c3210e1784f0a0660642180c106240c60684288c21876186390cc118440743385211a2309c2a86995c24cae1123e0c4118631203243619c390cf1708686433062118310c7170460c052c281222a0cf0f86304050c20186170ca130488c83345a1268b107090838c423c74196160c41886a9182108a1143c0c5120430a4334ba1802508e1686d0e8370a212a561102d06c90037486138420dc190668c43384e1a01a0841b06006830c5c1062e0c4190660782040c194150c518c2706c234481982d0c81384508c2405e2140b84e0d0468dc24c9e1121c04c0a08686021c7619e180840e0638b42385c1062c0ca1388603c31c5410e2a0ca19861138554241a8430820704b9240306e19a1a0d31c04786c224181a4470d12104388c30c50186430851606e91c36c9a1084608a1e8469142203e11a22090138480985483e104150c00e04688020c5e8981f084050680b4300321080e0c52284784c3148e018150c8160a201431c6418e330ce180438c431c5e1b051082270698ec32848116350cc0c06585034c7e1a43d0cc140a68ac5746c13a450df1506a9142202811e2608f1286182831032110230c01006887c31c161801e0c30184205033c44186240c4098680b83145418c3b0ca128688b031c0f0980e0cf150460ac34074104580982980685031c761a4370d61d0428e0360a81343d08c190678485182619c262020a067868270ac11a610952306c90c2145218c260881406b8c4344381b02f0ce0d0400b0344364040a2020406384432c2e1a02108d132260944281811a290870706789c23c4e1b0530c40f06085c31c6819c2e0ce1686a0fc35c921002b0c7100428c033c401a2480d526062d6c7000c18828088108428cc80838100420cd178640683545a4041a0c4178638503302e1062d0c31584108c3386620c110c80f0478a82082420c160850484189c43c3d09e1d08e178438b83305c18a380da1e86a904220241a2290d22206c138310941ae510c71586c134574661141d0c6078420243200e1201f0cd1a4268583003610c0e0c7098628c82146410a1c0cd140470a42008a122240922184b10834464126380931b06787030c2c11c2b0d71d844104258801ba582020584302c318541102008a07067074314181a027083100a484c330361920708d170450883342218606082208460a824c5828a0814a1586a118374ae110490db2704412833c601ba370c42206a92c3748c1102b086128838543344e18a1b0c3020628443304a10a200c6060488b4228401842d0ce1a8638c021c6010e2d0c32b86c8f434c7218a0608f2484204c2587c2982208e0e060100338421364808f161430743008418644095238621242007e110190ca088400883342c10a030c60a0620503304818c17083048470948080c1960a0830708306c2101810c0d143028668b0318301941c0870806412c20c0a1263b08a0f0488a4218241140b0d41486b1003287a1ae4f0c80c8450a43343210e0c0c00a864820338461960b0ca060a48602040e18a030c8030660842083c11c280d11e06390021c52112190d6210658c82281811e300c418062d703344a194290ca0904103c3344210c140840d04106c3101a20e180d2128618382102a100030d32306705c32c5020a1d0c42306b8f0338581b6470cc0784707c32c1819a240c40d86182034c4e100040860b86688c3245610e3408a128499183346c1042f0c808864124310661081b0c31506c0ec2101e1882e0830506789031478188290c70c06607021434188050d31606a8d4228641ba481580a0620902105e1a0280870a0488ac328421940e0c3058430302002e2961808b0784c8f421c2610a280db2404296c328a41802c0cc070a18642083e19e33090141010642182211a15145038438bc21c5610a530c01a8621142041212a450ca1d06285c3202c180220870c06304824046180010821104507c3142c196100cf1584385420c18198221490a06383c20c0819e1908d0986c0e8350501a2220cf160430a83342a114130c30c8658705281c1a02c0c10b0698b422832180160c3028618a4320941803f0cd1004484821c2210c1c0c40884203420c561863044c118e001c2342810a3c0ce1786389c2280e1aa470d21306b8e42183011441085068448a8260881802e0cc0e84182c2105419c1b0cc09066044340441880e08f18a2608823c5210201202038a20182005c198290d72804485c2241c1920d0c701084834330681100f0921e86909c328781101a0ca0a0430291304818a2e0820184301c514121a0240cf1906c0e05602a1a42308403063858318101860d0901504104c5241c19a1d0d2250628a420c521a035143058a18103283e1984e1430d04604431c521a2240831106203c3403e1a42e0860484506c33c52188160d8220620702383c19c2a0cf10863854300041041a0c72204181833c3c1a22a0c61206707c3345c10c133cd0a04182020c621863114b0d86706433c5e1aa370c3048620283404a194200c90504202c3182a19c280ca0c0440543102e1860c0820e86506c2182a1a2200c50204183431460198270801a8430a0334361140d0cd148688ac3281e18a360cf1686286023c5a112160c2010438343403c10a190c70604306c2083818e1d0d92084302031c381a6260cb0686402c2083018e170c40c063064214301881a0d11184483433c3a1880b0c9060680a82146c19a140ce0f04306433424190090860b042810320181941008503860808334441860f0c4030448403142818a19084038680ac3384109e1e0820206908831410104140d01c844860318341a4240c40906689831c241983308a080620002242a1a0230860d04105820822112132020486482c3102a2880708a0884105c204041960f0cb0706100c3444210808143040a181c320141880c1430504106431812180000cc080a18183140a1a0370cd098620202140a18809143048428183100e18201
private def _zL : RArray Nat := (_B 512 (_B 256 (_B 128 (_B 64 (_B 32 (_B 16 (_W 0 0x4540fdad72c9d3a736ad9472a6c1d1c6255ad739de05b517c81f6f5dbd36b6c1d246241156b5cb27a7dd69b3d3cf5f143be17068e51216d6b964f231bce6809a83e0e8e33cdeb07b9bf4fbd3e6deda5ff22f83e40c4a1388ab5ae593ba3f6c995360e8c31301be900440bfef3592b6d6b964f387fe2561f1861f02151e060 0x1ea335a59f0a19e7698bb4ae57386f717179050232068a187b3a206335c28679daf7eba7b4773af86e48c8407a2821f80108f337c5fb708d35f97ce1433cecae754fd25b346f0d2717221030e1e54ec188478a5e2fdcfc72f9c28679d9ee6d2dc27fd446348e3e102ca11b4ec3a0e43f6d40faeed82286847bb76909a0de08cc918f8 0x9d583808c8a9f7e44fba3e54da6760e8c322ad6b9f7e697ba3e54d83a30c300b081f913e40fa74e943a676ca392b6087481903f312d3a736ad9472a6c1d18618095816de6f6f5cf4f6f4dadb08c7189025489f207d3a74cedd233d7c50ef85c1a3944a989640fa74ee919ebe2877c2e0d18a1808c0df4882005ff79ac95b358d33b1a9e70ffc4ac3e38c2ffbcd64ad9897387fe2561f1461807c 0x28a85b27a0bde7a5d3a82180a95da7de83786f5a463120a440028167df80aa359ee6981b13648df188c32414005433efc054b9cf73626c11be836191ca3c0f67150cfbf01546b4f6d3ef626c11b903004a4fbf0152e73dcc37b8b85c628f01705b916e45c11058 0x3a484d2397a7d680b99a391a806939bbab65a72b894e67abba59a6e2991cfe1d34a5401e55707c078540088504 0x2facb7a53e3bbcf568a7ae46f75a276933c4b6f4d86b5c7c6261516b2de94f8eeef77b87eb8fa277559a4cf12dbd37ee46313063700f52817d4a7dbe7453cc871afdaeb70ed1735c8d13baacd267896de9bf723189e301ea501e7e94f8eee9fba006cb7a29ee1da2e7557a277559a4cf12dbd37ee46313c603d4a01134b02e0cc 0x217f19aed5a436a01a7f6eead967b7e5aa43a04e7abea59ea5b2300830ee1e3116ae1c3869ca80622ae04c3f8cd76ad21b4feddd636d98b3dbd487409c2544b37b1e93e1fc3b47c34621061c30e54158 0x1e4a03ed29b1be5094f7bcc45c634046151ca 0x40fc89f244c81f4ced947256c10e8e3207e625b4066d5b28e54d83a30c303079bdbd75a5cf4f6f4dadb08c7189025489f680c81f4cedd233d7c50ef85c1a3944a9896d01903ee919ebe2877c2e0d18a1808c085478 0x2a8f11a239fa7f726a317e8ff2b1db31eb992cc22b072c7f0e985003decfef28af7d30ee55f662d83f35cfcd3eccf57b8b9665d0387c60c3b3bdbfa4770e1a729000f7b3fbcd181563749cd8db662d8d7465dea78bcc9b7e87ab825998945213b87502958 0x152d6553ad733494c577169d8e33d0fb1b19d4e562724a03e478018478 0xae445aff37fa5e67bfa236c88a2b9786072892f3efd7833d1e0479bfe0433dfe703aa23119231b15c9ef67e5c89e7c3a5967bfb1176bbb59e979e7679d7de7e7635346a053e75dcdacf4bce44fceacc573fee71b1146373f0b9251a868125e7dfa32f1119e8f4e9a8670219eff381d51188ca18cc 0x309f509b85ade1728d1af335c08206 0xd3d2036faa59afc3b4e67c19bc6f19a232863e0d2cad8c8f977d0bbd9afc1a35e5a7ad3e30d92322c618c8f977cfc1a35f6119e765a7ad3e30d92322c61485303b114 0x45139460 0x72c909b7cba7a35eba9bc2af1beff607a70e30d8232346073510) (_W 16 0x673f10a3500d48f18bd3941622e59cd2cb9d8fe1d20a 0x4aa8c6353a8be40fa74e943a6767af8a1df0b83492915518c6a7517c81f4cedd1f256c10e90306fa401102ffbcd64ada8c699d8d4ea2fce1ff89587c8187c085478 0xae45d3f9de3378bcfd3573c91b541c5f3044dd170614518a2e9fcef19aec6f179fa691b9236a838be6089ba2e0c2ca0304a0202e9fb6559bc66f179fa7991cd962ada6f69778a263062e0b0 0x2f8d087263f01dd409146 0x67960e02306407da07582ca67813d0539c2d023459d29b443d143532c1d3860cb03a03ed03ac16533a536887a9968efaf1e0ee189c265942606581d57f55dda07582ca6788ae9efa7ad0e744fc1d30622054 0x258d577407dbe76f8dbdf814cb334a6d573477e057cf3c50ec4360934a0cb03a03e533c0a6599a2ce94da21e8a1db1ea65821d30613032c0eabfaaee533c0a6599c4574f5a1ce91fdb1e0874c1888 0x181e96ac996965a9a2560c0c306a2c06e3564d09b85ade1728d1af335c082463a0f81c44ec 0x816521bd733494c577169d8e33d0fb1b19d4e562724a03e478018478 0x114f429c1e086 0xf67178d147596c8d699cb163efa67ae7d81340cca1b43bc11c1c3218694daeb6c7dd0df92c25ee3d9ef6bababde141633287b39e9e855a28eb2da066d33a166c059436c7df4c697ba1de08e0e1954 0x44711ede66a496ed5a4366856f3d04c5efc059346 0x842e037624270c6 0xa02f65b624270c6 0x15b6dbf43ad0b3038318683d9d00374ccfabb70e72342fd92740bcf730601228a3d9cf47681dd33b70e72342fd92740bcf730601228a1506c 0x10d35c3d85352bc4e10624ed0d3285497195cfe3de5d18f81185472880 0x2baaadd7aa075f26ad79f190d027585c5074d5c5a306)) (_B 48 (_W 32 0x2d1cfdb45eeb1b4b9d61b5d4d213856da5f3cddf6f855d71b43fc0a3c6 0x19cfc500d48f2e53941622e59cd2cb9d8fe1d1ca 0x97525fced41fc1c146 0x2b9174fdb2acd87b391cf77344da446161ca 0x45a7b1a10e7f7a828eb5c6857a4968138aab9c5fbc7fef8a1d6ee5f386 0x23d6d0877c9db3b3fac1d186 0x1ece7a799be2fdc29ea35acbe8d1ac86c19f3ced97a22ea9fa4b61b9e31ece66fa596997cbf6a35acbe8d1d78e79dae1fcf1a22ea9fa4b70a5c07e08a91186d1480e0 0x2a83d48c3d086 0x66bd75b69be8afc9612f40cc531c6 0x430d09b85ad8ff484cb3f44ac171c6 0x62527b7977ed2f9ee6d2da0c770d8d2c2e2e20a00a059ede02a6bea35a81f0a19e767b9d7968319a33e0b8c8c288493e0f4 0x518c1c046 0x1087634cf6748432106 0x118f420c1a086 0xcfb890c33086 0x421c32046) (_W 48 0x738d213f6c150c6 0x119501f268a7bb8698993aea039f76967b8ee8b39e8628ccc1878018478 0x2328a967dda29eee1a6264eba9d6967b8ee8b39e8628ccb1878018478 0x6c20ca23e39dcf76f89a04ece8258206 0x2186967a81eb0daa86ba99e6e909afbe91fc6f608cc0c2ca 0x4c9f4f97426d44f640ec073e8cfd72c0c61b8465b846152ca 0xc0912d2cb5344ac18146 0x8a913e40fa676e8f92b6087461895227c81f5c0dbd34e5d33b043b381581872880139460 0x688f58f3cfc200c6 0x15b79c41c086 0x2ea28913e5df16a760fbc30af9f070b7a4ce805bcc608c8d192c 0x7b466bb3615b3dcc7734afd11b4236101ca 0x2a7c44046 0x354b4dfc16086 0x1253770c27086 0x430cf4b426fa73484cb3f44ac171c6))) (_B 96 (_B 80 (_W 64 0x22230baabe89dd6a30fc0867bfea844448c88c63efd55f798cfa3ad461f3dfc22e8b83492894 0x2715aea17adde5538ad6c2a5de91d8a28246 0x1e0a136829a736869c9cea599f064f7aa5692dcc16933f23632346 0x463c1a046 0x3cfc32046 0x621276c9a4ea8d9306ad3a1ef11718e8361520a 0x3da335a59ebdfd9a7b9a98e8318a37963e2f20a 0x14a4f67440cff7266c9eb592fb94bdd49b63ed0ef0e0b18f4 0xa527b3a2067fbd227ad64bee52f7526d1a34b5d0ef0e0c18f4 0xcc7459cf7f4cfe207476cf474dcc10d1030aca3e198e7f1a2cf24a67fa0bc539987461874 0x663421da23609da27dd409186 0x196ca356b21f306d1f94f6a11a1ef1adc45c6340461528a 0x248d167448d187333cc33084618cc73f8d167448d45b333cc3308471868 0x3cfc23046 0x3d9c23046 0x3e3c23046) (_W 80 0x1246a8bc44e941adff98821e1861957eb545f31557cf47889d6ff07881848 0xc34943596c9eb25ad2d71dac7df3008e0818f4 0xd90d44f8 0x44102b470 0xd91448fa513d90385dd1f7a87c19f568739fae08dab0f85cc28f8 0x54b275d4eb4b3d253a07c57771dd16747acfb3a4670e46272ca03e478018478 0x80f93275d407772d253a0bc57771dd16747acfb3a4670e462730a03e478018478 0xd3fc977463c180c6 0x494e807624270c6 0x54b3eec9d753ad2cf494cf43593df3f79bc519c51f18c2362728e03e478018478 0x80f93275d4073eeddcb494cf43593df3f79bc519c51f18c236272ce03e478018478 0x809d7772d0d73eed4eb494cf43593df3f79bc519c51f18c236272ce03e478018478 0x7c7440d6f7ac577f67ded53439cf5f3d1e71b0f401e761328a 0x1e49f2e8fbbeea1cf3b44adddb3e0d11b021824a 0x421c23046 0x101ef6b290de9298aee587c63633cb9389e104e151ce03e478018478)) (_B 112 (_W 96 0x24ce90e8e50fb1f6e19acc6877823820602855c 0x17be920a63a3d146b319e9679da21650d823828602855c 0x145540f440d85b8dec331063d12bb616e37b0c431910 0x276fcf41a086 0x634d76b3e1c450c6 0x634dbcf3e1c450c6 0x6cfcf5b3cec200c6 0xa51ecca43535d79fcd50e382ec997f7622e5ab03e1c28a027500 0x432d1033edc70345dcfab0c061a61227cb8e06865be3e0cfab211d26b346d08d8c0a28c0 0x816521bd253a0ac577169d8e33d0fb1b19d4e562724a03e478018478 0x8a7a14e82db697583b146 0xf67400dd333ead58b40bd0b3649de873dcc18048a28f673d1da0774cd58b40bd0b3649de873dcc18048a2854 0x270f3ff055188cda34d1e4d3fad5e3719d72259306 0x15528de55b4d1e61636d783465d98b56512cf3caf09af60e28a 0x554a37500e55b4d1e615b2d3956512cf3caf09af60e24a 0x76479ff82a8c46529ae84b33df58339061a1ca) (_W 112 0x2022483fd9586ced22dc091c6 0x122483dc27f64ed22dc091c6 0xabe79fa2421def33e1cfeb3d0e48f9edfe2e3f286 0x309f509b5d4de1c39cfa3335c08206 0x5d497f586ced41fc1c146 0x19af5d6da6fa2bf251ffc16186 0x182e515efa529ae98b9667beb06730e1a14a 0xf3f436bd3467f3486d223492c517465c6cb409cf5744b3ce4838a9061d34a 0x303ccd1c8d0a3500e55b4d1d3968ce838a6ba92cd44e9fb4f61d30a 0x10d405ccd1c8d273584eaff767e47f212dc5cb379ea5095061d30a 0x1b5f423c12086 0x3f2825a896cfe0976dd0173cecf2b9fc059306 0xd97dc73624270c6 0xd99f663624270c6 0xd9bf66b624270c6 0x2a7c4e046)))) (_B 192 (_B 160 (_B 144 (_W 128 0x74a36d8d3ebfb9efe9478226186 0xf3f2cee52352dda2349531bdd409206 0x663421db37716d8d34ffcf87dd409206 0xf3f2cee0fb6cddc5bc0548fdd409206 0x8c1c22046 0x24572a5c07086 0x355bcf41a086 0x36074844a086 0x6820046 0x349c21046 0xf673d3d40b545da072efd1a3590d833445d53f45dd8cb496c373860b64f4 0x3cfc5c3396922368dc5175ebe0e3465c6cb3d5c12cc03b0494f61d30a 0x355e742fd1bf559cf5f7d0d57f0441020a78ed0bf547d567e0fdc037d0d57f0448183c 0x3d2d1ab722efef56cc2b146 0xf63335dab486d63f3869a37270d7ab42bdda7465da333d5c593c6 0x185f42cd49fe87e715dec45186) (_W 144 0x288f42cd49fe8ae715dec45186 0x1a6742cd49fe8be715dec45186 0x216b8e5d3839c54cf655c3b186 0xb047777bbe7ab161cb63be3f381861ed4dc 0x3d9cf4f502d517681cbbf468d64360cd11754fd8cb496c373460b64f4 0x1481f935ee258d2f15fdd9715da547763a606e239ebf561baf6123a0b3ca 0x29128af7d428c62f60fd058c6cb39a5973b3061d1ca 0x17d3d8cd14c7e05428c517188cfb3714cf5704b3f086a90e61d2ca 0x673f148f2e58db662d71095d2cef3b9c58f61d20a 0x1d93d8cd18150a3145c62321ad12cd961c938f61d20a 0xce51d1c8d4032e62f741622e59cd2cb9d8fe1d1ca 0xa440d1333e5d29b7c37bb9468d7d4ea0d5e37dfd11f624e617984d67f346d56463148a 0x75b153c6df557cfe71e1c513620c18a1fe484 0x1b8c823932d4b79dfe4bf4d1d37b3cdc08246 0x8f5b3fbe3183fd7ab5e4c1d1c6 0x8798b46d23c22e54b6ae62f82261c6)) (_B 176 (_W 160 0xa440d1333e5c7037c37bb9468d790a6805f4feaf1befe88faa561b50362640a 0xef56f7ac4fbb2c7d45f741d0e73d7c1ee8b82492994b741d0e707031870 0x7b39227db9ede9cda89e5a5b2070b9d4c38e17b4e0d4cf6b2e7ef481d3873f5c364c6 0xf32107eb1b7d55b406d28f3f9e4072abdab761fcf93098c1878 0x3b23cf8d2a4794a67ab9a59a7a00108fe1a18a 0x1edf47fba536865be1bdd00ba8b67a06e7c1a23ea958a36863e0d38a 0xf3a107eb6acd113406d28f3f9d87f3dfd1a76adcf9309a58f860c2874 0x663483dc1b586e0af22dc09186 0x4890876cde7e7dd409186 0x155c77732fd2cb7bbd13b49ad8bf8a9dc034a8c352c6 0x7b39f6e7b7a536a27af8f45d9e76c8190a6805d4b02d11f54ae887481d3873f5c364c6 0x3cfe0fbc054b74c1c3d146 0x2a7348449086 0x65fcf5b3cec1f0c6 0x297a37709da8d6a07d106cbbaf7e327ae1ea63c07f5e7a0de28def64e333ca 0x1327d3e5d09b513d903b01cfa36d7cfd72c0c61b8463b8461530a) (_W 176 0x19e925b1bdd90369cea240ec5193de30db232903e172ca 0x88cc15046 0x28fdb2265fb4b9d61b4edda5f3dcdbb7446d06f855e3d0dfc88c5dbc462a38e 0xd76c977463c180c6 0xd9df673624270c6 0x1eee3433f7c3b0c6 0x140f468d103c24c33106 0x18c939b7c37bb9468d7c72e9c1908e5a7ad3ea9f8236346 0x2491a54f4 0x188a1a11e7c99fb6eddb14e8dda65eb2fa577cedf3ae815b4b6837dd918d31e4e3140a 0x707296d2bb4f1ebfb2c573b719d153414cc1238e83e272ca 0x290e8e8d1b3663b59870cc60344712e461624a 0xa44cc70385addf7214fa77a20cfa39c500b3e0d11f54ac513120e38a 0x4aa8ae44f922699d9ebe2877c2e0d18a139460 0xc811b5af23da616c4dafc75139efe284af44e0e24a20245c 0xc811dbe6985c8fec4dafc75139efe284af44e0e24a20245c))) (_B 224 (_B 208 (_W 192 0x9588ccfcb816d70346fdbd36b6c23206 0xf8f709c97f3b4c9f41fc1b186 0x25d559f42cd253fac1d186 0xc0f4b56dd2135f0d9fbc94161c6 0x2aff767c56086 0x58281da53e5c3b3071559e762c3a27754fc339286 0x1c647ca0635fb5ceb8fa106819bdde5b1de3738286 0x1cb23e5d09b7cfc1a35f30dbc2af1befe30d8232306 0x314f4b424d30f347d02b6eecf4f403d4273d7e057819c51244360b34a 0xce469428d48f18bd713d5dd2cef3b9c58f61d1ca 0x67258d6b2e5713d5dd2cef3b9c58f61d18a 0xcd6a35a81f0ad8c9f0a5a0df0abc7b752719a22a28a 0x615c6997acbed2f95cea17a4b63b9ce1f17222a24a 0x449c29e973b4be573c70eb87c5ae815c71628de42e2e2ca 0x56db6fd88305c21868 0xc44f5b28b2a4a672bbe7e989867b1719722720e) (_W 208 0x3f6c21046 0x45a3bbd556d75ae3e841bdde5b1de3738206 0x7b38bc6829acb646b4ce58a5af5cf9e9679da21650d8238346 0x1c1ca5b71bddef1b52bb25adc633d0d3c7526c382c6 0x79bfa5f1e8bb3ced90385dd23347dea581658d93de7ebc236386 0x68489f2efaa584679da2567c1c2de933a016f318232346 0x120f4edcf674842f106 0x1087588cf6748433106 0x492cfef47ae0d351ec4a146 0xf4b434db1722c2b106 0x13152cd07750ad7ff3f7d33733fc2420617048c 0x7e33eddbbf540d87f509d7631fbd28f4bdcf47736cff7044d20461734a 0x430d607407d60b299cb3346ed10f532e9e73dad397076ac4e0430a 0x18571a65eb2fb4be573a4b63b9ce1f17222b20a 0x4c9f4f97426d1f7513d903b01cfa33f5cb03346db446152ca 0x10c379bd703583e9f36f6d2ff917c1f206)) (_B 240 (_W 224 0x920f7afd3b7758cf8741fc1c1c6 0xe9fc9ef15182453dd4b686c391c6 0x1eb6ed7bb56e2d9a521c1d186 0x8535b3d1032cdd0373eac30186 0x7b38cd6a07af7eba7a5773afb6d64c3dc5c67c24631963e2824e 0x76502b470 0xf674cad19f429d153451c9eb4bdd9b34f1cc31f68778238346 0xf674cad19f429d15327ad2f7468d2d766cd3c7308778238346 0x11144cc54f1b7d2f3377e00b4e0cf933dfc513620c28a 0x3db4e9ede44a59ebdfd9a7b9a98e8318a37963e2f28a 0x3db4e9f7e44a59ebdfd9a7b9a98e8318a37963e2f28a 0x1ece88195c644b2ff84db6d6a63ac86c19cbfe1bca36352ca 0xf37224d2e74c5e15b3dcd89b1dcd2bfa46d34461024a 0x7b3a206449b2ff84db6d6c4da98eb21b0672ff8237963e352ca 0x2eb748409086 0x588dcd73e1c460c6) (_W 240 0x4b5cf5b3cec220c6 0x6829046 0x6828046 0xe90d29b94cc2e0c6 0x154e9776b0db4af2fbc95e7b9a57709faa16c178237306 0x19ef40dc23086 0x18ac1f046 0x2537d6ac40086 0x27e33dec15086 0x1d6c6db1a7d28f1e1c513620c14a 0x3bd5bdd36f3eecb1f5beed57797e20f55dcf5f07ba2e092ca 0x7cb411cfcb227cf5f3ddd33b343b9e460f1ca 0x7cb411cfcb518c6a7517cf5f3ddd33b343b9e460f24a 0x1e9520f4edd210b8318b813b4b8 0x360c1650a56e98d94f6a11a1ef1adc45c6340461524a 0xcb650d32854973f8f797463e046151ca))))) (_B 384 (_B 320 (_B 288 (_B 272 (_W 256 0x196ca3565094f6a11a1ef1adc45c6340461520a 0xca74bbf697e3833dcdf6f542d25b346fb4461924a 0xcd6e11a5cebdf8c9ea63a0de28dee24e2e20a 0x18297b4ae953913443d5c68cf9ee61bd21024a 0xc14bcbbf4aec64f696d06fb86c695046311ca 0x29292eee5f76dae2e3695c9878e3e33f43e2320a 0x516c25046 0x483c2f046 0x3cfc2f046 0x483c2e046 0x421c25046 0x3cfc25046 0x3d9c25046 0x3e3c25046 0x659c49046 0x421c20046) (_W 272 0x426c22046 0x23d6d20f7afe0af41fc1c186 0x3d9f14f8275bd00baa4c2d186 0x3e3d8af6b9dc3b3cdd71f453c241c6 0x23d6d0878b4da273fac1d186 0x881b01f723a11e98fb1d693582241c6 0xc1e3f59f56559b9bec3fa1b6e6da5de7c98a26286 0x60f1facfab739cab3737d2ef6ade98bcc7e9e4e27286 0x2b91facfab17cd50361fe40b48bdab73e4c26286 0xa967dda29e2bb93aea75a59ee3ba2ce7a18a33286 0x93b3efd0cb28561f5afd167de431206 0x3da8a1a11e7c99fb6eddb14e02e11f5dfa0df8646332c6 0x7a5a11e297a65eb2fa62e8a1bb76d2ba57709faa1692d8237346 0xbcef683624270c6 0x10852ed6f315ad23b792d56b420cffb0a2e2e1928a 0x3e5a486697aa367a79ebe2877c2e0d18a)) (_B 304 (_W 288 0x3e5a486593aa367a79ebe2877c2e0d18a 0x62922849a1d684d9936d059ebeaffc45c49a0461624a 0x9eb67bda29eee1a626b2a9d69e19e867f18a338a3e142ca 0xf4f42ac727858d0bf602d3c7e91f210e2e2e1628a 0x3d3d0ab1c9d3c7e92d49bafdd0bf602cf430e2e2e162ca 0x3d3d0ab1c9d3c7e94d49be93d0bf602cf430e2e2e162ca 0x3d3d0ab1c9d3c7bd8d49be95d0bf602cf430e2e2e162ca 0x3d3d0ab1c9d3c7e97d49be96d0bf602cf430e2e2e162ca 0x491a3febf3915e6198221146 0x18607448c91f52bcdff3d1d0432a3c21246 0x248d1ff410c8af30cc21146 0x1155b9c607443c91f3d1d4af4a2d41f4dcc21286 0x90b570cfe3459c8af30cc21186 0x65b9cf7b570ccbb4c0d6ff2cbe04ba76e9d78fe5e202c6 0x4b1ac16533c8a6599a73e8ef821d1c6 0xf8eabbac176c5a0a6b43a046985a73e8efb7c6def821d306) (_W 304 0xa7ccc4b88bd4f779bdcdf6f6d2ff917c1d246 0xc4a55173efcf7317eda5b597d063ba3e34246 0x430d3d167db173cdfa1464d7bb41cc26246 0x22aa2b9ac699d8d4f1179ebe2877c2e0d1ca 0xf0537f446e51ee6e8dcda1812231ca 0x6526afafee02b0b6db3a0c61bdc362f1ca 0x7b39abe02a8d69edb0b6db3a0c61bdc362f20a 0x1637bb8eaff767cf3b768c34186 0x3f6c23046 0x463c18046 0x88cc14046 0x3d6c2e046 0x4fac23046 0x125e7dfb78684b8fa64cc0367bf9a28206 0x265880d433442cfbf2c2d28b3d6d0bb481c24286 0x22d52fcadf50ad68b419cfdf9bbd77755bc24286))) (_B 352 (_B 336 (_W 320 0x12c6abbac16843a6069cfa3be6fd821d206 0x2ffbcd64ad9896bb3821d146 0x2ffbcd64ad9ac699d8d4ebb3821d1c6 0x2f8d20ff64ed22dc09146 0xf673d3d40b545da0717ed2e7597d1a3445d53f496c37306 0x17bcf4b150d0432efd1a3445d53f496c37246 0x861a14eb258b3ea4f9e6fd0acae8a99235246 0x1b8d593426dca346bd7537855e38e0d4f73cdc082c6 0x430e7d426ddf77e0d1af986de1335c08246 0x2b8c054b9cf730dee2e1714a 0x2186853af86b25aeb6a4f9e6e909a2a6cfda36648d4162ca 0xfdb3eac25086 0x26423046 0x1c2c22046 0x17fd5c34f6d7eb925c5735c211c6 0xc128740fd5c344acf7f469d37371421246) (_W 336 0xaab3f8dc55f7d22f4dcc21186 0xaab44acf7f469d37371421186 0x4c4fbf3f0d42b5a2d0673f7d80355bc24246 0x198d20f709dc1b586ced22dc091c6 0x23ebd20f709dc1b3b64db22dc09206 0xf8f2cedcd7688d82749531bdd409206 0x22cedb37634d48f4ffcf87dd409206 0xe6d949ee34f448e5df1e2c151c6 0x480d92f3e8c230c6 0x4e3d03f3e1c120c6 0x760d0a7877c2e0c6 0x3d9d0033d1dd3381bd0bf7a1dbef40bcf730601228a 0x6c1d97f7b1cf3b7b0c31146 0x1ec7938caf77b0c31106 0xf5b3f2d0e3417d03773bc99a65cf475a0c1a286 0x26550cd10b3efcaff200e9abaea5e2a1c6)) (_B 368 (_W 352 0x77aaf39f767efa31e7f1c86e7afbcb754461f246 0x77b589f767f1c86e7afaefea2f821e206 0x60943a07eae1a2567bfa21e7a3a6e703bde7e761c286 0x90b570d33f476cf47b7ae23f4dcc1a206 0x1b8c823932d4b7907dea34d1d37b3cdc08246 0x23d6cfef566c70b7bec6f35e4c1d206 0x8fef566c70b7bed4e35e4d6233fec1d246 0x6e38b9d013abad4b7907dea34d1d37b3cdc08286 0x8798b472c3953409b6ae62f82261c6 0x8798b472c5d68e54b6ae62f82261c6 0x8798b46f9b9528f9b6ae62f82261c6 0x41ae7b3d7516f73ad12b43dd58f43fc30246 0x6a07e85fa37f505a696f35bbbeabf8a13246 0x44cd3ab85635777ae85b484d39f55cc2c246 0x1948a86bfb9f7e9f7b1360282371c6 0xaf1e14740cc3c0c61b4520) (_W 368 0x6f3c2a046 0x603c18046 0x483c1f046 0x901c4a046 0x421c33046 0x3cfc33046 0x421c29046 0x34e3f397b2567fd9e8f507ce57511820c246 0x48920f706e0a722dc09186 0x22ceda23689d31bdd409186 0x22cedb376ced48fdd409186 0x119b581e9e34dbc11106 0x2a7c70046 0x399483ced5e7e0bb41fc1c186 0x9d6f25fd3b7758cf8741fc1c1c6 0x2483d3b75e7dd633e1e0bb41fc1c206)))) (_B 448 (_B 416 (_B 400 (_W 384 0xe65d6f25fced41fc1c146 0x3d2d3ab85527ba16d2134e7c151c6 0xa4b9d61b550d753484d7df48fc10206 0x3056dd7c31c3d9fbc9416186 0x1fbc25046 0x1fbc21046 0x220f55cc1c086 0x34fb411c11086 0x35133dec14086 0x3f6c25046 0x483c22046 0x3cfc22046 0x3d9c22046 0x3e3c22046 0x709d5c046 0x421c22046) (_W 400 0x7bdc40046 0xbb5c4a046 0x3d6c29046 0x686c29046 0x3d9c28046 0x3e3c28046 0x4fac28046 0x3cfc28046 0x43bc3d046 0x421c28046 0x448c36046 0x4cac36046 0x2483dc277afced41fc1c186 0x3ded14f429d0f3416db4b0f4151c6 0x175453d0a743cdb4b0f415186 0x43cd0d75ccc9d37ced2ab6d3c151c6)) (_B 432 (_W 416 0x10f3435d733567e7ff7ced2ab6d3c15206 0xc07d75e847b0ae5dba42693582241c6 0xadbb0be859cc0ec14c3595c531c6 0xadbd11e859f4dec14c3595c531c6 0xadbb4ce859e046c14c3595c531c6 0x85ce8b758ccb375f1d0373eac301c6 0x983d0cb3edc70345dd7c73eac301c6 0x983d6333edc70345dd7c73eac301c6 0x983d0cb440cfb71c0d1773eac301c6 0x78fd9ef40dc220c6 0x5a2d51390cc2a0c6 0x798de673e8c210c6 0xb5ad43740dc1f0c6 0x4e3d03f3e1c150c6 0x934ea7782cc310c6 0x5aadc2f830c300c6) (_W 432 0x75fcf5b3cec2b0c6 0x588d82f3e1c460c6 0x18d348428086 0x285b9c449086 0x39df9c408086 0x5caf0b3980c530c6 0x566dd7f3d6cf3b3fbd2fb5e4c3e1c6 0x416db4b404d2535ccdb4f590c271c6 0x20b62dbcf9f583b106 0x20b65ffecf7583b106 0xf3f8c4dc5687588d146 0xf3f960dc4aff588d146 0xf3fa03dc5e6f588d146 0x1e7e2dbcf9f588d106 0x1e7e5ffcb37588d106 0x1e7e2dbd67f5894106))) (_B 480 (_B 464 (_W 448 0x1e7e5ffcb375894106 0x14df4cdd49f9c5c7b7a5c45186 0x214eadbf4d6c14c3595c53186 0x10cb3edc70345dd7c73eac30186 0xf4b564d09b85ade177dc18186 0x1ecb7b1d6af82fcf3b7b0c31186 0x3d6e0df1c2d827689c1d146 0x1a686ddaf521c4a106 0x429d49fe86e715dec45146 0x4dbc1c046 0x463c20046 0x3d2c20046 0x3d9c20046 0x3e3c20046 0x3d6c32046 0x421c31046) (_W 464 0x3d6c31046 0x659c3f046 0x686c3f046 0x1383436c21086 0x187c21046 0x143740dc21086 0x34d390ec17086 0x1eb73f4c30086 0x1ecba9dc42086 0x109b79ec32086 0xb76ede353dd1c348bc19146 0x6c1d6af7b3cf3b7b0c31146 0x28c682dcaf7583b106 0xf4b46adb1722c2c106 0x142f73dcf5b44dc23106 0x120f4edd4773fec2f106)) (_B 496 (_W 480 0xda2f687624270c6 0xbd0f68f624270c6 0x1eee3433f7c2f0c6 0x1eee3433f7c440c6 0x10d35c3d85352bc44106 0x135faefd103c24c33106 0x5fcc25046 0x6efc25046 0x802c23046 0x759c2f046 0x79ec2e046 0x4e9c3f046 0x444c22046 0xd54c37046 0x3d6c2b046 0x421c2b046) (_W 496 0x6c9c42046 0x4fac25046 0x686c41046 0x6f3d5b046 0xabec49046 0x809c24046 0x88ec24046 0x3f6c14046 0x429c31046 0x3dbc4a046 0xcc2d557cc1c1e0c6 0x8fedfff3d1c2c0c6 0x4ddd4fb5f8c250c6 0x4e0dabb436c200c6 0x78dd2933f4c210c6 0xb52d557cdac200c6)))))) (_B 544 (_B 528 (_W 512 0x652d5ef439c190c6 0x33b72a5c08086 0xd07cf4b408c080c6 0x7a9f4df3e1c360c6 0x7aed5133cfc3c0c6 0x5aadb0350ec300c6 0x5aadb03830c300c6 0x5aadc2f50ec300c6 0x13b748426086 0x4edd6b33fec5c0c6 0x75fe2773cec460c6 0x511df0b7c1c340c6 0x566f5973d6c210c6 0x762df0b890c340c6 0x9c793bc33086 0x93fcf3f404c090c6) (_W 528 0xac4f63b917c210c6 0x453d0a74c4c880c6 0x2bbb9c415086 0x592d103669c660c6 0x5cad103669c490c6 0x5d3d103669c670c6 0x26427046 0x189390ec1c086 0x19ff4dbc16086 0x247b4c2c15086 0x247b4c2c14086 0x2dff4dfc16086 0x3437423c14086 0x1b0b6c0c42086 0x18ac26046 0x2dec26046)) (_B 548 (_Q 544 0x267c57046 0x358b3dec15086 0x1d93b9dc12086 0x35fb5e2c0c086) (_Y 548 0x176b3dbd5a086 0x244b3dec12086 0x1513501c2c086))))
private def _eA : RArray Expr := (_B 4 (_Q 0 (_s (_m 3 _v12) (_m 1 _v13)) (_s (_m 3 _v7) (_m 1 _v13)) (_s (_m 3 _v15) (_m 1 _v13)) (_s (_m 6 _v18) (_m 1 _v13))) (_L (_s (_m 3 _v4) (_m 2 _v13))))
private abbrev _uP := ugQPeel _gR _gT 973 _zL
private abbrev _goP := goPeel _gR _gT 973 _eA
private abbrev _em0:=(_m (-1) _v7)
private abbrev _em1:=(_m (-1) _v5)
private abbrev _em2:=(_m (-1) _v4)
private abbrev _em3:=(_m (-1) _v3)
private abbrev _em4:=(_m (-1) _v10)
private abbrev _em5:=(_m (-1) _v15)
private abbrev _em6:=(_m (-1) _v8)
private abbrev _em7:=(_m (-1) _v13)
private abbrev _em8:=(_m (-1) _v6)
private abbrev _em9:=(_m (-1) _v18)
private abbrev _em10:=(_m (-1) _v9)
private abbrev _em11:=(_m (-1) _v17)
private abbrev _em12:=(_m (-1) _v16)
private abbrev _em13:=(_m 2 _v6)
private abbrev _em14:=(_m (-1) _v11)
private abbrev _em15:=(_m 2 _v7)
private abbrev _em16:=(_m (-1) _v12)
private abbrev _em17:=(_m (-1) _v0)
private abbrev _em18:=(_m (-1) _v22)
private abbrev _em19:=(_m (-1) _v14)
private abbrev _em20:=(_m 4 _v15)
private abbrev _em21:=(_m (-1) _v23)
private abbrev _em22:=(_m (-1) _v2)
private abbrev _em23:=(_m 2 _v13)
private abbrev _em24:=(_m 2 _v11)
private abbrev _em25:=(_m 2 _v16)
private abbrev _em26:=(_m (-2) _v7)
private abbrev _em27:=(_m 2 _v5)
private abbrev _em28:=(_m 2 _v14)
private abbrev _em29:=(_m (-1) _v19)
private abbrev _em30:=(_m (-1) _v21)
private abbrev _em31:=(_m (-1) _v20)
private abbrev _em32:=(_m 2 _v12)
private abbrev _em33:=(_m 4 _v16)
private abbrev _em34:=(_m 2 _v15)
private abbrev _em35:=(_m (-4) _v15)
private abbrev _em36:=(_m 2 _v22)
private abbrev _em37:=(_m 2 _v23)
private abbrev _em38:=(_m (-1) _v24)
private abbrev _em39:=(_m 2 _v9)
private abbrev _em40:=(_m (-2) _v15)
private abbrev _em41:=(_m 4 _v14)
private abbrev _em42:=(_m 4 _v18)
private abbrev _em43:=(_m 127 _v0)
private abbrev _em44:=(_m 2 _v3)
private abbrev _em45:=(_m 2 _v24)
private abbrev _em46:=(_m (-4) _v5)
private abbrev _em47:=(_m 2 _v19)
private abbrev _em48:=(_m (-2) _v13)
private abbrev _em49:=(_m 2 _v10)
private abbrev _em50:=(_m 2 _v28)
private abbrev _em51:=(_m (-2) _v14)
private abbrev _em52:=(_m 4 _v17)
private abbrev _em53:=(_m (-2) _v11)
private abbrev _em54:=(_m 1 _v10)
private abbrev _em55:=(_m 10009 _v0)
private abbrev _em56:=(_m (-1) _v1)
private abbrev _em57:=(_m (-2) _v24)
private abbrev _em58:=(_m (-1) _v29)
private abbrev _em59:=(_m (-4) _v17)
private abbrev _em61:=(_m 1 _v11)
private abbrev _em62:=(_m 2 _v4)
private abbrev _em63:=(_m (-2) _v10)
private abbrev _em64:=(_m (-2) _v16)
private abbrev _em65:=(_m 2 _v17)
private abbrev _em66:=(_m 16 _v15)
private abbrev _em67:=(_m (-92) _v3)
private abbrev _em68:=(_m 53 _v6)
private abbrev _em69:=(_m 61 _v3)
private abbrev _em70:=(_m 7 _v18)
private abbrev _em71:=(_m 4 _v2)
private abbrev _em72:=(_m 2 _v21)
private abbrev _em73:=(_m (-2) _v5)
private abbrev _em74:=(_m (-1) _v26)
private abbrev _em75:=(_m 2 _v27)
private abbrev _em76:=(_m (-2) _v28)
private abbrev _em77:=(_m 2 _v29)
private abbrev _em78:=(_m (-1) _v28)
private abbrev _em79:=(_m (-4) _v11)
private abbrev _em80:=(_m (-2) _v25)
private abbrev _em82:=(_m 4 _v19)
private abbrev _em83:=(_m (-4) _v16)
private abbrev _em84:=(_m (-2) _v23)
private abbrev _em85:=(_m (-1) _v25)
private abbrev _em87:=(_m (-2) _v29)
private abbrev _em88:=(_m 16 _v14)
private abbrev _em89:=(_m (-4) _v14)
private abbrev _em90:=(_m 2 _v25)
private abbrev _em94:=(_m (-2) _v21)
private abbrev _em97:=(_m (-4) _v13)
private abbrev _em98:=(_m 16 _v10)
private abbrev _em100:=(_m (-4) _v12)
private abbrev _em123:=(_m (-1179) _v0)
private abbrev _em130:=(_m (-1180) _v0)
private abbrev _em144:=(_m (-1896) _v0)
private abbrev _em200:=(_m (-1408) _v1)
private abbrev _em201:=(_m (-8131) _v2)
private abbrev _em202:=(_m (-1142) _v3)
private abbrev _em227:=(_m (-153185516) _v1)
private abbrev _em230:=(_m (-163895825) _v5)
private abbrev _em231:=(_m (-221549490) _v7)
private abbrev _em238:=(_m (-2199133944) _v2)
private abbrev _em239:=(_m (-843997431) _v6)
private abbrev _uf0:=(_up (_a (_a (_a (_a (_m 3 _v0) _em56) (_m (-4) _v2)) _em44) _em8))
private abbrev _uf1:=(_up _v0)
private abbrev _uf2:=(_up (_a (_a _em17 _em22) (_n 1)))
private abbrev _uf3:=(_up _v8)
private abbrev _uf4:=(_up _v1)
private abbrev _uf5:=(_up (_a _em1 (_n 1)))
private abbrev _uf6:=(_up _v2)
private abbrev _uf7:=(_up _v5)
private abbrev _uf8:=(_up (_a _em22 _v5))
private abbrev _uf9:=(_up (_a _v0 _em56))
private abbrev _uf10:=(_ud (_up _em1) (_up (_a _v5 (_n (-1)))))
private abbrev _uf11:=(_up (_a _v11 (_n 1)))
private abbrev _uf12:=(_up _em10)
private abbrev _uf13:=(_up _v4)
private abbrev _uf14:=(_up _v9)
private abbrev _uf15:=(_ud (_up _em17) (_up (_a _v0 (_n (-1)))))
private abbrev _uf16:=(_up (_a (_a (_a (_a _v3 _em2) _v6) _v9) _em4))
private abbrev _uf17:=(_ud (_up _em22) (_up (_a _v4 (_n (-2)))))
private abbrev _uf18:=(_ul _em17 (_n 0))
private abbrev _uf19:=(_ul _em56 (_n 0))
private abbrev _uf20:=(_ul _em22 (_n 0))
private abbrev _uf21:=(_ul (_a (_a (_a (_a _v1 (_m (-3) _v0)) (_m (-2) _v3)) _em71) _v6) (_n 0))
private abbrev _uf22:=(_ul _em6 (_n 0))
private abbrev _uf23:=(_ul (_a (_a (_a (_a _v3 _em2) (_m (-4) _v10)) _v6) _v9) (_n 0))
private abbrev _uf24:=(_ul _em11 (_n 0))
private abbrev _uf25:=(_ul _em9 (_n 0))
private abbrev _uf26:=(_ul _em29 (_n 0))
private abbrev _uf27:=(_up (_a _v0 _v3))
private abbrev _uf28:=(_up (_a _v7 (_n (-8))))
private abbrev _uf29:=(_up (_a (_a (_a (_a _em3 _v4) _em8) _em10) _v10))
private abbrev _uf30:=(_ul (_a (_a (_n (-1)) _v0) _v2) (_n 0))
private abbrev _uf31:=(_ud (_up (_a (_a (_a _v3 _em13) _em26) _em6)) (_up (_a (_a _em44 _em2) _em13)))
private abbrev _uf32:=(_up (_a _v7 (_n (-16))))
private abbrev _uf33:=(_ul (_a (_n (-1)) _v5) (_n 0))
private abbrev _uf34:=(_ud (_up _em22) (_up (_a _v8 (_n (-1)))))
private abbrev _uf35:=(_ul (_a _v1 _em17) (_n 0))
private abbrev _uf36:=(_ul (_a (_a _em72 _v5) _em2) (_n 0))
private abbrev _uf37:=(_ul (_a (_a _em94 _em1) _v4) (_n 0))
private abbrev _uf38:=(_ul (_a (_a (_a (_a _em3 _v4) (_m 4 _v10)) _em8) _em10) (_n 0))
private abbrev _uf39:=(_ul (_a (_n (-1)) _em16) (_n 0))
private abbrev _uf40:=(_ul (_a (_a _em16 _em37) _em4) (_n 0))
private abbrev _uf41:=(_ul (_a (_a (_n (-1)) _em84) _v10) (_n 0))
private abbrev _uf42:=(_ul (_a (_a (_n (-1)) _v8) _em57) (_n 0))
private abbrev _uf43:=(_ud (_ul (_a (_n 1) _v24) (_n 0)) (_ul _em38 (_n 0)))
private abbrev _uf44:=(_ul _em10 (_n 0))
private abbrev _uf45:=(_ud (_ul _v23 (_n 0)) (_ul (_a (_n 1) _em21) (_n 0)))
private abbrev _uf46:=(_ul (_a _em19 _em17) (_n 0))
private abbrev _uf47:=(_up _v7)
private abbrev _uf48:=(_up _em0)
private abbrev _uf49:=(_up (_a (_a _v0 _v4) _em8))
private abbrev _uf50:=(_up (_a _v4 _em0))
private abbrev _uf51:=(_up _v13)
private abbrev _uf52:=(_up (_a (_a (_a _v4 _v6) _em26) _em6))
private abbrev _uf53:=(_up (_a (_a (_a _v0 (_m (-4) _v2)) _em62) _em8))
private abbrev _uf54:=(_ud (_up _em22) (_up (_a _v2 (_n (-1)))))
private abbrev _uf55:=(_ud (_up _em3) (_up (_a _v3 (_n (-1)))))
private abbrev _uf56:=(_up (_a (_a _em3 _v4) _em8))
private abbrev _uf57:=(_up (_a (_a (_a (_a (_a (_m 5 _v0) (_m 4 _v4)) _em73) (_m (-5) _v6)) (_m 4 _v7)) (_n 2)))
private abbrev _uf58:=(_up (_a (_a _v3 _em2) _v6))
private abbrev _uf59:=(_ul _em2 (_n 0))
private abbrev _uf60:=(_ud (_ub (_ul (_a _em37 _em4) (_n 0)) (_ul (_a _em84 _v10) (_n 0))) (_ub (_ul (_a (_a (_n 1) _em37) _em4) (_n 0)) (_ul (_a (_a (_n (-1)) _em84) _v10) (_n 0))))
private abbrev _uf61:=(_ul _em1 (_n 0))
private abbrev _uf62:=(_ud (_ub (_ul (_a _em6 _em45) (_n 0)) (_ul (_a _v8 _em57) (_n 0))) (_ub (_ul (_a (_a (_n 1) _em6) _em45) (_n 0)) (_ul (_a (_a (_n (-1)) _v8) _em57) (_n 0))))
private abbrev _uf63:=(_ul (_a (_a (_a _em19 _em6) _em23) _v15) (_n 0))
private abbrev _uf64:=(_ul (_a (_a (_a _v14 _v8) _em48) _em5) (_n 0))
private abbrev _uf65:=(_ul _em5 (_n 0))
private abbrev _uf66:=(_ul (_a (_n (-1)) _v15) (_n 0))
private abbrev _uf67:=(_up (_a _v9 (_n 1)))
private abbrev _uf68:=(_ud (_up _em22) (_up _em8))
private abbrev _uf69:=(_ud (_up _em2) (_ud (_up (_a _v4 (_n (-2)))) (_ud (_up _em8) (_up (_a _v6 (_n (-2)))))))
private abbrev _uf70:=(_ud (_up (_a _em14 (_n (-1)))) (_up _v11))
private abbrev _uf71:=(_ud (_up _em16) (_up (_a _v12 (_n (-1)))))
private abbrev _uf72:=(_up (_a (_a (_a (_a _v3 _em2) _v6) _v9) _em63))
private abbrev _uf73:=(_up (_a (_a (_a (_a _em3 _v4) _em8) _em10) _em49))
private abbrev _uf74:=(_ud (_up (_a (_a _v4 _v6) _em26)) (_up (_a (_a _v0 _v4) _em26)))
private abbrev _uf75:=(_ud (_up _em22) (_up (_a _em6 (_n 1))))
private abbrev _uf76:=(_ud (_ul _v2 (_n 0)) (_ul (_a (_n 1) _em22) (_n 0)))
private abbrev _uf77:=(_ud (_ul _v0 (_n 0)) (_ul (_a (_n 1) _em17) (_n 0)))
private abbrev _uf78:=(_ul (_a (_m (-8) _v22) _v7) (_n 0))
private abbrev _uf79:=(_ul (_a (_n 8) _em0) (_n 0))
private abbrev _uf80:=(_ul _v9 (_n 0))
private abbrev _uf81:=(_ul (_a _em1 _v2) (_n 0))
private abbrev _uf82:=(_ud (_ul (_a (_n (-7)) _v7) (_n 0)) (_ud (_ul (_a (_n 9) _em0) (_n 0)) (_ud (_ul (_a (_n (-7)) _v4) (_n 0)) (_ul (_a (_a (_a (_n (-4)) _em17) _em2) _v6) (_n 0)))))
private abbrev _uf83:=(_ud (_ul (_a (_n (-3)) _v21) (_n 0)) (_ul (_a (_n 4) _em30) (_n 0)))
private abbrev _uf84:=(_ud (_ul (_a (_n (-2)) _v10) (_n 0)) (_ul (_a (_n 3) _em4) (_n 0)))
private abbrev _uf85:=(_ud (_ul _v25 (_n 0)) (_ul (_a (_n 1) _em85) (_n 0)))
private abbrev _uf86:=(_ud (_ul _v7 (_n 0)) (_ud (_ul _v5 (_n 0)) (_ud (_ul (_a (_n 2) _em1) (_n 0)) (_ud (_ul _v8 (_n 0)) (_ud (_ul (_a (_n 1) _v0) (_n 0)) (_ud (_ul (_a (_n 1) _em17) (_n 0)) (_ud (_ul (_a (_n 1) _v2) (_n 0)) (_ud (_ul (_a (_n 1) _em22) (_n 0)) (_ul (_a (_n 1) _em11) (_n 0))))))))))
private abbrev _uf87:=(_ul (_a (_n 1) _em0) (_n 0))
private abbrev _uf88:=(_ul _em31 (_n 0))
private abbrev _uf89:=(_ud (_up _em12) (_up (_a _v16 (_n (-1)))))
private abbrev _uf90:=(_ud (_ul (_a (_n 1) _v26) (_n 0)) (_ul _em74 (_n 0)))
private abbrev _uf91:=(_ud (_ub (_ul _v1 (_n 0)) (_ul _em56 (_n 0))) (_ub (_ul (_a (_n (-1)) _v1) (_n 0)) (_ul (_a (_n 1) _em56) (_n 0))))
private abbrev _uf92:=(_ud (_ub (_ul _v0 (_n 0)) (_ul _em17 (_n 0))) (_ub (_ul (_a (_n (-1)) _v0) (_n 0)) (_ul (_a (_n 1) _em17) (_n 0))))
private abbrev _uf93:=(_ul (_a (_a _em75 _v5) _em7) (_n 0))
private abbrev _uf94:=(_ul (_a (_a (_m (-2) _v27) _em1) _v13) (_n 0))
private abbrev _uf95:=(_ul (_a (_a (_n (-1)) (_m (-2) _v27)) _v13) (_n 0))
private abbrev _uf96:=(_ud (_ub (_ul (_a _em75 _em7) (_n 0)) (_ul (_a (_m (-2) _v27) _v13) (_n 0))) (_ub (_ul (_a (_a (_n 1) _em75) _em7) (_n 0)) (_ul (_a (_a (_n (-1)) (_m (-2) _v27)) _v13) (_n 0))))
private abbrev _uf97:=(_up (_a (_a _em2 _v5) _em32))
private abbrev _uf98:=(_up (_a (_a _v4 _em1) (_m (-2) _v12)))
private abbrev _uf99:=(_ud (_up (_a (_a (_m 2 _v0) _v4) (_m (-2) _v6))) (_up (_a (_a (_a (_a _v0 _v4) _em1) _em8) _v7)))
private abbrev _uf100:=(_up (_a (_a _em0 (_m 16 _v13)) (_n 8)))
private abbrev _uf101:=(_ud (_up (_a _em12 (_n 1))) (_up (_a _v16 (_n (-2)))))
private abbrev _uf102:=(_up (_a (_a (_a _em2 _em8) _em15) _v8))
private abbrev _uf103:=(_ud (_up (_a _em12 (_n (-1)))) (_up _v16))
private abbrev _uf105:=(_ud (_up (_a (_a (_a _v3 _em2) _v6) _v11)) (_up (_a (_a (_a _em3 _v4) _em8) _v11)))
private abbrev _uf106:=(_ul (_a _em7 _em17) (_n 0))
private abbrev _uf107:=(_ul (_a _v13 _em2) (_n 0))
private abbrev _uf108:=(_ul (_a _em75 _em7) (_n 0))
private abbrev _uf109:=(_ul (_a _em6 _em45) (_n 0))
private abbrev _uf110:=(_ud (_ul (_a _em7 _v4) (_n 0)) (_ud (_ul _v7 (_n 0)) (_ud (_ul (_a (_n 1) _em1) (_n 0)) (_ud (_ul (_a (_n 1) _v5) (_n 0)) (_ud (_ul (_a _em15 _em2) (_n 0)) (_ul _v15 (_n 0)))))))
private abbrev _uf111:=(_ul (_a (_a _em50 _v13) _em2) (_n 0))
private abbrev _uf112:=(_ul (_a (_a (_a (_n (-1)) _em76) _em7) _v4) (_n 0))
private abbrev _uf113:=(_ul (_a (_a (_n (-1)) _v28) _em87) (_n 0))
private abbrev _uf114:=(_ud (_ul (_a (_a (_a (_a (_a (_a _v14 _em6) _em12) _em77) _v13) _em0) _v6) (_n 0)) (_ul (_a (_a (_a _em6 _em12) _em1) _em62) (_n 0)))
private abbrev _uf115:=(_ud (_ul (_a (_n 1) _v27) (_n 0)) (_ul (_m (-1) _v27) (_n 0)))
private abbrev _uf116:=(_ud (_ub (_ul _v15 (_n 0)) (_ul _em5 (_n 0))) (_ub (_ul (_a (_n (-1)) _v15) (_n 0)) (_ul (_a (_n 1) _em5) (_n 0))))
private abbrev _uf117:=(_ul (_a _em78 _em77) (_n 0))
private abbrev _uf119:=(_ud (_up (_a _em16 (_n (-1)))) (_up _v12))
private abbrev _uf120:=(_ud (_up (_a _em19 (_n (-1)))) (_up _v14))
private abbrev _uf121:=(_up (_a (_a (_a _v0 _v4) _em0) _em49))
private abbrev _uf122:=(_ud (_up (_a (_a (_a (_a _v4 _v6) _em26) _em6) _em39)) (_up (_a (_a (_a _v0 _v4) _em26) (_m 4 _v9))))
private abbrev _uf123:=(_up (_a (_a _v10 _v11) _em64))
private abbrev _uf124:=(_up (_a (_a _em4 _em25) (_n 1)))
private abbrev _uf125:=(_ud (_up (_a _em7 (_n 2))) (_up (_a _v13 (_n (-3)))))
private abbrev _uf126:=(_ud (_up _em11) (_up (_a _v17 (_n (-1)))))
private abbrev _uf127:=(_ud (_up (_a _em19 (_n 1))) (_up (_a _v14 (_n (-2)))))
private abbrev _uf128:=(_ud (_up (_a _em9 (_n (-1)))) (_up _v18))
private abbrev _uf129:=(_ud (_up (_a _em3 (_n 1))) (_up (_a _v3 (_n (-2)))))
private abbrev _uf130:=(_up (_a _v12 (_n 1)))
private abbrev _uf131:=(_ud (_up _em0) (_up (_a _v7 _em19)))
private abbrev _uf132:=(_up (_a _v4 _em1))
private abbrev _uf133:=(_ul (_a _em37 _em4) (_n 0))
private abbrev _uf134:=(_ud (_ub (_ul _v2 (_n 0)) (_ul _em22 (_n 0))) (_ub (_ul (_a (_n (-1)) _v2) (_n 0)) (_ul (_a (_n 1) _em22) (_n 0))))
private abbrev _uf135:=(_ud (_ul _v27 (_n 0)) (_ul (_a (_n 1) (_m (-1) _v27)) (_n 0)))
private abbrev _uf136:=(_ud (_up (_a (_a (_a _v3 _em2) _v6) _em39)) (_up (_a (_a (_a _em3 _v4) _em8) _em39)))
private abbrev _uf137:=(_ud (_up (_a _em7 (_n (-1)))) (_up _v13))
private abbrev _uf138:=(_ud (_up (_a _em5 (_n (-1)))) (_up _v15))
private abbrev _uf139:=(_up (_a (_a _em2 _v5) _em23))
private abbrev _uf140:=(_up (_a (_a _v4 _em1) _em48))
private abbrev _uf141:=(_up (_a (_a _em0 _em88) (_n 8)))
private abbrev _uf142:=(_up (_a (_a _em0 (_m 8 _v12)) (_n 24)))
private abbrev _uf143:=(_ud (_up _em19) (_up (_a _v14 (_n (-1)))))
private abbrev _uf144:=(_ud (_up (_a _em3 (_n 4))) (_up (_a _v3 (_n (-5)))))
private abbrev _uf145:=(_up (_a (_a _em0 (_m 16 _v12)) (_n 8)))
private abbrev _uf146:=(_ud (_up (_a _em3 (_n 5))) (_up (_a _v3 (_n (-6)))))
private abbrev _uf148:=(_up (_a (_a _em6 _em65) (_n 1)))
private abbrev _uf149:=(_ud (_up _em56) (_up (_a _v1 (_n (-1)))))
private abbrev _uf151:=(_ud (_up (_a _em11 (_n (-1)))) (_up _v17))
private abbrev _uf152:=(_ud (_up (_a _em0 _v14)) (_up (_a _v7 _em51)))
private abbrev _uf153:=(_up (_a (_a _em0 _v13) _v14))
private abbrev _uf154:=(_ud (_up (_a _em29 (_n 1))) (_up (_a _v19 (_n (-2)))))
private abbrev _uf155:=(_ud (_up (_a (_a (_a _em1 _v9) _em4) (_n (-1)))) (_up (_a (_a (_a _v5 _em10) _v10) _v12)))
private abbrev _uf156:=(_ud (_up (_a (_a _v5 _em10) _v10)) (_up (_a (_a (_a (_a _em1 _v9) _em4) _v12) (_n 2))))
private abbrev _uf157:=(_up (_a (_a _em2 _v5) _em25))
private abbrev _uf158:=(_up (_a (_a _v4 _em1) _em64))
private abbrev _uf159:=(_up (_a (_a (_a _v0 _v4) _em0) _v12))
private abbrev _uf160:=(_ud (_up (_a (_a (_a (_a _v4 _v6) _em26) _em6) _v11)) (_up (_a (_a (_a _v0 _v4) _em26) _em24)))
private abbrev _uf161:=(_up (_a _em19 _em20))
private abbrev _uf162:=(_up (_a _v14 _em35))
private abbrev _uf163:=(_up (_a (_a _v12 _v14) (_n 1)))
private abbrev _uf164:=(_up (_a _v0 _v14))
private abbrev _uf165:=(_ul (_a _em17 _em3) (_n 0))
private abbrev _uf166:=(_ul (_a (_m 8 _v22) _em10) (_n 0))
private abbrev _uf167:=(_ul (_a (_m (-8) _v22) _v9) (_n 0))
private abbrev _uf168:=(_ul (_a (_a (_n (-15)) (_m (-16) _v26)) _v7) (_n 0))
private abbrev _uf169:=(_ul _em0 (_n 0))
private abbrev _uf170:=(_ul _v7 (_n 0))
private abbrev _uf171:=(_ul (_a (_a _em17 _em2) _v6) (_n 0))
private abbrev _uf172:=(_ul (_a (_a _em50 _v5) _em7) (_n 0))
private abbrev _uf173:=(_ul (_a (_a _em76 _em1) _v13) (_n 0))
private abbrev _uf174:=(_ud (_ul (_a (_n 1) _v21) (_n 0)) (_ul _em30 (_n 0)))
private abbrev _uf175:=(_ud (_ul _v3 (_n 0)) (_ul (_a (_n 1) _em3) (_n 0)))
private abbrev _uf176:=(_ud (_ul _v21 (_n 0)) (_ul (_a (_n 1) _em30) (_n 0)))
private abbrev _uf177:=(_ud (_ul (_a _v22 _em21) (_n 0)) (_ul (_a (_a (_n 1) _em18) _v23) (_n 0)))
private abbrev _uf178:=(_ud (_ub (_ul _v2 (_n 0)) (_ul _em22 (_n 0))) (_ul (_a (_n 2) _em2) (_n 0)))
private abbrev _uf179:=(_ul (_a (_a (_n (-1)) _em76) _v13) (_n 0))
private abbrev _uf180:=(_ud (_ub (_ul (_a _em50 _em7) (_n 0)) (_ul (_a _em76 _v13) (_n 0))) (_ub (_ul (_a (_a (_n 1) _em50) _em7) (_n 0)) (_ul (_a (_a (_n (-1)) _em76) _v13) (_n 0))))
private abbrev _uf181:=(_ul (_a (_m 4 _v25) _em4) (_n 0))
private abbrev _uf182:=(_ul (_a (_a (_n (-3)) (_m (-4) _v25)) _v10) (_n 0))
private abbrev _uf183:=(_ul (_a (_a (_n (-1)) _v22) (_m (-2) _v26)) (_n 0))
private abbrev _uf184:=(_ul (_a _v7 _em2) (_n 0))
private abbrev _uf185:=(_ul (_a (_a _em17 (_m (-2) _v4)) _v6) (_n 0))
private abbrev _uf186:=(_ud (_ul (_a (_n (-1)) _v10) (_n 0)) (_ul (_a (_n 2) _em4) (_n 0)))
private abbrev _uf187:=(_ud (_ul (_a (_n (-4)) _v21) (_n 0)) (_ul (_a (_n 5) _em30) (_n 0)))
private abbrev _uf188:=(_ud (_ul (_a (_n (-12)) _v6) (_n 0)) (_ul (_a (_n 13) _em8) (_n 0)))
private abbrev _uf189:=(_ud (_ul _v26 (_n 0)) (_ul (_a (_n 1) _em74) (_n 0)))
private abbrev _uf190:=(_ul (_a (_m 8 _v21) _em0) (_n 0))
private abbrev _uf191:=(_ul (_a (_m (-8) _v21) _v7) (_n 0))
private abbrev _uf192:=(_ul (_a (_a (_n (-1)) _v8) (_m (-2) _v22)) (_n 0))
private abbrev _uf193:=(_ul (_a (_a (_n (-1)) _em84) _v11) (_n 0))
private abbrev _uf194:=(_ul (_a (_a (_n (-1)) _v21) _em57) (_n 0))
private abbrev _uf195:=(_ul (_a (_n 1) _em30) (_n 0))
private abbrev _uf196:=(_ul _v10 (_n 0))
private abbrev _uf197:=(_ud (_ul (_a (_a (_a (_a _v8 _em15) _em79) _em2) _em8) (_n 0)) (_ul (_a (_a (_a _em15 _em17) (_m (-8) _v11)) _em2) (_n 0)))
private abbrev _uf198:=(_ul (_a _em16 _em37) (_n 0))
private abbrev _uf199:=(_ud (_ul (_a (_n 1) _v22) (_n 0)) (_ul _em18 (_n 0)))
private abbrev _uf200:=(_ul (_a (_m 8 _v22) _em0) (_n 0))
private abbrev _uf201:=(_ul (_a (_a (_n (-1)) _v22) _em80) (_n 0))
private abbrev _uf202:=(_ul (_a (_a (_a _v8 _em15) _em2) _em8) (_n 0))
private abbrev _uf203:=(_ul (_a (_a (_a _em6 _em26) _v4) _v6) (_n 0))
private abbrev _uf204:=(_ul (_a (_a (_a _em17 (_m (-2) _v4)) _em71) _v6) (_n 0))
private abbrev _uf205:=(_ul (_a (_a (_a (_a (_a (_n (-2)) _em27) (_m (-4) _v7)) (_m (-5) _v0)) (_m (-4) _v4)) (_m 5 _v6)) (_n 0))
private abbrev _uf206:=(_ud (_ul _v2 (_n 0)) (_ul (_a (_n 1) _em6) (_n 0)))
private abbrev _uf207:=(_ud (_ul _v2 (_n 0)) (_ul (_a (_n (-1)) _v8) (_n 0)))
private abbrev _uf208:=(_ud (_ul _v1 (_n 0)) (_ud (_ul (_a (_n 2) _em56) (_n 0)) (_ud (_ul (_a (_n (-5)) _v3) (_n 0)) (_ud (_ul (_a (_n 7) _em3) (_n 0)) (_ud (_ul (_a (_n (-6)) _v4) (_n 0)) (_ud (_ul (_a (_n 8) _em2) (_n 0)) (_ud (_ul (_a (_n (-12)) _v6) (_n 0)) (_ud (_ul (_a (_n 14) _em8) (_n 0)) (_ud (_ul (_a (_n (-7)) _v7) (_n 0)) (_ud (_ul (_a (_n 9) _em0) (_n 0)) (_ud (_ul (_a (_n (-3)) _v8) (_n 0)) (_ud (_ul (_a (_n 5) _em6) (_n 0)) (_ul (_a (_n 1) _em9) (_n 0))))))))))))))
private abbrev _uf209:=(_ud (_ul (_a (_n 1) _v0) (_n 0)) (_ud (_ul (_a (_n 1) _em17) (_n 0)) (_ud (_ul (_a (_n 1) _v2) (_n 0)) (_ud (_ul (_a (_n 1) _em22) (_n 0)) (_ud (_ul (_a (_n (-6)) _v3) (_n 0)) (_ud (_ul (_a (_n 8) _em3) (_n 0)) (_ud (_ul (_a (_n (-6)) _v4) (_n 0)) (_ud (_ul (_a (_n 8) _em2) (_n 0)) (_ud (_ul _v5 (_n 0)) (_ud (_ul (_a (_n 2) _em1) (_n 0)) (_ud (_ul (_a (_n (-11)) _v6) (_n 0)) (_ud (_ul (_a (_n 13) _em8) (_n 0)) (_ud (_ul (_a (_n (-7)) _v7) (_n 0)) (_ud (_ul (_a (_n 9) _em0) (_n 0)) (_ud (_ul (_a (_n (-2)) _v8) (_n 0)) (_ud (_ul (_a (_n 4) _em6) (_n 0)) (_ul (_a (_n 1) _em29) (_n 0))))))))))))))))))
private abbrev _uf210:=(_ud (_ul (_a (_n (-11)) _v6) (_n 0)) (_ul (_a (_n 12) _em8) (_n 0)))
private abbrev _uf211:=(_ud (_ul (_a (_n (-2)) _v8) (_n 0)) (_ul (_a (_n 3) _em6) (_n 0)))
private abbrev _uf212:=(_ud (_ul (_a (_n (-6)) _v4) (_n 0)) (_ul (_a (_n 7) _em2) (_n 0)))
private abbrev _uf213:=(_ud (_ul _v8 (_n 0)) (_ul (_a (_n 1) _em6) (_n 0)))
private abbrev _uf214:=(_ud (_ul (_a (_n (-5)) _v4) (_n 0)) (_ul (_a (_n 6) _em2) (_n 0)))
private abbrev _uf215:=(_ud (_ul _v1 (_n 0)) (_ul (_a (_n 1) _em56) (_n 0)))
private abbrev _uf216:=(_ud (_ul (_a (_n (-2)) _v21) (_n 0)) (_ul (_a (_n 3) _em30) (_n 0)))
private abbrev _uf217:=(_ud (_ul (_a (_n (-1)) _v24) (_n 0)) (_ul (_a (_n 2) _em38) (_n 0)))
private abbrev _uf218:=(_ud (_ul (_a (_n (-2)) _v22) (_n 0)) (_ul (_a (_n 3) _em18) (_n 0)))
private abbrev _uf219:=(_ud (_ul (_a (_n (-3)) _v23) (_n 0)) (_ul (_a (_n 4) _em21) (_n 0)))
private abbrev _uf220:=(_ud (_ul (_a (_n (-16)) _v4) (_n 0)) (_ul (_a (_n 17) _em2) (_n 0)))
private abbrev _uf221:=(_ud (_ul (_a (_n (-1)) _v25) (_n 0)) (_ul (_a (_n 2) _em85) (_n 0)))
private abbrev _uf222:=(_ud (_ul (_a (_n (-7)) _v21) (_n 0)) (_ul (_a (_n 8) _em30) (_n 0)))
private abbrev _uf223:=(_ud (_ul (_a (_n 1) _v28) (_n 0)) (_ul _em78 (_n 0)))
private abbrev _uf224:=(_ul (_a (_a (_a (_n (-1)) _v14) (_m (-2) _v30)) _em8) (_n 0))
private abbrev _uf225:=(_ul (_a (_a _em12 (_m 2 _v30)) _v6) (_n 0))
private abbrev _uf226:=(_ud (_ub (_ul (_a (_a _em50 _v13) _em2) (_n 0)) (_ul (_a (_a _em76 _em7) _v4) (_n 0))) (_ub (_ul (_a (_a (_a (_n 1) _em50) _v13) _em2) (_n 0)) (_ul (_a (_a (_a (_n (-1)) _em76) _em7) _v4) (_n 0))))
private abbrev _uf227:=(_ud (_ub (_ul (_a _em78 _em77) (_n 0)) (_ul (_a _v28 _em87) (_n 0))) (_ub (_ul (_a (_a (_n 1) _em78) _em77) (_n 0)) (_ul (_a (_a (_n (-1)) _v28) _em87) (_n 0))))
private abbrev _uf228:=(_ud (_up _em1) (_up (_a _em17 _em22)))
private abbrev _uf229:=(_ud (_up (_a (_a _v0 _v4) _em8)) (_up (_a (_a (_a _em2 _em8) _em15) _v8)))
private abbrev _uf230:=(_up (_a _v7 (_m (-16) _v14)))
private abbrev _uf231:=(_ud (_up _em5) (_up (_a _v15 (_n (-1)))))
private abbrev _uf232:=(_ud (_up (_a _em7 (_n 3))) (_up (_a _v13 (_n (-4)))))
private abbrev _uf233:=(_ud (_up (_a _em5 (_n 1))) (_up (_a _v15 (_n (-2)))))
private abbrev _uf234:=(_ud (_up (_a _em5 (_n 2))) (_up (_a _v15 (_n (-3)))))
private abbrev _uf235:=(_up (_a _v10 _em64))
private abbrev _uf236:=(_up (_a (_a _em4 _em52) (_n 3)))
private abbrev _uf237:=(_ud (_up (_a _em12 (_n 2))) (_up (_a _v16 (_n (-3)))))
private abbrev _uf238:=(_ud (_up (_a _em11 (_n 1))) (_up (_a _v17 (_n (-2)))))
private abbrev _uf239:=(_ud (_up (_a _em9 (_n (-2)))) (_up (_a _v18 (_n 1))))
private abbrev _uf240:=(_ud (_up (_a _em3 (_n 3))) (_up (_a _v3 (_n (-4)))))
private abbrev _uf241:=(_ud (_up (_a _em11 (_n 2))) (_up (_a _v17 (_n (-3)))))
private abbrev _uf242:=(_ud (_up _em7) (_up (_a _v13 (_n (-1)))))
private abbrev _uf243:=(_ud (_up (_a _em19 (_n 2))) (_up (_a _v14 (_n (-3)))))
private abbrev _uf244:=(_up (_a (_a _em2 _v5) _em28))
private abbrev _uf245:=(_up (_a (_a _v4 _em1) _em51))
private abbrev _uf246:=(_ud (_up (_a _em0 (_n 8))) (_up (_a _v7 (_n (-248)))))
private abbrev _uf247:=(_ud (_up (_a _em3 (_n (-1)))) (_up _v3))
private abbrev _uf248:=(_ud (_up (_a _em7 (_n 1))) (_up (_a _v13 (_n (-2)))))
private abbrev _uf249:=(_up (_a (_a _em6 (_m 2 _v18)) (_n 1)))
private abbrev _uf250:=(_ud (_up (_a _em14 (_n 1))) (_up (_a _v11 (_n (-2)))))
private abbrev _uf251:=(_up (_a (_a _v0 _em62) _em8))
private abbrev _uf252:=(_up (_a (_a _em6 _em25) (_n 1)))
private abbrev _uf253:=(_up (_a _v14 (_n (-32))))
private abbrev _uf254:=(_ud (_up (_a _em0 _v14)) (_ud (_up (_a _v7 (_m (-3) _v14))) (_up (_a _em0 _v13))))
private abbrev _uf255:=(_ud (_up _em21) (_up (_a _v23 (_n (-1)))))
private abbrev _uf256:=(_ud (_up (_a _em21 (_n 1))) (_up (_a _v23 (_n (-2)))))
private abbrev _uf257:=(_ud (_up (_a (_a (_a _em1 _v9) _em4) (_n (-1)))) (_ud (_up (_a (_a (_a _v5 _em10) _v10) (_n (-1)))) (_ud (_up (_a _v5 (_n (-1)))) (_up _v11))))
private abbrev _uf258:=(_up _em4)
private abbrev _uf259:=(_ud (_up (_a _em9 (_n 1))) (_up (_a _v18 (_n (-2)))))
private abbrev _uf260:=(_up (_a _v13 _em89))
private abbrev _uf261:=(_ud (_up _em0) (_up (_a _v7 _em7)))
private abbrev _uf262:=(_ud (_up (_a (_a (_a (_a _em1 _v7) _em4) _em16) _em51)) (_up (_a (_a (_a _v5 _em0) _v10) _v12)))
private abbrev _uf263:=(_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-177) _v0) (_m (-15) _v1)) (_m 214 _v2)) (_m (-57) _v3)) (_m (-93) _v4)) (_m 39 _v5)) (_m 34 _v6)) (_m 57 _v7)) (_m (-54) _v11)) (_m (-3) _v12)) _em97) (_n (-1))))
private abbrev _uf264:=(_up (_a _v15 (_n (-32))))
private abbrev _uf265:=(_up (_a (_a _em2 _v5) (_m 2 _v18)))
private abbrev _uf266:=(_up (_a (_a _v4 _em1) (_m (-2) _v18)))
private abbrev _uf268:=(_up (_a (_a _v4 _em19) _em40))
private abbrev _uf269:=(_up (_a (_a _em2 _v14) _em34))
private abbrev _uf270:=(_up (_a _em12 (_n 1)))
private abbrev _uf271:=(_up (_a (_a (_a _v8 _v13) _em51) _em12))
private abbrev _uf272:=(_ud (_up (_a (_a (_a _em0 _v10) _v11) _em11)) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a _v4 _v5) _v6) _em26) _em6) _em10) _v10) _v11) _em35) _v16)))
private abbrev _uf273:=(_up (_a _v12 (_n 3)))
private abbrev _uf274:=(_ud (_up (_a _em85 (_n (-1)))) (_up _v25))
private abbrev _uf275:=(_ud (_up (_a _em30 (_n 1))) (_up (_a _v21 (_n (-2)))))
private abbrev _uf276:=(_ud (_ul (_a (_a (_n (-2)) _v21) _v5) (_n 0)) (_ul (_a (_a (_n 3) _em30) _em1) (_n 0)))
private abbrev _uf277:=(_ud (_ul _v5 (_n 0)) (_ul (_a (_n 1) _em1) (_n 0)))
private abbrev _uf278:=(_ul (_a (_a _em90 _v5) _em7) (_n 0))
private abbrev _uf279:=(_ud (_ul (_a (_n 1) _v25) (_n 0)) (_ul _em85 (_n 0)))
private abbrev _uf280:=(_ul (_a _em6 _em36) (_n 0))
private abbrev _uf281:=(_ul (_a (_a (_n (-1)) _em80) _v13) (_n 0))
private abbrev _uf282:=(_ud (_ul (_a (_n (-5)) _v3) (_n 0)) (_ul (_a (_n 6) _em3) (_n 0)))
private abbrev _uf283:=(_ul (_a (_a (_a (_n (-1)) _v14) (_m (-2) _v31)) _em8) (_n 0))
private abbrev _uf284:=(_ul (_a (_a _em12 (_m 2 _v31)) _v6) (_n 0))
private abbrev _uf285:=(_ud (_ul (_a (_n (-1)) _v3) (_n 0)) (_ul (_a (_n 2) _em3) (_n 0)))
private abbrev _uf286:=(_ud (_ul (_a (_n 2) _v31) (_n 0)) (_ul (_a (_n (-1)) (_m (-1) _v31)) (_n 0)))
private abbrev _uf287:=(_ud (_ul _v24 (_n 0)) (_ul (_a (_n 1) _em38) (_n 0)))
private abbrev _uf288:=(_ul (_a _em50 _em7) (_n 0))
private abbrev _uf289:=(_ud (_ul (_a (_a (_n (-2)) _em85) _v10) (_n 0)) (_ul (_a (_a (_n 3) _v25) _em4) (_n 0)))
private abbrev _uf290:=(_ud (_ul (_a (_a (_a (_a (_n (-1)) (_m (-1) _v27)) _v29) _em1) _v13) (_n 0)) (_ul (_a (_a (_a (_a (_n 2) _v27) _em58) _v5) _em7) (_n 0)))
private abbrev _uf291:=(_ul (_a (_a (_a (_n (-1)) _v14) (_m (-2) _v26)) _em8) (_n 0))
private abbrev _uf292:=(_ul (_a (_a _em12 (_m 2 _v26)) _v6) (_n 0))
private abbrev _uf293:=(_ud (_ul (_a _em7 _v4) (_n 0)) (_ud (_ul _v7 (_n 0)) (_ud (_ul (_a (_n 2) _em1) (_n 0)) (_ud (_ul _v5 (_n 0)) (_ud (_ul (_a (_a (_a (_n (-1)) _em15) _v0) _em2) (_n 0)) (_ul (_a (_n 1) _em5) (_n 0)))))))
private abbrev _uf294:=(_ud (_ul (_a (_n (-1)) _v29) (_n 0)) (_ul (_a (_n 2) _em58) (_n 0)))
private abbrev _uf295:=(_ud (_ul _v29 (_n 0)) (_ul (_a (_n 1) _em58) (_n 0)))
private abbrev _uf296:=(_ud (_ul (_a (_n (-8)) _v21) (_n 0)) (_ul (_a (_n 9) _em30) (_n 0)))
private abbrev _uf297:=(_ud (_ub (_ul _v5 (_n 0)) (_ul _em1 (_n 0))) (_ub (_ul (_a (_n (-1)) _v5) (_n 0)) (_ul (_a (_n 1) _em1) (_n 0))))
private abbrev _uf299:=(_ud (_up (_a _em5 (_n (-2)))) (_up (_a _v15 (_n 1))))
private abbrev _uf300:=(_ud (_up (_a _em16 (_n 1))) (_up (_a _v12 (_n (-2)))))
private abbrev _uf301:=(_ud (_up (_a _em2 (_n 2))) (_up (_a _v4 (_n (-3)))))
private abbrev _uf302:=(_ud (_up (_a (_a _v0 _v4) _em8)) (_ud (_up (_a (_a (_a (_a (_m 2 _v0) _v4) _em1) (_m (-2) _v6)) _em15)) (_up (_a (_a (_a (_a (_a (_m 10 _v0) (_m 8 _v4)) _em46) (_m (-10) _v6)) (_m 8 _v7)) (_n 4)))))
private abbrev _uf303:=(_ud (_up (_a _em7 (_n 4))) (_up (_a _v13 (_n (-5)))))
private abbrev _uf304:=(_ud (_up (_a _em3 (_n 6))) (_up (_a _v3 (_n (-7)))))
private abbrev _uf305:=(_ud (_up (_a _em8 (_n 13))) (_up (_a _v6 (_n (-14)))))
private abbrev _uf306:=(_up (_a (_a _em10 _v11) (_n 2)))
private abbrev _uf307:=(_ud (_up (_a _em10 (_n 3))) (_up (_a _v11 (_n (-3)))))
private abbrev _uf309:=(_up (_a _em0 (_m 8 _v15)))
private abbrev _uf310:=(_up (_a (_a _v5 _em4) (_m (-4) _v18)))
private abbrev _uf312:=(_ud (_up (_a _em0 (_n 7))) (_ud (_up (_a _v7 (_n (-9)))) (_ud (_up _em4) (_ud (_up (_a _em4 _em52)) (_ud (_up (_a (_a _v10 _em59) (_n (-2)))) (_up _v12))))))
private abbrev _uf314:=(_ud (_up (_a _em7 (_n 5))) (_up (_a _v13 (_n (-6)))))
private abbrev _uf315:=(_ud (_up (_a _em7 (_n 8))) (_up (_a _v13 (_n (-9)))))
private abbrev _uf316:=(_ud (_up (_a _em11 (_n 3))) (_up (_a _v17 (_n (-4)))))
private abbrev _uf317:=(_ud (_up (_a _em12 (_n 7))) (_up (_a _v16 (_n (-8)))))
private abbrev _uf318:=(_ud (_up (_a _em12 (_n (-2)))) (_up (_a _v16 (_n 1))))
private abbrev _uf319:=(_up (_a (_a _v10 _v11) _em51))
private abbrev _uf321:=(_up (_a (_a _em4 _em28) (_n 1)))
private abbrev _uf322:=(_up (_a (_a _em6 _em34) (_n 1)))
private abbrev _uf324:=(_up (_a (_a _em0 _em66) (_n 8)))
private abbrev _uf326:=(_ud (_up _v11) (_up (_a (_a _v10 _em64) (_n (-1)))))
private abbrev _uf327:=(_ud (_up _em1) (_ud (_up _em6) (_ud (_up (_a _v0 (_n (-1)))) (_ud (_up (_a _v2 (_n (-1)))) (_up (_a _v13 (_n (-1))))))))
private abbrev _uf328:=(_ud (_up (_a _em19 (_n 3))) (_up (_a _v14 (_n (-4)))))
private abbrev _uf329:=(_ud (_up (_a _v7 (_n (-9)))) (_ud (_up (_a _em0 (_n 7))) (_up (_a _v10 (_n (-2))))))
private abbrev _uf330:=(_ud (_up (_a _v7 (_n (-9)))) (_ud (_up (_a _em0 (_n 7))) (_ud (_up (_a _em10 (_n 3))) (_up (_a _v10 (_n (-6)))))))
private abbrev _uf333:=(_up (_a (_a _em0 _em98) (_n 8)))
private abbrev _uf334:=(_ud (_up (_a _em4 (_n (-1)))) (_up _v10))
private abbrev _uf336:=(_up (_a (_a _em2 _v5) _em24))
private abbrev _uf337:=(_up (_a (_a _v4 _em1) _em53))
private abbrev _uf338:=(_ud (_up (_a _em16 (_n 2))) (_up (_a _v12 (_n (-3)))))
private abbrev _uf339:=(_ud (_up (_a _em16 (_n 3))) (_up (_a _v12 (_n (-4)))))
private abbrev _uf340:=(_ud (_up (_a _em4 (_n 4))) (_up (_a _v10 (_n (-5)))))
private abbrev _uf344:=(_up (_a (_a _em2 _v5) _em34))
private abbrev _uf345:=(_up (_a (_a _v4 _em1) _em40))
private abbrev _uf346:=(_ud (_up (_a _em30 (_n (-1)))) (_up _v21))
private abbrev _uf347:=(_ud (_up _em29) (_up (_a _v19 (_n (-1)))))
private abbrev _uf348:=(_ud (_up _em18) (_up (_a _v22 (_n (-1)))))
private abbrev _uf349:=(_ud (_up (_a _em29 (_n 2))) (_up (_a _v19 (_n (-3)))))
private abbrev _uf350:=(_ud (_up (_a _em18 (_n 1))) (_up (_a _v22 (_n (-2)))))
private abbrev _uf351:=(_ud (_up (_a _em21 (_n 2))) (_up (_a _v23 (_n (-3)))))
private abbrev _uf352:=(_ud (_up (_a _em31 (_n 4))) (_up (_a _v20 (_n (-5)))))
private abbrev _uf353:=(_ud (_up (_a _em21 (_n (-1)))) (_up _v23))
private abbrev _uf354:=(_ud (_up (_a _em29 (_n (-3)))) (_up (_a _v19 (_n 2))))
private abbrev _uf355:=(_ud (_up (_a _em29 (_n (-1)))) (_up _v19))
private abbrev _uf356:=(_ud (_up (_a (_a (_a _em1 _v9) _em4) (_n (-3)))) (_up (_a (_a _v5 _em10) _v10)))
private abbrev _uf358:=(_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-9) _v0) (_m 16 _v2)) (_m (-8) _v3)) (_m (-5) _v4)) _em73) _v6) (_m 7 _v7)) (_m (-7) _v11)) _em16) (_n (-1))))
private abbrev _uf360:=(_up (_a (_a _em4 _em65) (_n 1)))
private abbrev _uf361:=(_up (_a (_a (_a _em14 _v13) _v15) (_n 1)))
private abbrev _uf363:=(_up (_a _em7 _em41))
private abbrev _uf364:=(_ud (_up (_a _em0 _v13)) (_up (_a _v7 _em48)))
private abbrev _uf365:=(_ud (_up (_a (_a (_a _em1 _v7) _em4) _em16)) (_up (_a (_a (_a (_a _v5 _em0) _v10) _v12) _em51)))
private abbrev _uf366:=(_ud (_up (_a _em3 (_n 40))) (_up (_a _v3 (_n (-41)))))
private abbrev _uf367:=(_ud (_up _v6) (_up (_a _v3 (_n (-1)))))
private abbrev _uf369:=(_ud (_up (_a (_a (_a _em1 _v7) _em4) _em16)) (_up (_a (_a (_a (_a _v5 _em0) _v10) _v12) _em40)))
private abbrev _uf370:=(_ud (_up (_a (_a (_a (_a _em1 _v7) _em4) _em16) _em34)) (_up (_a (_a (_a (_a _v5 _em0) _v10) _v12) _em35)))
private abbrev _uf371:=(_ud (_up _em6) (_up (_a _v8 (_n (-1)))))
private abbrev _uf372:=(_ud (_up _em9) (_up (_a _v18 (_n (-1)))))
private abbrev _uf373:=(_ud (_up _em22) (_ud (_up (_a (_a (_a _em44 _em2) _em13) (_n (-2)))) (_up (_a (_a _v3 _em13) (_n (-1))))))
private abbrev _uf375:=(_ud (_up (_a _em3 (_n 2))) (_up (_a _v3 (_n (-3)))))
private abbrev _uf376:=(_up (_a (_a _v5 _v10) (_m (-4) _v18)))
private abbrev _uf377:=(_up (_a (_a (_a _em1 _em4) _em42) (_n 1)))
private abbrev _uf378:=(_ud (_up _em14) (_up (_a _v11 (_n (-1)))))
private abbrev _uf379:=(_up (_a (_a (_a (_a (_m (-8) _v5) (_m (-4) _v10)) _em79) _v14) _em20))
private abbrev _uf380:=(_ud (_up _v15) (_up (_a (_a (_a _em46 _em63) _em53) _v15)))
private abbrev _uf381:=(_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-12) _v0) (_m (-10) _v1)) (_m 21 _v2)) (_m (-10) _v3)) (_m (-8) _v4)) (_m 9 _v5)) _em13) (_m 9 _v7)) _em10) (_m 5 _v10)) _em79) _em16) (_m (-5) _v15)) (_m (-6) _v16)) (_n (-1))))
private abbrev _uf382:=(_up (_a (_a (_a _em6 _em7) _em28) _v16))
private abbrev _uf383:=(_ud (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a _em2 _em1) _em8) _em15) _v8) _v9) _em4) _em14) _em20) _em12)) (_up (_a (_a (_a (_a (_a (_a (_a (_a _em2 _em1) _em8) _v7) _v8) _v9) _em20) _em12) _em11)))
private abbrev _uf384:=(_ud (_up (_a (_a (_a (_a (_a (_a (_a (_a _v4 _v5) _v6) _em0) _em6) _em10) _em35) _v16) _v17)) (_up (_a (_a (_a _v7 _em4) _em14) _v17)))
private abbrev _uf385:=(_ud (_up (_a _em74 (_n (-1)))) (_up _v26))
private abbrev _uf386:=(_ud (_up (_a _em38 (_n (-2)))) (_up (_a _v24 (_n 1))))
private abbrev _uf387:=(_ud (_up (_a _em85 (_n (-2)))) (_up (_a _v25 (_n 1))))
private abbrev _uf388:=(_ud (_up (_a _em38 (_n (-1)))) (_up _v24))
private abbrev _uf390:=(_up (_a _em0 (_m 16 _v19)))
private abbrev _uf392:=(_ud (_up (_a _em9 (_n 7))) (_up (_a _v18 (_n (-8)))))
private abbrev _uf393:=(_up (_a (_a _em6 _em72) (_n 1)))
private abbrev _uf394:=(_up (_a (_a _em3 _v4) (_m (-2) _v26)))
private abbrev _uf395:=(_up (_a (_a (_a _v3 _em2) (_m 2 _v26)) (_n 1)))
private abbrev _uf397:=(_ud (_up _em74) (_up (_a _v26 (_n (-1)))))
private abbrev _uf398:=(_ud (_up (_a _em18 (_n 3))) (_up (_a _v22 (_n (-4)))))
private abbrev _uf399:=(_ud (_up (_a _em31 (_n 6))) (_up (_a _v20 (_n (-7)))))
private abbrev _uf400:=(_ud (_up (_a _em31 (_n 8))) (_up (_a _v20 (_n (-9)))))
private abbrev _uf401:=(_ud (_ub (_ul (_a _em90 _em7) (_n 0)) (_ul (_a _em80 _v13) (_n 0))) (_ub (_ul (_a (_a (_n 1) _em90) _em7) (_n 0)) (_ul (_a (_a (_n (-1)) _em80) _v13) (_n 0))))
private abbrev _uf402:=(_ud (_ul (_a (_n (-3)) _v4) (_n 0)) (_ul (_a (_n 4) _em2) (_n 0)))
private abbrev _uf403:=(_ud (_ub (_ul (_a (_a _em19 (_m 2 _v31)) _v6) (_n 0)) (_ul (_a (_a _v14 (_m (-2) _v31)) _em8) (_n 0))) (_ub (_ul (_a (_a (_a (_n 1) _em19) (_m 2 _v31)) _v6) (_n 0)) (_ul (_a (_a (_a (_n (-1)) _v14) (_m (-2) _v31)) _em8) (_n 0))))
private abbrev _uf404:=(_ul (_a (_a _em80 _em1) _v13) (_n 0))
private abbrev _uf405:=(_ud (_ul (_a (_n 1) _v29) (_n 0)) (_ul _em58 (_n 0)))
private abbrev _uf406:=(_ud (_ul (_a (_n (-3)) _v27) (_n 0)) (_ul (_a (_n 4) (_m (-1) _v27)) (_n 0)))
private abbrev _uf407:=(_ud (_ul (_a (_n (-1)) _v22) (_n 0)) (_ul (_a (_n 2) _em18) (_n 0)))
private abbrev _uf408:=(_ud (_ul _v12 (_n 0)) (_ul (_a (_n 1) _em16) (_n 0)))
private abbrev _uf409:=(_ud (_ul (_a (_n (-8)) _v10) (_n 0)) (_ul (_a (_n 9) _em4) (_n 0)))
private abbrev _uf410:=(_ud (_ul (_a (_n (-7)) _v28) (_n 0)) (_ul (_a (_n 8) _em78) (_n 0)))
private abbrev _uf411:=(_ud (_ul (_a (_n (-3)) _v29) (_n 0)) (_ul (_a (_n 4) _em58) (_n 0)))
private abbrev _uf412:=(_ul (_a (_a (_n (-15)) (_m (-16) _v25)) _v7) (_n 0))
private abbrev _uf413:=(_ud (_ul (_a (_n 1) _v31) (_n 0)) (_ul (_m (-1) _v31) (_n 0)))
private abbrev _uf414:=(_ud (_ul (_a (_n (-9)) _v3) (_n 0)) (_ul (_a (_n 10) _em3) (_n 0)))
private abbrev _uf415:=(_ud (_ul (_a (_n (-6)) _v3) (_n 0)) (_ud (_ul (_a (_n 8) _em3) (_n 0)) (_ud (_ul (_a (_n (-5)) _v4) (_n 0)) (_ud (_ul (_a (_n 7) _em2) (_n 0)) (_ud (_ul (_a (_n 1) _v5) (_n 0)) (_ud (_ul (_a (_n 1) _em1) (_n 0)) (_ud (_ul (_a (_n (-7)) _v7) (_n 0)) (_ud (_ul (_a (_n 9) _em0) (_n 0)) (_ud (_ul _v8 (_n 0)) (_ud (_ul (_a (_n 2) _em6) (_n 0)) (_ul (_a (_n 1) _em31) (_n 0))))))))))))
private abbrev _uf416:=(_ud (_ul (_a (_n 1) _v12) (_n 0)) (_ul _em16 (_n 0)))
private abbrev _uf417:=(_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 886197960 _v12)) _em227) (_m 29009481 _v16)) (_m 373373934 _v17)) (_m 170960000 _v24)) (_m 4225927008 _v26)) _em230) _em231) (_m 2405928125 _v0)) (_m 1130744506 _v3)) (_m 153185516 _v18)) (_m 187600720 _v20)) (_m 199762774 _v19)) (_m 596444673 _v4)) _em238) _em239) (_n 0))
private abbrev _cf1:=(_p _v0)
private abbrev _cf2:=(_p _v9)
private abbrev _cf3:=(_le _v3 (_n 1))
private abbrev _cf4:=(_p _v2)
private abbrev _cf5:=(_le (_a _v0 _v2) (_n 1))
private abbrev _cf6:=(_p _v3)
private abbrev _cf7:=(_p _v8)
private abbrev _cf8:=(_p _v1)
private abbrev _cf9:=(_le _v1 _v0)
private abbrev _cf10:=(_le _v2 _v3)
private abbrev _cf11:=(_le (_g (_n 1)) _v11)
private abbrev _cf12:=(_le _v9 (_n 0))
private abbrev _cf14:=(_le (_a (_s _em71 (_m 3 _v0)) _v1) (_s _em27 _v6))
private abbrev _cf15:=(_le (_s _v4 _v3) _em15)
private abbrev _cf16:=(_le _em15 (_s _v4 _v3))
private abbrev _cf17:=(_le (_a (_s _em71 (_m 3 _v0)) _v1) (_s _em62 _v5))
private abbrev _cf18:=(_le (_s _v6 _v3) _em15)
private abbrev _cf19:=(_le _em15 (_s _v6 _v3))
private abbrev _cf20:=(_p (_a _v5 _v0))
private abbrev _cf21:=(_al (_le _v2 (_n 0)) (_bo (_le _v8 (_n 1)) (_le (_n 1) _v8)))
private abbrev _cf22:=(_le (_s _em32 _v10) _v11)
private abbrev _cf23:=(_le _em32 _v10)
private abbrev _cf24:=(_le _v10 (_a _em32 (_n 1)))
private abbrev _cf31:=(_le _em33 (_s _v3 _v10))
private abbrev _cf32:=(_le (_g (_n 2)) _v17)
private abbrev _cf33:=(_le _v6 (_a _v4 _v0))
private abbrev _cf34:=(_al (_le _v2 (_n 0)) (_bo (_le (_n 2) _v4) (_le _v6 (_n 0))))
private abbrev _cf35:=(_le _em49 (_a (_s (_a _v9 _v4) _v6) _v5))
private abbrev _cf36:=(_le (_a (_s (_a _v9 _v4) _v6) _v5) _em49)
private abbrev _cf37:=(_le (_n 8) _v13)
private abbrev _cf38:=(_le (_m 8 _v14) _v13)
private abbrev _cf39:=(_le _v13 (_m 8 _v14))
private abbrev _cf40:=(_le _em66 _v13)
private abbrev _cf41:=(_le _v13 (_a _em66 (_n 8)))
private abbrev _cf42:=(_le _v5 (_s _v4 _v6))
private abbrev _cf43:=(_le (_s _v4 _v6) _v5)
private abbrev _cf44:=(_le _v10 (_n 0))
private abbrev _cf45:=(_le _v5 (_s (_a _em23 _v8) _v6))
private abbrev _cf46:=(_le (_s (_a _em23 _v8) _v6) _v5)
private abbrev _cf47:=(_le _v5 (_s (_a _em13 _v0) _em71))
private abbrev _cf48:=(_le (_m 5 _v5) (_a (_a (_s (_a (_m 4 _v13) (_m 4 _v6)) _em44) (_m 5 _v0)) (_n 2)))
private abbrev _cf49:=(_al (_le _v4 (_n 0)) (_al (_le (_n 2) _v4) (_al (_le _v6 (_n 0)) (_le (_n 2) _v6))))
private abbrev _cf50:=(_le (_s _v3 _v10) (_a _em33 (_n 3)))
private abbrev _cf51:=(_le (_a (_s _em33 _v3) _v10) _v17)
private abbrev _cf53:=(_le _em54 (_a (_s (_a _v9 _v4) _v6) _v5))
private abbrev _cf54:=(_le (_a (_s (_a _v9 _v4) _v6) _v5) _em54)
private abbrev _cf111:=(_le (_m 2 (_s _v9 _v10)) (_a (_s _v5 _v4) _v6))
private abbrev _cf112:=(_le (_a (_s _v5 _v4) _v6) (_m 2 (_s _v9 _v10)))
private abbrev _cf113:=(_al (_le (_s (_a _v8 _em32) _em13) _v5) (_le (_s _v4 _em13) _em27))
private abbrev _cf116:=(_al (_le (_s (_s _v4 _v5) _v6) _em24) (_le (_a (_s _v5 _v4) _v6) _em24))
private abbrev _cf119:=(_le (_s _v9 _v10) (_a _em52 (_n 3)))
private abbrev _cf120:=(_al (_le (_a (_n 1) _em52) (_s _v9 _v10)) (_le (_g (_n 1)) _v16))
private abbrev _cf121:=(_al (_le (_a (_n 1) _em52) (_s _v9 _v10)) (_p _v16))
private abbrev _cf122:=(_al (_le (_s _v9 _v10) (_a _em52 (_n 2))) (_le (_g (_n 1)) _v16))
private abbrev _cf123:=(_al (_le _v5 (_a _v6 _v0)) (_al (_le (_a _em27 _v3) (_a (_a _v6 _em23) (_m 2 _v0))) (_le (_a (_m 10 _v5) (_m 4 _v3)) (_a (_a (_a (_m 8 _v6) (_m 8 _v13)) (_m 10 _v0)) (_n 4)))))
private abbrev _cf125:=(_al (_le _em23 (_a _v5 _v6)) (_le (_s _em23 _v0) _v6))
private abbrev _cf126:=(_al (_le _v5 (_a _v6 _v0)) (_bo (_le _v5 (_s (_a _em23 _v8) _v6)) (_le (_s (_a _em23 _v8) _v6) _v5)))
private abbrev _cf129:=(_le _v10 (_a _em82 (_n 3)))
private abbrev _cf130:=(_al (_le (_a (_n 1) _em82) _v10) (_le (_g (_n 1)) _v18))
private abbrev _cf131:=(_al (_le _v13 (_n 7)) (_al (_le (_n 9) _v13) (_al (_le _v10 (_n 0)) (_al (_le _v10 _em82) (_al (_le (_a (_n 2) _em82) _v10) (_p _v18))))))
private abbrev _cf132:=(_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 _v0)) (_m (-240617) _v1)) (_m (-711393) _v2)) (_m 341864 _v4)) (_m 257976 _v6)) (_m (-176328) _v3)) (_m (-169881) _v5)) (_m (-200290) _v13)) (_m 106962 _em24)) (_m 54635 _em66)) (_m 204005 _v3)) (_m 192951 _v18)) (_m 41946 _v17)) (_n 0))
private abbrev _cf134:=(_le _v10 (_a _em39 (_n 1)))
private abbrev _cf140:=(_le (_a _v8 _v15) (_a _em25 _v18))
private abbrev _cf141:=(_le (_a _em25 _v18) (_a _v8 _v15))
private abbrev _cf143:=(_al (_le _v2 (_n 0)) (_le (_n 2) _v4))
private abbrev _cf145:=(_le (_s _v3 _v10) (_a _em33 (_n 1)))
private abbrev _cf147:=(_le _v10 (_a _em42 (_n 3)))
private abbrev _cf148:=(_al (_le (_a (_n 1) _em42) _v10) (_le (_g (_n 1)) _v17))
private abbrev _cf149:=(_al (_le _v13 (_n 7)) (_al (_le (_n 9) _v13) (_al (_le _v10 (_n 0)) (_al (_le _v10 _em42) (_al (_le (_a (_n 2) _em42) _v10) (_p _v17))))))
private abbrev _cf150:=(_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) _em55) (_m (-2284) _v1)) (_m (-7241) _v2)) (_m 2794 _v4)) (_m 3303 _v6)) (_m (-4907) _v3)) (_m (-2284) _v5)) (_m (-1622) _v13)) (_m 571 _em24)) (_m 1096 _em66)) (_m 6537 _v3)) (_m 2807 _v17)) (_n 0))
end
end
private theorem _w0 {x0:ℤ} (h0:0≤x0) :(-1)*x0≤0:=by omega
private theorem _w1 {x0:ℤ} (h0:0≤x0) : -1*x0≤0:=by omega
private theorem _w2 {x0:ℤ} (h0:x0≤1) :0≤(-1)*x0+(1):=by omega
private theorem _w3 {x0 x1 x2 x3 x4:ℤ} (h0:4*x0 - 3*x1+x2≤2*x3 - x4) :x2+(-3)*x1+(-2)*x3+(4)*x0+x4≤0:=by omega
private theorem _w4 {x0:ℤ} (h0:8∣x0) :(-8)*((x0)/8)+x0≤0:=by omega
private theorem _w5 {x0 x1 x2 x3 x4:ℤ} (h0:4*x0=x1+x2 - x3+x4) :x2+(-1)*x3+(-4)*x0+x4+x1≤0:=by omega
private theorem _w6 (x0:ℤ) :(-1)+(-2)*((x0)/2)+x0≤0:=by omega
private theorem _w7 (x0:ℤ) :(-1)+x0+(-2)*((x0)/2)≤0:=by omega
private theorem _w8 {x0 x1:ℤ} (h0: -x0≤x1) :0≤x0+x1:=by omega
private theorem _w9 {x0 x1:ℤ} (h0:x0+x1≤1) :(-1)+x0+x1≤0:=by omega
private theorem _w10 (x0:ℤ) :(-1)*x0+(2)*((x0)/2)≤0∧x0+(-2)*((x0)/2)≤0∨(1)+(-1)*x0+(2)*((x0)/2)≤0∧(-1)+x0+(-2)*((x0)/2)≤0:=by omega
private theorem _w11 {x0 x1:ℤ} (h0:(x0 - x1)%2=0) :x0-x1≤2*((x0-x1)/2)∧2*((x0-x1)/2)≤x0-x1:=by omega
private theorem _w12 {x0:ℤ} (h0:x0≤1) :(-1)+x0≤0:=by omega
private theorem _w13 {x0:ℤ} (h0:x0=0) :0≤(-1)*x0:=by omega
private theorem _w14 {x0 x1:ℤ} (h0: -(x0%2)≤x1) : -1≤x1:=by omega
private theorem _w15 {x0 x1 x2 x3 x4:ℤ} (h0:4*x0 - 3*x1+x2≤2*x3 - x4) :0≤(3)*x1+(-1)*x2+(-4)*x0+(2)*x3+(-1)*x4:=by omega
private theorem _w16 {x0 x1:ℤ} (h0:(x0 - x1)%2=0) :0≤(-1)*x0+x1+(2)*((x0-x1)/2):=by omega
private theorem _w17 {x0 x1:ℤ} (h0:(x0 - x1)%2=0) :0≤x0+(-1)*x1+(-2)*((x0-x1)/2):=by omega
private theorem _w18 {x0 x1:ℤ} (h0:x0≤x1) :x0+(-1)*x1≤0:=by omega
private theorem _w19 {x0 x1:ℤ} (h0:(x0 - x1)%2=0) :(2)*(((-1)*x1+x0)/2)+x1+(-1)*x0≤0:=by omega
private theorem _w20 {x0 x1:ℤ} (h0:(x0 - x1)%2=0) :(-2)*(((-1)*x1+x0)/2)+(-1)*x1+x0≤0:=by omega
private theorem _w21 {x0:ℤ} (h0:8∣x0) :(8)*((x0)/8)+(-1)*x0≤0:=by omega
private theorem _w22 {x0 x1 x2 x3 x4:ℤ} (h0:4*x0=x1+x2 - x3+x4) :(-1)*x2+x3+(4)*x0+(-1)*x4+(-1)*x1≤0:=by omega
private theorem _w23 {x0 x1:ℤ} (h0: -(x0%2)≤x1) :(-1)+(-1)*x1≤0:=by omega
private theorem _w24 {x0 x1:ℤ} (h0: -(x0%2)≤x1) :(-1)*x1+(2)*((x0)/2)+(-1)*x0≤0:=by omega
private theorem _w25 {x0:ℤ} (h0:x0=0) :x0≤0:=by omega
private theorem _w26 {x0:ℤ} (h0:8∣x0) :(-1)+((x0)/8)+(-2)*((x0)/16)≤0:=by omega
private theorem _w27 (x0:ℤ) :(-1)*x0+(2)*((x0)/2)≤0:=by omega
private theorem _w28 {x0 x1:ℤ} (h0:0≤x0+x1) :(-1)*x0+(-1)*x1≤0:=by omega
private theorem _w29 {x0 x1:ℤ} (h0:x0+x1≤1) :0≤(-1)*x0+(-1)*x1+(1):=by omega
private theorem _w30 {x0 x1:ℤ} (h0: -(x0%2)≤x1) :0≤x1+(1):=by omega
private theorem _w31 {x0 x1:ℤ} (h0: -x0≤x1) :0≤x1+x0:=by omega
private theorem _w32 {x0 x1 x2:ℤ} (h0:x0=1→x1=1) (h1:0≤x2) (h2:x2+x0≤1) (h3:0≤x1) :x0≤x1:=by omega
private theorem _w33 {x0:ℤ} (h0:x0=0) :0≤x0∧x0≤0:=by omega
private theorem _w34 (x0 x1:ℤ) :(-1)+x0+(-2)*((x0+(-1)*x1)/2)+(-1)*x1≤0:=by omega
private theorem _w35 (x0:ℤ) :0≤(-1)*x0+(2)*(x0/2)+(1):=by omega
private theorem _w36 (x0:ℤ) :2*(x0/2)≤x0∧x0≤2*(x0/2)+1:=by omega
private theorem _w37 (x0:ℤ) :(2)*((x0)/2)+(-1)*x0≤0∧(-2)*((x0)/2)+x0≤0∨(1)+(2)*((x0)/2)+(-1)*x0≤0∧(-1)+(-2)*((x0)/2)+x0≤0:=by omega
private theorem _w39 {x0 x1:ℤ} (h0:x0≤x1) :0≤x1+(-1)*x0:=by omega
private theorem _w40 {x0:ℤ} (h0:8∣x0) :16*(x0/16)≤x0∧x0≤16*(x0/16)+8:=by omega
private theorem _w41 {x0:ℤ} (h0:4≤x0) (h1:8∣x0) :(8)+(-1)*x0≤0:=by omega
private theorem _w42 {x0 x1:ℤ} (h0:0≤x0+(-x1)) :(-1)*x0+x1≤0:=by omega
private theorem _w43 {x0:ℤ} (h0:0<x0) :(1)+(-1)*x0≤0:=by omega
private theorem _w44 {x0:ℤ} (h0:8∣x0) :0≤(-1)*x0+(16)*(x0/16)+(8):=by omega
private theorem _w45 (x0:ℤ) :0≤x0+(-2)*(x0/2):=by omega
private theorem _w46 {x0 x1 x2 x3 x4:ℤ} (h0:x0+2*x1 - 2*x2≤x3∨x4 - 2*x2≤2*x3) :(0≤x3+(2)*x2+(-2)*x1+(-1)*x0∨0≤(2)*x3+(-1)*x4+(2)*x2):=by omega
private theorem _w47 {x0:ℤ} (h0:0≤x0) :0≤(-1)*x0+(2)*(x0/2)+(1):=by omega
private theorem _w48 {x0 x1:ℤ} (h0: -(x0%2)≤x1) :2*(x0/2)-x0≤x1:=by omega
private theorem _w49 {x0 x1 x2:ℤ} (h0:0≤x0) (h1:x1≤x0) (h2:0≤x1) (h3:0≤x2) (h4:x0+x2≤1) :x1≤0∧(-1)*x1≤0∨(-1)+x1≤0∧(1)+(-1)*x1≤0:=by omega
private theorem _w50 {x0 x1 x2:ℤ} (h0:0≤x0) (h1:x1≤x0) (h2:0≤x1) (h3:0≤x2) (h4:x0+x2≤1) :x0≤0∧(-1)*x0≤0∨(-1)+x0≤0∧(1)+(-1)*x0≤0:=by omega
private theorem _w51 (x0:ℤ) :(0≤(-1)*x0∨0≤x0+(-1)):=by omega
private theorem _w52 {x0 x1:ℤ} (h0: -(x0%2)≤x1) :0≤x0+x1+(-2)*(x0/2):=by omega
private theorem _w53 {x0:ℤ} (h0:x0=0) :0≤x0:=by omega
private theorem _w54 {x0 x1 x2:ℤ} (h0:x0≤x1+x2) :0≤x2+x1+(-1)*x0:=by omega
private theorem _w55 {x0 x1 x2 x3 x4:ℤ} (h0:x0=1→2≤x1∧x2≤0∧(x2<0→1≤x3+x2)) (h1:0≤x0) (h2:0≤x4) (h3:x4+x0≤1) :(0≤(-1)*x0∨0≤x1+(-2)):=by omega
private theorem _w56 {x0 x1:ℤ} (h0:¬(x0=1∧x1=1)) :(0≤(-1)*x0∨(0≤x0+(-2)∨(0≤(-1)*x1∨0≤x1+(-2)))):=by omega
private theorem _w57 {x0 x1 x2 x3 x4:ℤ} (h0:2*x0≤x1+2*x2∨x0+x3≤x1+x4+x2) :(0≤(2)*x2+x1+(-2)*x0∨0≤x2+x1+(-1)*x3+(-1)*x0+x4):=by omega
private theorem _w58 {x0:ℤ} (h0:4≤x0) (h1:8∣x0) :0≤x0+(-8):=by omega
private theorem _w59 {x0:ℤ} (h0:4≤x0) (h1:8∣x0) :8≤x0:=by omega
private theorem _w60 {x0:ℤ} (h0:4≤x0) (h1:16∣x0) :16≤x0:=by omega
private theorem _w61 (x0:ℤ) :(-15)+(-16)*((x0)/16)+x0≤0:=by omega
private theorem _w62 (x0 x1:ℤ) :0≤x0+(-1)*x1+(2)*((x1-x0)/2)+(1):=by omega
private theorem _w72 {x0 x1 x2 x3 x4:ℤ} (h0:2*x0=x1+x2 - x3+x4) :0≤x2+(-1)*x3+x4+x1+(-2)*x0:=by omega
private theorem _w73 {x0 x1 x2 x3 x4:ℤ} (h0:2*x0=x1+x2 - x3+x4) :0≤(-1)*x2+x3+(-1)*x4+(-1)*x1+(2)*x0:=by omega
private theorem _w74 {x0:ℤ} (h0:8∣x0) :8*(x0/8)≤x0∧x0≤8*(x0/8):=by omega
private theorem _w75 {x0 x1 x2 x3 x4:ℤ} (h0:x0=x1+x2 - x3+x4) :1*x0≤x1+x2-x3+x4∧x1+x2-x3+x4≤1*x0:=by omega
private theorem _w76 (x0:ℤ) :(2)*((x0)/2)+(-1)*x0≤0:=by omega
private theorem _w77 {x0 x1 x2:ℤ} (h0:0≤x0) (h1:x1≤x0) (h2:0≤x1) (h3:0≤x2) (h4:x0+x2≤1) :x2≤0∧(-1)*x2≤0∨(-1)+x2≤0∧(1)+(-1)*x2≤0:=by omega
private theorem _w78 {x0 x1 x2 x3 x4:ℤ} (h0:x0=x1+x2 - x3+x4) :0≤x2+(-1)*x3+x4+x1+(-1)*x0:=by omega
private theorem _w79 {x0:ℤ} (h0:0≤x0) :0≤(x0/2):=by omega
private theorem _w80 {x0 x1 x2 x3 x4:ℤ} (h0:2*x0=x1+x2 - x3+x4) (h1:8∣x1) :0≤x2+(-1)*x3+x4+(-2)*(x0-x1/2):=by omega
private theorem _w81 {x0 x1 x2 x3 x4:ℤ} (h0:2*x0=x1+x2 - x3+x4) (h1:8∣x1) :0≤(-1)*x2+x3+(-1)*x4+(2)*(x0-x1/2):=by omega
private theorem _w82 {x0 x1 x2 x3 x4:ℤ} (h0:x0=1→2≤x1∧x2≤0∧(x2<0→1≤x3+x2)) (h1:0≤x0) (h2:0≤x4) (h3:x4+x0≤1) :(0≤(-1)*x0∨0≤(-1)*x2):=by omega
private theorem _w83 {x0 x1 x2 x3:ℤ} (h0:x0≤x1+2*x2+x3∨x3 - x0+x1≤2*x2) :(0≤x3+(-1)*x0+x1+(2)*x2∨0≤(-1)*x3+x0+(-1)*x1+(2)*x2):=by omega
private theorem _w84 {x0 x1 x2:ℤ} (h0:x0=1→x1=1) (h1:0≤x2) (h2:x2+x0≤1) (h3:0≤x1) :0≤(-1)*x0+x1:=by omega
private theorem _w85 {x0 x1 x2:ℤ} (h0:x0=1→x1=1) (h1:0≤x2) (h2:x2+x0≤1) :(0≤(-1)*x0∨0≤x1+(-1)):=by omega
private theorem _w86 {x0 x1:ℤ} (h0:x0-x0%16≤x1) :0≤x1+(-16)*(x0/16):=by omega
private theorem _w87 {x0:ℤ} (h0:0≤x0) :0≤(2)*(x0/2):=by omega
private theorem _w88 {x0 x1 x2 x3 x4:ℤ} (h0:x0=1→2≤x1∧x2≤0∧(x2<0→1≤x3+x2)) (h1:0≤x0) (h2:0≤x4) (h3:x4+x0≤1) :x0≤0∨2≤x1∧x2≤0:=by omega
private theorem _w89 {x0 x1 x2 x3 x4:ℤ} (h0:2*x0=x1+x2 - x3+x4) :2*x0≤x1+x2-x3+x4∧x1+x2-x3+x4≤2*x0:=by omega
private theorem _w90 (x0:ℤ) :4*(x0/4)≤x0∧x0≤4*(x0/4)+3:=by omega
private theorem _w91 {x0 x1:ℤ} (h0:x0%4=0→ -1≤x1) :1+4*(x0/4)≤x0∨ -1≤x1:=by omega
private theorem _w92 {x0 x1 x2:ℤ} (h0:x0=8→0<x1→x1%4=1→0≤x2) :x0≤7∨9≤x0∨x1≤0∨x1≤4*(x1/4)∨2+4*(x1/4)≤x1∨0≤x2:=by omega
private theorem _w93 {x0 x1 x2 x3 x4 x5 x6:ℤ} (h0:x0=2*x1+x2 - x3∧x0≤2*x3+x4 - 4*x5∧5*x0≤4*x1+4*x3 - 2*x6+5*x4+2∧(x5=1→x2=1)) :x0≤2*x1+x2-x3∧2*x1+x2-x3≤x0:=by omega
private theorem _w94 {x0 x1 x2 x3 x4 x5 x6:ℤ} (h0:x0=2*x1+x2 - x3∧x0≤2*x3+x4 - 4*x5∧5*x0≤4*x1+4*x3 - 2*x6+5*x4+2∧(x5=1→x2=1)) :x0≤2*x3+x4-4*x5:=by omega
private theorem _w95 {x0 x1 x2 x3 x4 x5 x6:ℤ} (h0:x0=2*x1+x2 - x3∧x0≤2*x3+x4 - 4*x5∧5*x0≤4*x1+4*x3 - 2*x6+5*x4+2∧(x5=1→x2=1)) :5*x0≤4*x1+4*x3-2*x6+5*x4+2:=by omega
private theorem _w96 {x0 x1 x2 x3 x4 x5 x6:ℤ} (h0:x0=2*x1+x2 - x3∧x0≤2*x3+x4 - 4*x5∧5*x0≤4*x1+4*x3 - 2*x6+5*x4+2∧(x5=1→x2=1)) (h1:0≤x4) (h2:x4+x5≤1) :x5≤0∨x2≤1∧1≤x2:=by omega
private theorem _w97 {x0 x1 x2:ℤ} (h0:x0-(x0-x1)%2≤x2) :2*((x0-x1)/2)≤x0-x1∧x0-x1≤2*((x0-x1)/2)+1∧x1+2*((x0-x1)/2)≤x2:=by omega
private theorem _w98 {x0 x1:ℤ} (h0:(x0+x1)%4≤1) :4*((x0+x1)/4)≤x0+x1∧x0+x1≤4*((x0+x1)/4)+1:=by omega
private theorem _w99 {x0 x1:ℤ} (h0: -x0≤x1) :(-1)*x0+(-1)*x1≤0:=by omega
private theorem _w100 {x0:ℤ} (h0:x0=0) :(-1)*x0≤0:=by omega
private theorem _w101 {x0 x1 x2:ℤ} (h0:x0≤x1+x2) :(-1)*x2+(-1)*x1+x0≤0:=by omega
private theorem _w102 (x0:ℤ) :(4)*((x0)/4)+(-1)*x0≤0:=by omega
private theorem _w103 (x0:ℤ) :(-3)+(-4)*((x0)/4)+x0≤0:=by omega
private theorem _w104 {x0 x1 x2 x3 x4:ℤ} (h0:x0≤x1∧(2*x0≤x2+x1∨2*x0≤x1+x3)∧(5*x0≤4*x1∨2*x0≤x2+x1)∧(x2≤x1+x3∨x2=2*x0+x4 - x1)∧x2≤2*x1+x3) :x0+(-1)*x1≤0:=by omega
private theorem _w105 {x0 x1 x2 x3 x4:ℤ} (h0:x0≤x1∧(2*x0≤x2+x1∨2*x0≤x1+x3)∧(5*x0≤4*x1∨2*x0≤x2+x1)∧(x2≤x1+x3∨x2=2*x0+x4 - x1)∧x2≤2*x1+x3) :(-1)*x3+(-2)*x1+x2≤0:=by omega
private theorem _w106 {x0:ℤ} (h0:4≤x0) (h1:8∣x0) :(1)+(-1)*((x0)/8)≤0:=by omega
private theorem _w107 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:ℤ} (h0:x0=x1 - x2∧x3≤x4+x3%2∧(x5=1→2≤x1)∧x6=0∧0<x3∧(x7+2*x8≤4*x3+x1+x2∨2*x8≤2*(4*x3)+x9+x1)) :x7+(2)*x8+(-4)*x3+(-1)*x1+(-1)*x2≤0∨(2)*x8+(-1)*x9+(-8)*x3+(-1)*x1≤0:=by omega
private theorem _w108 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:ℤ} (h0:x0=x1 - x2∧x3≤x4+x3%2∧(x5=1→2≤x1)∧x6=0∧0<x3∧(x7+2*x8≤4*x3+x1+x2∨2*x8≤2*(4*x3)+x9+x1)) :(-1)*x4+(2)*((x3)/2)≤0:=by omega
private theorem _w109 {x0 x1 x2 x3 x4 x5 x6:ℤ} (h0:x0=2*x1+x2 - x3∧x0≤2*x3+x4 - 4*x5∧5*x0≤4*x1+4*x3 - 2*x6+5*x4+2∧(x5=1→x2=1)) :x2+(2)*x1+(-1)*x3+(-1)*x0≤0:=by omega
private theorem _w110 {x0 x1 x2 x3 x4 x5 x6:ℤ} (h0:x0=2*x1+x2 - x3∧x0≤2*x3+x4 - 4*x5∧5*x0≤4*x1+4*x3 - 2*x6+5*x4+2∧(x5=1→x2=1)) :(-1)*x2+(-2)*x1+x3+x0≤0:=by omega
private theorem _w111 {x0 x1 x2 x3 x4 x5 x6:ℤ} (h0:x0=2*x1+x2 - x3∧x0≤2*x3+x4 - 4*x5∧5*x0≤4*x1+4*x3 - 2*x6+5*x4+2∧(x5=1→x2=1)) :(-1)*x4+(-2)*x3+(4)*x5+x0≤0:=by omega
private theorem _w112 {x0 x1 x2 x3 x4 x5 x6:ℤ} (h0:x0=2*x1+x2 - x3∧x0≤2*x3+x4 - 4*x5∧5*x0≤4*x1+4*x3 - 2*x6+5*x4+2∧(x5=1→x2=1)) :(-2)+(2)*x6+(-4)*x1+(-5)*x4+(-4)*x3+(5)*x0≤0:=by omega
private theorem _w113 {x0 x1 x2 x3 x4 x5 x6:ℤ} (h0:x0=2*x1+x2 - x3∧x0≤2*x3+x4 - 4*x5∧5*x0≤4*x1+4*x3 - 2*x6+5*x4+2∧(x5=1→x2=1)) (h1:0≤x4) (h2:x4+x5≤1) (h3:0≤x5) :x5≤0∨(1)+(-1)*x2≤0:=by omega
private theorem _w114 {x0 x1 x2 x3 x4:ℤ} (h0:x0=x1+x2 - x3+x4) :0≤(-1)*x2+x3+(-1)*x4+(-1)*x1+x0:=by omega
private theorem _w117 {x0 x1 x2:ℤ} (h0:x0+2*x1=x2) :0≤x2+(-1)*x0+(-2)*x1:=by omega
private theorem _w118 {x0 x1 x2:ℤ} (h0:x0+2*x1=x2) :0≤(-1)*x2+x0+(2)*x1:=by omega
private theorem _w119 {x0 x1 x2 x3:ℤ} (h0:x0+x1=2*x2+x3) :0≤x0+x1+(-2)*x2+(-1)*x3:=by omega
private theorem _w120 (x0 x1:ℤ) :0≤(-1)*x0+x1+(-2)*((x1-x0)/2):=by omega
private theorem _w121 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:ℤ} (h0:(x0+x1=x2+x3+2*x4 - x5 - x6+4*x7 - x8 - x9∧x0+x1≤x10+x4)∨(x10+x4=x0+x1∧x0+x1≤x2+x3+2*x4 - x5 - x6+4*x7 - x8 - x9)∨(x10+x4=x2+x3+2*x4 - x5 - x6+4*x7 - x8 - x9∧x2+x3+2*x4 - x5 - x6+4*x7 - x8 - x9≤x0+x1)) :(0≤(-1)*x4+x1+x0+(-1)*x10∨0≤x6+x8+x5+(-2)*x4+(-1)*x3+(-1)*x2+x1+x0+(-4)*x7+x9):=by omega
private theorem _w122 {x0 x1 x2:ℤ} (h0: -((x0+x1)%4)≤x2) :0≤x2+(3):=by omega
private theorem _w123 (x0:ℤ) :0≤(-1)*x0+(4)*(x0/4)+(3):=by omega
private theorem _w124 (x0:ℤ) :(0≤(-1)*(x0/16)∨0≤(x0/16)+(-1)):=by omega
private theorem _w125 {x0 x1 x2 x3:ℤ} (h0:x0=0→x1=1→x2+x3=0) (h1:x0=0) (h2:x1≤1) :(0≤(-1)*x1∨0≤(-1)*x2+(-1)*x3):=by omega
private theorem _w126 {x0:ℤ} (h0:x0≤8∨248≤x0) :(0≤(-1)*x0+(8)∨0≤x0+(-248)):=by omega
private theorem _w127 {x0 x1 x2 x3 x4 x5:ℤ} (h0:0<x0→x1=1→0<x2→x3=0→x4=0→1≤x5) (h1:0<x0) (h2:x1≤1) (h3:0≤x3) (h4:0≤x4) :(0≤(-1)*x1∨(0≤(-1)*x2∨(0≤x3+(-1)∨(0≤x4+(-1)∨0≤x5+(-1))))):=by omega
private theorem _w128 {x0 x1:ℤ} (h0:¬(x0=1∧x1=1)) :x0≤0∨2≤x0∨x1≤0∨2≤x1:=by omega
private theorem _w129 {x0 x1 x2:ℤ} (h0: -((x0-x1)%4)≤x2) :4*((x0-x1)/4)≤x0-x1∧x0-x1≤4*((x0-x1)/4)+3∧4*((x0-x1)/4)-x0+x1≤x2:=by omega
private theorem _w130 {x0 x1 x2 x3:ℤ} (h0:x0=1→x1=1∧2≤x2) (h1:x3+x0≤1) (h2:0≤x3) (h3:0≤x0) :x0≤0∨x1≤1∧1≤x1∧2≤x2:=by omega
private theorem _w131 {x0 x1 x2 x3:ℤ} (h0: -x0-(x1+x2)%2≤x3) (h1:(x1+x2)%4≤1) : -x0-x1-x2+4*((x1+x2)/4)≤x3:=by omega
private theorem _w132 {x0:ℤ} (h0:4≤x0) (h1:64∣x0) :64≤x0:=by omega
private theorem _w133 {x0 x1 x2:ℤ} (h0:x0≤0∨x1≤x0) (h1:4*x2=x1) (h2:4≤x0) :4*x2≤x0:=by omega
private theorem _w134 {x0:ℤ} (h0:0≤x0) (h1:x0≤1) :x0≤0∧(-1)*x0≤0∨(-1)+x0≤0∧(1)+(-1)*x0≤0:=by omega
private theorem _w156 {x0 x1 x2 x3:ℤ} (h0:x0+x1=2*x2+x3) :0≤(-1)*x0+(-1)*x1+(2)*x2+x3:=by omega
private theorem _w157 {x0 x1:ℤ} (h0:(x0-x1)%2=0) :0≤x1+(-1)*x0+(2)*((x0-x1)/2):=by omega
private theorem _w158 {x0 x1:ℤ} (h0:(x0-x1)%2=0) :0≤(-1)*x1+x0+(-2)*((x0-x1)/2):=by omega
private theorem _w159 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:ℤ} (h0:(x0+x1=x2+x3+2*x4 - x5 - x6+4*x7 - x8 - x9∧x0+x1≤x10+x4)∨(x10+x4=x0+x1∧x0+x1≤x2+x3+2*x4 - x5 - x6+4*x7 - x8 - x9)∨(x10+x4=x2+x3+2*x4 - x5 - x6+4*x7 - x8 - x9∧x2+x3+2*x4 - x5 - x6+4*x7 - x8 - x9≤x0+x1)) :(0≤x6+x8+x5+(-1)*x4+(-1)*x3+(-1)*x2+(-4)*x7+x9+x10∨0≤x4+(-1)*x1+(-1)*x0+x10):=by omega
private theorem _w160 {x0:ℤ} (h0:16∣x0) :0≤x0+(-16)*(x0/16):=by omega
private theorem _w161 {x0:ℤ} (h0:16∣x0) :0≤(-1)*x0+(16)*(x0/16):=by omega
private theorem _w162 {x0 x1 x2:ℤ} (h0:x0=1→x1=1) (h1:x2+x0≤1) (h2:0≤x2) (h3:0≤x1) :0≤(-1)*x0+x1:=by omega
private theorem _w163 (x0 x1:ℤ) :0≤(-1)*x0+(-1)*x1+(4)*((x0+x1)/4)+(3):=by omega
private theorem _w164 {x0:ℤ} (h0:4≤x0) (h1:16∣x0) :0≤x0+(-16):=by omega
private theorem _w165 {x0 x1:ℤ} (h0: -x0 - 1≤x1) :0≤x0+x1+(1):=by omega
private theorem _w166 {x0:ℤ} (h0:8∣x0) :0≤x0+(-16)*(x0/16):=by omega
private theorem _w167 (x0:ℤ) :0≤x0+(-4)*(x0/4):=by omega
private theorem _w168 {x0 x1 x2:ℤ} (h0:x0=8→0<x1→x1%4=1→0≤x2) :(0≤(-1)*x0+(7)∨(0≤x0+(-9)∨(0≤(-1)*x1∨(0≤(-1)*x1+(4)*(x1/4)∨(0≤x1+(-4)*(x1/4)+(-2)∨0≤x2))))):=by omega
private theorem _w169 {x0 x1:ℤ} (h0:x0≤8*x1+24) :0≤(-1)*x0+(8)*x1+(24):=by omega
private theorem _w170 (x0:ℤ) :(0≤(-1)*(x0/2)∨0≤(x0/2)+(-1)):=by omega
private theorem _w171 (x0:ℤ) :(0≤(-1)*(x0/4)+(1)∨0≤(x0/4)+(-2)):=by omega
private theorem _w172 (x0:ℤ) :(0≤(-1)*(x0/2)+(1)∨0≤(x0/2)+(-2)):=by omega
private theorem _w173 (x0:ℤ) :(0≤(-1)*(x0/4)∨0≤(x0/4)+(-1)):=by omega
private theorem _w174 (x0:ℤ) :(0≤(-1)*x0+(4)∨0≤x0+(-5)):=by omega
private theorem _w175 (x0:ℤ) :(0≤(-1)*(x0/2)+(2)∨0≤(x0/2)+(-3)):=by omega
private theorem _w176 {x0:ℤ} (h0: -2≤x0) :0≤x0+(2):=by omega
private theorem _w177 {x0:ℤ} (x1:ℤ) (h0:8∣x0) :0≤(4)*((x1-x0/2)/4)+(-1)*(x1-x0/2)+(3):=by omega
private theorem _w178 {x0 x1 x2 x3:ℤ} (h0:x0=0→x1%4=0→0≤x2) (h1:x0=0) (h2:8∣x3) :(0≤(-4)*((x1-x3/2)/4)+(x1-x3/2)+(-1)∨0≤x2):=by omega
private theorem _w179 {x0:ℤ} (x1:ℤ) (h0:8∣x0) :0≤(-2)*((x1-x0/2)/2)+(x1-x0/2):=by omega
private theorem _w180 {x0:ℤ} (x1:ℤ) (h0:8∣x0) :0≤(2)*((x1-x0/2)/2)+(-1)*(x1-x0/2)+(1):=by omega
private theorem _w181 {x0 x1 x2:ℤ} (h0:x0=1→x1=1) (h1:0≤x2) (h2:x2+x0≤1) :(0≤(-1)*x0∨0≤(-1)*x1+(1)):=by omega
private theorem _w182 {x0:ℤ} (h0:8∣x0) :0≤(-1)*x0+(8)*(x0/8):=by omega
private theorem _w183 {x0 x1:ℤ} (h0: -(x0%2)≤x1) :(0≤x1∨0≤x0+(-2)*(x0/2)+(-1)):=by omega
private theorem _w184 {x0 x1 x2:ℤ} (h0:0<x0→x1≤x2) (h1:0<x0) :0≤(-1)*x1+x2:=by omega
private theorem _w185 (x0 x1:ℤ) :(0≤(-1)*((x0-x1)/2)+(-1)∨0≤((x0-x1)/2)):=by omega
private theorem _w186 {x0:ℤ} (h0:0≤x0) :(0≤(-1)*x0∨0≤x0+(-1)):=by omega
private theorem _w187 {x0 x1 x2 x3 x4:ℤ} (h0:2*x0=x1+x2 - x3+x4) (h1:8∣x1) :2*(x0-x1/2)≤x2-x3+x4∧x2-x3+x4≤2*(x0-x1/2):=by omega
private theorem _w188 {x0 x1 x2:ℤ} (h0:x0=1→x1=1) (h1:0≤x2) (h2:x2+x0≤1) :x0≤0∨x1≤1∧1≤x1:=by omega
private theorem _w189 {x0:ℤ} (x1:ℤ) (h0:8∣x0) :4*((x1-x0/2)/4)≤(x1-x0/2)∧(x1-x0/2)≤4*((x1-x0/2)/4)+3:=by omega
private theorem _w190 {x0 x1 x2:ℤ} (h0:x0%4=0→ -1≤x1) (h1:8∣x2) :1+4*((x0-x2/2)/4)≤(x0-x2/2)∨ -1≤x1:=by omega
private theorem _w191 {x0 x1 x2 x3:ℤ} (h0:x0=0→x1%4=0→0≤x2) (h1:x0=0) (h2:8∣x3) :1+4*((x1-x3/2)/4)≤(x1-x3/2)∨0≤x2:=by omega
private theorem _w192 {x0 x1 x2:ℤ} (h0:x0+2*x1=x2) :x0+2*x1≤x2∧x2≤x0+2*x1:=by omega
private theorem _w193 {x0 x1 x2 x3:ℤ} (h0:x0+x1=2*x2+x3) :x0+x1≤2*x2+x3∧2*x2+x3≤x0+x1:=by omega
private theorem _w194 {x0:ℤ} (h0:16∣x0) :16*(x0/16)≤x0∧x0≤16*(x0/16):=by omega
private theorem _w195 {x0 x1:ℤ} (h0:(x0-x1)%4≤1) :4*((x0-x1)/4)≤x0-x1∧x0-x1≤4*((x0-x1)/4)+1:=by omega
private theorem _w196 {x0:ℤ} (h0:x0=16∨x0=32∨64≤x0) :x0≤16∨32≤x0∧x0≤32∨64≤x0:=by omega
private theorem _w197 (x0 x1:ℤ) :(-1)*x0+(2)*((x0+(-1)*x1)/2)+x1≤0∧x0+(-2)*((x0+(-1)*x1)/2)+(-1)*x1≤0∨(1)+(-1)*x0+(2)*((x0+(-1)*x1)/2)+x1≤0∧(-1)+x0+(-2)*((x0+(-1)*x1)/2)+(-1)*x1≤0:=by omega
private theorem _w198 (x0:ℤ) :(-5)+((x0)/2)≤0∨(6)+(-1)*((x0)/2)≤0:=by omega
private theorem _w199 {x0 x1 x2 x3:ℤ} (h0:x0≤x1+x2+x3∨x3 - x0+x1≤x2) :(0≤x3+(-1)*x0+x1+x2∨0≤(-1)*x3+x0+(-1)*x1+x2):=by omega
private theorem _w200 {x0 x1 x2 x3:ℤ} (h0:(x0+x1)%4≤1) (h1: -((x0+x1)%2)≤x2) (h2:32∣x3) :0≤x0+(-1)*x3+x1+x2+(-4)*((x0+x1-x3)/4):=by omega
private theorem _w201 {x0 x1 x2:ℤ} (h0: -((x0+x1)%4)≤x2) :0≤x0+x1+x2+(-4)*((x0+x1)/4):=by omega
private theorem _w202 {x0:ℤ} (h0:x0%2=0) :0≤x0+(-2)*(x0/2):=by omega
private theorem _w203 {x0:ℤ} (h0:x0%2=0) :0≤(-1)*x0+(2)*(x0/2):=by omega
private theorem _w204 {x0 x1 x2:ℤ} (h0:0<x0→x0<x1→x0%2=1→x2= -x0 - 1) :(0≤(-1)*x0∨(0≤(-1)*x1+x0∨(0≤(-1)*x0+(2)*(x0/2)∨0≤(-1)*x0+(-1)*x2+(-1)))):=by omega
end ProximityPrize.SubmissionBinaryLower.CutSum76G
open ProximityPrize.SubmissionBinaryLower.CutSum76G
section
set_option linter.all false
set_option maxHeartbeats 35000000
set_option maxRecDepth 8000
section
set_option linter.all false
set_option maxHeartbeats 35000000
set_option maxRecDepth 8000

set_option maxHeartbeats 35000000
set_option maxRecDepth 8000

set_option maxHeartbeats 35000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
namespace UP9P0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 22 (_B 11 (_B 5 (_B 2 (_P 0 _uf1 _uf9) (_Y 2 _uf6 _uf2 _uf5)) (_B 8 (_Y 5 _uf13 _uf27 _uf0) (_Y 8 _uf97 _uf98 _uf3))) (_B 16 (_B 13 (_P 11 (_up (_a (_a (_a _v3 _em2) _v6) _em40)) (_up (_a (_a (_a _em3 _v4) _em8) _em34))) (_Y 13 _uf67 _uf31 _uf47)) (_B 19 (_Y 16 _uf48 _uf49 _uf17) (_Y 19 _uf68 _uf136 _uf69)))) (_B 33 (_B 27 (_B 24 (_P 22 _uf99 _uf100) (_Y 24 (_up (_a _v10 (_n 2))) (_up (_a (_a _em41 _em5) (_n 3))) _uf228)) (_B 30 (_Y 27 (_ud (_up (_a (_a _em89 _v15) (_n (-1)))) (_up _v10)) (_ud (_up (_a (_a _em41 _em5) (_n 2))) (_up (_a _v10 (_n 1)))) _uf4) (_Y 30 (_up (_a _em53 _v15)) (_up (_a (_a _em24 _em5) (_n 1))) (_up _v16)))) (_B 39 (_B 36 (_Y 33 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-280) _v0) (_m 88 _v1)) (_m 199 _v2)) _em67) (_m (-75) _v4)) (_m 167 _v5)) _em68) (_m 52 _v7)) (_m (-56) _v9)) (_m (-64) _v10)) (_m (-208) _v13)) (_m (-33) _v16)) (_n (-1)))) _uf119 _uf137) (_Y 36 _uf70 _uf10 _uf71)) (_B 42 (_Y 39 _uf55 _uf120 _uf138) (_Y 42 _uf299 _uf300 _uf301)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 34 (_Uc 0x32fb2a5c08086) (_Ud 35 (_Uc 0x1bb74dbc17086) (_Ud 20 (_Ud 27 (_Uc 0x13112a44c12944804c44a113103f181d4f74a1d12b469c8af30cc212060c303a216891923ea579bfe7a3951e109230a832afd67d5afce45798660884618540c303a9f6bf3a24648fafc6a579866088491854120581fa4a0242d5c322bc90f3dfcf774dcc510e91183872865448d187333c90f8fecf478ffd41f4dcc212861064682aac8af8fecf475f7d22f4dcc211c627103f4dbc90f9b1cf8760b73a83e7bd81c48c4c065b9cf7b4dbccbb22bc90f3ddd373a60e9b97894a18940e090) (_Uc 0x12468b3a30f24b8a108a3198e7f1a2cf24a8b6e284230c3412468ffa086e29966108a30a824e12468ffafcee29966088451854127058130655fad10f247cf47410d4af32cc2120646ad0c3570e4037ffd7df44bc161c612b4a410646827053925053d1957eb442d10f247cf4752bccb308481937746ad10b7ffcf47508c2718612b4a4270539250541957eb3ead7e7714cb3044230c5559f56e2afbe917a6e6108c31382a06181d4fb5f9e49443c91f5f8f30fcf9388c9185416048)) (_Ud 27 (_Uc 0x12c44a91304a51204b112844c1957eb448c91f3d1d7e752bcc33044240c240b03f494032a2ce891a30e667921e9bda6e610d3118388284191a11514fd1ff22be003246c510e21418a243d91f40fcf874dec0e1462b04c331c8af243dcd73dfcf774dcc510e91183872894195187571cccf243e3ff875d41f4dcc21246430e4035f7d923b47d22f44bc2c1c6271155b9cf7b499d36f32ed5c7333f31bcc5e57978a8a18a81fb503f4dbc90f9b1cf87430cf7b900d6e7507c0e286260b01064680cb739ef69b79976ae3999e4879eee9b9d3074dcbc4a58c4a65fe6ff83e10caabe626150431404858a7e457afdf001923628871060c5207e9b7afdec8f9f0ec16e7507cf7b038918ac2a0700e090) (_Uc 0x151453d16065442d187443c91f3d1d4af32cc21206442d3775f7d9e75f8c251462704191a054194fab410d187714cb3084618653ead7e7461dc532cc1108c30b020c8d0861c80768fafbe917b3ce0a8c30832341382a0fe22a0a8a32a2568d3a30ee2a35654784238c2c06570d10b461d10f247d4af46acf472a3c21286150653ead043461dc546aca8f084718653ead7e7461dc546aca8f044238c2c0a83f88a832a30ee2c7fe945c3aea0fa6e6109030f9629fb8abefa45f0eb84230c4e0fda81fa6df3639f0e945a1867bdc806b73a83e071431305814820c8d01c198e7f1b8ae6bc92288621b070a50bfe303b8ae6bc92288621b070a50902ff9ef6ae1a7b6a7fa5069b9b8b4c1d3656252460e094)))))
  h (by decide +kernel)
end UP9P0
namespace UP9P1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 26 (_B 13 (_B 6 (_B 3 (_Y 0 _uf1 _uf4 _uf9) (_Y 3 _uf6 _uf2 _uf7)) (_B 9 (_Y 6 _uf5 _uf0 _uf139) (_Q 9 _uf140 _uf14 _uf72 _uf73))) (_B 19 (_B 16 (_Y 13 _uf11 (_up (_a (_a _v10 _v11) _em40)) (_up (_a _v10 _em40))) (_Y 16 (_up (_a (_a _em4 _em34) (_n 1))) _uf302 _uf28)) (_B 22 (_Y 19 _uf12 _uf8 _uf50) (_Q 22 _uf74 _uf229 (_ud (_up (_a (_a _v0 _v4) _em8)) (_up (_a (_a (_a _v4 _v6) _em26) _em6))) _uf230)))) (_B 39 (_B 32 (_B 29 (_Y 26 _uf141 (_up (_a (_a _v5 _em4) _em59)) (_up (_a (_a (_a _em1 _v10) _em52) (_n 3)))) (_Y 29 _uf75 _uf34 (_up (_a _v10 _em83)))) (_B 35 (_Y 32 (_up (_a (_a _em4 _em33) (_n 3))) (_ud (_up (_a _em0 (_n 7))) (_ud (_up (_a _v7 (_n (-9)))) (_ud (_up _em4) (_ud (_up (_a _em4 _em33)) (_ud (_up (_a (_a _v10 _em83) (_n (-2)))) (_up _v12)))))) _uf142) (_Q 35 (_ud (_up (_a (_a _v10 _em83) (_n (-1)))) (_up (_a (_a _em0 (_m 8 _v12)) (_n 16)))) (_up _v18) (_ud (_up _em3) (_ud (_up (_a _v4 (_n (-16)))) (_ud (_up _em2) (_ud (_up (_a _v5 (_n (-1)))) (_ud (_up (_a _em0 (_n 7))) (_ud (_up (_a _v7 (_n (-9)))) (_ud (_up _em6) (_ud (_up (_a _v8 (_n (-2)))) (_up (_a _v18 (_n (-1)))))))))))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-280) _v0) (_m 88 _v1)) (_m 199 _v2)) _em67) (_m (-75) _v4)) (_m (-32) _v5)) _em68) (_m 52 _v7)) (_m (-56) _v11)) (_m (-64) _v12)) (_m (-208) _v14)) (_m (-33) _v18)) (_n (-1))))))) (_B 45 (_B 42 (_Y 39 _uf231 _uf232 _uf143) (_Y 42 _uf101 _uf233 _uf303)) (_B 48 (_Y 45 (_ud (_up (_a _em11 (_n (-2)))) (_up (_a _v17 (_n 1)))) _uf10 _uf89) (_Q 48 _uf144 _uf234 _uf304 _uf305)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 23 (_Uc 0xfc67dbaa06c3fa84ebb19e8e7fba6fe5578be6689b58f82cb280c128079d083f59f56a59b5668899efed5ba0369479fcec3f9f26131a30e84a0f324a74a36d8d3e557a51e130a30c22521283129283f1958634f955e94784c28c3f19586bb19e8e5578fde94784c38c52018250128296929d28db7003a6fe5578be6130c312822c928107eb3ead4b36acd55b3dfdab7406d28f3f9d87f3e4c263461e3a5153d1a72abcab309851808d1609c) (_Ud 17 (_Uc 0x3f19f6ea81b0fea13aec67a3a7b6a11a5069bf8be6689a444e1430a0304a01e7420fd67d5a7b6d59a2267bfb56e80da51e7f3b0fe7c984c68c3a1283cc929d28db634fa7b67bfa51e130c30c22521283129283f1958634fa7b67bfa51e130c30fc6561aec67a3a7b67bf8fde94784c40c52018250128296929d28db7003a7b67bfa6fe2f984c38c4a08b24a041facfab4f6dab3556cf7f6add01b4a3cfe761fcf93098d1878e9454f469d3db3dfcab309861808d1609c) (_Ud 17 (_Ud 42 (_Ud 22 (_Ud 39 (_Uc 0x8d) (_Ud 37 (_Uc 0x45d) (_Ud 37 (_Uc 0x75b1b6e0074dfc5f3480d67b3dfc513620c20a) (_Ud 37 (_Uc 0x52d) (_Ud 37 (_Uc 0x1f8cac31a7d7f73dfd28f044c30c3f19586bb19e8e3f7afee7bfa51e0898818a40304a0) (_Uc 0x3ad9feea818d3e947c81e8d79efe289b10610506da111333f6c6df444d28f540d7635f8d383903d1af3e4cf7f144d8830e2820ba889a036a818fde7d5a51ef179fa697ba83e131831583a148060940230981d28a9e7d5afee7bfb566aafaa0608988187e33eddbbf540d67f78dd42b5d9cff73dfd12f4dfc5f309ba8f85cd287e33edd113406d50378dd42b3dfd12fb49c5f3344d86270a9650e8422406b3f9eb6ae384220c422cfe7adab8e10863109d29feea818d3ebfb9efe94782261c61854a421034121167f6aecf5b571c201062f0b4e9454f3ead7f73dfdab3557cfe7044c40c100ba424cfb7406cfe71fbcfab5fdd28fcc9dab7b48edf978bcc18a42103a11e848c21074d2102011854a42103412107f52f00492b0299180940a3494080461129094189494)))))) (_Uc 0x74a2a7a34ebfb9efe5598226186)) (_Uc 0x748499f6e80d9fce82fa3b67bfa25f6938be6689b0c4e152ca)) (_Ud 49 (_Ud 22 (_Ud 35 (_Uc 0x3ad8a9e36faabea818f0e289b1060c50ff23ad9feea818d3e947b576b3d9efe289b10610506da105d444d01b540c7ef3ead28f6aed67b4bdd41f098c18742900c1280461300bc2107a121187f436c2108621075b3fdd5031a7d28f1e1c513620c18a1854a42103412102711e84841d34840f94615290840d04841fd4bc0124ac0a646025028d2503e51844a425062525020ba5618d3e9478f0e289b1060c504174ac35d8cf471fbd28f1e1c513620c20a2900c12809414b4941d6c6db801d37f17cc787144d88306289411749402349c) (_Uc 0xeb62a78dbe979aa063c38a26c41831482fa5267e983e18c1388742420e9a420eb67fbb9d636fa5e67f38f0e289b1060e51081a090888a2662a78dbe9799fce9c1b576b3d9f267bf8a26c4185945e1515c8ba7edb5669799fcef19bc5e7239eee689b488c305145674a2a7b5669799fce7bfa34e135036181ca18094e9454f1b7d2f33f9e4072abc261c625075b1b6e6cf1b7d2f31e1c513620c18a25062525020ba7ed8dbe97995863c38a26c4183944a0a5a4a0eb636dc00e9bfb5669798f0e289b1060e5128307a1267ed9f56e73b5669799fcee6fa5de2898a1894)) (_Uc 0x74a2a7a34f6959efe559c226186)) (_Uc 0x747dba036ddf9fcf007a1b67c99efe897a6fe2f984dd47c2e615d28db634fda567bfa51f0898618f5b3edc6db1fbd28f803e413cccd18bccbdab73e4d9137e1181cc2820fd636fa22680da51e7f3c01f209e656d5b9f26131831983078fd67d59567007a1b67c9cda6e6da5de2898a18c829074)))))
  h (by decide +kernel)
end UP9P1
namespace UP9P2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 10 (_B 5 (_B 2 (_P 0 _uf1 _uf9) (_Y 2 _uf6 _uf7 _uf13)) (_B 7 (_P 5 _uf0 _uf3) (_Y 7 _uf28 _uf8 _uf56))) (_B 15 (_B 12 (_P 10 _uf121 (_up (_a _v9 (_n (-1))))) (_Y 12 _uf122 (_up (_a _v7 (_m (-16) _v12))) _uf145)) (_B 17 (_P 15 _uf306 _uf307) (_Y 17 _uf51 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-280) _v0) (_m 88 _v1)) (_m 199 _v2)) _em67) (_m (-75) _v4)) (_m (-32) _v5)) _em68) (_m 52 _v7)) (_m (-56) _v10)) (_m (-64) _v11)) (_m (-208) _v12)) (_m (-33) _v13)) (_n (-1)))) _uf71))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0xcab3bc770edadd74c7e67f009e6767cbaba6284b10496506559de3b876d3875baf337620e013574c509620928a0cab3b2570edb24e80f9eef0099f2eb75aba6284b104965080260f8eab3aac6c959f5ec939f2eb75aba67a3c026684bf0f830b2830)
  h (by decide +kernel)
end UP9P2
namespace UP9P3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 37 (_B 18 (_B 9 (_B 4 (_Q 0 _uf1 _uf4 _uf9 _uf6) (_B 6 (_P 4 _uf2 _uf7) (_Y 6 _uf5 _uf0 _uf139))) (_B 13 (_Q 9 _uf140 _uf3 _uf14 _uf72) (_B 15 (_P 13 _uf73 _uf11) (_Y 15 _uf123 _uf235 _uf124)))) (_B 27 (_B 22 (_Q 18 _uf28 (_up (_a _v7 (_m (-8) _v15))) _uf309 _uf12) (_B 24 (_P 22 _uf8 _uf102) (_Y 24 _uf52 _uf53 _uf57))) (_B 32 (_B 29 (_P 27 _uf75 _uf34) (_Y 29 _uf230 _uf141 _uf310)) (_B 34 (_P 32 (_up (_a (_a (_a _em1 _v10) _em42) (_n 3))) (_up (_a _v10 _em59))) (_Y 34 _uf236 _uf312 _uf142))))) (_B 55 (_B 46 (_B 41 (_Q 37 (_ud (_up (_a (_a _v10 _em59) (_n (-1)))) (_up (_a (_a _em0 (_m 8 _v12)) (_n 16)))) (_up _v19) (_ud (_up _em3) (_ud (_up (_a _v4 (_n (-16)))) (_ud (_up _em2) (_ud (_up (_a _v5 (_n (-1)))) (_ud (_up (_a _em0 (_n 7))) (_ud (_up (_a _v7 (_n (-9)))) (_ud (_up _em6) (_ud (_up (_a _v8 (_n (-2)))) (_up (_a _v19 (_n (-1)))))))))))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-280) _v0) (_m 88 _v1)) (_m 199 _v2)) _em67) (_m (-75) _v4)) (_m (-32) _v5)) _em68) (_m 52 _v7)) (_m (-56) _v11)) (_m (-64) _v12)) (_m (-208) _v14)) (_m (-33) _v19)) (_n (-1))))) (_B 43 (_P 41 _uf125 _uf237) (_Y 43 _uf238 _uf126 _uf101))) (_B 50 (_Q 46 _uf232 _uf239 _uf15 _uf89) (_B 52 (_P 50 _uf10 _uf143) (_Y 52 _uf240 _uf303 _uf144)))) (_B 64 (_B 59 (_Q 55 _uf146 (_ud (_up (_a _em8 (_n 12))) (_up (_a _v6 (_n (-13))))) _uf304 (_ud (_up (_a _em8 (_n 11))) (_up (_a _v6 (_n (-12)))))) (_B 61 (_P 59 _uf305 _uf314) (_Y 61 (_ud (_up (_a _em12 (_n 4))) (_up (_a _v16 (_n (-5))))) _uf241 _uf234))) (_B 69 (_B 66 (_P 64 (_ud (_up (_a _em3 (_n 10))) (_up (_a _v3 (_n (-11))))) (_ud (_up (_a _em8 (_n 21))) (_up (_a _v6 (_n (-22)))))) (_Y 66 (_ud (_up (_a _em3 (_n 11))) (_up (_a _v3 (_n (-12))))) _uf315 (_ud (_up (_a _em12 (_n 6))) (_up (_a _v16 (_n (-7))))))) (_B 71 (_P 69 _uf316 (_ud (_up (_a _em7 (_n 7))) (_up (_a _v13 (_n (-8)))))) (_Y 71 _uf127 (_ud (_up (_a _em3 (_n 15))) (_up (_a _v3 (_n (-16))))) _uf317))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 41 (_Uc 0x5519fb67e5cba84bb10e2adb3d67cda0be81ba22e7cb85068c901a1be7d184218d38a1fb720bb78684bb10e2ada4067d1a1fe9778a2830615848c2f8cfdb621c55b50bdabf43fcf3701c8188c64bd42b08c2188c2f8de43621c55b480cfa343fcf3701c8188c13848c2f8cfdb621c55b78fd6ef43fcf3701c818b02b0a8) (_Ud 45 (_Uc 0x15c95ae49f8ad691d9b5e68a3488c303142c9f970f9a9768b5cdb686de330f79e8eb419f7e08a2408c2e614a4aa1e9c5a97649f8fa78cc3deaeb85048c360c1e7bd9f96a5d8fa736d932ae5a477373a5dfa85141831b15c943f6e5d52ee6d7315cd146911860728c444631f7e84b927f8cbc8e48d8a28c41a41462c6425dac324fd16b5dbc91b541e5d0451d17069451c7e7edcba84bb58649faed73719f0ec2a5de28a0b18c83509c444617425e41b1f4e6db264aafd491d85050d5c943f6e5d425e6d7315cd146911860728c4270859270fdb09c1189c52509787acfbf24fc7d3c64f7f145188348289c45acf5b3d1c270c6271112b5e1e724fc9961528348ec914103138307883f6e5d425d7df1f4d5cb4bbc5141231386615ae49fade74c99c5dbcf879b7d5d7541e5d045058dfe8ac6871cdb686daede7a3c3c6b41a5dea83cba88a0c18d00488fdb24fd6f35dacf87614f3701c918c83e3ca1fb72ea12eb79956f36b98ae7fd9a289913860a28c48088fdb24fcaa7615cef3cdc07206300b8) (_Ud 46 (_Ud 43 (_Ud 44 (_Uc 0x6a5) (_Ud 47 (_Ud 39 (_Uc 0x157cf5b3decfdb3f2e5d425d7df48bd083622d9ef3e5c28346) (_Ud 39 (_Uc 0x16f348427086) (_Ud 39 (_Uc 0x438cf5b3d1c270c6) (_Ud 39 (_Uc 0x105164fcb87cd09787aeb573dd1372654b3445d3df48ec9141a3043f2d50f425e1ebad505f2b4c99806d11748ec28306480dcf73e8d68709c418a81b0cc) (_Ud 39 (_Uc 0x3f6c27046) (_Ud 39 (_Uc 0x1052164cc) (_Ud 39 (_Uc 0x1054446176f0d097906eb567bdcf744dcf972654b3445c2834624bc617425e41bad592f73ec9952cd11748ec282c62307792303d52305312304e1230cc) (_Ud 39 (_Uc 0x87cc270463cfcf93425dac32a9c56b572e1f7387bfa47614163043f2d50f425d0e3417cad35dbcf4726601b445d23b0a0d18cc04d61ade6bb59f0e2b5ab960d0e3025bcd76b3e1c99907c1a1863f2d50f4e2d0976b0eb5417cab7793e01fd4a83cba08a0d18e0047ad9f96871a0be81b932f259e8eb4183450c6e1987edb586b79b9debb58ab60d0c3180640d808faf3f6dac3480cfa35bcdcf75a1cf87614f3701cc18a8) (_Uc 0x1e7f1a02352ed42f5bbcaa715ad8587dcf9b4a0d23b245068c888c2f0f9a9775aa0be4ca96691db78fa8282c63e4d50f4e2d4bb2adf196f1e99b4451e170d1051f96a87a97682fade6e779f378cb78f6999f0fa81144311868c28c0087e5aa1e9c5c046a5dd6a82fb78f697ea541e5d045068c740d87e5a97682fade74c99cc65e4f907cf87d408a2188c345947e5a976871a0bf4c99c4e2cf47c65e4f807f505060c700af2601c8661fb69019f46b79b9eeb439f0e7d7c046c286e50c54111ea5da85eb77954e2b5b0b0fbaad691d9a282863e4d0ab4e2d4bb2adf196f1e99b4451e170d1051f96855a97682fade6e779f378cb78f6999f0fa81144311868c28c0087e5a1569c5a9775aa0bf8cb78f697ea0a0b18e83f2d0abaf54bb417d6f3c65e4f907cf87d408a2188c345947e5a1569c5a9775aa0be55be32f27c03fa8282c6380579300e42fad0ab4e2dbc352ed2033e8caa7793d5d7541e417045060c2b09187eda85ed5fade6e7bad0e7c3a2614372462303d5231e43480cfa35bcdcf75a1cf8744c286e48c4609c246150660e07c79eb621bc352ec56b792cf374bbd0830a2d0c9451f1e7ad9f26de1a9775a956e4cbc9691785050c6608f208f5b3f2d0e364bdcfb265e4b3d1d683068a18cc2307792303d523047914c4cc2304e1230f8f3d6d0e373dd13773bde4b1f3cf47418c15286300dc))))))))) (_Uc 0x9c56b954f0fda71e2b5b0a977a47628a0919496f0d097438e1fb5dbcf474e3c9943fd2836451e864b2992f87ecf3f4e3c23106230222425d0e350bdabf67bcf975dbcf47265854a0d88f245070cd5f84a08c4a1181ea918298918270918660cc684ba1c6cf7c3f655baed67a3a71e7cb9efea83c82ec478228e8b834e2992f87ed933809c321062506633f6d6f387edcef5dac55b4e3d0ff3cdc07286300c8))) (_Uc 0x8020563437d42b2a9d18b413d117541e417623c9147c361a30a8020563437d9332a9d18b413d117541e5d2451f0d868b2894)) (_Ud 37 (_Ud 51 (_Uc 0x13d492f185e1f3425d92f73ec7d32654b3445d23b0a0b18f5b185d097417f196f1d937462f343d4c8a3f08c0e51410fcb543d38b425d05f1f4f196f1dbcbd4141631d83078ac682f95a63e9e334cbad069778a282463905612a06c231abf0941188c0f548c14c48c13848c1a94b0) (_Uc 0xae44212f217b9e691d9efe8418a28a23e1920a24bcfbf425ed433d1e42b73ce01b3dfd23b345050c8e1e7e21097740cf8790bd0a7572e1f73e6d3df3dfd23b245068c629f262b1ba0769fb267215b9e691d9f0e827a22ec8a2d0f868c291c3cfe1ff5dcdd033e1e0375bbcfaf808d85120a18beb42ad0975dbdd033e1e0375bbe427575d5079741141830e1fe8ac6bb7e6be86dd34e7a3c846b41a5dea83cba88a0c19209c56bc3febb9cbb01baddf01d9f0ec2a5de28a0b19182056baed70ffaee72eba062adc06eb77a1fe9778a2830632114a0509787fd773975d03cd6cc573fecd144c89c30494882184978c2e84baff769db267017a86691dd33688b8228a06c34594a4a12ebfdc06769baddf017a86691de6ae941aa16bf1851487c2c6955c8ac6bfdc0667a3c057017a86691de6a6917ea0a0c19083e2b92b5d7fb80ccf47a67cfa33dfd50748ec51472360d28a3d0fc80205635fedcff3e1ed3b64cd18b413d117541d23b04518170d1a5025d5cff3e1e1ff5dcd5cb068718f3f3f2e023425c56b48edcff156e1f73e6d3df80ae9a3d5317141c346425cab75dbd7fb73fcf87b4dd6ef80bd43348ee9a3575d3df245078c79fb9dee7f9f0f017a8679a783438c10f7b3f2d0ab425d76f5fede473d1e02ba68f34bd4a83a476141e3208600e040f7b158d76f5fede473d1e02b80bd433572d23bcd1d2efd428a0f19003f0aa3158c56b48ee6e3156d9eb3e6cf7f622e02b3e5c28306350f8f3dec5635dac56b48edcff156d9eb3e6cf7f622e02b3e5c28386320f89c56b8ad691db9fe2add33e7d1a1fe9778a282863d0f0)) (_Uc 0x5722109790bdcf3623cf7f420c514511f0c905125e7dfa12f6a19e8f215b9e700d9efec479a28286470208425dd0390bd0a7623c55b4f7cf7fd8b8a3344e1a28a314f7b158dd0390adcf3623f3673dfd0833fef50a28b7230c98523940a12f0ffaee720bb11ee81e6c662b9ff668a2644e1828a4910c24bcfbf425d7fb80ccf4780bd433806cf7f623cd141631f850b8ac6bfdb9ff015a1b67bfabb67fdaa0ec479228c4230c96550284b8ad6c47b9ff4cf98ae7fd9a289913860828f43c059158d0df50ad16b26588f3d1cfbf413d117445120461a2ca13d511185d097417c7d326601b3dff5311e68a0a185612a08c444faf3efd09750bdabf67bcf971f4c99623cf7f14518834c288c0f548c14c48c13848c1a94b02b0cc)))))
  h (by decide +kernel)
end UP9P3

theorem payU9P {o9:ℤ} (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i)
 (hp:HPass g u n ht)
 (hh3:g=0 → u%4=3 → -1 ≤ ht)
 (tl:-2 ≤ tw)
 (tc:-((e-u)%4) ≤ tw)
 (tn:u=0 → 0<n → 4*((e+n)/4)-e ≤ tw)  (src:g=0 → e=1 → i+v=0) (vm:v=1 → a=1) (new9:g≤8*ht+24)
 (four9:4∣u → g≤8*ht+16) (oP:0≤o9) (hit9:0<k → r<16 ∧ 0<r → e=0 → g=8 → a=1 → 1≤o9) :
 0 ≤ (280)*i+(-88)*b+(-199)*v+(92)*k+(75)*r+(-167)*e+(-53)*w+(-52)*g+(28)*(2*D)+(13)*(g-g%16)+(199)*(if 0<g then e else 0)+(64)*ht+(33)*o9 := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩ := hp
 by_contra! bad
 have mZ0 := ii
 have mZ1 := _w39 bi
 have mZ2 := vn
 have mZ3 := _w29 iv
 have mZ4 := _w2 eu
 have mZ5 := rn
 have mZ7 := _w15 so
 have mZ8 := _w16 er
 have mZ9 := _w17 er
 have mZ10 := an
 have mZ13 := _w30 lo
 have mZ23 := _w44 gd
 have mZ29 := bn
 have mZ32 := oP
 have mZ37 := _w51 e
 have mZ45 := en
 have mZ46 := zn
 have mZ47 := _w72 ord
 have mZ48 := _w73 ord
 have mZ49 := _w52 lo
 have mZ50 := _w45 u
 have mZ51 := _w35 u
 have mZ60 := _w166 gd
 have mZ61 : 0 ≤ e + (-1)*u + (-4)*((e-u)/4) := by clear * - tc;omega
 have mZ62 : 0 ≤ (-1)*e + u + (4)*((e-u)/4) + (3) := by clear * - tc;omega
 have mZ65 := _w167 u
 have mZ66 := _w123 u
 have mZ67 := _w168 hs
 have mZ68 := _w169 new9
 have mZ69 : (0 ≤ u + (-4)*(u/4) + (-1) ∨ 0 ≤ (-1)*g + (8)*ht + (16)) := by clear * - four9;omega
 have mZ70 : (0 ≤ (-1)*k ∨ (0 ≤ r + (-16) ∨ (0 ≤ (-1)*r ∨ (0 ≤ e + (-1) ∨ (0 ≤ (-1)*g + (7) ∨ (0 ≤ g + (-9) ∨ (0 ≤ (-1)*a ∨ (0 ≤ a + (-2) ∨ 0 ≤ o9 + (-1))))))))) := by clear * - hit9 en;omega
 have mZ72 := _w170 u
 have mZ73 : (0 ≤ (-1)*((r-e)/2) + (3) ∨ 0 ≤ ((r-e)/2) + (-4)) := by clear * - ii;omega
 have mZ74 := _w124 g
 have mZ75 := _w171 u
 have mZ76 := _w172 u
 have mZ77 : (0 ≤ (-1)*((r-e)/2) + (4) ∨ 0 ≤ ((r-e)/2) + (-5)) := by clear * - ii;omega
 have mZ78 : (0 ≤ (-1)*((e-u)/4) + (-2) ∨ 0 ≤ ((e-u)/4) + (1)) := by clear * - ii;omega
 have mZ79 := _w173 u
 have mZ80 := _w174 k
 have mZ81 := _w175 u
 have mZ82 : (0 ≤ (-1)*k + (6) ∨ 0 ≤ k + (-7)) := by clear * - ii;omega
 have mZ83 : (0 ≤ (-1)*w + (13) ∨ 0 ≤ w + (-14)) := by clear * - ii;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,mode9⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f38 : (0 ≤ (4)*((u-z/2)/4) + (-1)*(u-z/2) + (2) ∨ 0 ≤ ht + (1)) := by clear * - hh3 g0 zd;omega
  have f50 : 0 ≤ (-280)*i + (88)*b + (199)*v + (-92)*k + (-75)*r + (167)*e + (53)*w + (52)*g + (-56)*D + (-64)*ht + (-208)*(g/16) + (-33)*o9 + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  exact UP9P0.cert (_B 16 (_W 0 i b v k r e w g a D ht ((u-z/2)/2) ((r-e)/2) (g/16) ((u-z/2)/4) (u-z/2)) (_L o9)) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,⟨mZ3,mZ4⟩⟩⟩,⟨⟨mZ5,⟨(_w8 ki),mZ7⟩⟩,⟨mZ8,⟨mZ9,mZ10⟩⟩⟩⟩,⟨⟨⟨(_w80 ord zd),(_w81 ord zd)⟩,⟨mZ13,⟨(_w46 sh),(_w53 g0)⟩⟩⟩,⟨⟨(_w13 g0),⟨(_w54 wi),(_w55 z3 vn ii iv)⟩⟩,⟨(_w82 z3 vn ii iv),⟨(_w83 zl),(_w56 mz)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w57 sp),mZ23⟩,⟨(_w176 hl),⟨(_w177 u zd),(_w125 src g0 eu)⟩⟩⟩,⟨⟨(_w178 h0 g0 zd),⟨f38,mZ29⟩⟩,⟨(_w179 u zd),⟨(_w180 u zd),mZ32⟩⟩⟩⟩,⟨⟨⟨f50,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨mZ37,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by clear * - ge;omega
  have mZ53 := _w58 ge gd
  have mZ54 := _w13 zz
  have mZ55 := _w84 ve ii iv en
  have mZ71 : 0 ≤ (-280)*i + (88)*b + (199)*v + (-92)*k + (-75)*r + (-32)*e + (53)*w + (52)*g + (-56)*D + (-64)*ht + (-208)*(g/16) + (-33)*o9 + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  rcases mode9 with far|near|high
  ·have f19 : (0 ≤ i + r + (-1)*w ∨ (0 ≤ (2)*i + r + (-1)*e + (-2)*w + (2)*g ∨ 0 ≤ (10)*i + (8)*r + (-4)*e + (-10)*w + (8)*g + (4))) := by clear * - ml;omega
   have f26 : 0 ≤ r + (-1)*g := by clear * - far;omega
   have f27 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
   have f28 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
   have f29 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ r + w + (-2)*g + (-1)*a) := by clear * - far;omega
   exact UP9P1.cert (_B 16 (_W 0 i b v k r e w g a z u D ht ((r-e)/2) (g/16) (u/2)) (_Y 16 (u/4) ((e-u)/4) o9)) ⟨⟨⟨⟨⟨mZ0,⟨mZ29,mZ1⟩⟩,⟨mZ2,⟨mZ3,mZ45⟩⟩⟩,⟨⟨mZ4,⟨mZ7,mZ8⟩⟩,⟨⟨mZ9,mZ46⟩,⟨mZ47,mZ48⟩⟩⟩⟩,⟨⟨⟨mZ13,⟨mZ49,mZ50⟩⟩,⟨mZ51,⟨f19,mZ53⟩⟩⟩,⟨⟨mZ54,⟨mZ55,f26⟩⟩,⟨⟨f27,f28⟩,⟨f29,mZ60⟩⟩⟩⟩⟩,⟨⟨⟨⟨mZ23,⟨mZ61,mZ62⟩⟩,⟨(_w181 vm ii iv),⟨(_w85 vm ii iv),mZ65⟩⟩⟩,⟨⟨mZ66,⟨mZ67,mZ68⟩⟩,⟨⟨mZ69,mZ32⟩,⟨mZ70,mZ71⟩⟩⟩⟩,⟨⟨⟨mZ72,⟨mZ73,mZ74⟩⟩,⟨mZ75,⟨mZ76,mZ77⟩⟩⟩,⟨⟨mZ78,⟨mZ37,mZ79⟩⟩,⟨⟨mZ80,mZ81⟩,⟨mZ82,mZ83⟩⟩⟩⟩⟩⟩
  ·have f17 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
   have f19 : 0 ≤ i + r + (-1)*g + (2)*D := by clear * - near;omega
   have f22 : 0 ≤ n + (-1) := by clear * - near;omega
   have f23 : (0 ≤ r + w + (-2)*g + (-1)*a + (2)*n ∨ 0 ≤ i + r + (-2)*g + (4)*n) := by clear * - near;omega
   have f33 : 0 ≤ (-1)*n + ht + (2) := by clear * - hn near;omega
   have f34 : (0 ≤ (-1)*n + (3) ∨ 0 ≤ ht + (-3)) := by clear * - hn near;omega
   exact UP9P2.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 a n D ht) (_P 12 (g/16) o9))) ⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,⟨mZ45,mZ5⟩⟩⟩,⟨⟨mZ7,mZ10⟩,⟨mZ53,⟨mZ55,f17⟩⟩⟩⟩,⟨⟨⟨f19,f22⟩,⟨f23,⟨mZ60,mZ23⟩⟩⟩,⟨⟨f33,f34⟩,⟨mZ32,⟨mZ71,mZ74⟩⟩⟩⟩⟩
  ·have f19 : 0 ≤ g + (-8)*(g/8) := by clear * - gd;omega
   have f24 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
   have f25 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
   have f26 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
   have f27 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
   have f28 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
   have f29 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
   exact UP9P3.cert (_B 16 (_W 0 i b v k r e w g a z u D ht ((r-e)/2) (g/16) (g/8)) (_Q 16 (u/2) (u/4) ((e-u)/4) o9)) ⟨⟨⟨⟨⟨⟨mZ0,mZ29⟩,⟨mZ1,mZ2⟩⟩,⟨⟨mZ3,mZ45⟩,⟨mZ4,⟨mZ7,mZ8⟩⟩⟩⟩,⟨⟨⟨mZ9,mZ10⟩,⟨mZ46,mZ47⟩⟩,⟨⟨mZ48,mZ13⟩,⟨mZ49,⟨mZ50,mZ51⟩⟩⟩⟩⟩,⟨⟨⟨⟨mZ53,f19⟩,⟨(_w182 gd),mZ54⟩⟩,⟨⟨mZ55,f24⟩,⟨f25,⟨f26,f27⟩⟩⟩⟩,⟨⟨⟨f28,f29⟩,⟨mZ60,⟨mZ23,mZ61⟩⟩⟩,⟨⟨mZ62,mZ65⟩,⟨mZ66,⟨mZ67,mZ68⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨mZ69,mZ32⟩,⟨mZ70,mZ71⟩⟩,⟨⟨_Tu,mZ81⟩,⟨mZ75,⟨mZ79,mZ76⟩⟩⟩⟩,⟨⟨⟨mZ73,mZ78⟩,⟨_Tu,mZ72⟩⟩,⟨⟨mZ37,mZ74⟩,⟨_Tu,⟨mZ77,mZ80⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨mZ82,_Tu⟩⟩,⟨⟨mZ83,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩⟩

namespace UP9B0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 23 (_B 11 (_B 5 (_B 2 (_P 0 _uf1 _uf4) (_Y 2 _uf9 _uf6 _uf2)) (_B 8 (_Y 5 _uf7 _uf5 _uf13) (_Y 8 _uf27 _uf0 _uf97))) (_B 17 (_B 14 (_Y 11 _uf98 _uf3 (_up (_a (_a (_a _v3 _em2) _v6) _em64))) (_Y 14 (_up (_a (_a (_a _em3 _v4) _em8) _em25)) _uf67 (_up (_a _em53 _v16)))) (_B 20 (_Y 17 (_up (_a (_a _em24 _em12) (_n 1))) _uf31 _uf47) (_Y 20 _uf48 _uf49 _uf17)))) (_B 35 (_B 29 (_B 26 (_Y 23 _uf68 _uf136 (_ud (_up _em22) (_ud (_up (_a (_a _em3 (_m (-2) _v6)) (_n 1))) (_up (_a (_a (_a _em44 _em2) _em13) (_n (-2))))))) (_Y 26 _uf69 _uf99 _uf100)) (_B 32 (_Y 29 (_up (_a (_a _v5 _em35) _em12)) (_up (_a (_a (_a _em1 _em20) _v16) (_n 1))) (_up (_a _v10 (_n 2)))) (_Y 32 (_up (_a (_a _em41 _em12) (_n 3))) (_ud (_up (_a (_a _em89 _v16) (_n (-1)))) (_up _v10)) _uf34))) (_B 41 (_B 38 (_Y 35 _uf228 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em123 (_m 412 _v1)) (_m 857 _v2)) (_m (-350) _v3)) (_m (-372) _v4)) (_m 699 _v5)) (_m 220 _v6)) (_m 253 _v7)) (_m (-378) _v9)) (_m (-171) _v10)) (_m (-1568) _v13)) (_n (-1)))) _uf119) (_Y 38 _uf137 _uf70 _uf120)) (_B 44 (_Y 41 _uf138 _uf10 _uf55) (_Y 44 _uf103 _uf71 _uf318)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 37 (_Uc 0xb51cf3f3cec0a0c6) (_Ud 38 (_Uc 0x18935dcc1c086) (_Ud 24 (_Uc 0x98a34ea59a856bff95fef29e1f99898719d28668d3a96657fa856de7bca787e662620623131469cf9f42bcaff50ade53c3f33130e32628d39f3eaef95fea15bca787f37130e30d82e2627dfa856b45a0ce8579fbec01aade1212315bea15ad167efb276833a5f699bb7a6ab7aef67cd84860c27e960560afa541e7e56fd7a7f59e86a61aadea15bca787e6626246152568b4cdcfc364ed067481c2b18613f4b02b057d2a0684c4fbf41dd5df2bfd42b794f0fe6e261c61a0215bea89abbe57fa856b45c866f29e1fcdc4c48c340d82c2628d3a9668edaffe61f84830ce9433469d4b3476dbcf30fc241c623131469cf9f42bd1db30fc241864c51a73e7d5df476cc3f0906186c170215be8edad1672da357103a0ce85799fe1214309f2521e7e56fd7a7f5a9868ed987e120e3042b7cfc3476d68b396d1ab881d06733fc242861a1313efd077577d1db30fc241861a168b449d1ab544e433cdbc211861a04f92906c1607fd28055750ccb0b2c1e82ade125549c2431516a97e81daee73759f66585960e94baadec890a184827084) (_Ud 33 (_Uc 0x2aba8668d3a15e8ed987e120c30aaea19a34eaefa3b661f84830c362627dfa3b6b45a0ce885987e120e30b03fe9402aba866a599616583abc6ab7849689586472855750ccb0b2c1e6f34a5d56f0928597848728644c54b33dbcb0b2c1d5e355bc24b44ac24394322627cf9616583d055bc24aa938486285c4c51db5ffcfdf2c1d8036b1d0675ddd56f090a185c1230f8fcded2fb6b1d93fc952ff90cc2a20617048c2b22d52fd03b880d7739bacfb32c2f377cdcee7e6e2e2862e0f3f5dccb07795d9f304a5faeee81d82448c5a0452fd03b5dce6eb3eccb0b2c1d29755be9abaeb9b8a8b18a81209c) (_Uc 0x98a34ea15affe7efb0068d9aade121030b82462627f59f56401b0067d9aade48907185491a1313efd077200d80346cd56f090718681aa468162028667f5900697da3167d5aade1248c9c124147e1ad1697de6ff21985428c344050cd077200d2fb9bad56f462c9125fd2f049050d03548d05618a79fa8667f5f42ab7a856f29e1f9989881931469cfc350ad7ff3f7d33733fc2420617048c0856f9f86a15ad167efb276833a66e67f84850c2c0d01b4a627cfa0ee857900699b99fe120e30b81b4a627cfa0eeaef900699b99fe120e30b8360d03548d116c406bb9a966a15c07f6a7affe7efb58e83384858c2e091916c406a199f3e401b58e8339e8612745c304142e45b101a866a15a7267efb58e8339e8612745c30494441e7ebb9cddef2bb3e6094bf5ddd03b048918b42c04874a19a34e401d35e57f82249e23090c54ca56f90074d795fe0892788c242942c4ca81da866885da9e7d9aade401d3575d6662a246120a8)))))
  h (by decide +kernel)
end UP9B0
namespace UP9B1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 20 (_B 10 (_B 5 (_B 2 (_P 0 _uf1 _uf9) (_Y 2 _uf6 _uf2 _uf7)) (_B 7 (_P 5 _uf5 _uf0) (_Y 7 _uf14 _uf72 _uf73))) (_B 15 (_B 12 (_P 10 _uf11 _uf319) (_Y 12 (_up (_a _v10 _em51)) _uf321 _uf302)) (_B 17 (_P 15 _uf28 _uf12) (_Y 17 _uf8 _uf50 _uf74)))) (_B 30 (_B 25 (_B 22 (_P 20 _uf229 (_up (_a _v7 (_m (-16) _v13)))) (_Y 22 _uf100 (_up (_a (_a _v5 _em4) _em83)) (_up (_a (_a (_a _em1 _v10) _em33) (_n 1))))) (_B 27 (_P 25 (_up (_a _v10 _em35)) (_up (_a (_a _em4 _em20) (_n 3)))) (_Y 27 (_ud (_up (_a (_a _v10 _em35) (_n (-1)))) (_up (_a _v12 (_n 1)))) (_ud (_up (_a _em0 (_n 7))) (_ud (_up (_a _v7 (_n (-9)))) (_ud (_up _em4) (_ud (_up (_a _em4 _em20)) (_ud (_up (_a (_a _v10 _em35) (_n (-2)))) (_up _v12)))))) _uf75))) (_B 35 (_B 32 (_P 30 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em123 (_m 412 _v1)) (_m 857 _v2)) (_m (-350) _v3)) (_m (-372) _v4)) (_m (-407) _v5)) (_m 220 _v6)) (_m 253 _v7)) (_m (-378) _v11)) (_m (-171) _v12)) (_m (-1568) _v13)) (_n (-1)))) _uf142) (_Y 32 _uf143 _uf233 _uf231)) (_B 37 (_P 35 _uf103 _uf144) (_Y 37 _uf127 _uf242 _uf243)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 20 (_Uc 0x6ac501f3f8d5175dfd9f7402e20b52fd5eb5a3d90f18377b589f76ca1aa2e7afaefef2dd51187c81817113080) (_Ud 14 (_Uc 0x6ac501f3f8d7775dfd9f7402e20b52fd5eb5a3d90f18377b589f76ca1aeee7afaefef2dd51187c81817113080) (_Ud 14 (_Uc 0x3bd579d01f3eed193ce0cf5f3e1ed5b5dfde5bd58ac3fdf91d848b28585ef55e7407cfbb5bed94b571cf5f3e1ed5b5dfcd0f7682f091650e01f48e030c8e1deabce7ddadf684d9fc721b9ebebbf821e2461c07251c05851605cd579d01f5a3d94b571d89390ecfe390dd4bf796ea88c3e60c4c0e088783808c380c32380b0242e930380e4a380d8400929ded627ddb28721b9ebebbfbcb754461f2061f1d1035bdeb15dfd9f73f1e9b73d7cf479c6c3d0079d84ca284c0cb7bd6258fb3ef37bd3669cda0f67ddb28e8d9b21e3062c8eb1407cb1f67dd39b448dbd7482d397643d7f6660628a2408c22084) (_Uc 0x77aaf39f767efa31e7f1d3767afbcb754461f246ef501f3eed89390ecfe3a6ecf5fb57d9f7ce6f397ec3e7e27306263bdac4fbb650e9bb3d7d77f796ea88c3e40c8c9ba0e87383218c14287d2380c323877a4059f76b7da13658fba0e8739ebe0f745c12494380e4a3810840092818f4b5bdd36f3f8ed635dfd6fb402cfc7a6dd5f357ad577243c70c1880b5bee6f7a6cd39b41ecfbb651dbdb3d1f3935dfc1e3462c8eb1407cb1f5bed00b882dbd7482d397043d7f15818a2890230881f1d1035bdeb15dfd6fbb54d0e73d7cf47343d004bc2651440063d2d6f74dbcfe3b58d77f67dd00b3f1e9b757cd5eb55dd90f1c306ac501f2c7dbbf545d9f74e6d947b57d07b3eed90f183050a88783808c380c323877a4059f767efa31e7f1b3eee83a1ce7afb21eef230494510ba4c0e03928e137bc41eab983418c44065bdeb12c7d1135a3d9f7651f38fce2f387dbf9b894b18941d0b23ac501f2c7d9f7402e20b6f5d20b4e5d90f5fd99818a28902301712006c1309c))))
  h (by decide +kernel)
end UP9B1
namespace UP9B2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_W 0 _uf1 _uf9 _uf7 _uf13 _uf27 _uf0 _uf3 _uf28 _uf8 _uf56 _uf121 _uf122 _uf145 _uf306 _uf307 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em123 (_m 412 _v1)) (_m 857 _v2)) (_m (-350) _v3)) (_m (-372) _v4)) (_m (-407) _v5)) (_m 220 _v6)) (_m 253 _v7)) (_m (-378) _v10)) (_m (-171) _v11)) (_m (-1568) _v12)) (_n (-1)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0xd4e1cdf6c95c3b7009d37e7c9aba607f45c124941a9c364ae1dba6fd26b419e013424d5d303fa2e0928a0e03538737dad26ab1b2568d9dacf009e73f4dfa126483cc182c)
  h (by decide +kernel)
end UP9B2
namespace UP9B3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 27 (_B 13 (_B 6 (_B 3 (_Y 0 _uf1 _uf4 _uf9) (_Y 3 _uf6 _uf2 _uf7)) (_B 9 (_Y 6 _uf5 _uf0 _uf139) (_Q 9 _uf140 _uf3 _uf14 _uf72))) (_B 20 (_B 16 (_Y 13 _uf73 _uf11 _uf123) (_Q 16 _uf235 _uf124 _uf28 (_up (_a _v7 (_m (-8) _v15))))) (_B 23 (_Y 20 _uf309 _uf12 _uf8) (_Q 23 _uf52 _uf53 _uf57 _uf230)))) (_B 41 (_B 34 (_B 30 (_Y 27 _uf141 _uf310 (_up (_a (_a (_a _em1 _v10) _em42) (_n 1)))) (_Q 30 (_up (_a _v10 _em59)) _uf236 (_ud (_up (_a (_a _v10 _em59) (_n (-1)))) (_up (_a _v12 (_n 1)))) _uf312)) (_B 37 (_Y 34 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em123 (_m 412 _v1)) (_m 857 _v2)) (_m (-350) _v3)) (_m (-372) _v4)) (_m (-407) _v5)) (_m 220 _v6)) (_m 253 _v7)) (_m (-378) _v11)) (_m (-171) _v12)) (_m (-1568) _v14)) (_n (-1)))) _uf142 _uf125) (_Q 37 _uf237 _uf238 _uf126 _uf101))) (_B 48 (_B 44 (_Y 41 _uf232 _uf143 _uf89) (_Q 44 _uf128 _uf144 _uf239 (_ud (_up (_a _em3 (_n 8))) (_up (_a _v3 (_n (-9))))))) (_B 51 (_Y 48 _uf15 _uf10 _uf314) (_Q 51 _uf234 _uf315 _uf317 _uf127)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 36 (_Uc 0x2a8cfdb3f2dacf4bcdacb3e1d5f7884cf9b44ed037445cf97644470cf31d3967d183c18dcc943f6dacf557dacb3e1d5f7798cfa343fd56b088c186ad210be33f6dacb3e1d5f790fe00b43fcf3701c91884799e9c7084218842f8dceb6b2cf8757dde633e8d0ff3cdc0724621034121399287edb59e979b5967c3abef6b5a71e87faad6c888c189c26094) (_Ud 40 (_Uc 0x572513e33e8d197742d2f336be71b11401e761720a31511fb6d67a5e6871a01f6b99efe88dafc72239f2f1c7c45441e861c34a5253e33e8d0e3187d2f3b5be21b3d1cfbf885d5d7644460c7c79eb67c99f975a8c3e979a01e86db00eb41a316c88afeccc0e6145a1615c943f6dacf4bce443315e71b11401e76171ca2b0a8223cfdb6b3d2f34f8cfa3621cf8757dd0ff462d9115fd9981cb28a4) (_Ud 41 (_Uc 0x10041f974e5d38ec439f0e8c5a59688bdaeed67ce07559588e088cc3269540b10e8cbba16979a36e7bfa2367fdc88f1c7c459bfcfc38514a4aabea638c3e8dbb5a67a3bcbe87fa506c88a444e1828a799d1b73cfde5f084418840888fdb6b3d2f3531e43f802d4373e5dad33d1d5f743fd283644478c420eaa420ea2420682421503319fb6d67ba1ea1bb10e8dbe74e7c3abeef2fa1fe7cba316088afe2b039c53cce8dba26f9d186220c40188509b10e8cbba16979a3167bfa2367fdb222d513866581786093949531e43f4e3c61f4bce44b886cf473efe9cf575d9111831eb67c98c2ea639e8e30fa5e7225c43e55bc08688bb2223063d6cfcb531c61f912e21f67edcef3d1d683064a18c02f0a82e06b127098) (_Uc 0x16942ee87a32ee85daf67bfa2367fd8a22cdcac3041464125e30bba1f4e5d38f5a8c3f021a22e111230202888c2ee87a2775a8c3f0219effaa1111230d5a4a108889f5e7dfba1f21fc016a1b9f2f5a8c3e7bf845d17069651083aa9083a89081a09083589384c150016942e8cbba16979daf67bfa2367fddc5c459bf370c105190080a2230ba276569d6a30fc08688bce075446232461ab494211137084118841d54841d44840d04841ac49c2a080))))
  h (by decide +kernel)
end UP9B3

theorem payU9B  (ft:Frame 3 1 i b v k r e w g a z u n D)
 (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i) (mid:Middle69 i v k r e w g a)
 (hp:HPass g u n ht)
 (hh3:g=0 → u%4=3 → -1 ≤ ht)
 (src:g=0 → e=1 → i+v=0) (vm:v=1 → a=1) (new9:g≤8*ht+24) (tw4:(e-u)%4 ≤ 1) :
 0 ≤ (1179)*i+(-412)*b+(-857)*v+(350)*k+(372)*r+(-699)*e+(-220)*w+(-253)*g+(189)*(2*D)+(98)*(g-g%16)+(1106)*(if 0<g then e else 0)+(171)*ht := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩ := hp
 by_contra! bad
 have mZ0 := ii
 have mZ1 := bn
 have mZ2 := _w39 bi
 have mZ3 := vn
 have mZ4 := _w29 iv
 have mZ5 := en
 have mZ6 := _w2 eu
 have mZ7 := rn
 have mZ8 := _w8 ki
 have mZ9 := _w15 so
 have mZ10 := _w16 er
 have mZ11 := _w17 er
 have mZ12 := an
 have mZ15 := _w30 lo
 have mZ28 := _w44 gd
 have mZ42 := _w51 e
 have mZ47 := zn
 have mZ48 := _w72 ord
 have mZ49 := _w73 ord
 have mZ50 := _w52 lo
 have mZ51 := _w45 u
 have mZ52 := _w35 u
 have mZ60 := _w166 gd
 have mZ61 : 0 ≤ e + (-1)*u + (-4)*((e-u)/4) := by clear * - tw4;omega
 have mZ62 : 0 ≤ (-1)*e + u + (4)*((e-u)/4) + (1) := by clear * - tw4;omega
 have mZ63 := _w167 u
 have mZ64 := _w123 u
 have mZ65 : (0 ≤ u + (-4)*(u/4) + (-1) ∨ 0 ≤ ht + (1)) := by clear * - h1;omega
 have mZ66 := _w168 hs
 have mZ69 := _w169 new9
 have mZ70 := _w170 u
 have mZ71 := _w171 u
 have mZ72 := _w173 u
 have mZ73 : (0 ≤ (-1)*((e-u)/4) + (-1) ∨ 0 ≤ ((e-u)/4)) := by clear * - ii;omega
 have mZ74 := _w174 k
 have mZ75 := _w172 u
 have mZ76 := _w124 g
 have mZ77 := _w175 u
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,mode9⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1):=fun p => msm g0 p.1 p.2
  have f26 : (0 ≤ (-1)*v ∨ (0 ≤ (-1)*k + (-2)*w + (1) ∨ 0 ≤ (2)*k + (-1)*r + (2)*w + (-2))) := by clear * - mt ii iv;omega
  have f32 : 0 ≤ e + (-4)*((e-(u-z/2))/4) + (-1)*(u-z/2) := by clear * - tw4 zd;omega
  have f33 : 0 ≤ (-1)*e + (4)*((e-(u-z/2))/4) + (u-z/2) + (1) := by clear * - tw4 zd;omega
  have f43 : 0 ≤ (-1179)*i + (412)*b + (857)*v + (-350)*k + (-372)*r + (699)*e + (220)*w + (253)*g + (-378)*D + (-171)*ht + (-1568)*(g/16) + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  exact UP9B0.cert (_B 16 (_W 0 i b v k r e w g a D ht ((u-z/2)/2) ((r-e)/2) (g/16) ((u-z/2)/4) ((e-(u-z/2))/4)) (_L (u-z/2))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,⟨mZ3,mZ4⟩⟩⟩,⟨⟨mZ5,⟨mZ6,mZ7⟩⟩,⟨mZ8,⟨mZ9,mZ10⟩⟩⟩⟩,⟨⟨⟨mZ11,⟨mZ12,(_w80 ord zd)⟩⟩,⟨(_w81 ord zd),⟨mZ15,(_w179 u zd)⟩⟩⟩,⟨⟨(_w180 u zd),⟨(_w46 sh),(_w53 g0)⟩⟩,⟨(_w13 g0),⟨(_w54 wi),(_w55 z3 vn ii iv)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w82 z3 vn ii iv),⟨(_w83 zl),f26⟩⟩,⟨(_w56 mz),⟨(_w57 sp),mZ28⟩⟩⟩,⟨⟨f32,⟨f33,(_w176 hl)⟩⟩,⟨(_w177 u zd),⟨(_w178 h0 g0 zd),(_w85 vm ii iv)⟩⟩⟩⟩,⟨⟨⟨(_w125 src g0 eu),⟨f43,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨mZ42,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by clear * - ge;omega
  have mZ54 := _w58 ge gd
  have mZ55 := _w13 zz
  have mZ56 := _w84 ve ii iv en
  have mZ68 : 0 ≤ (-1179)*i + (412)*b + (857)*v + (-350)*k + (-372)*r + (-407)*e + (220)*w + (253)*g + (-378)*D + (-171)*ht + (-1568)*(g/16) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  rcases mode9 with far|near|high
  ·have f18 : (0 ≤ i + r + (-1)*w ∨ (0 ≤ (2)*i + r + (-1)*e + (-2)*w + (2)*g ∨ 0 ≤ (10)*i + (8)*r + (-4)*e + (-10)*w + (8)*g + (4))) := by clear * - ml;omega
   have f25 : 0 ≤ r + (-1)*g := by clear * - far;omega
   have f26 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
   have f27 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
   exact UP9B1.cert (_B 16 (_W 0 i b v k r e w g a z u D ht (g/16) (u/2) (u/4)) (_L ((e-u)/4))) ⟨⟨⟨⟨⟨mZ0,mZ2⟩,⟨mZ3,⟨mZ4,mZ5⟩⟩⟩,⟨⟨mZ6,mZ9⟩,⟨mZ47,⟨mZ48,mZ49⟩⟩⟩⟩,⟨⟨⟨mZ15,mZ50⟩,⟨mZ51,⟨mZ52,f18⟩⟩⟩,⟨⟨mZ54,mZ55⟩,⟨mZ56,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,mZ60⟩,⟨mZ28,⟨mZ61,mZ62⟩⟩⟩,⟨⟨mZ63,mZ64⟩,⟨mZ65,⟨mZ66,(_w181 vm ii iv)⟩⟩⟩⟩,⟨⟨⟨mZ68,mZ69⟩,⟨mZ70,⟨mZ71,mZ72⟩⟩⟩,⟨⟨mZ73,mZ74⟩,⟨mZ75,⟨mZ76,mZ77⟩⟩⟩⟩⟩⟩
  ·have f10 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
   have f12 : 0 ≤ i + r + (-1)*g + (2)*D := by clear * - near;omega
   have f16 : (0 ≤ r + w + (-2)*g + (-1)*a + (2)*n ∨ 0 ≤ i + r + (-2)*g + (4)*n) := by clear * - near;omega
   have f19 : 0 ≤ (-1)*n + ht + (2) := by clear * - hn near;omega
   have f20 : (0 ≤ (-1)*n + (3) ∨ 0 ≤ ht + (-3)) := by clear * - hn near;omega
   exact UP9B2.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 a n D ht) (_L (g/16)))) ⟨⟨⟨⟨mZ0,mZ2⟩,⟨mZ5,mZ7⟩⟩,⟨⟨mZ8,mZ9⟩,⟨mZ12,mZ54⟩⟩⟩,⟨⟨⟨mZ56,f10⟩,⟨f12,f16⟩⟩,⟨⟨mZ28,f19⟩,⟨f20,mZ68⟩⟩⟩⟩
  ·have f19 : 0 ≤ g + (-8)*(g/8) := by clear * - gd;omega
   have f25 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
   have f26 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
   have f27 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
   exact UP9B3.cert (_B 16 (_W 0 i b v k r e w g a z u D ht ((r-e)/2) (g/16) (g/8)) (_Y 16 (u/2) (u/4) ((e-u)/4))) ⟨⟨⟨⟨⟨mZ0,⟨mZ1,mZ2⟩⟩,⟨mZ3,⟨mZ4,mZ5⟩⟩⟩,⟨⟨mZ6,⟨mZ9,mZ10⟩⟩,⟨⟨mZ11,mZ12⟩,⟨mZ47,mZ48⟩⟩⟩⟩,⟨⟨⟨mZ49,⟨mZ15,mZ50⟩⟩,⟨⟨mZ51,mZ52⟩,⟨mZ54,f19⟩⟩⟩,⟨⟨(_w182 gd),⟨mZ55,mZ56⟩⟩,⟨⟨f25,f26⟩,⟨f27,mZ60⟩⟩⟩⟩⟩,⟨⟨⟨⟨mZ28,⟨mZ61,mZ62⟩⟩,⟨⟨mZ63,mZ64⟩,⟨mZ65,mZ66⟩⟩⟩,⟨⟨mZ68,⟨mZ69,_Tu⟩⟩,⟨⟨mZ77,mZ71⟩,⟨mZ72,mZ75⟩⟩⟩⟩,⟨⟨⟨_Tu,⟨mZ76,mZ70⟩⟩,⟨⟨mZ73,mZ74⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨mZ42,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩

namespace UP9J0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 18 (_B 9 (_B 4 (_Q 0 _uf1 _uf9 _uf6 _uf2) (_B 6 (_P 4 _uf5 _uf13) (_Y 6 _uf27 _uf0 _uf97))) (_B 13 (_Q 9 _uf98 _uf3 (_up (_a (_a (_a _v3 _em2) _v6) _em51)) (_up (_a (_a (_a _em3 _v4) _em8) _em28))) (_B 15 (_P 13 _uf67 _uf31) (_Y 15 _uf47 _uf48 _uf49)))) (_B 27 (_B 22 (_Q 18 _uf17 _uf136 _uf69 _uf99) (_B 24 (_P 22 _uf100 (_up _v11)) (_Y 24 _uf322 (_up (_a _v10 (_m (-16) _v13))) (_up _em34)))) (_B 32 (_B 29 (_P 27 (_ud (_up _em1) (_up (_a _v10 (_n (-16))))) (_ud (_up _em8) (_ud (_up (_a _v0 (_n (-1)))) (_up (_a _v8 (_n (-2))))))) (_Y 29 _uf228 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em130 (_m 494 _v1)) (_m 674 _v2)) (_m (-461) _v3)) (_m (-120) _v4)) (_m 505 _v5)) (_m 215 _v6)) (_m 77 _v7)) (_m (-122) _v9)) (_m (-18) _v10)) _em79) _em35) (_n (-1)))) _uf55)) (_B 34 (_P 32 _uf137 _uf119) (_Y 34 _uf10 _uf120 _uf71)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 27 (_Uc 0xbfeb739976ae1adfe597c0974edd3af1fcbc4048c2ffadceae1a7b6941adfe597c0974edd3af1f95880a184c21848012d44b513086120038) (_Uc 0x1556b019efe981adff9883c30c0a08a032abff98ba2e65dadfe487861895570d5ffcc5d13b46d6ff4e5c10f55a560720a1f0500cb73ab86ca79976b7fe634efdb0ff8e6621246140aab580cf7f3ead6ffcc41e18660943a07eae1ac067bf9f56b7fe620f1230a80a08a0555abfe8859efeb7fe620f0c31556affdb067bfadff9883c30c2a0a0196e7570d94f4f6d2835bff31a77ed87fc65e212861404c25453f2cbd10f244d55f246d10f785c1c3943822a29f9fc6597a21e983c44e941821e20645453f5facb2f443d307557cf47889c10f12309038100a420f9629fac067bf9f5798821e18640fc53f580f3155ed3973ead4234a0c1e8a93874928544552674dbd5173a2d4ffcf1d113557cf47078a18502aad5ffcc557b3dfd6ff143daa460b18a19731444d57b3dfd12f5bfc1ec3138547286557fed83cc511355ed4235bfc1e2061504c14155f653d7e308831850430da03074218700c29f965e887a60e889aabf9e19e8eabda8460f1630e03e5adce9178a7e597a21eafd9e8e0f103207e9b7ce0f9df9f0e8619ef79ddadcea0f81c50c4811910d84408c3a065b9cf7b14fccbb4c0cb2f443e9dffc65e2224622080521038))
  h (by decide +kernel)
end UP9J0
namespace UP9J1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 17 (_B 8 (_H 0 _uf1 _uf9 _uf6 _uf5 _uf0 _uf244 _uf245 _uf3) (_B 12 (_Q 8 _uf14 _uf72 _uf73 _uf11) (_B 14 (_P 12 _uf123 _uf124) (_Y 14 _uf31 _uf28 _uf12)))) (_B 26 (_B 21 (_Q 17 _uf50 _uf74 _uf229 _uf324) (_B 23 (_P 21 _uf34 _uf51) (_Y 23 _uf246 _uf148 (_up (_a _v12 (_m (-16) _v15)))))) (_B 30 (_Q 26 (_up _em65) _uf326 _uf327 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em130 (_m 494 _v1)) (_m 674 _v2)) (_m (-461) _v3)) (_m (-120) _v4)) (_m 505 _v5)) (_m 215 _v6)) (_m 77 _v7)) (_m (-122) _v11)) (_m (-18) _v12)) _em97) _em59) (_n (-1))))) (_B 32 (_P 30 _uf328 _uf103) (_Y 32 _uf10 _uf240 _uf89)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x12c66579fc6df1ac16677a3be8877c2e0e1ca258d577421d3034e7d1df37ee053043a40c02aa186b03a03e533c0a6599a376887a9974f39ed69cb83b5627021851082e12c76c5c8a70299666985a73e8efb7c6def821d2861b096355fccaf37ee0535e1d0e7477d13f343b8627091250f82f68f01960732bd3034e7dbe3582ccef88bd1df043a50c382186b03995e981a73edf1ac1667792268ef821d2861c050101443712104bd2004b91b096355fccaf6f8d60b33bd787439d1df44fcd0ee189c245143e0b82f68f0380f8e657a6069cfa3bedf1ac16677aece0874918701209635e2ccaf3f8dbe3582ccef477cd0ef85c1c41428080aa1960755dd60b299e22f2ccd39f477c10e9230e0861ac0eabbac165339226599c4574f783a48c3800a2382ece100230e01b890825e90025c8d84b19036657b7c6b0599debc3a1ce8efa27e68770c4e0e28a1f05c17b47812038)
  h (by decide +kernel)
end UP9J1
namespace UP9J2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 20 (_B 10 (_B 5 (_B 2 (_P 0 _uf1 _uf9) (_Y 2 _uf6 _uf2 _uf5)) (_B 7 (_P 5 _uf13 _uf0) (_Y 7 _uf139 _uf140 _uf3))) (_B 15 (_B 12 (_P 10 _uf28 _uf8) (_Y 12 _uf56 _uf58 _uf121)) (_B 17 (_P 15 _uf122 _uf141) (_Y 17 _uf27 _uf4 (_up _v10))))) (_B 30 (_B 25 (_B 22 (_P 20 _uf329 _uf330) (_Y 22 _uf34 (_up _v12) _uf246)) (_B 27 (_P 25 (_up (_a _v11 (_m (-16) _v14))) (_up _em34)) (_Y 27 (_up (_a _em17 _v5)) (_ud (_up _em1) (_ud (_up _em6) (_ud (_up (_a _v0 (_n (-1)))) (_ud (_up (_a _v2 (_n (-1)))) (_up (_a _v12 (_n (-1)))))))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em130 (_m 494 _v1)) (_m 674 _v2)) (_m (-461) _v3)) (_m (-120) _v4)) (_m 505 _v5)) (_m 215 _v6)) (_m 77 _v7)) (_m (-122) _v10)) (_m (-18) _v11)) _em100) _em35) (_n (-1))))))) (_B 35 (_B 32 (_P 30 _uf137 _uf10) (_Y 32 _uf55 _uf125 _uf15)) (_B 38 (_Y 35 _uf149 _uf247 _uf129) (_Y 38 _uf54 _uf242 _uf248)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 15 (_Ud 28 (_Uc 0x50914147c7411c96f3f2cc075d9cf5f3ddd33b343b9e460f24a1502c51504e515060) (_Uc 0x21f889023009d22807e22e28c02812a82392de7e59c3702da8bf22da02699daf269bdb5b60e9a31082a058a2a00722a099a485989723195360e88309824a042a3c22a82392de7e5980f1179ebe7bba67668773c8c1e4942a058a2a09ca2a0c03800424aa08e4b7a4867e5980e4899ebe7bb9a1dc31383c9284e914095411d80fcf4cfcb301c9133d7cf774cecd0ee79183ca28501502c51502f51507000243ed11f46025504725bd2433f2cc07816e45b404d7934dedadb074c188413a4500fb45c5180501502c51500dd1502151e070)) (_Ud 28 (_Uc 0x2848a0a3e392de7e5a37e99d980ebb39ebe2877c2e0d20a1502c51504e515060) (_Ud 28 (_Uc 0x48f969219f966b1a37e3539ebe2877c2e0d1ca4eac1c04611f515490cfbf34be45b404e463507c1d2062105825524334bdcdf5d8cf4f6f4d397076ac4e0620a2506013a4501f2e4673f2cd6346fc6a73d7c50ef85c1a3942e28c028207e4b7980ee8fdb2e9cba466e71a026a0fa6760e96306024012a4b79f96603ba46e71a0274fda6767af8a1df0b834a288c280540b1454037454085478) (_Ud 28 (_Uc 0x424aa4867e5913e489a37e7af8a1df0b83472903f490cd2f680cdab747ca9b074718600c048025496f3f2cc07680d1bf4cedd233d7c50ef85c1a4944609d22812b2339f9644f92268df9ebe2877c2e0d1ca171460140540b14540bd454) (_Uc 0x8f969219f96a31a37e353a8be7af8a1df0b83482915490cb27a7dd7633d3cf5f143be17068e509028aa486593c8b6809c8c6a0fdb260e9031084c12a921964ee6faec67a7b7a69cb83b5627031051283009d2280f972339f96a31a37e353a8be7af8a1df0b8348285c51805040fe2331a9d45f747ed974e5d233738d013507d33b074c183012009525bcfcb386d45f748dce3404e9fb4cecf5f143be1706965118500a81628a801c8a8266a2a9219a5f117aec67a79ebe2877c2e0d1ca456d9b312e4632a6c1d14613049408547888ccfcb738d03f404e9fb48cc1c1c61502c51504e5150a013a45017145018070)))))
  h (by decide +kernel)
end UP9J2
namespace UP9J3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 24 (_B 12 (_B 6 (_B 3 (_Y 0 _uf1 _uf4 _uf9) (_Y 3 _uf6 _uf2 _uf5)) (_B 9 (_Y 6 _uf0 _uf244 _uf245) (_Y 9 _uf3 _uf14 _uf72))) (_B 18 (_B 15 (_Y 12 _uf73 _uf11 _uf123) (_Y 15 _uf235 _uf124 _uf28)) (_B 21 (_Y 18 _uf12 _uf102 _uf52) (_Y 21 _uf53 _uf57 _uf75)))) (_B 36 (_B 30 (_B 27 (_Y 24 _uf34 _uf324 _uf236) (_Y 27 _uf51 _uf246 _uf249)) (_B 33 (_Y 30 (_up (_a _v12 (_m (-16) _v15))) (_up (_m 2 _v18)) _uf326) (_Y 33 (_up (_a _em17 _v5)) _uf327 (_ud (_up (_a _v7 (_n (-9)))) (_ud (_up (_a _em0 (_n 7))) (_ud (_up (_a (_a _v10 _em59) (_n (-1)))) (_up (_a _v11 (_n (-2)))))))))) (_B 42 (_B 39 (_Y 36 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em130 (_m 494 _v1)) (_m 674 _v2)) (_m (-461) _v3)) (_m (-120) _v4)) (_m 505 _v5)) (_m 215 _v6)) (_m 77 _v7)) (_m (-122) _v11)) (_m (-18) _v12)) _em97) (_m (-4) _v18)) (_n (-1)))) _uf243 _uf237) (_Y 39 _uf101 (_ud (_up (_a _em19 (_n 4))) (_up (_a _v14 (_n (-5))))) _uf328)) (_B 45 (_Y 42 _uf15 _uf89 _uf149) (_Q 45 _uf240 _uf103 _uf126 _uf146)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 35 (_Uc 0x121671308c11870) (_Ud 35 (_Uc 0x627c23046) (_Ud 35 (_Ud 37 (_Uc 0xf8f24530f43ada0bb67cf9b57bd013442de77326e05f436d4233e4c112203023d2cc9627dbeb43adadf682d5ef404d603683cfd34dedadb090f1898) (_Uc 0x90a9aa61f035ce26df5c0ced6fa0564b9a2ceb83db4ee7da846af59f260891019354c3cf9f347d02b25cedab815e067817d0db508cf93344868c629e96849a61e68fa056b83a84eddd9e9e7afc0af0338a24886c166949a8ba7cf9a3e815b41e7e9aebe809a5eea0fc0af03384868c521302e1f1e7a5a61e68fa0564b9ae0f6d3b9f67c9c816e6dc0af033a316125589c0c794602e0f9efa1b60d0631789aa12698798e74ff92e6b83a84e7af8a24f0b82c928883e3cf4b424d30f43acd1f4e9cf9b25cd707509cf5f815e067144910d82ce28884d530f31ce06325cd1675c1d0db508d5eb3e4c11216311062a12698798e6f3d92e6b83a84e7af8a24f0b82c928881c0c53d2cc943ada0b684cfd3449cf4f3d7de77326d1126e360c30a3e3cf4b3250eb426cc9b682ed9f684cfd3555d013580d37b6b6c243c60c84f4b627d557404e4433f4d133a80d6034dec2d2862b03214d45d422ce5f40ad557404e4433f4e217507c242c62b0603e3cf4b4c3ce5f40adbbb3d3d80764fd137736cf93462c24ab13818d28b40848a126639d3feddd9e9eb019ebe0890918883e3cf4b424d30f31cd3a73e6dbbb3d3d93f509cf5f1449e17059851109aa61e639c0c6ddd9e9e8b3b27e89ba846af59f260890c1888315047424cc7379edbbb3d3d6033d7c1121231103818b3ea1d6d05db46d099fa6ddd9e9e7afbcee64da224dc6c18614401f1e7a5992c4fb7d6875b5bed05aaae809ac06e959fa69bda316125589c0c7945c023d2cc943ad09b326da0b684cfd35d7d013580d37b6b6c243863d2c5d31cda133f4d75f404e7173910ba83e1216302883d00f44dd8074c3dd273d3dcdb6b6c2c2862d0f8f24509331cc973580e717cf6cf5f044848c580e07c7cfa875b4176d192e6d099fa738b9f367afbcee64da224dc6c1869440023d2cc9627dbeb43adadf682d75f404d603910cfd34dedadb090f18ac3e3e7d627da133f4d75f404d6034def3d73cdc062c62a0a42809c)) (_Uc 0x3149143ada0bb6bc9733d7de77326d1126c5c2c4947c7922c4fb7d6875b5bed05db5eaf7a026b01ab067cd9ebe0890e1894))))
  h (by decide +kernel)
end UP9J3

theorem payJet9 {ht tw:ℤ}  (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i)
 (pol:g=0 → w≤0 ∨ 1≤ i ∨ 2≤a) (src:g=0 → e=1 → i+v=0)
 (vm:v=1 → a=1) (vs:0<g → i≤e)
 (evD:u=0→D%2=0) (rise:g=8→z=0→u%4=0→2≤D) (yn:0≤tw)
 (ex:0<g→e=1→0<a→i=0→v=0→1≤tw)
 (sep:g≤8 ∨ 248≤g) (hu:g-g%16≤ht) (hx:g=0→e=1→16≤ht)
 (hf:HFlat g z u n (2*D)) :
 0 ≤ 1180*i-494*b-674*v+461*k+120*r-505*e-215*w-77*g+61*(2*D)+18*ht+4*tw+2*(a-a%2) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 unfold HFlat at hf
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f54 : (0 ≤ (-1)*e ∨ 0 ≤ ht + (-16)) := by clear * - hx g0 eu;omega
  have f55 : (0 ≤ (-1)*w ∨ (0 ≤ i + (-1) ∨ 0 ≤ a + (-2))) := by clear * - pol g0;omega
  have f57 : 0 ≤ (-1180)*i + (494)*b + (674)*v + (-461)*k + (-120)*r + (505)*e + (215)*w + (77)*g + (-122)*D + (-18)*ht + (-4)*tw + (-4)*(a/2) + (-1) := by clear * - bad;omega
  exact UP9J0.cert (_W 0 i b v k r e w g a D ht tw ((r-e)/2) (g/16) (u-z/2) (a/2)) ⟨⟨⟨⟨⟨ii,(_w39 bi)⟩,⟨vn,(_w29 iv)⟩⟩,⟨⟨(_w2 eu),rn⟩,⟨(_w8 ki),⟨(_w15 so),(_w16 er)⟩⟩⟩⟩,⟨⟨⟨(_w17 er),an⟩,⟨(_w80 ord zd),(_w81 ord zd)⟩⟩,⟨⟨(_w30 lo),(_w46 sh)⟩,⟨(_w53 g0),⟨(_w13 g0),(_w54 wi)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w55 z3 vn ii iv),(_w83 zl)⟩,⟨(_w56 mz),(_w57 sp)⟩⟩,⟨⟨(_w44 gd),yn⟩,⟨(_w47 an),⟨(_w86 hu),(_w87 an)⟩⟩⟩⟩,⟨⟨⟨f54,f55⟩,⟨(_w125 src g0 eu),⟨f57,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g := by omega
  have f26 : 0 ≤ r + (-1)*g := by clear * - far;omega
  have f27 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
  have f28 : (0 ≤ i + r + (-1)*w ∨ 0 ≤ (-1)*r + (-1)*w + (2)*g + a) := by clear * - far;omega
  have f59 : 0 ≤ (-1180)*i + (494)*b + (674)*v + (-461)*k + (-120)*r + (505)*e + (215)*w + (77)*g + (-122)*D + (-18)*ht + (-4)*tw + (-4)*(a/2) + (-1) := by clear * - bad;omega
  exact UP9J1.cert (_B 16 (_W 0 i b v k r e w g a z u D ht tw ((r-e)/2) (g/16)) (_P 16 (u/2) (a/2))) ⟨⟨⟨⟨⟨ii,(_w39 bi)⟩,⟨vn,(_w2 eu)⟩⟩,⟨⟨(_w15 so),(_w16 er)⟩,⟨(_w17 er),an⟩⟩⟩,⟨⟨⟨zn,(_w72 ord)⟩,⟨(_w73 ord),(_w30 lo)⟩⟩,⟨⟨(_w52 lo),(_w35 u)⟩,⟨(_w46 sh),⟨(_w58 ge gd),(_w13 zz)⟩⟩⟩⟩⟩,⟨⟨⟨⟨f26,f27⟩,⟨f28,(_w44 gd)⟩⟩,⟨⟨(_w85 vm ii iv),yn⟩,⟨(_w126 sep),⟨(_w47 an),(_w86 hu)⟩⟩⟩⟩,⟨⟨⟨(_w87 an),(_w183 lo)⟩,⟨(_w127 ex gpos eu ii vn),f59⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g := by omega
  have f17 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
  have f18 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
  have f19 : 0 ≤ i + r + (-1)*g + (2)*D := by clear * - near;omega
  have f23 : (0 ≤ r + w + (-2)*g + (-1)*a + (2)*n ∨ 0 ≤ i + r + (-2)*g + (4)*n) := by clear * - near;omega
  have f31 : 0 ≤ D := by clear * - near lo;omega
  have f32 : (0 ≤ g + (-9) ∨ (0 ≤ (-1)*g + (7) ∨ 0 ≤ D + (-2))) := by clear * - near hf zz;omega
  have f33 : (0 ≤ g + (-9) ∨ (0 ≤ (-1)*g + (7) ∨ (0 ≤ (-1)*n + (3) ∨ 0 ≤ D + (-6)))) := by clear * - near hf zz;omega
  have f59 : 0 ≤ (-1180)*i + (494)*b + (674)*v + (-461)*k + (-120)*r + (505)*e + (215)*w + (77)*g + (-122)*D + (-18)*ht + (-4)*tw + (-4)*(a/2) + (-1) := by clear * - bad;omega
  exact UP9J2.cert (_W 0 i b v k r e w g a n D ht tw ((r-e)/2) (g/16) (a/2)) ⟨⟨⟨⟨⟨ii,(_w39 bi)⟩,⟨vn,⟨(_w29 iv),(_w2 eu)⟩⟩⟩,⟨⟨rn,(_w15 so)⟩,⟨(_w16 er),⟨(_w17 er),an⟩⟩⟩⟩,⟨⟨⟨(_w58 ge gd),(_w84 ve ii iv en)⟩,⟨f17,⟨f18,f19⟩⟩⟩,⟨⟨f23,(_w44 gd)⟩,⟨(_w8 ki),⟨bn,f31⟩⟩⟩⟩⟩,⟨⟨⟨⟨f32,f33⟩,⟨(_w85 vm ii iv),⟨yn,(_w126 sep)⟩⟩⟩,⟨⟨(_w86 hu),(_w87 an)⟩,⟨(_w184 vs gpos),⟨(_w127 ex gpos eu ii vn),f59⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g := by omega
  have f24 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
  have f25 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
  have f26 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
  have f27 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
  have f28 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
  have f29 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
  have f58 : (0 ≤ g + (-9) ∨ (0 ≤ (-1)*g + (7) ∨ (0 ≤ u + (-4)*(u/4) + (-1) ∨ 0 ≤ D + (-2)))) := by clear * - rise zz;omega
  have f59 : 0 ≤ (-1180)*i + (494)*b + (674)*v + (-461)*k + (-120)*r + (505)*e + (215)*w + (77)*g + (-122)*D + (-18)*ht + (-4)*tw + (-4)*(a/2) + (-1) := by clear * - bad;omega
  exact UP9J3.cert (_B 16 (_W 0 i b v k r e w g a z u D ht tw ((r-e)/2) (g/16)) (_Y 16 (u/2) (u/4) (a/2))) ⟨⟨⟨⟨⟨ii,⟨bn,(_w39 bi)⟩⟩,⟨vn,⟨(_w29 iv),(_w2 eu)⟩⟩⟩,⟨⟨(_w15 so),⟨(_w16 er),(_w17 er)⟩⟩,⟨an,⟨zn,(_w72 ord)⟩⟩⟩⟩,⟨⟨⟨(_w73 ord),⟨(_w30 lo),(_w52 lo)⟩⟩,⟨(_w45 u),⟨(_w35 u),(_w58 ge gd)⟩⟩⟩,⟨⟨(_w13 zz),⟨f24,f25⟩⟩,⟨f26,⟨f27,f28⟩⟩⟩⟩⟩,⟨⟨⟨⟨f29,⟨(_w44 gd),(_w123 u)⟩⟩,⟨yn,⟨(_w126 sep),(_w47 an)⟩⟩⟩,⟨⟨(_w86 hu),⟨(_w87 an),(_w183 lo)⟩⟩,⟨(_w184 vs gpos),⟨(_w127 ex gpos eu ii vn),f58⟩⟩⟩⟩,⟨⟨⟨f59,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩

namespace FPCap78G0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 12 (_B 6 (_B 3 (_Y 0 _uf1 _uf9 _uf4) (_Y 3 _uf2 _uf5 (_up (_a (_a _em2 _v5) _em39)))) (_B 9 (_Y 6 (_up (_a (_a _v4 _em1) (_m (-2) _v9))) _uf13 _uf27) (_Y 9 _uf0 _uf333 _uf47))) (_B 18 (_B 15 (_Y 12 _uf48 _uf49 (_ud (_up _v6) (_up (_a _v3 _v6)))) (_Y 15 _uf17 _uf68 (_ud (_up _em22) (_ud (_up _v6) (_up (_a (_a _v3 _v6) (_n (-1)))))))) (_B 21 (_Y 18 (_ud (_up (_a (_a (_a _v3 _em2) _v6) (_m 2 _v8))) (_up (_a (_a (_a _em3 _v4) _em8) (_m 2 _v8)))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-15) _v0) _v1) (_m 13 _v2)) (_m (-5) _v3)) (_m (-6) _v4)) (_m 4 _v5)) _v6) (_m 6 _v7)) (_m (-8) _v8)) (_m (-48) _v10)) (_n (-1)))) _uf334) (_Y 21 (_ud (_up (_a _em10 (_n (-1)))) (_up _v9)) _uf10 (_ud (_up (_a _em6 (_n (-1)))) (_up _v8))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x5ef40fd58746fd24391bd02f3d0c13038828f67561d51f490ea074e2d02391bd02f3d0c13038a283c17bd03f561d24381ad02f3d0cfe304d5089052040fd4bf561e71b3ecd24381acfe3242648c221ece81fab0e7dda487035a05e7a19fc609aa0e24a1105c17bd58746fd24388dd02f3d0de7f04cd089052052fd58746fe71b3ecde7f490edb7e42c48c221eceac3a37e7dda48711ba05e7a1bcfe099a0e24a110f673ced587547d24388dd02f3d0de7f04cd071250782c20561e46b490ea074e2d02391bf3e33ecc9099432040fd4bf561e46b3ecd24381acfe3242648c2e203ced4bf561e46b3ecde7f490edb7e42c48c2c0702f7a07eac3a37f505a4869439e86f3f82132463d9d03f561d1bf575de83490d2873d0de7f042650c201ece79dab0eaebaa3e921d40e79fa50e7a1bcfe084cb183c120fcb40fe9e301c31854b6cdd2f02c21850)
  h (by decide +kernel)
end FPCap78G0
namespace FPCap78G1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 6 (_B 3 (_Y 0 _uf1 _uf4 _uf2) (_Y 3 _uf27 _uf0 (_up (_a (_a _em0 (_m 16 _v9)) (_n 8))))) (_B 9 (_Y 6 (_up (_a _v8 (_n 1))) _uf28 _uf8) (_Y 9 _uf50 _uf74 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-15) _v0) _v1) (_m 13 _v2)) (_m (-5) _v3)) (_m (-6) _v4)) _em73) _v6) (_m 6 _v7)) (_m (-8) _v8)) (_m (-48) _v9)) (_n (-1)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x7b3ce3eca9aac6c95db767fda27f9f381648c06aac6c95db767fd9e8f507a3be082c81828)
  h (by decide +kernel)
end FPCap78G1
namespace FPCap78G2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 16 (_W 0 _uf1 _uf9 _uf4 _uf6 _uf2 _uf7 _uf5 _uf336 _uf337 _uf13 _uf0 _uf3 (_up (_a _v7 (_m (-8) _v13))) (_up (_a _em0 (_m 8 _v13))) _uf145 _uf28) (_W 16 _uf8 _uf56 _uf58 _uf121 _uf122 _uf17 (_ud (_up (_a _v7 (_n (-16)))) (_up (_a _v10 (_n (-2))))) (_ud (_up (_a _v7 (_n (-16)))) (_ud (_up (_a _em10 (_n 3))) (_up (_a _v10 (_n (-6)))))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-15) _v0) _v1) (_m 13 _v2)) (_m (-5) _v3)) (_m (-6) _v4)) _em73) _v6) (_m 6 _v7)) (_m (-8) _v10)) (_m (-48) _v12)) (_n (-1)))) _uf125 _uf71 _uf248 _uf250 _uf129 _uf15 _uf54))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x35a03a9ece79fbd076e9a4de875a166c93abfe8179ee60c0245947b3dba7391a17ec93a67f9f7ba667a7a05e7b9830091650d87b3a67f6e7a7d6e99a50e7a7a6dec93bd0e9ed83058c3e1ece801ba66907b24e937abfef43a05e7b9830091450b099fb2ae817a6dec939e9ef41bd0e7b9830091251f1e99fdb979f5a05e7ad9e9e91f82440c3c0e879fa6dec93a4df6e3a026f45a006f43a05e7b9830091650e02e06722e0c80d680eaf2a11e9b7b24ee99a4de7b9abfef439a180449285c0ce45c19050)
  h (by decide +kernel)
end FPCap78G2
namespace FPCap78G3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 17 (_B 8 (_H 0 _uf1 _uf9 _uf4 _uf6 _uf7 _uf5 _uf97 _uf98) (_B 12 (_Q 8 _uf0 _uf3 _uf14 (_up (_a _v7 (_m (-8) _v14)))) (_B 14 (_P 12 (_up (_a _em0 (_m 8 _v14))) _uf100) (_Y 14 _uf72 _uf73 _uf11)))) (_B 25 (_H 17 _uf28 _uf12 _uf8 _uf52 _uf53 _uf57 _uf34 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-15) _v0) _v1) (_m 13 _v2)) (_m (-5) _v3)) (_m (-6) _v4)) _em73) _v6) (_m 6 _v7)) (_m (-8) _v11)) (_m (-48) _v13)) (_n (-1))))) (_B 29 (_Q 25 _uf338 _uf146 _uf15 _uf339) (_B 31 (_P 29 _uf340 _uf10) (_Y 31 _uf127 (_ud (_up (_a _em4 (_n 5))) (_up (_a _v10 (_n (-6))))) _uf54)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x40881a08e9c3a2decadb7e6affe81e7c19218058a28f674e1d30f6f7d4cf561dbf344dd2873ced1ff442d4ff0601634a409c3b13edf9c8dfa05c0e67c1abfe086050a9250644cd387627dbf391bea1b59ef40781cd1bf04306850b28842003270e9879f3f039b7be79da99eac3b7e76d5e8079ffe236203460cc93873e7e0736f7cf3ba86d67ba85de776fcc10c1831002e0f8817a206823a70e8ffb7be79daef67c1bceedf982182c640881a08e9c3a3fea2f9e767c1bceedf982182863e3dbdfa84e05b887d02f440cf3b427f3fb048a190208e9c3b13edf9b7bf509dbae79dac06c5192182c63e3d9313f02dce4ebcbc476909ac079fba05e041630f03a0e0360d0009229c3b13edf9e7e6909ac06ac19f060860a1864)
  h (by decide +kernel)
end FPCap78G3

theorem flatG78 {i b v k r e w g a z u n D:ℤ} (ft:Frame 3 1 i b v k r e w g a z u n D)
 (hf:HFlat g z u n (2*D)) :
 0≤15*i-b-13*v+5*k+6*r-4*e-w-6*g+4*(2*D)+3*(g-g%16)+6*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at cs ord gd zd
 unfold HFlat at hf
 by_contra! bad
 have mZ0 : 0 ≤ i := by clear * - ii;omega
 have mZ1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
 have mZ2 : 0 ≤ b := by clear * - bn;omega
 have mZ3 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
 have mZ4 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
 have mZ5 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
 have mZ6 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
 have mZ7 : 0 ≤ r := by clear * - rn;omega
 have mZ8 : 0 ≤ i + k := by clear * - ki;omega
 have mZ9 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
 have mZ10 : 0 ≤ (-1)*g + (16)*(g/16) + (8) := by clear * - gd;omega
 have mZ22 : (0 ≤ (-1)*e ∨ 0 ≤ e + (-1)) := by clear * - ii;omega
 have mZ24 : 0 ≤ D + (1) := by clear * - lo;omega
 have mZ30 : 0 ≤ v := by clear * - vn;omega
 have mZ31 : 0 ≤ e := by clear * - en;omega
 have mZ32 : 0 ≤ a := by clear * - an;omega
 have mZ33 : 0 ≤ g + (-8)*(g/8) := by clear * - gd;omega
 have mZ34 : 0 ≤ (-1)*g + (8)*(g/8) := by clear * - gd;omega
 have mZ42 : (0 ≤ (-1)*(g/8) + (1) ∨ 0 ≤ (g/8) + (-2)) := by clear * - ii;omega
 have mZ45 : (0 ≤ (-1)*i ∨ 0 ≤ i + (-1)) := by clear * - ii;omega
 have mZ46 : (0 ≤ (-1)*v ∨ 0 ≤ v + (-1)) := by clear * - ii;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,mode9⟩
 ·have gnp:¬0<g:=by clear * - g0;omega
  have f26 : 0 ≤ g := by clear * - g0;omega
  have f27 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f28 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f29 : (0 ≤ w ∨ 0 ≤ k + w) := by clear * - zero;omega
  have f30 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f31 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f32 : (0 ≤ (-1)*v ∨ (0 ≤ w ∨ 0 ≤ k + w + (-1))) := by clear * - z3 vn ii iv;omega
  have f33 : (0 ≤ k + (-1)*r + w + (2)*D ∨ 0 ≤ (-1)*k + r + (-1)*w + (2)*D) := by clear * - zl;omega
  have f34 : 0 ≤ (-15)*i + b + (13)*v + (-5)*k + (-6)*r + (4)*e + w + (6)*g + (-8)*D + (-48)*(g/16) + (-1) := by clear * - bad gnp;simp only [if_neg gnp] at bad;omega
  exact FPCap78G0.cert (_B 8 (_H 0 i b v k r e w g) (_Y 8 D ((r-e)/2) (g/16))) ⟨⟨⟨⟨mZ0,⟨mZ1,mZ2⟩⟩,⟨mZ3,⟨mZ4,mZ5⟩⟩⟩,⟨⟨mZ6,⟨mZ7,mZ8⟩⟩,⟨mZ9,⟨mZ10,f26⟩⟩⟩⟩,⟨⟨⟨f27,⟨f28,f29⟩⟩,⟨f30,⟨f31,f32⟩⟩⟩,⟨⟨f33,⟨f34,_Tu⟩⟩,⟨_Tu,⟨mZ22,_Tu⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by clear * - ge;omega
  have mZ25 : 0 ≤ g + (-8) := by clear * - ge gd;omega
  have mZ26 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have mZ29 : 0 ≤ (-15)*i + b + (13)*v + (-5)*k + (-6)*r + (-2)*e + w + (6)*g + (-8)*D + (-48)*(g/16) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  rcases mode9 with far|near|high
  ·have f30 : 0 ≤ r + (-1)*g := by clear * - far;omega
   have f31 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
   exact FPCap78G1.cert (_B 8 (_H 0 i b v k r e w g) (_P 8 D (g/16))) ⟨⟨⟨mZ0,⟨mZ2,mZ3⟩⟩,⟨mZ8,⟨mZ9,mZ10⟩⟩⟩,⟨⟨mZ24,⟨mZ25,mZ26⟩⟩,⟨f30,⟨f31,mZ29⟩⟩⟩⟩
  ·have fl:=fun (h8:g=8)=>hf near.2.2.2.1 near.2.2.2.2.1 zz h8
   have f30 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
   have f31 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
   have f32 : 0 ≤ i + r + (-1)*g + (2)*D := by clear * - near;omega
   have f36 : (0 ≤ r + w + (-2)*g + (-1)*a + (2)*n ∨ 0 ≤ i + r + (-2)*g + (4)*n) := by clear * - near;omega
   have f37 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
   have f38 : (0 ≤ g + (-16) ∨ 0 ≤ D + (-2)) := by
    by_cases h:g=8
    ·have ff:=fl h
     clear * - ff;omega
    ·clear * - h gd ge;omega
   have f39 : (0 ≤ g + (-16) ∨ (0 ≤ (-1)*n + (3) ∨ 0 ≤ D + (-6))) := by
    by_cases h:g=8
    ·have ff:=fl h
     clear * - ff;omega
    ·clear * - h gd ge;omega
   exact FPCap78G2.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 a n D ((r-e)/2)) (_P 12 (g/16) (g/8)))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,mZ30⟩⟩,⟨⟨mZ3,mZ31⟩,⟨mZ4,mZ5⟩⟩⟩,⟨⟨⟨mZ6,mZ7⟩,⟨mZ9,mZ32⟩⟩,⟨⟨mZ33,mZ34⟩,⟨mZ10,mZ25⟩⟩⟩⟩,⟨⟨⟨⟨mZ26,f30⟩,⟨f31,f32⟩⟩,⟨⟨f36,f37⟩,⟨f38,f39⟩⟩⟩,⟨⟨⟨mZ29,_Tu⟩,⟨_Tu,mZ42⟩⟩,⟨⟨_Tu,_Tu⟩,⟨mZ45,mZ46⟩⟩⟩⟩⟩
  ·have f13 : 0 ≤ z := by clear * - zn;omega
   have f20 : 0 ≤ k + (-1)*r + w + z + (-2)*u := by clear * - ord;omega
   have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + (2)*u := by clear * - ord;omega
   have f28 : 0 ≤ (-1)*z := by clear * - zz;omega
   have f30 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
   have f32 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
   have f33 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
   have f34 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
   exact FPCap78G3.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 a z u D) (_Y 12 ((r-e)/2) (g/16) (g/8)))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,mZ30⟩⟩,⟨⟨mZ31,mZ4⟩,⟨mZ5,mZ6⟩⟩⟩,⟨⟨⟨mZ9,mZ32⟩,⟨f13,mZ33⟩⟩,⟨⟨mZ34,mZ10⟩,⟨f20,⟨f21,mZ24⟩⟩⟩⟩⟩,⟨⟨⟨⟨mZ25,f28⟩,⟨mZ26,f30⟩⟩,⟨⟨f32,f33⟩,⟨f34,mZ29⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨mZ45,_Tu⟩⟩,⟨⟨_Tu,mZ22⟩,⟨mZ42,⟨_Tu,mZ46⟩⟩⟩⟩⟩⟩

namespace UP9G0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 18 (_B 9 (_B 4 (_Q 0 _uf1 _uf9 _uf6 _uf2) (_B 6 (_P 4 _uf5 _uf13) (_Y 6 _uf27 _uf0 (_up (_a (_a _em2 _v5) _em49))))) (_B 13 (_Q 9 (_up (_a (_a _v4 _em1) _em63)) _uf3 (_up (_a (_a (_a _v3 _em2) _v6) (_m (-2) _v12))) (_up (_a (_a (_a _em3 _v4) _em8) _em32))) (_B 15 (_P 13 _uf67 _uf31) (_Y 15 _uf47 _uf48 _uf49)))) (_B 27 (_B 22 (_Q 18 _uf17 _uf68 _uf136 _uf69) (_B 24 (_P 22 _uf99 (_up (_a (_a _em0 (_m 16 _v11)) (_n 8)))) (_Y 24 _uf4 (_ud (_up _em22) (_ud (_up (_a (_a _v3 _em13) (_n (-1)))) (_up (_a (_a (_a _em44 _em2) _em13) (_n (-2)))))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em144 (_m 766 _v1)) (_m 1680 _v2)) (_m (-639) _v3)) (_m (-754) _v4)) (_m 1108 _v5)) (_m 130 _v6)) (_m 756 _v7)) (_m (-1008) _v9)) (_m (-6048) _v11)) (_n (-1))))))) (_B 31 (_Q 27 _uf334 _uf70 _uf10 _uf54) (_B 33 (_P 31 (_ud (_up _em4) (_up (_a _v10 (_n (-1))))) _uf119) (_Y 33 (_ud (_up (_a _em2 (_n 3))) (_up (_a _v4 (_n (-4))))) _uf129 _uf55)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 27 (_Uc 0x11af2a5c08086) (_Ud 28 (_Uc 0x2dc74dbc17086) (_Ud 20 (_Uc 0x24a491a3fe821c9303bde7e761c146130125248d1ff5f9e4981def3f9f8705184c16103f181d12b443cf47d04d287926077bcfcec3848c18607442cf7f4c0d373443d7e381def3f3b0e1230a832afd67d5a7b724c0ef79f9d870618540c303a9f69edc92887afc703bde7e761c20615048) (_Ud 14 (_Uc 0x2c4998e885a67f103a3b67a3ba1e54783440c2b28f818607442d10f4cfe2073d1dd0f2a3c1a24612054331d1674cfe207476cf47743ca8f0688186b51f06547fcfab4cfdd0f92450d7622f058c50982a221ea7dafc60e8630a8485ab8699fd43e7bf9eee9b98a1aa50330c8e5121629fa67fa0d9efe686af44e1914ab78d4f7a87eddfb76d37b1432038c510832a2ce9a1a67eaada3b67a3a6e60d1030f08a8a7e8ffa67e8ed9236686af44e1918a13064454f7b14fcf6f4cfd1db246cd0d5e89c1c39432207e9b7a71e7c3d43ec16e7507cf7b0389187c201cd3ded36f3f8d33f886e493435d88bc1c3942ff9ef69b7afd699fc437249a1aec45e0e1ca12074) (_Uc 0x589242d5c3442d33f476cf474fbd373043440c2b28f82c68aca3e0ed2440c87b783c08c321246885c44e9b9a67f6f3e8f99878618781957eb443cf474cfe477b46d37306881910b443e473679d7e30745188c17fc6074cfe21b92510d7622f070a50e8240a8485ab868b3a67e8ed9e8e9f7a6e608688186b51f058d1ad47c1da488190f6f078118641951673eae2274dcd33fb79f47ccc3c38c3c0ca8ff9f5699fc92886bb1178385284c150fe305411830c0ea7da21ebf1a67f24a21aec45e0e1ca12054)))))
  h (by decide +kernel)
end UP9G0
namespace UP9G1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 6 (_B 3 (_Y 0 _uf1 _uf9 _uf2) (_Y 3 _uf0 _uf3 _uf67)) (_B 9 (_Y 6 _uf31 _uf28 _uf8) (_Q 9 _uf50 _uf74 _uf333 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em144 (_m 766 _v1)) (_m 1680 _v2)) (_m (-639) _v3)) (_m (-754) _v4)) (_m (-288) _v5)) (_m 130 _v6)) (_m 756 _v7)) (_m (-1008) _v9)) (_m (-6048) _v10)) (_n (-1)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0xd38fce5ec959ff689fd447395a20cbd138188285dd0a034e3f6f7ce5ec959ff689fd4473959a0cbd138189285dd0a018)
  h (by decide +kernel)
end UP9G1
namespace UP9G2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 15 (_B 7 (_B 3 (_Y 0 _uf1 _uf9 _uf6) (_Q 3 _uf2 _uf7 _uf5 _uf13)) (_H 7 _uf0 _uf336 _uf337 _uf3 _uf28 _uf8 _uf56 _uf58)) (_B 22 (_B 18 (_Y 15 _uf121 _uf122 _uf145) (_Q 18 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em144 (_m 766 _v1)) (_m 1680 _v2)) (_m (-639) _v3)) (_m (-754) _v4)) (_m (-288) _v5)) (_m 130 _v6)) (_m 756 _v7)) (_m (-1008) _v10)) (_m (-6048) _v12)) (_n (-1)))) _uf4 _uf329 _uf330)) (_H 22 _uf71 _uf70 _uf250 _uf149 _uf55 _uf129 _uf15 _uf54)))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x17e85f21924391ed30b9cdea2b5c2c91b14257a270710506656e7339cde07b444d70b3d1d5d791fc122861d195b0501185021a450440ea27490e47b4c2e7373d1c9133dfc5095e89c1c494cad82808c2810d228218739bc907a17a2067a3c8d6ab582640c380d8cadce667e5dbefa15a72e919b7ee7fdc8ff50dabae0918330656cfcba84dbf791ad56b064718683d2d95b9cccfcbb7dcf87d09d23391ff4233dfc5095e89c1c594320c02a32b60a8230a84328a82c05fa17cb9a7bdb2b6b85ce667e59b5f23f9a128d05e1020a15195b0541185421945416040)
  h (by decide +kernel)
end UP9G2
namespace UP9G3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 18 (_B 9 (_B 4 (_Q 0 _uf1 _uf4 _uf9 _uf6) (_B 6 (_P 4 _uf2 _uf7) (_Y 6 _uf5 _uf0 _uf97))) (_B 13 (_Q 9 _uf98 _uf3 _uf14 _uf72) (_B 15 (_P 13 _uf73 _uf11) (_Y 15 _uf319 (_up (_a _v10 _em51)) _uf321)))) (_B 27 (_B 22 (_Q 18 _uf28 _uf12 _uf8 _uf52) (_B 24 (_P 22 _uf53 _uf57) (_Y 24 _uf34 _uf100 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a _em144 (_m 766 _v1)) (_m 1680 _v2)) (_m (-639) _v3)) (_m (-754) _v4)) (_m (-288) _v5)) (_m 130 _v6)) (_m 756 _v7)) (_m (-1008) _v11)) (_m (-6048) _v13)) (_n (-1))))))) (_B 31 (_Q 27 _uf339 _uf338 _uf243 _uf127) (_B 33 (_P 31 _uf15 _uf10) (_Y 33 _uf340 _uf242 _uf146)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x111102a7bd1eb7d9e8e8959efe0868818f5b115199f0ef4b9f36815a25751b9efe886abc8c2e5147ad9f267db9feea2f9e8e829a1b6f4b9f36d0bbd267bf8a1abd13830d2888164fdba80de8f517e70b3d1d12ba8dcf7f043450c1042116a2fa0a686dce167a39f6e7bfad3ef478a1a030c2860444454667c3a056895d46e7bfa21aaf230b9055727dbae1ed0bbd2723ba45fa19ea068918beb517ea2f3e8d6873d1cff791dd5d75a7de8f068b18743e3d45fb7ed42b91ccf373d6d22f3d1d06304ca188c222b9447edbd1e829c0167cb9b5e686a940cc2a414421003e5027edbd1f519a33662b9ff60d57856151ca1e0f8f3decfb79c9d70f2b4d18b3dfd5db3fed69f7a3cd0d456561793d330b18773250fdb7a3e7273e1d12ba8bcfa343fd56b068b18741c06c)
  h (by decide +kernel)
end UP9G3

theorem payF9G  (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i)
 (hf:HFlat g z u n (2*D)) :
 0 ≤ (1896)*i+(-766)*b+(-1680)*v+(639)*k+(754)*r+(-1108)*e+(-130)*w+(-756)*g+(504)*(2*D)+(378)*(g-g%16)+(1396)*(if 0<g then e else 0) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 unfold HFlat at hf
 by_contra! bad
 have mZ0 := ii
 have mZ1 := _w39 bi
 have mZ2 := vn
 have mZ3 := _w29 iv
 have mZ4 := _w2 eu
 have mZ5 := rn
 have mZ7 := _w15 so
 have mZ8 := _w16 er
 have mZ9 := _w17 er
 have mZ10 := an
 have mZ13 := _w30 lo
 have mZ14 := _w46 sh
 have mZ23 := _w44 gd
 have mZ24 := bn
 have mZ27 := _w185 r e
 have mZ29 := _w51 e
 have mZ30 := _w51 v
 have mZ34 : (0 ≤ (-1)*k + (1) ∨ 0 ≤ k + (-2)) := by clear * - ii;omega
 have mZ35 := _w51 k
 have mZ41 := en
 have mZ48 := _w124 g
 have mZ51 := _w186 ii
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,mode9⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f33 : (0 ≤ (-1)*v ∨ (0 ≤ k + (2)*w + (-1) ∨ 0 ≤ (2)*k + (-1)*r + (2)*w + (-2))) := by clear * - mt ii iv;omega
  have f34 : 0 ≤ (-1896)*i + (766)*b + (1680)*v + (-639)*k + (-754)*r + (1108)*e + (130)*w + (756)*g + (-1008)*D + (-6048)*(g/16) + (-1) := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  exact UP9G0.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 a D ((r-e)/2) (g/16)) (_L (u-z/2)))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,mZ3⟩⟩,⟨⟨mZ4,mZ5⟩,⟨(_w8 ki),⟨mZ7,mZ8⟩⟩⟩⟩,⟨⟨⟨mZ9,mZ10⟩,⟨(_w80 ord zd),(_w81 ord zd)⟩⟩,⟨⟨mZ13,mZ14⟩,⟨(_w53 g0),⟨(_w13 g0),(_w54 wi)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w55 z3 vn ii iv),(_w82 z3 vn ii iv)⟩,⟨(_w83 zl),(_w56 mz)⟩⟩,⟨⟨(_w57 sp),mZ23⟩,⟨mZ24,⟨f33,f34⟩⟩⟩⟩,⟨⟨⟨mZ27,_Tu⟩,⟨mZ29,mZ30⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨mZ34,mZ35⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by clear * - ge;omega
  have mZ36 := _w58 ge gd
  have mZ37 := _w84 ve ii iv en
  have mZ40 : 0 ≤ (-1896)*i + (766)*b + (1680)*v + (-639)*k + (-754)*r + (-288)*e + (130)*w + (756)*g + (-1008)*D + (-6048)*(g/16) + (-1) := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  rcases mode9 with far|near|high
  ·have f26 : 0 ≤ r + (-1)*g := by clear * - far;omega
   have f27 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
   exact UP9G1.cert (_B 8 (_H 0 i b v k r e w g) (_Y 8 a D (g/16))) ⟨⟨⟨mZ0,⟨mZ1,mZ3⟩⟩,⟨mZ7,⟨mZ10,mZ13⟩⟩⟩,⟨⟨mZ14,⟨mZ36,mZ37⟩⟩,⟨⟨f26,f27⟩,⟨mZ23,mZ40⟩⟩⟩⟩
  ·have f17 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
   have f18 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
   have f19 : 0 ≤ i + r + (-1)*g + (2)*D := by clear * - near;omega
   have f23 : (0 ≤ r + w + (-2)*g + (-1)*a + (2)*n ∨ 0 ≤ i + r + (-2)*g + (4)*n) := by clear * - near;omega
   have f33 : (0 ≤ g + (-9) ∨ (0 ≤ (-1)*g + (7) ∨ 0 ≤ D + (-2))) := by clear * - near hf zz;omega
   have f34 : (0 ≤ g + (-9) ∨ (0 ≤ (-1)*g + (7) ∨ (0 ≤ (-1)*n + (3) ∨ 0 ≤ D + (-6)))) := by clear * - near hf zz;omega
   exact UP9G2.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 a n D ((r-e)/2)) (_L (g/16)))) ⟨⟨⟨⟨mZ0,⟨mZ1,mZ2⟩⟩,⟨⟨mZ3,mZ41⟩,⟨mZ4,mZ5⟩⟩⟩,⟨⟨⟨mZ7,mZ8⟩,⟨mZ9,mZ10⟩⟩,⟨⟨mZ36,mZ37⟩,⟨f17,f18⟩⟩⟩⟩,⟨⟨⟨f19,⟨f23,mZ23⟩⟩,⟨⟨mZ40,mZ24⟩,⟨f33,f34⟩⟩⟩,⟨⟨⟨mZ48,mZ27⟩,⟨_Tu,_Tu⟩⟩,⟨⟨mZ35,mZ34⟩,⟨mZ51,mZ30⟩⟩⟩⟩⟩
  ·have f11 : 0 ≤ z := by clear * - zn;omega
   have f22 : 0 ≤ (-1)*z := by clear * - zz;omega
   have f25 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
   have f26 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
   have f27 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
   have f29 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
   exact UP9G3.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 a z u D) (_Y 12 ((r-e)/2) (g/16) (u/2)))) ⟨⟨⟨⟨⟨mZ0,mZ24⟩,⟨mZ1,mZ2⟩⟩,⟨⟨mZ3,mZ41⟩,⟨mZ4,⟨mZ7,mZ8⟩⟩⟩⟩,⟨⟨⟨mZ9,mZ10⟩,⟨f11,(_w72 ord)⟩⟩,⟨⟨(_w73 ord),mZ13⟩,⟨(_w52 lo),⟨(_w45 u),(_w35 u)⟩⟩⟩⟩⟩,⟨⟨⟨⟨mZ36,f22⟩,⟨mZ37,f25⟩⟩,⟨⟨f26,f27⟩,⟨f29,⟨mZ23,mZ40⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨mZ51,mZ29⟩,⟨_Tu,⟨mZ48,_Tu⟩⟩⟩⟩⟩⟩
theorem R75x167
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i)
 (hp:HPass g u n ht)
 (hh3:g=0 → u%4=3 → -1 ≤ ht)
 (tl:-2 ≤ tw)
 (tc:-((e-u)%4) ≤ tw)
 (tn:u=0 → 0<n → 4*((e+n)/4)-e ≤ tw)  (src:g=0 → e=1 → i+v=0) (vm:v=1 → a=1) :
 0 ≤ (1000009)*i+(-240617)*b+(-711393)*v+(341864)*k+(257976)*r+(-176328)*e+(-169881)*w+(-200290)*g+(106962)*(2*D)+(54635)*(g-g%16)+(204005)*(if 0<g then e else 0)+(192951)*ht+(41946)*tw := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩ := hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have rr10 := _w11 er
  have rr14 := _w187 ord zd
  have rr20 := _w33 g0
  have rr25:r-k-w ≤ 2*D ∨ k-r+w ≤ 2*D := by clear * - zl;omega
  have rr29 := _w40 gd
  have rr30:4*((e-(u-z/2))/4) ≤ e-(u-z/2) ∧ e-(u-z/2) ≤ 4*((e-(u-z/2))/4)+3 ∧ 4*((e-(u-z/2))/4)-e+(u-z/2) ≤ tw := by clear * - tc zd;omega
  have rr34 := _w189 u zd
  have rr37:e ≤ 0 ∨ i+v ≤ 0 := by clear * - src g0 eu;omega
  have rr39:(u-z/2) ≤ 4*((u-z/2)/4)+2 ∨ -1 ≤ ht := by clear * - hh3 g0 zd;omega
  have rr40:1+(1000009)*i+(-240617)*b+(-711393)*v+(341864)*k+(257976)*r+(-176328)*e+(-169881)*w+(-200290)*g+(106962)*(2*D)+(54635)*(16*(g/16))+(204005)*0+(192951)*ht+(41946)*tw ≤ 0 := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  exact _goP (_B 16 (_W 0 i b v e r k w ((r-e)/2) a u (z/2) D g (g/16) ((e-(u-z/2))/4) tw) (_P 16 ht ((u-z/2)/4))) (_B 22 (_B 11 (_B 5 (_B 2 (_P 0 _cf1 _cf9) (_Y 2 _cf4 _cf5 _cf6)) (_B 8 (_Y 5 _cf3 (_p _v4) _cf20) (_Y 8 _cf14 _cf15 _cf16))) (_B 16 (_B 13 (_P 11 _cf7 _cf111) (_Y 13 _cf112 _cf11 _cf113)) (_B 19 (_Y 16 (_p _v12) (_le _v12 (_n 0)) _cf33) (_Y 19 _cf34 _cf116 _cf49)))) (_B 33 (_B 27 (_B 24 (_P 22 (_al (_le _em13 (_a _v4 (_m 2 _v0))) (_le (_a _v6 _v3) (_a (_a _v4 _v12) _v0))) (_le (_m 16 _v13) _v12)) (_Y 24 (_le _v12 (_a (_m 16 _v13) (_n 8))) (_le _em41 (_s _v3 (_s _v9 _v10))) (_le (_s _v3 (_s _v9 _v10)) (_a _em41 (_n 3))))) (_B 30 (_Y 27 (_le (_a (_s _em41 _v3) (_s _v9 _v10)) _v15) (_le (_g (_n 2)) _v15) _cf21) (_Y 30 (_le (_g (_n 2)) _v16) (_le _em52 (_s _v9 _v10)) _cf119))) (_B 39 (_B 36 (_Y 33 _cf120 (_al (_le _v3 (_n 0)) (_le (_a _v0 _v2) (_n 0))) _cf121) (_Y 36 _cf122 (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 _v0)) (_m (-240617) _v1)) (_m (-711393) _v2)) (_m 341864 _v5)) (_m 257976 _v4)) (_m (-176328) _v3)) (_m (-169881) _v6)) (_m (-200290) _v12)) (_m 106962 _em24)) (_m 54635 (_m 16 _v13))) (_m 204005 (_n 0))) (_m 192951 _v16)) (_m 41946 _v15)) (_n 0)) _0)) (_B 42 (_Y 39 _0 _0 _0) (_Y 42 _0 _0 _0))))) (_Ps 0x1f1d5bb473d12b5b5cfe36ded73f3f1cfdf094a16361a2169c99f8e3eda8e70c1d1b99a0a586e3cea54c32413297cfc71a4c25db273530d064c11c8a9a89f566f79f8e7ef8c2289676d54b078c4c541b0d4fb4e4cfc714dd473449ca3ff5c6d2c3778dc93c1e413297cfc71a4c25db273530d064c11c8a828d81208b043a2938e2e7e398a6308a259db552c1e293307d1c33f1cdd28ffd71b4b0dde3724f078a4c30a4e8ffa3867e39ba51ffae36961bbc6e49e0f1c9898e6ad26293ae7e7e3992630e206289676d5d4c3441304720004880c293a7267e38a6ea39a086309d5f47b3470d922ca5f3f1fe90979595a786832608e46c34e4cfc71f6d6d73f8d473a368f668e1b8c11b85882652f9f8ff484bcacad3c3419304722c0a3604822c10e8a4e38b9f8e629ab563084a30b307c7173f1cc0b09441618e6f47fc61470cfc731fe8f668e1b1c58a8eb9f9f8ff484bcacad3c34213047226000122050624cf6306021608d751201c53744fd5ab834a57e564d5311d1eca186c727a8cd29c99fbead7adaea3db6f70bf8a2596087d6c40493048a6c1cd29c98d2612ed939a986842608e451b02411608745279a51c3314c61144b3b6aa583c52706a386aa384618b7351cf625d1c33755af5b5d47ba36396915b107ae351c36493048ae6ad27cecd2649b65e68984bb64e6a61a1c98a8f348d2612ed939a98683262602390002446a28959fc64038c263fd1ecd1c3630b1b0d10b201c7db4c7d13f860e8da3d9a386c816687a39e885900e6eb4f689fc30746d1ecd1c3648b449d0df47ad54708c416d3ba85e8f5af1f463a586078c2c122801d001a2a6a27d5ab564038c263fd1ecd1c3630b1512df8354fb51cd54708c516ad7a9f7463a58607882c1228a86c1cd29c9fd212f2b2b4f0d084c11c8a3604822c10e8a4f34a386629ab563084a30b307e69470cc0b09441706a386aa384618b1b5d897470cdd56bd6d751ee8ddcb1a56c41eb8d470d904c1228a8f34fd212f2b2b4f0d064c11c8980004881418933d8c180858235233514e4d22714dd13f56ae0d295f959354c4347b2861b209ea26f7a44e7efab5eb6ba8f6dbdc2fe28965821f5b10124c12294be9138d2612ed939a986832608e451b02411608745271c5d227314c61144b3b6aa583c52706a386aa384218b7351cf470ca3356bd6d751ee8d8e5a456c41eb8d470d904c122b9ab49f3ab9fa44e649b65e68984bb64e6a61a2098a8eb9fa44e34984bb64e6a61a10989808e4000911a8a2567f1a72630a44e63fd1ecd1c3638b1b0d10b4e4d2271f6d31f44fe183a368f668e1b2459a1e8e7a2169c99466d3da27f0c1d1b47b3470d922d127437d1eb551c21105b4eea17a3d6bc7d18e96181e30b048a00740068a9a89f56ad5a72630a44e63fd1ecd1c3638b1512df8354fb51cd547084516ad7a9f7463a58607882c1228a852fa44ff484bcacad3c34193047228d81208b043a2938e2e91398a6ad58c2128c2cc1f1c5d227302c25105c1a8e1aa8e10862c6d7470ca3356bd6d751ee8ddcb1a56c41eb8d470d8e4c1228a8eb9fa44ff484bcacad3c34213047226000122050624cf6306021608d5cd473d0bb14de0d51cd043295e85196ae21a3d9430ddd27d4f0c906dcd56ef9d42ecdd5edd34f295f959354c4347b2861b2098dae85d8a6f06a8e6bf394af0414b2d8868f668e1bf57e92c3239b130587355bb3e4d1cfed4fdf56bd6d751ee17f144b7a685ad890a260915cd5a4f9ded4c936cbcd130976c9cd4c34393151fb51a4c25db273530d064c4c0472357f3bdaa726705c306dbd84a38b307fb5470cc0b094416440d5fceae7e889a176705c306dbd84a40b1d06d742ec537835473410d01b2a2f6860d4c4347b2861bba4fa9e1920d8dae85d8a6f06a8e6bf3a036545cdd0195c4347b3470dfabf4961920d8b1a8a3ffda9fbead7adaea3db6f70bf8a25e45fdd6c48493048a2a3f6bf484bcacad3c341930472260a028d81208b043ac499ec60c042c11a920420615fd1cf18ccfc714de0d51cdb7b2a2eb151eae1fa3d9e9e1b2898d5e2bf9ec63199f8e6eab5eaff94effbf8f571051ecf4f0d924c12294be7e38d2612ed939a986832608e451b02411608750c3408d08f473c7173f1ce0f4a1c61344b3b6ad3c1e4930c8118afead5b146d3fb6f68e19f8e63fd1ece961b285b9ab498a4eb9f9f8e6498c38818a259db57530d104c11c80012203211e8e7a7267e39bab6bb29fd5394ef99a0a586f324ca78679db4a783ca36361a7267e38fb6b6b9fc6a39d1b47b3470dc608dc2c413160a5f3f1fe90979595a786832608e451b02411608745271c5cfc7314d5ab18425185983e38b9f8e60584a20b0c847a39e8ffa3867e39bab6b9fc746d1eca186ea3188e0f2898a8eb9f9f8ff484bcacad3c34213047226000122050624cf6306021608d751201c53744fd5ab834a57e564d5311d1eca186c7261857f3e4d1cf18cd5ff625cdd69ed47329de8f67a786cb16add9ec6ad7b4eebc7968eb07fda488081600741229b0734a72634984bb64e6a61a1098239146c09045821d430d023423d1cf9a51c3383d287184d12cedab4f07924c30afe8e78c66c4ba3866ea39689fd1b47b3d3c3650b449d177470d54708c4167b1a386aa5af1edbba11f461fda4880816091400eb9ab49f3b349926d979a2612ed939a98687262a3cd234984bb64e6a61a0c989808e4000910361900e3eda63e89fa0868bba036545fcf054f11d1eca186c9263578afe7b18c66c4b9badbbb29e53bd3f9cf5f1051ecf4f0d924c1228d864039ba8f5b4f689f947feb8d470dfcef14f0c8e4d127437d1eb551c231059ec68f5b4eebc7a85e5a3ac1ff692202058245003a00375144ad1a79a5393184fdf094716361a2164038fb698fa27e8bba036545fcf054f11d1eca186c9263578afe7b18c66c4b9badbbb29e53bd3f9cf5f1051ecf4f0d924c1229a1e8e7a216403adae6eb4f689fd1b47b3470d922d127437d1eb551c231059ec68f5b4eebc7a85e5a3ac1ff692202058245003a003454d44fab5f9c807184c7fa3d9d2c3630b1512df8354fb51cd54708c5167b1a9f6ad7968eb07fda4880616091454160d839a5393fa425e56569e1a1098239146c09045821d149e69470cc5356ac6109461660fcd28e1981612882c6d7625d1c33751cb44fca3ff5c6a386fe778a7864726893a2ee8e1aa8e11882cf63470d54b5e3db77423e8c3fb4910102c122801d151e69fa425e56569e1a0c982391300009102831267b183010b046a466a29c9a44e29ba27ead5c1a52bf2b26a98868f650c364130c2bf9f268e78c66aff9466d3da8e653bd1ecf4f0d942d5bb3d8d5af69dd78f2d1d60ffb4910102c00e8245297d2271a4c25db273530d064c11c8a3604822c10ea186811a11e8e78e2e9139c1e9438c2689676d5a783c9261857f473c633470ca33472d13fa368f67a786c916893a2ee8e1aa8e10882cf63470d54b5e3db77423e8c3fb4910102c122801d735693e7573f489cc936cbcd130976c9cd4c34413151d73f489c6930976c9cd4c3421313011c80012206c34e4d2271f6d31f44fd04345dd01b2a2fe782a78868f650c365131abc57f3d8c63328cdb77653ca77a7f39ebe20a3d9e9e1b20982451b0d39328cd1eb69ed13f28ffd71a8e1bf9de29e191c9a24e86fa3d6aa384220b3d8d1eb69dd78f50bcb47583fed244040b048a0074006ea2895a34e6f78c29139fbe128e2c6c3442d393489c7db4c7d13f45dd01b2a2fe782a78868f650c365131abc57f3d8c63328cdb77653ca77a7f39ebe20a3d9e9e1b2098245343d1cf442d3935b5ca3369ed13fa368f668e1b245a24e86fa3d6aa384220b3d8d1eb69dd78f50bcb47583fed244040b048a00740068a9a89f56bf3a72630a44e63fd1ece961b1c58a896fc1aa7da8e6aa384228b3d8d4fb56bcb47583fed244030b048a2a0b052fa44ff484bcacad3c34193047228d81208b043a2938e2e91398a6ad58c2128c2cc1f1c5d227302c251058dae8e194668e5a27e51ffae351c37f3bc53c32313449d177470d5470844167b1a386aa5af1edbba11f461fda4880816091400e8a8eb9fa44ff484bcacad3c34213047226000122050624cf6306021608d5cd473d0bb14de0d51cd043295e85196ae21a3d9430ddd27d4f0c906dcd56ef9d42ecdd5edd34f295f959354c4347b2861b2098dae85d8a6f06a8e6bf394af0414b2d8868f668e1bf57e92c3239b130581abc57f3e4cf6318cfb53f7fa9f56be17ffbedfd6c4850b048ae6ad27cef6a649b65e68984bb64e6a61a1c98a8fda8d2612ed939a98683262602391abcf63650fb54e4ce0b8b5f1076dec25245983fdaa38660584a20b2206afe7573f444d0bb302c251858e836ba1763eda63e89fa0868bba036545fcf054f10d1eca186c9263578afe7b18c67da9fbedbbb29f0bfb225b2313ebe2424982451b5d0bb3751eb69ed13f28ffd71a8e1bf9de29e191c98a4e8ffa1766ea3d71b7a50e51ffae351c37f3bc53c32413449d92f47ad5470844167b1a3d6d3baf1ef1fa11ec2bfda48908160914000801d001aadda39e8ffa9ee943a256b6ba34edbda17663fd1ecd1c3658b1b5d10b42ec7db4c7d13f45dd01b2a2fe782a78868f650c364931abc57f3d8c633ed4fdf6ddd94f85fd912d9189f5f12124c1229a1e8e7a3fe885adae85d9bad3da27f46d1ecd1c3650b408d08f3d8d1ff442f1076ded0bb3751eb8dbd28729de8f650c3668b449d92f47ad5470844167b1a3d6d3baf1ef1fa11ec2bfda48908160914000801d001a2a0dae85d9ba8e5adae8d3a8e746dc2a94f0df88e54f0c904d54b56ed78f054316007454473d1ff53ed0bb14dd473449ec2b4a1ca3ff5c6a386fe778a7864a2696fa24e8bba9f6a39aa8e108c2cf6353edb77423fa9bfb49120c2c122800115058151fb5fa425e56569e1a0c9823913050146c09045821d624cf6306021608d4902103c) 38 ⟨⟨⟨⟨⟨ii,bi⟩,⟨vn,⟨iv,en⟩⟩⟩,⟨⟨eu,⟨rn,(_w31 ki)⟩⟩,⟨so,⟨rr10.1,rr10.2⟩⟩⟩⟩,⟨⟨⟨an,rr14.1⟩,⟨rr14.2,⟨(_w14 lo),sh⟩⟩⟩,⟨⟨rr20.1,⟨rr20.2,wi⟩⟩,⟨(_w88 z3 vn ii iv),⟨rr25,(_w128 mz)⟩⟩⟩⟩⟩,⟨⟨⟨⟨sp,rr29.1⟩,⟨rr29.2,⟨rr30.1,rr30.2.1⟩⟩⟩,⟨⟨rr30.2.2,⟨tl,(_w188 vm ii iv)⟩⟩,⟨hl,⟨rr34.1,rr34.2⟩⟩⟩⟩,⟨⟨⟨(_w190 h1 zd),⟨rr37,(_w191 h0 g0 zd)⟩⟩,⟨rr39,⟨rr40,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr10 := _w11 er
  have rr14 := _w89 ord
  have rr17 := _w36 u
  have rr21 := _w74 gd
  have rr22 := _w33 zz
  have rr24:g ≤ r := by clear * - far;omega
  have rr25:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far;omega
  have rr27:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - far;omega
  have rr30 := _w40 gd
  have rr31 := _w129 tc
  have rr35 := _w90 u
  have rr38:1+(1000009)*i+(-240617)*b+(-711393)*v+(341864)*k+(257976)*r+(-176328)*e+(-169881)*w+(-200290)*g+(106962)*(2*D)+(54635)*(16*(g/16))+(204005)*e+(192951)*ht+(41946)*tw ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _goP (_B 16 (_W 0 i b v e k w r ((r-e)/2) a z u D (u/2) g (g/8) (g/16)) (_Q 16 ((e-u)/4) tw ht (u/4))) (_B 25 (_B 12 (_B 6 (_B 3 (_Y 0 _cf1 _cf8 _cf9) (_Y 3 _cf4 _cf5 _cf6)) (_B 9 (_Y 6 _cf3 _cf17 _cf18) (_Y 9 _cf19 _cf7 _cf2))) (_B 18 (_B 15 (_Y 12 _cf35 _cf36 _cf11) (_Y 15 _cf22 _cf23 _cf24)) (_B 21 (_Y 18 (_al (_le (_s (_a _v8 _em23) _em27) _v4) (_le (_s _v6 _em27) _em62)) _cf123 _cf37) (_Q 21 _cf38 _cf39 _cf2 _cf12)))) (_B 37 (_B 31 (_B 28 (_Y 25 _cf10 (_le _v13 _v6) _cf125) (_Y 28 _cf126 _cf40 _cf41)) (_B 34 (_Y 31 _cf31 _cf50 _cf51) (_Y 34 _cf32 _cf21 (_le (_g (_n 2)) _v18)))) (_B 43 (_B 40 (_Y 37 (_le _em82 _v10) _cf129 _cf130) (_Y 40 _cf131 _cf132 _0)) (_B 46 (_Y 43 _0 _0 _0) (_Q 46 _0 _0 _0 _0))))) (_Ps 0x92b415d3437e6e393f9cfa71453068bc243936a63126e3caf467b59f4f30fa00e08a6ebaa8e0d249a796a6d8e269a583420b165a1c47e337401e2173dbd9bb3dad6973e9c292c5a79e389a0ae0d062c60e8b282b9fd6b4bc72bff9f4e927c42e14922c8c16464b9e4937601cf6feaad93327ec514c1a998309262c8c973c926ec039ededc5a1b64fd8a298353306124c5c7493d3cb601c57b6e1c683145238b00622e3a49e9e5b00e2bdcc56ef18d6e28a4816093420c967f5aecf1ca49ec039ede7d3b116fcf9f2e14982c5c7493d3cb601c57b6dfc683145238b00622e3a49e9e5b00e2bde236ef18d6e28a4816093470009a003421c901d24acfef4d0da1514d9337568d7401f62e29cf3d96be1a24992567f7a686d0a8a6c99baaf01a00e14c4ac04f0d124c4c24acfef4d0da1514d93331dc29a58f09e131c9898615a6aecb3a49e37798ee14d2c784f0e0c4f09415c6cf9e66271bbc9fb145306a660c1c98c8ebffa686927a65f465bab46ba00fb1714e79ecb5f0d124c6475ffd343493d32fa32dd5780d0070a6256027868926260c8ebffa686927a65f465bab30fa00e08a7247a14c264931312037e4c7fb0983160134a0480d6db1fec280c59409018ff614042ca030ada15d8e791bbcfa7145306a660c1899405029ca02302269856d08dde63b8534b1e13c382131c03208f5f18fe7417d1373e2d7a33dae5535a5d2ff4a0d007245268b4f2d4db1c4d34b0684162ca6ae7f3e23f19ba00f10b9ededc19ed6b4b9f4e14982d7cf1c4d057068316307505fa36da83745c2d105a927f3a0be9e5b00e84f9ede733aa67317bbc69619f16149a2c0268e192cfeb8e4fe7417ec1740cd88b88af11369ff43a3d4c6260b171cfe74f2d80715edb871a0c5148e2c0189011083259fd6bb3c727f3b00e7b79f4ec45bb8e7cb85260b171cfe74f2d80715eddff1a0c5148e2c0188e02e39fce9e5b00e2bde22eef18d6e28a481609340068439203a2c8c973ccc4e901a8a6d4199ee4fd8a298353306124c64731bd8634d2e793e9c514c1a99830626679b2ce6379f164399fd6bb39eee80385248b087f7a6aebffa6867f390e67f5d19e803bf3e81b9eee7cb8229385a8a6dbf9f4614062c41898569ab9fce4399fd7467a00f887b117311d3767f5f17942c520af9e389a0ae0d062c60e91810e4a02827e5028a6d4185010b280647370da8333dd8634d2e793e9c514c1a9983082643985008b087250140a728059192e79989d203514da8333dc9fb145306a660c2498c8e637b0c69a5cf27d38a2983533060c4c64731bc8733faf10b3ddd007045238b0872501413f2814536a0c280859403239b86d4199eec31a6973c9f4e28a60d4cc1841321cc280458439280a0539402619e66e1b50667b9f1663b8534b1e13c263131312035b6c7fb0983160134c2b4d5cddf44dcc770a6963c278705263806412706c74210574d0df9b8e524f3e9cd14c1a99848826d4c624dc795e8cf6b3e9e61f401c114dd7551c1a493524937b0bd1373e2db833dae5535a5d2ff4a0d007245260b5f3c713415c1a0c58c1d1650573fad6978e57ff3e9d24fb0bc292459182c8c973c926ed439ede997b2664fd8a298353306124c59192e7924dda873dbdf9f436c9fb145306a660c2498b8e927a796d438af6dbf8d0628a471600c45c7493d3cb6a1c57bc46dde31adc514902c12684192e39493da873dbddc73e9df9bd414c00144f0e144c5c7493d3cb6a1c57b77fc683145238b00622e3a49e9e5b50e2bde22eef18d6e28a4816093470009a003480e92567f7a686d0a8a6c99bab46ba00fb1714e79ecb5f0d124c92b3fbd34368545364cdd5780d0070a62560278689262612567f7a686d0a8a6c9998ee14d2c784f098e4c4cc250571b3e79989c6ef27ec514c1a99830726323b2ce927a4069979c2663b8534b1e13c38393191d7ff4d0d24f4cbe8cb7568d7401f62e29cf3d96be1a249918679a49e901a65e7099f16eabc0680385312b013c34493130cf3493d2034cbce133e2dd5987d0070453923d0a613249898901bf263fd84c18b009a502406b6d8ff614062ca0480c7fb0a0216501856d0aec73c8dde7d38a2983533060c4ca02814e50044d30ada11bbcc770a6963c278704263806411b1d08415d3437e6e393f9cfa7345306a66122098f5f18fe7417d1373e2d7a33dae5535a5d2ff4a0d007245268b4f2d8671c4d34b0684162ca6ae7f3d85e7b7b51e7b5b51719bad2e7d3a00e14982c21cacce389a0ae0d062c60ea0bf469b506e8b85820b524fe7417d3cb6a1d09f3dbce67604e62b778d2c33e2c29345804d1c3259fd71c9fce82fa876819b117115e226d3fe8747a98c0c162e39fce9e5b50e2bdb6fe3418a291c5803120221064b8e4fe76a1cf6f5f2cfa77e6f5053000513c38513171cfe74f2da8715edf971a0c5148e2c0188e02e39fce9e5b50e2bdbf26ef18d6e28a48160934006901d16464b9e6627480d4536a0ccf727ec514c1a9983092632398dec31a6973c9f4e28a60d4cc1831333cd96731bcf8b21ccfeb5d9cf77401c29245843fbd3575ffd3433f9c8733fae8cf401ddc740dcf773e5c1149c2d45377fcfa30a031620c4c2b4d5cfe721ccfeba33d007c43d88b988e9bb3faf8b8a1629048c087232398dec31a6973c9f4e28a60d4cc18313191cc6f21ccfebc42cf77401c1148e2c21c89867998de7c5bab30fa00e08a7247a14c26313130a02827e5028a6d4185010b280cf3370da8333dcf8b618d34b9e4fa7145306a660c24990e614022c21c9405029ca0480d6db1fec260c5804d30ad357377d13731dc29a58f09e1c1498e019046c27048) 42 ⟨⟨⟨⟨⟨ii,⟨bn,bi⟩⟩,⟨vn,⟨iv,en⟩⟩⟩,⟨⟨eu,⟨so,rr10.1⟩⟩,⟨rr10.2,⟨an,zn⟩⟩⟩⟩,⟨⟨⟨rr14.1,⟨rr14.2,(_w14 lo)⟩⟩,⟨(_w48 lo),⟨rr17.1,rr17.2⟩⟩⟩,⟨⟨sh,⟨ml,(_w59 ge gd)⟩⟩,⟨⟨rr21.1,rr21.2⟩,⟨rr22.1,rr22.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w32 ve ii iv en),⟨rr24,rr25⟩⟩,⟨rr27,⟨rr30.1,rr30.2⟩⟩⟩,⟨⟨rr31.1,⟨rr31.2.1,rr31.2.2⟩⟩,⟨tl,⟨(_w188 vm ii iv),hl⟩⟩⟩⟩,⟨⟨⟨rr35.1,⟨rr35.2,(_w91 h1)⟩⟩,⟨(_w92 hs),⟨rr38,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr10 := _w11 er
  have rr17 := _w36 u
  have rr21 := _w74 gd
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr25:g-2*D ≤ r+i := by clear * - near;omega
  have rr27:u ≤ 0 ∧ 0 ≤ u ∧ 1 ≤ n := by clear * - near;omega
  have rr28:a+2*g-w-r ≤ 2*n ∨ 2*g-r-i ≤ 4*n := by clear * - near;omega
  have rr30 := _w40 gd
  have rr31 := _w129 tc
  have rr38:4*((e+n)/4) ≤ e+n ∧ e+n ≤ 4*((e+n)/4)+3 ∧ 4*((e+n)/4)-e ≤ tw := by clear * - tn near;omega
  have rr39:n-2 ≤ ht := by clear * - hn near;omega
  have rr40:n ≤ 3 ∨ 3 ≤ ht := by clear * - hn near;omega
  have rr41:1+(1000009)*i+(-240617)*b+(-711393)*v+(341864)*k+(257976)*r+(-176328)*e+(-169881)*w+(-200290)*g+(106962)*(2*D)+(54635)*(16*(g/16))+(204005)*e+(192951)*ht+(41946)*tw ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _goP (_B 16 (_W 0 i b v e r k w ((r-e)/2) a (u/2) u g (g/8) D n (g/16)) (_Q 16 ((e-u)/4) tw ((e+n)/4) ht)) (_B 20 (_B 10 (_B 5 (_B 2 (_P 0 _cf1 _cf9) (_Y 2 _cf4 _cf5 _cf6)) (_B 7 (_P 5 _cf3 (_p _v4)) (_Y 7 _cf14 _cf15 _cf16))) (_B 15 (_B 12 (_P 10 _cf7 (_le _em39 _v10)) (_Y 12 _cf134 (_le (_n 8) _v11) (_le (_m 8 _v12) _v11))) (_B 17 (_P 15 (_le _v11 (_m 8 _v12)) _cf10) (_Y 17 _cf42 _cf43 (_le (_s _v11 _em23) (_a _v4 _v0)))))) (_B 30 (_B 25 (_B 22 (_P 20 _cf44 (_p _v10)) (_Y 22 (_le (_n 1) _v14) (_al (_le (_s (_s (_a _v8 _em24) _v6) _v4) _em28) (_le (_s (_s _em24 _v4) _v0) _em41)) (_le _em66 _v11))) (_B 27 (_P 25 (_le _v11 (_a _em66 (_n 8))) _cf31) (_Y 27 _cf50 _cf51 _cf32))) (_B 35 (_B 32 (_P 30 (_le _em42 (_a _v3 _v14)) (_le (_a _v3 _v14) (_a _em42 (_n 3)))) (_Y 32 (_le (_s _em42 _v3) _v17) (_le (_s _v14 (_n 2)) _v19) (_al (_le _v14 (_n 3)) (_le (_n 3) _v19)))) (_B 38 (_Y 35 (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 1000009 _v0)) (_m (-240617) _v1)) (_m (-711393) _v2)) (_m 341864 _v5)) (_m 257976 _v4)) (_m (-176328) _v3)) (_m (-169881) _v6)) (_m (-200290) _v11)) (_m 106962 _em23)) (_m 54635 _em66)) (_m 204005 _v3)) (_m 192951 _v19)) (_m 41946 _v17)) (_n 0)) _0 _0) (_Y 38 _0 _0 _0))))) (_Ps 0xc811a5beaf9bd06cc99f26f01f57edf5e246883d8669e9d223835cec247130c811c92e969a5beaf9bd06883cff6a09bc06df5a7a6288e0d4cc24693086228d81008b043a687a126f41b7d724bf576a67a236f01a20e9e98a238353309164c024e24ea9d82a10b044bd5bad276d983618b0482e6a126e01b7d7d59a236f01e246883d8669e98a238353309164c881f1d6933ded093af5dbebeabec334f4d303780cd11ef1e74f0b964c5c) 36 ⟨⟨⟨⟨⟨ii,bi⟩,⟨vn,⟨iv,en⟩⟩⟩,⟨⟨eu,rn⟩,⟨so,⟨rr10.1,rr10.2⟩⟩⟩⟩,⟨⟨⟨an,rr17.1⟩,⟨rr17.2,⟨(_w59 ge gd),rr21.1⟩⟩⟩,⟨⟨rr21.2,(_w32 ve ii iv en)⟩,⟨rr24.1,⟨rr24.2,rr25⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr27.1,rr27.2.1⟩,⟨rr27.2.2,⟨rr28,rr30.1⟩⟩⟩,⟨⟨rr30.2,rr31.1⟩,⟨rr31.2.1,⟨rr31.2.2,tl⟩⟩⟩⟩,⟨⟨⟨rr38.1,rr38.2.1⟩,⟨rr38.2.2,⟨rr39,rr40⟩⟩⟩,⟨⟨rr41,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr10 := _w11 er
  have rr14 := _w89 ord
  have rr17 := _w36 u
  have rr21 := _w74 gd
  have rr22 := _w33 zz
  have rr24 := _w93 high
  have rr29 := _w40 gd
  have rr30 := _w129 tc
  have rr34 := _w90 u
  have rr37:1+(1000009)*i+(-240617)*b+(-711393)*v+(341864)*k+(257976)*r+(-176328)*e+(-169881)*w+(-200290)*g+(106962)*(2*D)+(54635)*(16*(g/16))+(204005)*e+(192951)*ht+(41946)*tw ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _goP (_B 16 (_W 0 i b v e k w r ((r-e)/2) a z u D (u/2) g (g/8) (g/16)) (_Q 16 ((e-u)/4) tw ht (u/4))) (_B 29 (_B 14 (_B 7 (_B 3 (_Y 0 _cf1 _cf8 _cf9) (_Q 3 _cf4 _cf5 _cf6 _cf3)) (_B 10 (_Y 7 _cf17 _cf18 _cf19) (_Q 10 _cf7 _cf2 _cf35 _cf36))) (_B 21 (_B 17 (_Y 14 _cf11 _cf22 _cf23) (_Q 17 _cf24 _cf37 _cf38 _cf39)) (_H 21 _cf2 _cf12 _cf10 _cf45 _cf46 _cf47 _cf48 _cf21))) (_B 44 (_B 36 (_B 32 (_Y 29 _cf40 _cf41 _cf31) (_Q 32 _cf50 _cf51 _cf32 (_le (_g (_n 2)) _v18))) (_H 36 (_le _em82 _v10) _cf129 _cf130 _cf131 _cf132 _0 _0 _0)) (_B 51 (_B 47 (_Y 44 _0 _0 _0) (_Q 47 _0 _0 _0 _0)) (_H 51 _0 _0 _0 _0 _0 _0 _0 _0)))) (_Ps 0xef6969a66e3ca5c6848512f22a5864626a4a49e37fa66ebe5a1b67c5afa79b14f405d2ff4a0c9141a2d3374cbfb109c3164e0e37027a5a6c019f3e99baf96be9e6672cf6b41ecfa7d47c582283c5a66f8a9f6212062d17f3ebd04bc53faf352ddcab89629bbcec080e58b089a307471b813d2d31bfd3375f2d7d34bad07b401faef3e9f51f1608a0e1600249c5f2d03709c2164e2fa697584e10b2709c4b93838da1569278dfe99b8f2be59f2ebe9e63e9c51441a99830b2699ba65fd884e18b271337a34fb109031638da1569698dfe99baf96be9e698adde73e5c9fb145106a660c309844d2717cb40dc27085938be9a5d613842c9c2712e4e0e010e532f7e5cfa309031610c6814b4d8034cddf93528cf8b6e0cf6b3e9db5045175d54706964cf8f289698dfe99b8f31d59f367d3b6a08a2ebaa8e0d289903f2bf26a51af9f112ff82dcf3701c916000460e804d31517f8c969a0be3ce296c33a12144bc8a961924990670278b2e37fcdde89bb516975a0f67bbb02e803922830584391ded2d3417c79618cf536e4cd90a25e454b0c904d863759cf5307831600f483342ad2d31bfe6ef44dcf8b6c8f553ddd0070a0b1610e4700c8340a5a682fa5f63cb0c6848512f22a5864727848ae6969a0bea29b3567c5b6479945b3ddc514676e0961b2c98439a049374bec794b8d090a25e454b0c8c4c71b6851cb4becf6b3e7d7d3d550077e7d0373ddcf970a0d165f5b4297d9f3ea3bafa799b7f3e8d2c30451581e470c944c4188439205f3a18e927a65ecd5c186f1b9f16b379ed6b85a5dedaa2283859021ed007493d2fb78dc7959ae20d6e28a0a16307455f2f9da1830d033670cf5341fd0070a09165638ae6d0a3967b5b57689bbf579a8e73e6cfa7145106a660c3099f1e991a397061b57689bcca679ba0667b5a0c60b162c00084390c825046814b4d05f4bec79619d090a25e454b0c8e4d32315cc597472cf6b19cddc7ebad18b729cfa7d468a0c169918ae62cba3967b58ce6ee3f5cf473b94e7d3ea345060b1c6d2d3472d05f4becf6b3e7da8bd55007771dae3d47c585070b4c8d0c7472da8b4baddc740de653890cf6b5c2c1b2c598110002001532f77fcfa309c31620c421c9387c7944b4d6db779d93f5c0cf8b8eacf9b670d090a25e454b0c984c6634b4d1cb5b6dde764fdd173dacf8b8eacf9b993cf973e9db5045175d547069e4d32f63ccfa309031610c4f93431d2d3472d32f66ad93f745cf6b3e7cf8b8eadfabcd6279f4e28a20d4cc18813000a10e6814b4d6db779d93f5c0cf8b77cd090a25e454b0c924f0915cd2d34cbd9ab64fcf8b59bcf6b862f31f4e28a20d4cc1861308727c7fca97dadb6ef3c16eb35c4604072458c1d0002b6dba563fd84e18b0c824e265ecd584e10b272814b4d05f4bec79619d090a25e454b0c8e4da8b4bac2708584392709c4b93940a5a697dbc6e3cc746848512f22a5864727848ae6969b7067b5bc6edc5a1b67c5bf5f98fa7145106a660c30984396a487b8e52d36e1cfa336428979152c323930062d490f71ca5a7315a9466c8512f22a58647260935f936aec7fb094316190417ca97dbf26a51af9f118101c8163074026844d001a1040b2ed75a44722ba02e4fbc63628e6a40530d904ddf394bcf5307831610f4208165daeb59bcf6b862cdcb27dd007245050b18724088165d3534b8cf5359ac7e73e9c282459c1d08205974d4da8f6bacf6b5f4cdcb27dc914142c41cb52205974f9e4577f45147d738961a189c7474e99ea60f062c21e8f5e20f9f165df8f3dadfaf332d0070a091630e4a25a6d73b37e84fcc7689b9f169f3a3ee80ba5ff3239f36941cc5c5078b3e3ca25a69a9b5cece19ea731d8f34719f366c8512f22a5864c26631a5a6d73cc763cd1be7cbbaadab228c91e8530d124c6636b9d9c33d4d9bf89625d88e7d1b0203942ce188001087ad488431c59766fd09f516db5b0dd88b988e9bb3faf8c8b16490500e8f5e20f9f165d35366ecf6b7eacccb0a091620e4a13165c9e34d4dae74f3c7e73e9c28205941d001a4088165c9e34d4d6671f9cfa70a0816407639f58ccf5307831600f70915cc5971bbd737cca2d9eee28a33b704b0d904c21c8a41417ec3bec4240c590243da00e927aa9669da0be9c7a5feab59f1614162d05f514fb109c3164e17a7f2aa971312f779d8101c7164e28a6cd584e10b270815a6d54b233c1a1059384e25c9c2f4fe5552e22db6a51b02038e2c026844d20442096863c72969aa963f38dde7bb85050b0c82207477b493d9ef1e586742428979152c3231320cd24f472d4536d8d9ef745cf6b3e7cf8b19ccfa7145106a660c309843931517f8c49b8f2e57a5c6848512f22a5864826419c09ed08dff0efa26ebe9a5d683d9eeec0ba00e48a0c1610e477b24dc79619d090a25e454b0c8a4c83342ad24f1bfe1df44dcf8b6a2f553ddd0070a0b1610e4700c8262a2ff19217417c7972bd2e33d4d6bb36428979152c325934b8d5373d4c1e0c5803d1c6e04f0446ff6b1cad35f4d2eb41ecf77605d007245060b08723bda42e82f8f2c339ea68a59b2144bc8a9619209b0cf3259ea60f062c01e8e3685582237fb58e569b517aa9eee80385050b08723828a6f2b9f4613862c4189384e4dc9c514db6309c2164e18a8bfc6485d05f1e58633d4dcaf452cd90a25e454b0c964d863992cf5307831600f477b485d05f1e58633d4db9336428979152c32413618dd673d4c1e0c5803d1c1b234bac2708584392709c4b9387c7940458035b6d4a38e9cf9b619d090a25e454b0c944cd17485d6db528e3a738339f5c67c5b6869618228ac0f23864b2608420971ca42ec01f5bf277a06683f85050b1822b6de266a51ae0615882c320880446ff8e9d0036a2cdcb401fadb3e9c282858005087340822c01adb6a51a5c6848512f22a5864726104022c019f3edc19ed6be9999680385050b087240fcab6da947d6baf9f118101c8163074000804da05217417d2fb1e58673d4d14b36428979152c32493619e64b3d4c1e0c5803d0890ba5f67cf8ce7321aa66a2dcc7e89bd1eca188753e3b0d944c2242e97d9f3e339cc86da1b38e7b5b94f31fa26f99a0a5884c1690ba5f67cf8ce7321b686bb7cc6684fcc8e7cdcc7e89be668296213458c1d0808a39697d9ed67cf8ce7321b686bb585050b582a90ba396339cc86fa79c6d9cf6b729df0f98fd137ccd052c4260b048e5b58e81bc5e69919ed6863ae16ab586650b28228638228e5b58e5698ce6fa7a006db39ed6e539eef52985068b000a991a18e8e5b58e81bb516975c9def959ed6b8583658b00026044e088e3690ba39682fa5f67b59f3ed63b517aaa00f621a1b67bb9f16141e2c11684393e3d32328d0bcae7d1a56e7cda5c6848512f22a5864a265638ae6d0a3967b5a8a6db1a56e7cdafa798fa7145106a660c30984396a4a342f2b9f46971a12144bc8a96191c997d6d0a5f67cfbcae7d1afa7995334b0c114560791c325133e3d1cb514db6349eec173cdd32340ccf6b418c162c5941108720005453795cfa309c3164e139372714536d8c27085938d494045e573e8d86742428979152c323936a2d2eb09c21610e49c2712e4e0831a052174bed93f1e59c342428979152c323935252174becf9f5b6d4a36a3cf6b64fcf8b604d2c37eaf305070b08723932336ed2176a3cf6b64fd43b40cd88b6d4f8beb4da7fd0e8f53189c2da921ee39493db873e8cd90a25e454b0c8e4e8d36e1cfa309c3164e139372728d36d8c27085938d49404569b401db873e8cd90a25e454b0c904c9c2712e4e00316a487b8e521798ad4a336428979152c32393049a40456db74ac7fb094316190417ca97dadb6a51accf118101c8163074026800d3e3cbe70452b73e6ddf338adfd1451f5ce258688265f39f3e08a56e7cdacde7b5c316665a00e14142c61c97a67bdacd684fbbe67a9a02e0d8e2cf8f4c8ca242e95b9f370c5e6672cf6b405cfa7911e63fb48e8f67a78d0f167c7958e86382295b9f36b35a13ea2dc3179abb344dcf770a0e164904be73e7c114ade18bccce59ed680bd4a67d385058b000a40a5c67a9b95646783428b383a30e500e9f1e5f38229a9a56e7cdafa6975bfa28a3eb9c4b0d124c41cb52201161acf6b37cdb5045038b285c114f9e457529dfd52fc514457b94f0d0e4da0ec7474e99ea60f062c21e8f5e20f9f045f8f3dadfaf332d0070a091630e4814493db3867a9b37f130534e3d8101ca168bf9ef693db37e84f8ca680b83638b20cd21766fe63bc51db63745d09f3e2e047d54f77605d00798b8a0e1630e4c54490bcc76ce3cc6ea51c3de7b59f17d679f4eda8228baeaa3834d268bfb3867a9b37e84fcc6ea519f5f8a1a586b0b87458b0c4a215608b37e84fcc6ea51e286961b6a08a0b16381f1e93db38f89ff59686df58e79ba066863a83eaf986c60b782208b6bb3c4ecfa35c0c361059831198d27b670cf5366fe637528e6e788c080e50b001a3134720a2fe7bda4f6ce19ea7319c406c7167075a910863822cdfa13ea2db6b61bb117311d3767f5f19162c920a01d1ebc41f3e08a6a6cdd9ed6fd5999614122c41ca2fe4f1a4f69e7a13f61fa02e0d8e2d17f3ded27b4f3d09f7e9cf53405c1b205843ded0ab0453536a3d1573dae187332f05b0a0b1638da15608a6a6d47a2ae7b59faf0c3eaacd3a1b67bb85068b045a20e470480f1373e8d7030c441640c52037e8d4a35c0c31105844d3e3c9e34f3d15b427cf7b405daef0b88160034a17431d2174d4d3cfc4cd4bf516db8f44dcf773e2c28c619b86cc263904a0e80012049e3599c8cf068416407639f58ccf5307831600f70915cc111bbd737cca2d9eee28a33b704b0d904c21c8a4120487b401d24f552cd3b417d38f4bfd56b3e2c282c5a0bf61df6213862c9c2726e4e5876db184e10b270815a6d54b233c1a1059384e25c9c2f4fe5552e2625ea51b02038e2c0269026dd822aa5a13f895a316a2db6abe5a06e7bb9f2e08a0d167c7a096aa5a406fcb9f46b81919e0d102c41882f9554b480df93528d7038897faad615942c0269f1e5f3a18e08aa9684fe2568c5a8b6dad86ec45cc474dd9fd7c5868b14824088412d0c78e5217552cd3b1bbcf77eb0c282c580050c82207498) 41 ⟨⟨⟨⟨⟨ii,⟨bn,bi⟩⟩,⟨⟨vn,iv⟩,⟨en,eu⟩⟩⟩,⟨⟨so,⟨rr10.1,rr10.2⟩⟩,⟨⟨an,zn⟩,⟨rr14.1,rr14.2⟩⟩⟩⟩,⟨⟨⟨(_w14 lo),⟨(_w48 lo),rr17.1⟩⟩,⟨⟨rr17.2,(_w59 ge gd)⟩,⟨rr21.1,rr21.2⟩⟩⟩,⟨⟨⟨rr22.1,rr22.2⟩,⟨(_w32 ve ii iv en),rr24.1⟩⟩,⟨⟨rr24.2,(_w94 high)⟩,⟨(_w95 high),(_w96 high ii iv)⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr29.1,⟨rr29.2,rr30.1⟩⟩,⟨⟨rr30.2.1,rr30.2.2⟩,⟨tl,hl⟩⟩⟩,⟨⟨⟨rr34.1,rr34.2⟩,⟨(_w91 h1),(_w92 hs)⟩⟩,⟨⟨rr37,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
theorem R75x131 {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn H:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4 ≤ j) (mid:Middle69 i v k r e w g a)
 (ml: -i ≤ m) (tl: -i ≤ t) (rt:t+2*xx0=r) (xx:0 ≤ xx0)
 (yn₀:0 ≤ yn) (yn₁:yn ≤ 1) (factor:a+m=2*t+yn)
 (special:0<g → e=0 → a=0 → r<2*g → k<r → (r-k)%2=1 → 2 ≤ m)
 (floor:m-(m-w)%2 ≤ H)
 (fee:0<u → r+i<2*g → min (min (m+u-1) (m+g-(r+i)/2-1)) (2*r-e-a) ≤ H)  (mm:Mid72 i k r e w g a m) (vm:v=1 → a=1 ∧ 2 ≤ m) :
 0 ≤ (10009)*i+(-1408)*b+(-8131)*v+(3162)*k+(2835)*r+(-1142)*e+(-1083)*w+(-3021)*g+(3158)*D+(737)*H := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml2⟩ := mid
 have gd:16∣g := dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z := dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) zd
 have mo := mm.odd
 have mt3 := mm.third
 norm_num at cs ord

 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1) := fun p=>msm g0 p.1 p.2
  have rr10 := _w11 er
  have rr13:z ≤ 16*(z/16) ∧ 16*(z/16) ≤ z := by clear * - zd;omega
  have rr14 := _w75 ord
  have rr17 := _w36 u
  have rr20 := _w33 g0
  have rr25:r-k-w ≤ 1*D ∨ k-r+w ≤ 1*D := by clear * - zl;omega
  have rr31 := _w192 rt
  have rr35 := _w193 factor
  have rr36 := _w97 floor
  have rr37:2*((r+i)/2) ≤ r+i ∧ r+i ≤ 2*((r+i)/2)+1 := by clear * - fee;omega
  have rr39:2*((r-k)/2) ≤ r-k ∧ r-k ≤ 2*((r-k)/2)+1 := by clear * - special;omega
  have rr40:1+(10009)*i+(-1408)*b+(-8131)*v+(3162)*k+(2835)*r+(-1142)*e+(-1083)*w+(-3021)*g+(3158)*D+(737)*H ≤ 0 := by clear * - bad;omega
  exact _goP (_B 16 (_W 0 i b v e r k w ((r-e)/2) a z (z/16) u D (u/2) g m) (_B 20 (_Q 16 t xx0 yn ((m-w)/2)) (_Y 20 H ((r+i)/2) ((r-k)/2)))) (_B 29 (_B 14 (_B 7 (_B 3 (_Y 0 _cf1 _cf8 _cf9) (_Q 3 _cf4 _cf5 _cf6 _cf3)) (_B 10 (_Y 7 (_p _v4) _cf20 _cf14) (_Q 10 _cf15 _cf16 _cf7 _cf2))) (_B 21 (_B 17 (_Y 14 (_le _v9 _em98) (_le _em98 _v9) (_le _em61 (_a (_s (_a _v9 _v5) _v4) _v6))) (_Q 17 (_le (_a (_s (_a _v9 _v5) _v4) _v6) _em61) (_le (_g (_n 1)) _v12) (_le (_s _em23 _v11) _v12) (_le _em23 _v11))) (_H 21 (_le _v11 (_a _em23 (_n 1))) (_al (_le (_s (_a _v8 _em28) _em13) _v5) (_le (_s _v4 _em13) _em27)) (_p _v14) (_le _v14 (_n 0)) _cf33 _cf34 (_al (_le (_s (_s _v4 _v5) _v6) (_m 1 _v12)) (_le (_a (_s _v5 _v4) _v6) (_m 1 _v12))) _cf49))) (_B 44 (_B 36 (_B 32 (_Y 29 (_al (_le _v2 (_n 0)) (_bo (_le _v8 (_n 1)) (_bo (_le (_n 1) _v8) (_le (_n 2) _v15)))) (_p (_a _v15 _v0)) (_p (_a _v16 _v0))) (_Q 32 (_le (_a _v16 _em65) _v4) (_le _v4 (_a _v16 _em65)) (_p _v18) (_le _v18 (_n 1)))) (_H 36 _cf140 _cf141 (_le _em47 (_s _v15 _v6)) (_le (_s _v15 _v6) (_a _em47 (_n 1))) (_le (_a _v6 _em47) _v20) (_le _em72 (_a _v4 _v0)) (_le (_a _v4 _v0) (_a _em72 (_n 1))) (_le _em36 (_s _v4 _v5)))) (_B 51 (_B 47 (_Y 44 (_le (_s _v4 _v5) (_a _em36 (_n 1))) (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) _em55) _em200) _em201) (_m 3162 _v5)) (_m 2835 _v4)) _em202) (_m (-1083) _v6)) (_m (-3021) _v14)) (_m 3158 _v12)) (_m 737 _v20)) (_n 0)) _0) (_Q 47 _0 _0 _0 _0)) (_H 51 _0 _0 _0 _0 _0 _0 _0 _0)))) (_Ps 0xc97e5507743ed0af4f9c52b0b471618f2a83ba2268bda1f68578a5616902c74325ddcf41dd17bb16cb2b14ac2d1c58d932f2a827a30e289d843ec2d1c58d079df2b63b2b462d00345ec6770b6948c2c413293d077613e65b3ecf173c5bd87bb839b8d081618f2a83ba2268bde2d74758a5616902c749970db132b96569ad8a2dba99b8586264117f773db83419dfa3a3adc675bed17b4d6d116cc2e3f13964c126cca577a30e595d8995d35b0b4716527a30f161a456cb58a26168c2cf3bc35307a3ad6fbb1627bf46c3db2ae9ad85a58b1c0a4f461d19f45ec6770b6964e1b1498e186b52762c4f7e8d9eb2cad17b4d6c116e590dc4e4931c01268d8340005082a64bf2a83ba1f762da7ce29585a38b0c79541dd11345ed0fbb16c52b0b48163a4ca933f2a8c3a2f762c4343ed3db14ac2d2858d0527a0eec27ccb67d9e2e78b7dc1e76311c5ccb86d8a36cb2b4d6c516dd4cdc2c3131a241773d077613e8dbc5acfb35bed35b245a48b994aef461cb2bb146da6b6168e2c681b0a4f8b0d96b144d84f3ecc9168c2cf3be55307a3aec4c5ec3db2ae7135b0b4a1638149e8cfa2f6c27cc5ee319f669ad922d2058e079bbb9ed49d898be83f996cfb35bed17b4d6d916e5933f13964c706be1ad49d898bd18b413cb2b45ed35b045b3e63713924c681b070049a1054216af9e8bf9e7605062c10e8e45ff958b0d22b530c513045a38b40ed2a353bd3074e2d4c3b11d59c144c2d2858ebcaacdeea1a446915a9869578a5616cbe2f0b124c0264681df2a889a2f6b37a0ce33b9a2df8cac2c4931d166b2a4c1a0858040ef0d45edb83993eb7b419c677345bf195858926340ea79da076ee7a2f719fd1be33b9a2df8cac2c4130081da9deb35c67ecf9d88f2e3a7167d9a6b648b76963b0d964d7434c1d87b655c2f105824d006200f3b40ed26753bd17b8cffb27a37e5af3ecc52b245bcf4370b184c02076a77acd719fb3e7623cb8e9c59f669ad922dda58ec365935d0d30761ed9570bc4160934018802d001ab35bd76549d85617882dd5bc57e83f4aac2b105c8281da9deb35b3e6c79b4a69c59f669ad922dda58ec3651353bd30759acf575d1ca933ffd87b78cd38b5bec322c5804d40ed4ef756f163694cf67c59fb23aa1d38b4aad6fb0c8c16eadf63ef4bc20615082d4ef63cf163ec6eddf40ee0b73fed0af05891601158f3526fb1749ae7f795cc1b1858029009a0107b13ec3c31085823500b38ada60ec3db2ae17882c1268055046320a076933a9de8bdb706833b8ff327cb5e7d98a5648b79e86e16309acd6f5d952761585e20b90503b53bd8f3756d2abec2d38b3ecd35b245bb4b1d86ca26eade2bf41fa55615882dd5b972de97840c2a105a9dec79e2b7421a60e7ffb0f705b9ff6a61b12fd8384a60b008aba1a60ec3db2ae17882c1268059009a0154118822d003a00057cf45fcf3b0283160874709052a353bd19f72bd14b4e2cfb314ac916d624761b249c8281df2a8cfa2268bd8cee68b7e32b0b0e4c741c103b53bda93b11d5a0067fdccb69ddadf6289822d2c58ea79da076ee7a2f761b8b19dcd16fc656162098040ed4ef6a4ec370f32ba7167d9a6b648b76963b0d944e0b77e8da93413d17b09c51609340188040ed26753bda9345eec7606dc5cb5e7d98a5648b79e86e163098040ed4ef6a4ec370f32ba7167d9a6b648b76963b0d944e0b77e8da93413d17b09c5160934018802d0002be7a2fe79d81418b043a38192eee7a0ee8bdf5fe5958a56168e2e65e5504f461c513b087d85a38b3cef0db14739f36827965628985a40b994aef461c513b1327e2ae168e2cf673ced03b2bbd38b461d3bb144ec24b616942e6540ef0db1327e28e915a6b616fb49c2c4133e3e65360be637c9517b09c61609340188015994aef461ec31e6b4be2a69ad85a40b293d1878b0d22b65ac5130b4617629a60ec3db2ae18882c70293d187467d17b19dc2da59386c526384ca7629b526827a2f6138a2c70049a08c40008415995267e5518745eec588687da7b629585a50b994aef461c513b0dc5e2ae168e2cf373cef0db0dc5d1c68bd8cee16d2c9c364133d9cf3b40ecaef4e2d1874eec513b146f85a50b3d9cf3b40ef0db0dc5b05f32da7772e3a6b616962cf8f60bec4b5d0f2545ec27185824d0062000400a804c8f0d45edb8b671d06719dc2da59386c826030d45edb836e2e6df419c6770b6964e1b2099e6e79de1adc5c3c69e1a2f633b85b4b270d904cf673ced03b2bbd38b461d3bb144e1e3ebec2d285cca81de1adc5c3c762ba4569ad85bed270b104e63343cfaf745edc6365ad96f0d071609340188001001a0074016cca577a30f61b875a5e6574d6c2d205949e8c3c586915b2d628985a30b3cef0d4c1ec370eb4bbf46c3db2ae7cda6b616962c70293d187467d17b19dc2da59386c5263861ad49d86e1dfa3462d04f5a5d17b4d6c116cf90dc4e5131c01268231082a10b57cf45fcf3b0283160874681b058) 46 ⟨⟨⟨⟨⟨ii,⟨bn,bi⟩⟩,⟨⟨vn,iv⟩,⟨en,eu⟩⟩⟩,⟨⟨rn,⟨(_w31 ki),so⟩⟩,⟨⟨rr10.1,rr10.2⟩,⟨an,zn⟩⟩⟩⟩,⟨⟨⟨rr13.1,⟨rr13.2,rr14.1⟩⟩,⟨⟨rr14.2,(_w14 lo)⟩,⟨(_w48 lo),rr17.1⟩⟩⟩,⟨⟨⟨rr17.2,sh⟩,⟨rr20.1,rr20.2⟩⟩,⟨⟨wi,(_w88 z3 vn ii iv)⟩,⟨rr25,(_w128 mz)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w130 vm iv ii vn),⟨(_w31 ml),(_w31 tl)⟩⟩,⟨⟨rr31.1,rr31.2⟩,⟨yn₀,yn₁⟩⟩⟩,⟨⟨⟨rr35.1,rr35.2⟩,⟨rr36.1,rr36.2.1⟩⟩,⟨⟨rr36.2.2,rr37.1⟩,⟨rr37.2,rr39.1⟩⟩⟩⟩,⟨⟨⟨rr39.2,⟨rr40,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr10 := _w11 er
  have rr14 := _w75 ord
  have rr24:g ≤ r := by clear * - far;omega
  have rr25:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far;omega
  have rr37 := _w97 floor
  have rr38:2*((r+i)/2) ≤ r+i ∧ r+i ≤ 2*((r+i)/2)+1 := by clear * - fee;omega
  have rr39:u ≤ 0 ∨ 2*g ≤ r+i ∨ m+u-1 ≤ H ∨ m+g-((r+i)/2)-1 ≤ H ∨ 2*r-e-a ≤ H := by clear * - fee;omega
  have rr44:1+(10009)*i+(-1408)*b+(-8131)*v+(3162)*k+(2835)*r+(-1142)*e+(-1083)*w+(-3021)*g+(3158)*D+(737)*H ≤ 0 := by clear * - bad;omega
  exact _goP (_B 16 (_W 0 i b v e k w r ((r-e)/2) a z u D g m ((m-w)/2) H) (_L ((r+i)/2))) (_B 15 (_B 7 (_B 3 (_Y 0 _cf1 _cf8 _cf4) (_Q 3 _cf5 _cf3 _cf17 _cf18)) (_H 7 _cf19 _cf7 _cf2 _cf53 _cf54 _cf11 (_al (_le (_s (_a _v8 _em32) _em27) _v4) (_le (_s _v6 _em27) _em62)) (_le (_n 16) _v12))) (_B 22 (_B 18 (_Y 15 _cf10 (_le _v12 _v6) (_al (_le _em32 (_a _v5 _v6)) (_le (_s _em32 _v0) _v6))) (_Q 18 (_al (_le _v2 (_n 0)) (_bo (_le _v8 (_n 1)) (_bo (_le (_n 1) _v8) (_le (_n 2) _v13)))) (_p (_a _v13 _v0)) (_le _em28 (_s _v13 _v5)) (_le (_s _v13 _v5) (_a _em28 (_n 1))))) (_H 22 (_le (_a _v5 _em28) _v15) (_le _em25 (_a _v6 _v0)) (_le (_a _v6 _v0) (_a _em25 (_n 1))) (_al (_le _v10 (_n 0)) (_al (_le _em32 (_a _v6 _v0)) (_al (_le (_s (_a _v13 _v10) (_n 1)) _v15) (_al (_le (_s (_s (_a _v13 _v12) _v16) (_n 1)) _v15) (_le (_s (_s _em13 _v3) _v8) _v15))))) (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) _em55) _em200) _em201) (_m 3162 _v4)) (_m 2835 _v6)) _em202) (_m (-1083) _v5)) (_m (-3021) _v12)) (_m 3158 _v11)) (_m 737 _v15)) (_n 0)) _0 _0 _0))) (_Ps 0x5a9316a8fce367a9b39efd9bba60d5291834826d136b532d7bb96fe8efb17d68f673d367068a16d136b532e5bfa3bec5f5a3d9cfc5df17b81bee097874b1632344dae5ef262e5bfa3bd68f673e20bc5ee06fb825e1d2c58c8d136b262d07f47dd9cf7ecddd306a948c1a413192626d72f79316995a3eece7b9b6fd9bba6686a51c3b08944c642d54cb5facf5396fe8efb17d68f673dfb3774c1a2c589137fa6d6deda7e608082ce0e8885ac7264c5aa3f38d9ea6ce7bf66ee99a1af8cac1a4932d498b547db6f3d4d9cfecbdfb3774cd0d7c6561924996a4c5aa3edb7ad1ece79ea78bba6ce08689163216b2f79316a8fb6deb47b39f1059ea69b3821a2858c85ac7264c5aa3e7a9a0fece7bf66ee99a1af8cac1a493192626d72f793167a9a656ce7b9b6fd9bba6686a51c3b08944c6411034) 27 ⟨⟨⟨⟨ii,⟨bn,vn⟩⟩,⟨⟨iv,eu⟩,⟨so,rr10.1⟩⟩⟩,⟨⟨⟨rr10.2,an⟩,⟨zn,rr14.1⟩⟩,⟨⟨rr14.2,(_w14 lo)⟩,⟨sh,(_w60 ge gd)⟩⟩⟩⟩,⟨⟨⟨(_w32 ve ii iv en),⟨rr24,rr25⟩⟩,⟨⟨(_w130 vm iv ii vn),(_w31 ml)⟩,⟨rr37.1,rr37.2.1⟩⟩⟩,⟨⟨⟨rr37.2.2,rr38.1⟩,⟨rr38.2,rr39⟩⟩,⟨⟨rr44,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr10 := _w11 er
  have rr21 := _w194 gd
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr25:g-1*D ≤ r+i := by clear * - near;omega
  have rr26:v ≤ 0 ∨ 2 ≤ r := by clear * - near ii iv;omega
  have rr28:a+2*g-w-r ≤ 1*n ∨ 2*g-r-i ≤ 2*n := by clear * - near;omega
  have rr37 := _w97 floor
  have rr44:1+(10009)*i+(-1408)*b+(-8131)*v+(3162)*k+(2835)*r+(-1142)*e+(-1083)*w+(-3021)*g+(3158)*D+(737)*H ≤ 0 := by clear * - bad;omega
  exact _goP (_W 0 i b v e r k w ((r-e)/2) D g (g/16) a n m ((m-w)/2) H) (_B 21 (_B 10 (_B 5 (_B 2 (_P 0 _cf1 _cf8) (_Y 2 _cf9 _cf5 _cf3)) (_B 7 (_P 5 (_p _v4) _cf20) (_Y 7 _cf14 _cf15 _cf16))) (_B 15 (_B 12 (_P 10 (_le (_g (_n 1)) _v8) (_le (_n 16) _v9)) (_Y 12 (_le _em98 _v9) (_le _v9 _em98) _cf10)) (_B 18 (_Y 15 _cf42 _cf43 (_le (_s _v9 (_m 1 _v8)) (_a _v4 _v0))) (_Y 18 _cf143 (_al (_le (_s (_s (_a _v11 _em39) _v6) _v4) (_m 1 _v12)) (_le (_s (_s _em39 _v4) _v0) _em32)) (_al (_le _v2 (_n 0)) (_bo (_le _v11 (_n 1)) (_bo (_le (_n 1) _v11) (_le (_n 2) _v13)))))))) (_B 31 (_B 26 (_B 23 (_P 21 (_p (_a _v13 _v0)) (_le _em28 (_s _v13 _v6))) (_Y 23 (_le (_s _v13 _v6) (_a _em28 (_n 1))) (_le (_a _v6 _em28) _v15) (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) _em55) _em200) _em201) (_m 3162 _v5)) (_m 2835 _v4)) _em202) (_m (-1083) _v6)) (_m (-3021) _v9)) (_m 3158 _v8)) (_m 737 _v15)) (_n 0)))) (_B 28 (_P 26 _0 _0) (_Y 28 _0 _0 _0))) (_B 36 (_B 33 (_P 31 _0 _0) (_Y 33 _0 _0 _0)) (_B 39 (_Y 36 _0 _0 _0) (_Y 39 _0 _0 _0))))) (_Ps 0x224678aa1367a3a926829a7a6d4b8a199a53308124da26d6875a336afba7a72b9b52e8eda0c6a4982192c596a7bda1d7515a336afba7a68dfb52f8c1e2ff799f470f962c21492392d4faf43ad09b3d1d493444c5cf066964e102098009098ab4c6875ce264efc04e52583240b245e577614c7cf53fcf470406161315698d0eb847c9df749ca4b064816d136b43ade433d1d9ab418d493173c19a593840926d14ff43ae03f790cf47aedd06f173c19a59384092610a4224678aa1d6d1f93bed9994960c902c917929e6cf1f3d4ff3d1c101858448cf1543aec63277e26f292c1920596ad31a1d6e599e8ea93a0c6a498b9e0cd2c9c2049368a7fa1d6d61b9667a3ab1e8378b9e0cd2c9c2049308521315698d0eb8ebc9df47bca4b06481648bbb86c658f9ea7f9e8e080c2c40a841d17bf157ace41b4c0db6f55ad1276a5c19245922ef59aaae3e7b82e0d8a2c11cac21182a307480a901d17bf157cbe0634c0db6f55ad57b6a5c19245922ef97ce0e3e7b82e0d8a2c51c9421282a6074c0ab9e69b59f0e09062c00e96a7d79fc6a49a1d68898b9e0cd2c9c2039300127074b53ebcfe3524cff74d2c5cf066964e101c98a07b3a6d6a2bacae7d7b6dea49afd6ab5a69671383258b120224678aa1367a3a926829a7a6d4b8a199a53308124da26d6875a336afba7a72b9b52e8eda0c6a4982192c596a7bda1d7515a336afba7a68dfb52f8c1e2ff799f470f962c21492392d4faf43ad09b3d1d493444c5cf066964e102098009098ab4c6875ce264efc04e52583240b245e577614c7cf53fcf470406161315698d0eb847c9df749ca4b064816d136b43ade433d1d9ab418d493173c19a593840926d14ff43ae03f790cf47aedd06f173c19a59384092610a4224678aa1d6d1f93bed9994960c902c917929e6cf1f3d4ff3d1c101858448cf1543aec63277e26f292c1920596ad31a1d6e599e8ea93a0c6a498b9e0cd2c9c2049368a7fa1d6d61b9667a3ab1e8378b9e0cd2c9c2049308521315698d0eb8ebc9df47bca4b06481648bbb86c658f9ea7f9e8e080c2c40a841d17bf157ace41b4c0db6f55ad1276a5c19245922ef59aaae3e7b82e0d8a2c11cac21182a307480a901d17bf157cbe0634c0db6f55ad57b6a5c19245922ef97ce0e3e7b82e0d8a2c51c9421282a6074c0ab9e69b59f0e09062c00e96a7d79fc6a49a1d68898b9e0cd2c9c2039300127074b53ebcfe3524cff74d2c5cf066964e101c98a07b3a6d6a2bacae7d7b6dea49afd6ab5a69671383258b1204c) 26 ⟨⟨⟨⟨⟨ii,bn⟩,⟨bi,⟨iv,eu⟩⟩⟩,⟨⟨rn,(_w31 ki)⟩,⟨so,⟨rr10.1,rr10.2⟩⟩⟩⟩,⟨⟨⟨(_w14 lo),(_w60 ge gd)⟩,⟨rr21.1,⟨rr21.2,(_w32 ve ii iv en)⟩⟩⟩,⟨⟨rr24.1,⟨rr24.2,rr25⟩⟩,⟨rr26,⟨rr28,(_w130 vm iv ii vn)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w31 ml),rr37.1⟩,⟨rr37.2.1,⟨rr37.2.2,rr44⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr10 := _w11 er
  have rr14 := _w75 ord
  have rr17 := _w36 u
  have rr21 := _w194 gd
  have rr22 := _w33 zz
  have rr24 := _w93 high
  have rr31 := _w192 rt
  have rr35 := _w193 factor
  have rr36 := _w97 floor
  have rr37:2*((r+i)/2) ≤ r+i ∧ r+i ≤ 2*((r+i)/2)+1 := by clear * - fee;omega
  have rr38:u ≤ 0 ∨ 2*g ≤ r+i ∨ m+u-1 ≤ H ∨ m+g-((r+i)/2)-1 ≤ H ∨ 2*r-e-a ≤ H := by clear * - fee;omega
  have rr39:2*((r-k)/2) ≤ r-k ∧ r-k ≤ 2*((r-k)/2)+1 := by clear * - special;omega
  have rr40:r ≤ 2 ∨ e ≤ 0 ∨ 2 ≤ a ∨ 1 ≤ i ∧ a ≤ 0 ∨ 2 ≤ m := by clear * - mo gpos eu en ii an;omega
  have rr41:r ≤ 2 ∨ e ≤ 0 ∨ 1 ≤ a ∨ 1 ≤ i ∨ 3 ≤ m := by clear * - mt3 gpos eu en ii an;omega
  have rr42:1 ≤ e ∨ 1 ≤ a ∨ 2*g ≤ r ∨ r ≤ k ∨ r-k ≤ 2*((r-k)/2) ∨ 2 ≤ m := by clear * - special gpos en an;omega
  have rr43:1+(10009)*i+(-1408)*b+(-8131)*v+(3162)*k+(2835)*r+(-1142)*e+(-1083)*w+(-3021)*g+(3158)*D+(737)*H ≤ 0 := by clear * - bad;omega
  exact _goP (_B 16 (_W 0 i b v e k w r ((r-e)/2) a z u D (u/2) g (g/16) m) (_B 20 (_Q 16 t xx0 yn ((m-w)/2)) (_Y 20 H ((r+i)/2) ((r-k)/2)))) (_B 36 (_B 18 (_B 9 (_B 4 (_Q 0 _cf1 _cf8 _cf9 _cf4) (_B 6 (_P 4 _cf5 _cf6) (_Y 6 _cf3 _cf17 _cf18))) (_B 13 (_Q 9 _cf19 _cf7 _cf2 _cf53) (_B 15 (_P 13 _cf54 _cf11) (_Y 15 _cf22 _cf23 _cf24)))) (_B 27 (_B 22 (_Q 18 (_le (_n 16) _v13) (_le _em88 _v13) (_le _v13 _em88) _cf2) (_B 24 (_P 22 _cf12 _cf10) (_Y 24 _cf45 _cf46 _cf47))) (_B 31 (_Q 27 _cf48 _cf21 (_p (_a _v15 _v0)) (_le (_a _v16 _em65) _v6)) (_B 33 (_P 31 (_le _v6 (_a _v16 _em65)) (_p _v18)) (_Y 33 (_le _v18 (_n 1)) _cf140 _cf141))))) (_B 54 (_B 45 (_B 40 (_Q 36 (_le _em47 (_s _v15 _v5)) (_le (_s _v15 _v5) (_a _em47 (_n 1))) (_le (_a _v5 _em47) _v20) (_le _em72 (_a _v6 _v0))) (_B 42 (_P 40 (_le (_a _v6 _v0) (_a _em72 (_n 1))) (_al (_le _v10 (_n 0)) (_al (_le _em23 (_a _v6 _v0)) (_al (_le (_s (_a _v15 _v10) (_n 1)) _v20) (_al (_le (_s (_s (_a _v15 _v13) _v21) (_n 1)) _v20) (_le (_s (_s _em13 _v3) _v8) _v20)))))) (_Y 42 (_le _em36 (_s _v6 _v4)) (_le (_s _v6 _v4) (_a _em36 (_n 1))) (_al (_le _v6 (_n 2)) (_al (_le _v3 (_n 0)) (_al (_le (_n 2) _v8) (_al (_bo (_le (_n 1) _v0) (_le _v8 (_n 0))) (_le (_n 2) _v15)))))))) (_B 49 (_Q 45 (_al (_le _v6 (_n 2)) (_al (_le _v3 (_n 0)) (_al (_le (_n 1) _v8) (_al (_le (_n 1) _v0) (_le (_n 3) _v15))))) (_al (_le (_n 1) _v3) (_al (_le (_n 1) _v8) (_al (_le _em23 _v6) (_al (_le _v6 _v4) (_al (_le (_s _v6 _v4) _em36) (_le (_n 2) _v15)))))) (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) _em55) _em200) _em201) (_m 3162 _v4)) (_m 2835 _v6)) _em202) (_m (-1083) _v5)) (_m (-3021) _v13)) (_m 3158 _v11)) (_m 737 _v20)) (_n 0)) _0) (_B 51 (_P 49 _0 _0) (_Y 51 _0 _0 _0)))) (_B 63 (_B 58 (_Q 54 _0 _0 _0 _0) (_B 60 (_P 58 _0 _0) (_Y 60 _0 _0 _0))) (_B 68 (_B 65 (_P 63 _0 _0) (_Y 65 _0 _0 _0)) (_B 70 (_P 68 _0 _0) (_Y 70 _0 _0 _0)))))) (_Ps 0x24110825a02e4fbab4718d8be65e3b0d8c4e413e4ca07867f1df3d4dfd5488bfd80cc344131d4f936d9ca078ecc963b6f0117902c81ca2ff0cfe3ae7a9d1ee84fa96ea2dac2e19922ea0e8ea7c9b6ce503e33e4ac7b7808bc81630e517f867db973d4f19b427d4b7516d6170cc9170074753e4db67281e67b253e1bc045e40b1073487f836389f54680186e28b0c50c7783e19fa44d0ef3aadb8fbf8d46f568fc173e5c2f3459ece7d7bc1eb399ea70cfd226877a02fe099f46c080e60ba062189f26503ccee7b5c33ea2db71f489ab47e07c16617982c12cc33f489dfbe7b3a1dea2db2e6160e2e926ac55583b209f26503b87f3319231ad117d072f0d8e4c783281dc3f7dacf53782cbcf5408bc817a076514d4d157783dc3f642c94cbef0117922c81c8f06503b87e5d7b5365e7aa045e38ba83b28a6a68abbc1ee1fbf764a19b7808bc91630e4783281dc3f7edcf53865cbcf5408bc816f076514d4d157783e67724e1fc326f0117922c41c80091e0ca0759ccf53a42ce6b27dd54c5c5e40b503a419c09e9a9a2ae7cfccd6c359275cd2eb41ecf77568c1179a2c21c9a99f2c0b0739605863cb061adcbb57cc310c59603c1a6a6b379ed6f07a786e5ba02e4fbab4748bf002b0d944d17f412de0f529e221e60d8c2c0009a99f2c0b0739605863cb004825b9768abbc1e80b83630b2c0a0ec82210d3c6fcf53405c9f75518d8be650cc36413134867455d54f258ddbc045e38b38724088b434fc0b3d4f1b7328d5022f2058244744d219d157f01c97806f01178e2cc1c90222d0d3c77cf53effcca35408bc817f0744d219d1578ecc963b6f01178e2ca1c90222d0d3c75cf53a3dcca35408bc817a074833219d1577eec958f7aaab47481aa778b3371e142c3128433d8f6975b66f3b3a586a8917d6719864927fea18e869a2aefdd9ed69d9f7f6b85a5de281822f2c582a4442aa5240e64128433b836c859231ad117d079983472640d17434dfb73d4dc1b6a6e20d6ea8117942ea0e8544a481116869bf6e7a9c32e651aa045e40ba03a2690ce8abc31e4a1937808bc71630e4811168698ca6f039946a81178e2de0e89a433a2af33992811de022f1c5883920445a1a6fd39ea73379946a8117902d40e90222d3538e9dfa73d4dfd5488bfd80cc344132d2413e4cbdb642c918d688be839786c6263c197b65d7b5365e7aa045e30bd03b2897b68abbf764a19b7808bc71640e47832f6dfb73d4e1972f3d5022f1c5d41d944bdb455e18f250c9bc045e38b18723c197b6329bc0e5e7aa045e30b783b2897b68abcce64a0477808bc71620e47832f6dfa73d4e66f2f3d5022f1c5a81d2d0b4c79682104b4d4e667405d157991ce2aa40fdc19f8cca165a10222d3f741adb973d4dfd5488bfd80cc344133cdc421569fba0d68abccf64a7c37808bca1630e481b1acf53a43c8cf068516f074f3710855a7ee835a2af33b92a3cde022f28588393cdc88b42ad3f77e9cf53b15dfd2fbc117e68561a2499026dda7ee7cda0d748598f6281bf86d3fe2ae763828597a689fa73d4e90b898c79f46c080e48ba063593540e961209f26855a0d6ce9975efeaa88b8bfd80cc364139450ab41ad9d3455dfbb250cdbc045e48b20723c1a156ce9bf6e7a9c32e5e7af308bc81750765142ad06b674d157863c94326f0117922c61c8f06855b3a6329f7ee835bfaaa22e2ff60330d904d17f674c653781e277e60d8c2c000c01d9450ab41ad9d3455e67325023bc045e48b10723c1a156ce9bf4e7a9ccde5e7af308bc816a074b02c31e58023ded04b72ed017455c1b1859607b39b2e8639cc7335a9170c3a5d6a27b8c6b85aad6ad185e68b20cc86759bd1573dae187d56907568eebf3ddc2f2c586250867522e90743beab74b0ce070bc91750a4a134d4e3a73e6d66f522e90743bd5f3516ce070bcb165a1ece825e2968abd20e877a02e0d8e2cb42d31e5a08412d353999d017455e64738aa903f7067e332859685154d9742ad3f73e6d06b59bcf6b516dcb7522e1872e6c117982cb09450c742ad06b455e66b861d2eb99ccf6b547d3822fa5cac18613365d04b42ad9d3522e66f39acf9b5e6117922ca0e9605863cb0047bda096e5da02e8ab83630b2c021cffa863a6a6b37a2ae7b5ccd6f83ae169778a0608bcb162af9116835be0e819ace67a9a0fea8117922d66f455cf6b75cd2eb431e66b7c1d70ba80c3428584392c081b2e825b3a6f83a5de83faf351717ed02f0d904cb02c31e58023ded04b72ed017455c1b185960a044701d517f8c9a9a89761face67a99b2aa117c1963f0c944e413e4cf9f4d4d9c72561fbae6f0117922c21c9a9a72c0b0739605863cb0671dcbb57cc310c59612094219d44b671c918d688be83ccc1a3933cdcd17398e3a7512d9c724635a22fa0f3306904cb4906317b6a25b38e48c6b445f41e660d1c99685a63cb4671e66757cc310c596879b9a2e855a7ee835a896ce39231ad117d079983492658483190ab41ad9d3512d9c724635a22fa0f3306924cb02c31e58338ee5dabe618862cb01c0bd344a25cc6684face67a9a02ec080e48b3cdc42cde8ab9ed7471a006835b96eeb9bc045e58b087240fcaa25cc67112ffb12cf3701c8160004a0ed0291c209ff2ecdfd5488bfd80cc34313135b935b666324fdfbc045e38b3072631a2b6f0598f6dc7b96f427a8dead1bf86d3fe2ae76402c58028dc9adafb59ea7df79f466caa845f0658fc3251307e98942e4ffbed67a9e38680baa82cd117e8dc761a2098259ff49ff782d09fa12dfff6e3daef3e9d5022f28583fd341023a26b726b6b2164a65f7808bc71650e7fd27fcbaf6a6cca35408bc617a0744d6e4d6d7eec94336f01178e2c81cffa4ffbf6e7a9c32e651aa045e38ba83a26b726b6c31e4a1937808bc71630e44d5b4653694dfd2fbc117e68561a189ffa4ffae8effff7d67d3d8de281922f20598c64ffbc0e63d8a06fe1b4ff8ab9d8ec716331a2b6329bc0f13be7ef8cfa360407245fc31000250b93feba3bfff6378a07481f7bf8b3cfc7240b04b3e93600e8e10835a2b7ded9ed66f98a0608bc817fea2b7deb9ea7de9948e08bc6160d51d13451ef3c97796f01178c2d21c98c68add8ee63db71ee5bf78ea37ab46fe1b4ff8ab9d914b1640a22b78e99ea763bc4ef0c6835e5117942c2fa63fea2b763ba13fddfa02ed779f4ebc922fdbc1b8949261834d0608e89a28f7764b1cf7808bc61680e7fd456e8ff3d4fbb7291c1178c2c1523a268a38d592c72de022f1859c39ff515b2ecf1a7291c1178a2c12a3a268a3331927efde022f1859839318d15b782cc7b6e3dcb7a13d46f568dfc369ff1573b1f962c814456df6b3d4de0b89427a8df6398d06a8117982c1fa62631a0d68adbc1663d8a06fe1b4ff8ab9d8fc81640a22b6fb59ea6f05c4b1cc6835e5117942c1fa620ff4d0408e89a28b2164a65f7808bc61650e4f37108adb53684fe38e5d9a02f32393ee5f7cc5c5e58bff515b2ebda9b89dd9a556977af288bc9162cadb1d992c71dfbf4baf1c351dd03351bd5a3045e60b00b250e4f8f456da9b427cbb33a7c1a185ca28638a31d9927efcb9beebcfa7045f4b95830926413238d1d99ed7dd5bf7e975f74e35baf348bf6971f894b261a92928720d74dff515b2ebe8f7291c1178a2f40eec1d134517eec94336f01178c2c81cffa8adbf6e7a9c32e523822f185d41d13451863c94326f01178c2c61c89ab68ca6d29bfa5f7822fcd0ac34313318d06b456de0731ec5037f0da7fc55cec7240b205115b194de078947d8d06bca22f245fc31f49b0074b81356d194ec577f4bef045f9a1586862626ada5d9f746fe97de08bf342b0d0c4ca17431d15b666fb9f436dd56e3cbef645f03f1d8689265f5ada5d9b3378d99f4680ba5fe5f7822f8ec07e2e24983f4c41f69a50ba18e8ada9e7dcda1b6eab71e5f7b22f81f8ec344932fac51ee5cf53ee4cfa3405d2ff5408be6911f8b892617d311c2106b456fb8f3dacdf3140c117902ca13456e42f3d4fb8b1f9d7951dc117902c1aa3a38f9341ad15b527dfff3e9ec6f72de42b2e6c917962d21c860d345914518324a3ba067dc3973608bc81680e4a13456fb833d4fb7f1f9d7951dc117902c1523a2c8a3dbd9251dfb77d555a3845e40b3872509a2b78df9ea7db98fcebca8ee08bc8160951d16451553c928ef8ddeaaad1c22f2059839318d06b456f1b731ec5037f0da7fc55cec8240b2fac512ecf1b33e8d0174bfd5022f9a447e2e20983f4c41023a0ff4d16451998c928eefdfeaaad1c22f2059439284d15b7dacf53782c7e75e5477045e40bd03a2c8a2c859251de65fd555a3845e40b2072509a2b65d7b5363f3af2a3b822f1c5d41d16451866d2eb642cf6b729d528ef08bc916631a0d68ade35ed4d98f67cb8a0608bc817007461c97d6288ca747d9f4680ba5fea8117cd223f17104fe18942e835a2b6329f6de80baa82cd117e8dc761a2098259f49a5c106628ca96eaf6d6ab917ca82a18b86265c4a283597af8d592405c9f7568e917e00561b209903e4cbd72ecf1a7291c1178c2c12a3b28a0d6e57adb331927efde022f2059839207c997aefb59ea6f05948e08bc7160811d94506b72bd6d642c94cbef0117902ca1c822f5da9b427cbb3405c1b185ca28638a31d992566dfbf2e6cfa7045f4b9583092650e4e3f2f5cbaf6a6e2344635baf288bc8161a929207c997ae5d7d1ee523822f185e81dd83b28a0d6e57adafdd92866de022f2059039207c997aefdb9ea70cb948e08bc71750765141adcaf5b618f250c9bc045e40b187240f932f5c653781ca47045e30b803a5c1718f2e083314586b252a5c08faa9eeead1822f2458839005051897ec6b3d4cd95508be0cb1f864826a48a2c3592897f1934b0e8f32e6c117922c41c9e6e509ff61acf6b897f1a372dd2ff4a0ce07645f638661a2c98e2f9d86b3dadaf340cdb8fc65ee0978e88162693fed79b4a7253a5067f9f6cfdb18a0648bca1638ac7adcd86b24d79a067daff6b6b0ba517dabf6a7f77371d9a2d422d851ed3cf7bed2e6f70b84160104f8f6bcec675d1cf3740cd9730b871749340009e6e5115b61acf6b897f1a3400d06b72dcc6b445f41e660d2c989a835b5e6d29c94e941b6cf8cf9ed6281b22f2859f1e8adaff67a9d8cfda3e33684fa55679ba0667bd83260b583ac35f6869919ed6a3b86c28b00b27c7b5e7633ae8e79ba06683584a38bac9a0004b861ad3233dad4770d84165c09a825a0d78c5a02ea96d3e9c117902cb8207c997aebfd9ea6c359ed680bb5e6977af288bcb165c1718f2e2a0882b4a4f8f456d7fb3d4d4a7233c1a185a81d135b935b59cb2500bbc045e38b13504b5b59cb3dad0173e9dcb7c65d28becfee0ccc6858b9450c71459cb2500b97372a59f4e08be972b06124d491459cb2500b973712fe326961822f2458e2f9d06b6bcd033863cf6b140c117902c8158e863b3967b5c02e975b5e7d9da1b6b85a5debca22f3459021ed15b781e2631e341af288bc81680c4c0ea811a0529934b816451672c928ef00beaaad1c22f20597026a096835e31680baa5b4fa7045e40b2e0591459cb2500b9737423a06608bc81640ac7431dcaf672cf6becde7b35c2d2ef6e3d79445e60b50220232096835b95eb6f6666caa845f0658fc3249398525c1718f2e021c9f1e825a2b6e55919e0d0a2ca0e800d20504b59ac8cf0684164074a490487b41ad01727ddc6b568e31b17fa4561b1c99483a9116825a0d776da02e7d3e30ef8f85e48b29071a2e825a0d6ac79b38c3be3e68be51c3b0c904ca4) 48 ⟨⟨⟨⟨⟨⟨ii,bn⟩,⟨bi,vn⟩⟩,⟨⟨iv,en⟩,⟨eu,⟨so,rr10.1⟩⟩⟩⟩,⟨⟨⟨rr10.2,an⟩,⟨zn,rr14.1⟩⟩,⟨⟨rr14.2,(_w14 lo)⟩,⟨(_w48 lo),⟨rr17.1,rr17.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w60 ge gd),rr21.1⟩,⟨rr21.2,rr22.1⟩⟩,⟨⟨rr22.2,(_w32 ve ii iv en)⟩,⟨rr24.1,⟨rr24.2,(_w94 high)⟩⟩⟩⟩,⟨⟨⟨(_w95 high),(_w96 high ii iv)⟩,⟨(_w31 ml),rr31.1⟩⟩,⟨⟨rr31.2,yn₀⟩,⟨yn₁,⟨rr35.1,rr35.2⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨rr36.1,rr36.2.1⟩,⟨rr36.2.2,rr37.1⟩⟩,⟨⟨rr37.2,rr38⟩,⟨rr39.1,⟨rr39.2,rr40⟩⟩⟩⟩,⟨⟨⟨rr41,rr42⟩,⟨rr43,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
theorem R75x171
 (ft:Frame 3 1 i b v k r e w g a z u n D)
 (sp:2*w ≤ r+2*i ∨ w+e ≤ r+g+i) (mid:Middle69 i v k r e w g a)
 (hp:HPass g u n ht)
 (hh3:g=0 → u%4=3 → -1 ≤ ht)
 (tw4:(e-u)%4 ≤ 1) :
 0 ≤ (10009)*i+(-2284)*b+(-7241)*v+(2794)*k+(3303)*r+(-4907)*e+(-2284)*w+(-1622)*g+(571)*(2*D)+(1096)*(g-g%16)+(6537)*(if 0<g then e else 0)+(2807)*ht := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 norm_num at cs ord gd zd
 obtain ⟨hl,h0,h1,hs,hn⟩ := hp
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz:¬(r=1 ∧ w=1):=fun p => msm g0 p.1 p.2
  have rr10 := _w11 er
  have rr14 := _w187 ord zd
  have rr16:2*((u-z/2)/2)-(u-z/2) ≤ D := by clear * - lo zd;omega
  have rr17:2*((u-z/2)/2) ≤ (u-z/2) ∧ (u-z/2) ≤ 2*((u-z/2)/2)+1 := by clear * - ii zd;omega
  have rr20 := _w33 g0
  have rr25:r-k-w ≤ 2*D ∨ k-r+w ≤ 2*D := by clear * - zl;omega
  have rr26:v ≤ 0 ∨ k ≤ 1-2*w ∧ 1-2*w ≤ k ∨ 2+r-2*w ≤ 2*k := by clear * - mt ii iv;omega
  have rr29 := _w40 gd
  have rr30:4*((e-(u-z/2))/4) ≤ e-(u-z/2) ∧ e-(u-z/2) ≤ 4*((e-(u-z/2))/4)+1 := by clear * - tw4 zd;omega
  have rr32 := _w189 u zd
  have rr36:(u-z/2) ≤ 4*((u-z/2)/4)+2 ∨ -1 ≤ ht := by clear * - hh3 g0 zd;omega
  have rr37:1+(10009)*i+(-2284)*b+(-7241)*v+(2794)*k+(3303)*r+(-4907)*e+(-2284)*w+(-1622)*g+(571)*(2*D)+(1096)*(16*(g/16))+(6537)*0+(2807)*ht ≤ 0 := by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  exact _goP (_B 16 (_W 0 i b v e r k w ((r-e)/2) a u (z/2) D ((u-z/2)/2) g (g/16) ((e-(u-z/2))/4)) (_P 16 ht ((u-z/2)/4))) (_B 23 (_B 11 (_B 5 (_B 2 (_P 0 _cf1 _cf8) (_Y 2 _cf9 _cf4 _cf5)) (_B 8 (_Y 5 _cf6 _cf3 (_p _v4)) (_Y 8 _cf20 _cf14 _cf15))) (_B 17 (_B 14 (_Y 11 _cf16 _cf7 _cf111) (_Y 14 _cf112 _cf11 (_le (_s _em32 (_s _v9 _v10)) _v11))) (_B 20 (_Y 17 (_le _em32 (_s _v9 _v10)) (_le (_s _v9 _v10) (_a _em32 (_n 1))) (_al (_le (_s (_a _v8 _em23) _em13) _v5) (_le (_s _v4 _em13) _em27))) (_Y 20 (_p _v13) (_le _v13 (_n 0)) _cf33)))) (_B 35 (_B 29 (_B 26 (_Y 23 _cf34 _cf116 (_al (_le _v2 (_n 0)) (_al (_bo (_le _v5 (_s (_n 1) _em13)) (_le (_s (_n 1) _em13) _v5)) (_le (_s (_a (_n 2) _v4) _em13) _em27)))) (_Y 26 _cf49 (_al (_le _em13 (_a _v4 (_m 2 _v0))) (_le (_a _v6 _v3) (_a (_a _v4 _v13) _v0))) (_le _em88 _v13))) (_B 32 (_Y 29 (_le _v13 (_a _em88 (_n 8))) (_le _em20 (_s _v3 (_s _v9 _v10))) (_le (_s _v3 (_s _v9 _v10)) (_a _em20 (_n 1)))) (_Y 32 (_le (_g (_n 2)) _v16) (_le _em52 (_s _v9 _v10)) _cf119))) (_B 41 (_B 38 (_Y 35 _cf120 _cf121 _cf122) (_Y 38 (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) _em55) (_m (-2284) _v1)) (_m (-7241) _v2)) (_m 2794 _v5)) (_m 3303 _v4)) (_m (-4907) _v3)) (_m (-2284) _v6)) (_m (-1622) _v13)) (_m 571 _em24)) (_m 1096 _em88)) (_m 6537 (_n 0))) (_m 2807 _v16)) (_n 0)) _0 _0)) (_B 44 (_Y 41 _0 _0 _0) (_Y 44 _0 _0 _0))))) (_Ps 0x64b9ff6a29406833a35748da3f71d7370f102c49446ce54d3db9044c28b534feb48ad4c3505d2278eee23fd0c4e38b2f4e584dcda7505e483497c11344a998407265e9f8672a5164bdba2632f84d7d037098e4c1188d05ea0ee72a516dcc90692faa2698627e1f1c98d05eaa2672b732418226cb233098a4c6817049446ce5f08db9044c28b0881d91c672c26e915d8fe97fa70f2419a26c9b3309944c5c08483919672a5164bd8cbee89b226205823113001e89288d9cad97b720898516189ff64719406833b246ae5a3f6135934dc3c413087fd91c6501c006957a15ea0ba4be134089984492610ffb238ca035fbd91f4abd30f5ddd41709bcbccc3e513046200f47af3ced45410cf9f39528b7f1d25fae99b87c91608f45c180c973fed45280d06746ae91b47ee3ae6e1e20589288d9ca9a7b72089851655fa2fe9eb9fd6915a986a0ba44f1ddc47fa189c9165e9f866d39406957d31709ba4bf1d6661020597a7e19ca94592f6e898cbe135f40dc2639304623417a83babbedc9cb1dba51692fccaba187c8163417aa89abbedc9cb1dbd06732ae86281c58d02e157e8bfa7ae7f5a456a61a82e913c77711fe862724589288d9cae5db7208985165e9f869159407001a55f4c5a4bf02266118ea5e102098b810907232ce54a2d91f4c3c65f744d913122c1188d469eba08672afdfac84da49370f8c4c11e8d024a0eeaefb72913c77711ff47138c2c681a17e5eaa26aefb7272c76f419ccaba18a07162e0d026003d124feb48ad4c3505d2278eee23fd0c4e38b12511b395b2f6e41130a2c313fec8e3280d067648d5cb47ec26b269b8788265e9f869159407001a55ea0ba4be134089984482610ffb238ca035fbd91f4abd30f5ddd41709bcbccc3e513046200f47af3ced45410cf9f39528b7f1d25fae99b87c91608f45c1a04941dce56cbdb9044c28b535077577db9489e3bb88ffa389c6162e0d0342fcbd544d5df6e4e58ede833995743140e2c5c1a0601b23af45fcf3b0283160875d07415c1d0858239124414d3ed1a47d417044c30b0c54510534f725cfb3784d0d347ef39b9f878916e93d71057a3432d22b4abd417497cd137144dc3f176661924d803d19031514f6f10534f48aed109871632186e0b822c00e97a2098ce957a15fac84deef37124a52f0f0c6c74b08811609154d104a63144dfe54fc24193534415b7ed16e51fb144de47c2431345fd0575b7d3cb67cc1120ec75a3f6484891600744c04622e0d469eba08620a517ac84da49370f8c4c11e89220a69e915da2a0b8226185986e0b822c00e97a2098ce957a15e867a4be13580cdc49294bc3c39b1d2c22045824553441298c5134d2ca184832661791962092f632fb22614589808c45c1a8d45410c414a2dfc7497eba66e1f1c5823d1804910534fb4691f505c1130c2c31514414d3dc973ecde13434d1fbce6e7e1e245ba4f5c415e8d0cb48ad2af505d25f344dc51370fc5d9986493600f4640c5453dbc414d3d22bb44261c58c861b82e08b003aa6882e59a0ceaefa1bfac84da4937120e4c74b08811609154d104a63144dfe54fc24193534415b7ed16e51fb144de47c2431345fd0575b7d3cb67cc1120ec75a3f6484891600744c04622e0d469eba08620a517ac84da49370f8c4c11e89220a69e915da2a0b8226185986e0b822c00ea9a20b966833abbe42ba4be134574dc483931d2c22045824553441298c5134d2ca184832661791962092f632fb22614589808c45c1a8d45410c414a2dfc7497eba66e1f1c5823d1806c8ebd17f3cec0a0c5821d741d05707421608e490124454d3ed1a47d417044c30b0c54511534f725cfb3784d0d347ef39b9f878916e93d71157a3432d22b4abd417497cd137144dc3f176661924d803d19031514f6f11534f48aed109871632186e0b822c00e97a2298ce957a15fac84deef3711ca52f0f0c6c74b08811609154d114a63144dfe54fc24193534455b7ed16e51fb144de47c2431345fd0575b7d3cb67cc1120ec75a3f6484891600744c04622e0d469eba08622a517ac84da49370f8c4c11e89222a69e915da2a0b8226185986e0b822c00e97a2298ce957a15e867a4be13580cdc47294bc3c39b1d2c22045824553445298c5134d2ca184832661791962292f632fb22614589808c45c1a8d45410c454a2dfc7497eba66e1f1c5823d1804911534fb4691f505c1130c2c31514454d3dc973ecde13434d1fbce6e7e1e245ba4f5c455e8d0cb48ad2af505d25f344dc51370fc5d9986493600f4640c5453dbc454d3d22bb44261c58c861b82e08b003aa688ae59a0ceaefa1bfac84da4937118e4c74b08811609154d114a63144dfe54fc24193534455b7ed16e51fb144de47c2431345fd0575b7d3cb67cc1120ec75a3f6484891600744c04622e0d469eba08622a517ac84da49370f8c4c11e89222a69e915da2a0b8226185986e0b822c00ea9a22b966833abbe42ba4be134574dc463931d2c22045824553445298c5134d2ca184832661791962292f632fb22614589808c45c1a8d45410c454a2dfc7497eba66e1f1c5823d1806c8ebd17f3cec0a0c5821d741d05707421608e4c975153269e9c1ac9e8fd84d25bcfc3c39330bcf97232d33c269c1a3f79cde861e1c589824a2369934f64bf5909b4926e23189bc5ef1fa646fb384a20b048a00f4313fecf97238d33966833b24748da3f71d7370f142cbd4ce59a356c97a55e857eb2137bbcdc47294bc3c41b800de3fb1fc250c582452f532fdec8f9b4ea0bc76e8fdf300761fb9164309104c727ae7f5a456997ef647d30f197dd13044c50b087cb91c67e1a456997efa45d2af497c5136439987ca26c8fc81e98784618b415d7ef99fd67f40ecfc381cf1274a5d96f07ca16091420e8d0c8fb25e98784618b5fbde3f4c8df67094416091468415d513647c1120ec75a3f648487163409808c401e8b8351a7ae821a64a2f5909b4926e1f189823d749eba6380dcbb6a3d2af433d25f09ac066e2394a5e1e24dacce54982e10b003a5ea6319d2af42bd0cf497c26b019b88e52978787362e0e9612822c12289298a63144d34b286120c9892996df48ae08337dc5134d2ca184862618a7ae9a667725cfb36e4e14747ec913790f3f0f124c227ae996df999dc973ecdd674c3c65f744c913162c01ea9a9ad16e4d136cf198644262e0c8617919699353851d1fb644de43e861e189844f5cf6f4cb6faf46b19a4569579bee289b3726e1fd3dcec2451b007a3222fe82badbe9e5b3e60890763ad1fb242448b003a2602311a8d45410d32516fe3a4bf5d3370f8e2c11e8c03457c722fea29fd6915a6784d38347ef39b3b0f122c8e33fad334f6f17a316915a986957a82e92f8226d9b9b87cb2600f45c047f5b4ee54983620b003a24a2367e1a6437f5909b4926e2318997a7e1a6319d2afd6426f779b88e52978786362e0e9612822c1228927e1a625ec65f09afa06e191498929897b42dc65f09aba63b098a4c640c53d73dbcfc34c4bd8cbe135f40dc26393190c2f3e5c8cb4cf09a6a68fde737a1878716b6fc81e98784618b58cd67f4c8df67094416091401ea0aeb6f986e81d9f87039a61e070e2c00e89808c468325d454c9a7a706b27a3f613496f3f0f0e4cc2f3e5c8cb4cf09a7068fde737a18787162609283ba64d3d92fd6426d249b88c626f17bc7e991bece12882c122803d0c4ffb3e5c8e341dd3324748da3f71d7370f122d4d4d001d22e833abbf63ff83e9c384c48b99fca930682160074bd4cbf7b23e6d3a82f1dba3f7cc01d87ee4590c244132f532fdec8fd22e915a55e6fb8a26cdc9b87f4666e1220db23f207a61e11862d03b3e5d0574cbf7ccfeb3fa3167fd9d2ecb7a3f6489ba2448e25abc0430f986c122841d130118803d17068319d5134abf05f08c4163a584a08b048ab6faa26987e3c609882d057544d6df04483b1d68fd92121c589808c4681a8d3d7410d32517ac84da49370f8c4c11e8927f5a98698857497c268ae9b88c626e93d73f0d31c06d47a55e867a4be13580cdc47294bc3c49b599ca9305c2160074bd3f0d318ce957a19e92f84d6033711ca52f0f0e6c5c1a1d27ae98e0372eda8f4abd0cf497c26b019b88e5297878936b3395260d042c00ea9a83babbe98857497c268ae9b88c6262e0d0633aa26957e0be11882c681d2c250458245125314c6289a69650c2419330bc8cb4c9a9c28e8fdb226f21f430f0c4c220769eba65b7d7a358cd2af4c3f1e33ecd417244d5be1d87ec11784cc3600f517f415d6df4f2d9f304483b1d68fd9212245801d1301188d46a2a0869928b7f1d25fae99b87c71608f4601b23af45fcf3b0283160875d07415c1d08582392508c) 39 ⟨⟨⟨⟨⟨ii,bn⟩,⟨bi,⟨vn,iv⟩⟩⟩,⟨⟨en,⟨eu,rn⟩⟩,⟨(_w31 ki),⟨so,rr10.1⟩⟩⟩⟩,⟨⟨⟨rr10.2,⟨an,rr14.1⟩⟩,⟨rr14.2,⟨(_w14 lo),rr16⟩⟩⟩,⟨⟨rr17.1,⟨rr17.2,sh⟩⟩,⟨rr20.1,⟨rr20.2,wi⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w88 z3 vn ii iv),⟨rr25,rr26⟩⟩,⟨(_w128 mz),⟨sp,rr29.1⟩⟩⟩,⟨⟨rr29.2,⟨rr30.1,rr30.2⟩⟩,⟨hl,⟨rr32.1,rr32.2⟩⟩⟩⟩,⟨⟨⟨(_w190 h1 zd),⟨(_w191 h0 g0 zd),rr36⟩⟩,⟨rr37,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr10 := _w11 er
  have rr14 := _w89 ord
  have rr17 := _w36 u
  have rr21 := _w74 gd
  have rr22 := _w33 zz
  have rr24:g ≤ r := by clear * - far;omega
  have rr25:2*g ≤ w+r ∨ 2*g-i ≤ r := by clear * - far;omega
  have rr27:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w := by clear * - far;omega
  have rr30 := _w40 gd
  have rr31 := _w195 tw4
  have rr33 := _w90 u
  have rr36:1+(10009)*i+(-2284)*b+(-7241)*v+(2794)*k+(3303)*r+(-4907)*e+(-2284)*w+(-1622)*g+(571)*(2*D)+(1096)*(16*(g/16))+(6537)*e+(2807)*ht ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _goP (_B 16 (_W 0 i b v e k w r ((r-e)/2) a z u D (u/2) g (g/8) (g/16)) (_Y 16 ((e-u)/4) ht (u/4))) (_B 23 (_B 11 (_B 5 (_B 2 (_P 0 _cf1 _cf8) (_Y 2 _cf9 _cf4 _cf5)) (_B 8 (_Y 5 _cf6 _cf3 _cf17) (_Y 8 _cf18 _cf19 _cf7))) (_B 17 (_B 14 (_Y 11 _cf2 _cf35 _cf36) (_Y 14 _cf11 _cf22 _cf23)) (_B 20 (_Y 17 _cf24 _cf123 _cf37) (_Y 20 _cf38 _cf39 _cf2)))) (_B 34 (_B 28 (_B 25 (_P 23 _cf12 _cf10) (_Y 25 (_le _v13 _v6) _cf125 _cf126)) (_B 31 (_Y 28 _cf40 _cf41 _cf31) (_Y 31 _cf145 _cf32 (_le _em42 _v10)))) (_B 40 (_B 37 (_Y 34 _cf147 _cf148 _cf149) (_Y 37 _cf150 _0 _0)) (_B 43 (_Y 40 _0 _0 _0) (_Y 43 _0 _0 _0))))) (_Ps 0x6318f53422d07f5f5d0735c1d5b33e9c512eed2f06944f09422d073449d05741fe9273e9d7d7844a48bc2526f422d073684d1db555d3d741fe9273ddd7d7344a60b0872190421f5e8e3ae0ecc9a3970d1b9f67cbe3ee7b5a117037afae7d38a25dda5e0d3c9ae0f0d1a2fead984820b240908f920cc9a06e12042c90751a683441d70756ce39f415d07f5f5cfa7144bbb4bc1a5935cdd3d709021610e4902413e483326e4da06e11062c024aa963899ea60c862c60ed027a996ce8e5a0be7d3b18eaf9c88e2897c9e6e1e249a64718f53422d07f2d9e7fb3e8e36f3e6cfa7144bbb4bc1a5935251079fecfa3472d203744cf6b422e06f5f5e1d74b0c253459f1e991a4068edb0af8fd9e6e8199ea6937a83e0c962c80880010482aa58e267a983218b183a10c709422d107449d05741fe9273e9d7d7844a48bc2526f422d107684d1db555d3d741fe9273ddd7d7344a60b087219048c0c631ea6845a0febeba0e6b83ab667d38a25dda5e0d289e12937a116839b4268edbab8f5afae6897d7f3b0c924c3208ef67a996cea1bab666ce5a2f1304a313751a683441d70756ce39f415d07f5f5cfa7144bbb4bc1a593087d7a38eb83a39709dd246e7d9f2f8fb9ed6845c0debeb9f4e28977697834f26b83d2468bfab6612082c902423e48427681b84810b2417374f5c240859204827c9084eec8340dc220c580495251074f8d1cbc7cf1ef3e8dd133dad2c3422e06f5f5c253458431087240ac73d4d26f41fcb674f8d1db4aad70b4bbc512962c808aa963899ea60c862c60e8241c2526f422d107684d1db7571eb5f5cd12fafe761924986412304824acf539a0d07fc79cfa75f5d0730948163bd9ea65b3ae0ead99b3968bc4c128c4c313e4cf5349bd08b41ff1e72d9da13476cf77094b1609048c120313e4cf53422d07f812cfa75f5d0730949164959ea73419fd70259f4e5b384a38b31517f8c7a996cf02fab666c84b968bc3441324acf5349be68341fe04b2d9da0f476cf77094a160904682306c) 38 ⟨⟨⟨⟨⟨ii,bn⟩,⟨bi,⟨vn,iv⟩⟩⟩,⟨⟨en,⟨eu,so⟩⟩,⟨rr10.1,⟨rr10.2,an⟩⟩⟩⟩,⟨⟨⟨zn,⟨rr14.1,rr14.2⟩⟩,⟨(_w14 lo),⟨(_w48 lo),rr17.1⟩⟩⟩,⟨⟨rr17.2,⟨ml,(_w59 ge gd)⟩⟩,⟨rr21.1,⟨rr21.2,rr22.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr22.2,(_w32 ve ii iv en)⟩,⟨rr24,⟨rr25,rr27⟩⟩⟩,⟨⟨rr30.1,⟨rr30.2,rr31.1⟩⟩,⟨rr31.2,⟨hl,rr33.1⟩⟩⟩⟩,⟨⟨⟨rr33.2,⟨(_w91 h1),(_w92 hs)⟩⟩,⟨rr36,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr25:g-2*D ≤ r+i := by clear * - near;omega
  have rr27:u ≤ 0 ∧ 0 ≤ u ∧ 1 ≤ n := by clear * - near;omega
  have rr28:a+2*g-w-r ≤ 2*n ∨ 2*g-r-i ≤ 4*n := by clear * - near;omega
  have rr30 := _w40 gd
  have rr36:n-2 ≤ ht := by clear * - hn near;omega
  have rr37:n ≤ 3 ∨ 3 ≤ ht := by clear * - hn near;omega
  have rr38:1+(10009)*i+(-2284)*b+(-7241)*v+(2794)*k+(3303)*r+(-4907)*e+(-2284)*w+(-1622)*g+(571)*(2*D)+(1096)*(16*(g/16))+(6537)*e+(2807)*ht ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _goP (_B 8 (_H 0 i b v e r k w a) (_B 12 (_Q 8 g D u n) (_P 12 (g/16) ht))) (_B 11 (_B 5 (_B 2 (_P 0 _cf1 _cf9) (_Y 2 _cf4 _cf6 (_p _v4))) (_B 8 (_Y 5 _cf20 _cf14 (_p _v7)) (_Y 8 (_le (_n 8) _v8) _cf10 _cf42))) (_B 16 (_B 13 (_P 11 _cf43 (_le (_s _v8 _em39) (_a _v4 _v0))) (_Y 13 _cf44 (_p _v10) (_le (_n 1) _v11))) (_B 19 (_Y 16 (_al (_le (_s (_s (_a _v7 (_m 2 _v8)) _v6) _v4) _em24) (_le (_s (_s (_m 2 _v8) _v4) _v0) (_m 4 _v11))) (_le (_m 16 _v12) _v8) (_le _v8 (_a (_m 16 _v12) (_n 8)))) (_Y 19 (_le (_s _v11 (_n 2)) _v13) (_al (_le _v11 (_n 3)) (_le (_n 3) _v13)) (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) _em55) (_m (-2284) _v1)) (_m (-7241) _v2)) (_m 2794 _v5)) (_m 3303 _v4)) (_m (-4907) _v3)) (_m (-2284) _v6)) (_m (-1622) _v8)) (_m 571 _em39)) (_m 1096 (_m 16 _v12))) (_m 6537 _v3)) (_m 2807 _v13)) (_n 0)))))) (_Ps 0xcf1d9eb71c9a47eaf5a287643d91682b921528586654e393f0aec8bf09dbf7b21cf53785c50aeed2f05144c501f1d95364ae3933e5ec8b3d4de1744fec87342b9153708144c40) 22 ⟨⟨⟨⟨ii,bi⟩,⟨vn,⟨en,rn⟩⟩⟩,⟨⟨(_w31 ki),⟨so,an⟩⟩,⟨(_w59 ge gd),⟨(_w32 ve ii iv en),rr24.1⟩⟩⟩⟩,⟨⟨⟨rr24.2,rr25⟩,⟨rr27.1,⟨rr27.2.1,rr27.2.2⟩⟩⟩,⟨⟨rr28,⟨rr30.1,rr30.2⟩⟩,⟨rr36,⟨rr37,rr38⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr10 := _w11 er
  have rr14 := _w89 ord
  have rr17 := _w36 u
  have rr21 := _w74 gd
  have rr22 := _w33 zz
  have rr24 := _w93 high
  have rr29 := _w40 gd
  have rr30 := _w195 tw4
  have rr32 := _w90 u
  have rr35:1+(10009)*i+(-2284)*b+(-7241)*v+(2794)*k+(3303)*r+(-4907)*e+(-2284)*w+(-1622)*g+(571)*(2*D)+(1096)*(16*(g/16))+(6537)*e+(2807)*ht ≤ 0 := by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _goP (_B 16 (_W 0 i b v e k w r ((r-e)/2) a z u D (u/2) g (g/8) (g/16)) (_Y 16 ((e-u)/4) ht (u/4))) (_B 25 (_B 12 (_B 6 (_B 3 (_Y 0 _cf1 _cf8 _cf9) (_Y 3 _cf4 _cf5 _cf6)) (_B 9 (_Y 6 _cf3 _cf17 _cf18) (_Y 9 _cf19 _cf7 _cf2))) (_B 18 (_B 15 (_Y 12 _cf35 _cf36 _cf11) (_Y 15 _cf22 _cf23 _cf24)) (_B 21 (_Y 18 _cf37 _cf38 _cf39) (_Q 21 _cf2 _cf12 _cf10 _cf45)))) (_B 37 (_B 31 (_B 28 (_Y 25 _cf46 _cf47 _cf48) (_Y 28 _cf21 _cf40 _cf41)) (_B 34 (_Y 31 _cf31 _cf145 _cf32) (_Y 34 (_le _em42 _v10) _cf147 _cf148))) (_B 43 (_B 40 (_Y 37 _cf149 _cf150 _0) (_Y 40 _0 _0 _0)) (_B 46 (_Y 43 _0 _0 _0) (_Q 46 _0 _0 _0 _0))))) (_Ps 0x1ded1c750dd38f8e7d0909b2d17864626a1bd247d884418b525c4f4b7d437520cf6b4e3d9d34bfd2836d59135989c3459350dd1b7ec4250c5a4ef225a06e11862c02492810faf412d007471d2df49dd4833dad9d3405ec83528d2ff4a0cf97244c80b25127740dc25085928b9ba5d612842c942512e4a044950ded73ec4220c5a92855b89e96fa86ea419ed69c7ae6f98fa7144dbb4bc1a59350de923ec4250c5a4ef641a06e11862c02492810faf42ad1c74b7d277520cf6b5cdf35adea519f2e7d38a26dda5e0d38992893ba06e12842c945cdd2eb0942164a128972502248e010e5323447cfa38e96f9ed6a1ba71e93b9f2e9fb9f367d3b6a289a3eccc1a7131ebd11f3e8e3a86e9c7a4ee7cbb51e7b59f4eda8a268fb3306984cf8ff95437f0fd38f62bd66788c080e48b183a0005277f0ed03708c31601240068f5e50f9f471e3bf3e8da7b3dacfa76d451347d99834a2640d17412d007471e3bf3e8da778835b8a262858c1d0862d49b768e3b3de9c7af967cbbaada84daa0bc344936a4a238ec9193c6fcb9f466c84d968bc324133862d488431d1c7877d137755b509b5417868826490481108e3b2464f1ccfe3f39f4e13102ce0eb52211c7648d7374badfd144d05d370d0e4c41cb776bf79ea60f062c01ee122b9a38ebafe6868e373516cf77044d520bc364932b1c573471d2df3dad3e344dd75fcd1b79f36e539eee6898d16a4a38e9f1aebf99c9b6afd7033e7e1d74b0c26fe8ac345934c8d0c74b7d3e344dd75f4bad857c7ecf6b5c2c1b2c5a0110002112421c864150de533ec4220c590243da00ee27bbf669da86e9c7a5feab584c50b50de1a3ec4250c59285e9fcaefdc4c7fd4a3604071c59290d1c6e612842c9420552b77ec8cf0684164a12897250bd3f95dfb88e4db57ec080e38b00921124a13412d0c7401d1c777ed3e3462d4bf405d1373ddc9134ab1986e5001f868c36190440e8ef67c5a86e9c7c73e8484d968bc32313087d7b89e96fa86e93bc346cd59f2ee8b9ed67cfae6f98fa7144dbb4bc1a79350de1a3ec4250c59284a49c9449dd0370942164a2e6e97584a10b250944b92810e5277726d03708c316012477b412d0073e2d05f4e3cd909b2d17864726991943e7cf8b8efcfa35e8cf6b4fdcf9b3e9db5144d1f6660d309b5250f8b8efcfa3618d0909b2d17864726a49f171df9f46901ae067cfaf467b5b647994774b0c263459f1e9918ddebd1b15f0619e6e8199ed683182c50b202210e400082f963bf3e8d2035c0d3cb88c080e48b183a09042188ef67c5b3de9c7b0ce8484d968bc32313a04f8b648c9e3a45de377f55f3911c513793cdc3e4931c6cf8b67bc6737e7fc3766acf97745dca73ddd283e44daf08fc346137e7fc3340dc230c58c491ebe31f3e7c58ce6dbf9f46fc79ed67d38a26dda5e0d28990287c5b2464f1b576dbf9f46b81b37f106b7144c60b403a70c47208c396a441f16c339c56fe8a2682e9b868627848ae67c5c3be89b8ce6a2d9eee089aa41786c82630e492090220f8b648c9e399fc7e73e9c262059c1d6a441f16c91ae6e975bfa289a0ba6e1a1c988396eed7ef3d4c1e0c5803d1c6cf8b4b7d75fcd09d95a6af99f3ea2d9eee889a9906e1b2c9a927c5a5be9f1aebf9b1f3c7bcfa35c0cf6b4b0cf9f098d1630c70915ccf8b5d7f3488689ba8b67bb8226a905e1b2498a413e4cf8b4b7d75fcd1b79c6d9cf6b729de13da44ec5a58b04991a18e96fa7c689baebe975c34e7b5ae160d962ce08958e2b99f1696f9ed69f1a26ebafe68dbdca73ddfc2fb26cec5868b000a991a18e96fa7c689baebe975a556c2b9ed6b8583658b0002804421c864120487b401dc4f77ecd3b50dd38f4bfd56b098a16a1bca67d884a18b2509493929299b35612842c9420552b77ec8cf0684164a12897250bd3f95dfb898ffb57ec080e38b0092509a096863a00e7c5bbf69f1a316a5fa02e89b9eee489a558cc372800fc3461b0c82207490) 39 ⟨⟨⟨⟨⟨ii,⟨bn,bi⟩⟩,⟨vn,⟨iv,en⟩⟩⟩,⟨⟨eu,⟨so,rr10.1⟩⟩,⟨rr10.2,⟨an,zn⟩⟩⟩⟩,⟨⟨⟨rr14.1,⟨rr14.2,(_w14 lo)⟩⟩,⟨(_w48 lo),⟨rr17.1,rr17.2⟩⟩⟩,⟨⟨(_w59 ge gd),⟨rr21.1,rr21.2⟩⟩,⟨⟨rr22.1,rr22.2⟩,⟨(_w32 ve ii iv en),rr24.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr24.2,⟨(_w94 high),(_w95 high)⟩⟩,⟨(_w96 high ii iv),⟨rr29.1,rr29.2⟩⟩⟩,⟨⟨rr30.1,⟨rr30.2,hl⟩⟩,⟨rr32.1,⟨rr32.2,(_w91 h1)⟩⟩⟩⟩,⟨⟨⟨(_w92 hs),⟨rr35,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.T60
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
theorem R75x126 {j:ℕ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:6 ≤ j) (mid:Middle69 i v k r e w g a) (gap:h=16 ∨ h=32 ∨ 64 ≤ h) (zy0:g=0 → (0 ≤ e+u-z → -(e+u-z) ≤ y) ∧ (e+u-z<0 → e+u-z-2 ≤ y))
 (tw4:(e+u)%4 ≤ 1)
 (lower:g ≤ 0 ∨ height ≤ g)
 (upper:g ≤ height ∨ 2*height ≤ g)
 (gt3:g ≤ 2*height ∨ 3*height ≤ g)
 (gt4:g ≤ 3*height ∨ 4*height ≤ g)
 (cd:g ≤ height ∨ 3*height ≤ g ∨ g ≤ c)
 (cn:0 ≤ c)
 (cg:g-height ≤ c)
 (es:4*h=height)
 (hh:16 ≤ h)
 (hs:16∣h)
 (yl:-h-(e+u)%2 ≤ y)
 (ny0:u=0 → 0<n → n-h-(n+e)%2 ≤ y)
 (roundG:e+u+y ≤ g ∨ g+2*h ≤ e+u+y)
 (round2:e+u+y ≤ g+2*h ∨ g+4*h ≤ e+u+y)
 (rMinus:e+u+y ≤ g-2*h ∨ g ≤ e+u+y)
 (rPlus:e+u+y ≤ g+4*h ∨ g+6*h ≤ e+u+y) :
 0 ≤ (10009)*i+(564)*b+(-9998)*v+(3283)*k+(4991)*r+(-2092)*e+(-1724)*w+(-3277)*g+(2899)*(1*D)+(101)*c+(380)*y := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 have gd:64∣g := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd:64∣z := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) zd
 norm_num at cs ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt := mth g0
  have mz := msm g0
  have rr10 := _w11 er
  have rr14 := _w75 ord
  have rr20 := _w33 g0
  have rr25:r-k-w ≤ 1*D ∨ k-r+w ≤ 1*D := by clear * - zl;omega
  have rr28 := _w98 tw4
  have rr38:e+u-z ≤ -1 ∨ z-e-u ≤ y := by clear * - zy0 g0;omega
  have rr39:0 ≤ e+u-z ∨ e+u-z-2 ≤ y := by clear * - zy0 g0;omega
  have rr40:1+(10009)*i+(564)*b+(-9998)*v+(3283)*k+(4991)*r+(-2092)*e+(-1724)*w+(-3277)*g+(2899)*(1*D)+(101)*c+(380)*y ≤ 0 := by clear * - bad g0;omega
  exact _goP (_B 16 (_W 0 i b v e r k w ((r-e)/2) a z u D g ((e+u)/4) h c) (_L y)) (_B 17 (_B 8 (_H 0 _cf1 _cf8 _cf5 _cf6 _cf3 (_p _v4) _cf20 _cf14) (_B 12 (_Q 8 _cf15 _cf16 _cf7 _cf2) (_B 14 (_P 12 (_le _em54 (_a (_s (_a _v9 _v5) _v4) _v6)) (_le (_a (_s (_a _v9 _v5) _v4) _v6) _em54)) (_Y 14 _cf11 _cf113 (_p _v12))))) (_B 25 (_H 17 (_le _v12 (_n 0)) _cf33 _cf34 (_al (_le (_s (_s _v4 _v5) _v6) _em61) (_le (_a (_s _v5 _v4) _v6) _em61)) (_le (_m 4 _v13) (_a _v3 _v10)) (_le (_a _v3 _v10) (_a (_m 4 _v13) (_n 1))) (_le (_n 16) _v14) (_al (_le _v14 (_n 16)) (_al (_bo (_le (_n 32) _v14) (_le _v14 (_n 32))) (_le (_n 64) _v14)))) (_B 29 (_Q 25 (_p _v15) (_le (_a (_s (_s (_g _v14) _v3) _v10) (_m 4 _v13)) _v16) (_al (_le (_a (_a _v3 _v10) _v16) _v12) (_le (_a _v12 _em28) (_a (_a _v3 _v10) _v16))) (_al (_le (_a (_a _v3 _v10) _v16) (_s _v12 _em28)) (_le _v12 (_a (_a _v3 _v10) _v16)))) (_B 31 (_P 29 (_al (_le (_s (_a _v3 _v10) _v9) (_g (_n 1))) (_le (_s (_s _v9 _v3) _v10) _v16)) (_al (_p (_s (_a _v3 _v10) _v9)) (_le (_s (_s (_a _v3 _v10) _v9) (_n 2)) _v16))) (_Y 31 (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) _em55) (_m 564 _v1)) (_m (-9998) _v2)) (_m 3283 _v5)) (_m 4991 _v4)) (_m (-2092) _v3)) (_m (-1724) _v6)) (_m (-3277) _v12)) (_m 2899 _em61)) (_m 101 _v15)) (_m 380 _v16)) (_n 0)) _0 _0))))) (_Ps 0xd4dacf93e75367ac2d3d3252ef72b0e902c028ae8e7a3fe9b3b0a6af9a7a6ccf92977b270eccf2f07944c01ef68e7a3fe9b3b0a69e9abe6ccf9297dacbc3bcdf3707944c3c847d36b515c080c5821d00a2ba39ead5a3fe9e9b33e9b3b0a6af992977b270e962e11f4dad4570203160874501300d654cf93473d3674f4d47b7f2d06fbd9387a54a3b0e924c78778f001953595c41ec6eeba5069b3f88ea85a176487cb163c3bc780f07403536be753674f4d99f252ef64e1d99e5e0f1c980515d1cf47fd367614d5f34f4d99f252ef64e1d99e5e0f28989806b2a68e7a6ce9e9a8f6ccfbf96837dec9c3d9f7370e924c78778f006b2a68e7a6ce9e9a8f6ccfbf96837dec9c3d9f7370e924c78778f03001aca9a39e9b3a7a6a3db33efe5a0df7b270f67dcdc3a4931e1de3c0c03a01a9b59f27cea6ce9e992977b270eec89c28393007bda39e8ffa6cec29a7a6af9b33e4a5f6b2f0ef37cdc1e51313002cafc6bbae941a6ceaffa0df6e5a176487ca163c3bc781d03c03536be75367f10d3d3667c94bbd9387481601457473d5ab47fd3d3667d367614d5f3252ef64e1d2c589806b2a68e7a6ce9e9a8f6ccfbf96837dec9c3d84e9d8749263c3bc7800ca9acafc6bbae941a6ceca7bf96837def2f0f75573f0e944c78778f001953595f8d775d2834d9d94f7f2d06fbde5e1eeaae7e1d2898f0ef1e06000ca9acafc6bbae941bb9e9b3b29efe5a0df901fb473f0edef2f0d184c600f07414211f4dad45702031608746c03536b515d6578c8e7a9de9b3abaf901b5ee0febb2f0e164c70) 32 ⟨⟨⟨⟨⟨ii,bn⟩,⟨iv,en⟩⟩,⟨⟨eu,rn⟩,⟨(_w31 ki),so⟩⟩⟩,⟨⟨⟨rr10.1,rr10.2⟩,⟨an,zn⟩⟩,⟨⟨rr14.1,rr14.2⟩,⟨(_w14 lo),⟨sh,rr20.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr20.2,wi⟩,⟨(_w88 z3 vn ii iv),rr25⟩⟩,⟨⟨rr28.1,rr28.2⟩,⟨hh,(_w196 gap)⟩⟩⟩,⟨⟨⟨cn,(_w131 yl tw4)⟩,⟨roundG,rMinus⟩⟩,⟨⟨rr38,rr39⟩,⟨rr40,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr0 := ii
  have rr1 := bn
  have rr4 := iv
  have rr6 := eu
  have rr9 := so
  have rr15 := _w14 lo
  have rr20 := _w132 ge gd
  have rr24:g ≤ r := by clear * - far;omega
  have rr28:w ≤ 2*r+i := by clear * - far;omega
  have rr29 := _w98 tw4
  have rr33 := cn
  have rr34 := _w131 yl tw4
  have rr39 := _w133 lower es ge
  have rr45:1+(10009)*i+(564)*b+(-9998)*v+(3283)*k+(4991)*r+(-2092)*e+(-1724)*w+(-3277)*g+(2899)*(1*D)+(101)*c+(380)*y ≤ 0 := by clear * - bad gpos;omega
  linarith only[rr0,rr1,rr15,rr20,rr24,rr28,rr29,rr33,rr34,rr39,rr4,rr45,rr6,rr9]
 ·have gpos:0<g := by omega
  have rr10 := _w11 er
  have rr17 := _w36 u
  have rr24:k ≤ r-w ∧ r-w ≤ k := by clear * - near;omega
  have rr25:g-1*D ≤ r+i := by clear * - near;omega
  have rr26:v ≤ 0 ∨ 2 ≤ r := by clear * - near ii iv;omega
  have rr27:u ≤ 0 ∧ 0 ≤ u ∧ 1 ≤ n := by clear * - near;omega
  have rr28:a+2*g-w-r ≤ 1*n ∨ 2*g-r-i ≤ 2*n := by clear * - near;omega
  have rr29 := _w98 tw4
  have rr44:g-4*h ≤ c := by clear * - cg es;omega
  have rr45:n-h-1 ≤ y := by clear * - ny0 near;omega
  have rr47:1+(10009)*i+(564)*b+(-9998)*v+(3283)*k+(4991)*r+(-2092)*e+(-1724)*w+(-3277)*g+(2899)*(1*D)+(101)*c+(380)*y ≤ 0 := by clear * - bad gpos;omega
  exact _goP (_B 16 (_W 0 i b v e r k w ((r-e)/2) a (u/2) u g D n ((e+u)/4) h) (_P 16 c y)) (_B 20 (_B 10 (_B 5 (_B 2 (_P 0 _cf1 _cf8) (_Y 2 _cf4 _cf6 _cf3)) (_B 7 (_P 5 (_p _v4) _cf14) (_Y 7 _cf15 _cf16 _cf7))) (_B 15 (_B 12 (_P 10 (_le _em39 _v10) _cf134) (_Y 12 (_le (_n 64) _v11) _cf10 _cf42)) (_B 17 (_P 15 _cf43 (_le (_s _v11 (_m 1 _v12)) (_a _v4 _v0))) (_Y 17 _cf143 _cf44 (_p _v10))))) (_B 30 (_B 25 (_B 22 (_P 20 (_le (_n 1) _v13) (_al (_le (_s (_s (_a _v8 _em24) _v6) _v4) (_m 1 _v13)) (_le (_s (_s _em24 _v4) _v0) _em23))) (_Y 22 (_le _em41 (_a _v3 _v10)) (_le (_a _v3 _v10) (_a _em41 (_n 1))) (_le (_n 16) _v15))) (_B 27 (_P 25 (_p _v16) (_al (_le (_a (_a _v3 _v10) _v17) _v11) (_le (_a _v11 _em34) (_a (_a _v3 _v10) _v17)))) (_Y 27 (_al (_le (_a (_a _v3 _v10) _v17) (_s _v11 _em34)) (_le _v11 (_a (_a _v3 _v10) _v17))) (_le _em20 _v11) (_le (_s _v11 _em20) _v16)))) (_B 35 (_B 32 (_P 30 (_le (_s (_s _v13 _v15) (_n 1)) _v17) (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) _em55) (_m 564 _v1)) (_m (-9998) _v2)) (_m 3283 _v5)) (_m 4991 _v4)) (_m (-2092) _v3)) (_m (-1724) _v6)) (_m (-3277) _v11)) (_m 2899 (_m 1 _v12))) (_m 101 _v16)) (_m 380 _v17)) (_n 0))) (_Y 32 _0 _0 _0)) (_B 37 (_P 35 _0 _0) (_Y 37 _0 _0 _0))))) (_Ps 0x2d54cb96edd3b8f0d8ab73acf4f3d8de1707f61b07144fc534dad0130443160074f374dad4cb3eedd3b8f0d8ab614cf4f4e9cf63785c1fd86c1c6132d54cb3eedd3b6a5ea9775ed8533d3cf63785c1fd86c1c5932d54cb3eedd3b8f0d8ab9b3cf4f3d8de1707f61b07144cb5532cfbb74ee3c362ad8533d3cf6387ad77707cb16861b0a6b07cfa679bb7b6a3da2be12102c00aa997631b1269b5a026ac184430b07e9a801d1a0028aea659ec67ddba771e1b7aec55bc2e0fec360e289800d9c1d953919c170c582390003e27ab4e09842c11288908fa6d6a2b80e18b043a5aa9972ddc8ced4bf896ebdc8ae7d59ec6f0b83fb0d838b263616aa2ba08ea65cb767b1c787495bc2e9a5d6de287f9c2b07164c54) 32 ⟨⟨⟨⟨⟨ii,bn⟩,⟨vn,⟨en,eu⟩⟩⟩,⟨⟨rn,so⟩,⟨rr10.1,⟨rr10.2,an⟩⟩⟩⟩,⟨⟨⟨rr17.1,rr17.2⟩,⟨(_w132 ge gd),⟨(_w32 ve ii iv en),rr24.1⟩⟩⟩,⟨⟨rr24.2,rr25⟩,⟨rr26,⟨rr27.1,rr27.2.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr27.2.2,rr28⟩,⟨rr29.1,⟨rr29.2,hh⟩⟩⟩,⟨⟨cn,roundG⟩,⟨rMinus,⟨(_w133 lower es ge),rr44⟩⟩⟩⟩,⟨⟨⟨rr45,rr47⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g := by omega
  have rr10 := _w11 er
  have rr14 := _w75 ord
  have rr17 := _w36 u
  have rr21:64*(g/64) ≤ g ∧ g ≤ 64*(g/64) := by clear * - gd;omega
  have rr22 := _w33 zz
  have rr24 := _w93 high
  have rr28 := _w98 tw4
  have rr39:g ≤ 4*h ∨ 8*h ≤ g := by clear * - upper es;omega
  have rr40:g ≤ 8*h ∨ 12*h ≤ g := by clear * - gt3 es;omega
  have rr41:g ≤ 12*h ∨ 16*h ≤ g := by clear * - gt4 es;omega
  have rr42:g ≤ 4*h ∨ 12*h ≤ g ∨ g ≤ c := by clear * - cd es;omega
  have rr43:g-4*h ≤ c := by clear * - cg es;omega
  have rr44:1+(10009)*i+(564)*b+(-9998)*v+(3283)*k+(4991)*r+(-2092)*e+(-1724)*w+(-3277)*g+(2899)*(1*D)+(101)*c+(380)*y ≤ 0 := by clear * - bad gpos;omega
  exact _goP (_B 16 (_W 0 i b v e k w r ((r-e)/2) a z u D (u/2) g (g/64) ((e+u)/4)) (_Y 16 h c y)) (_B 58 (_B 29 (_B 14 (_B 7 (_B 3 (_Y 0 _cf1 _cf8 _cf4) (_Q 3 _cf5 _cf6 _cf3 _cf17)) (_B 10 (_Y 7 _cf18 _cf19 _cf7) (_Q 10 _cf2 _cf53 _cf54 _cf11))) (_B 21 (_B 17 (_Y 14 _cf22 _cf23 _cf24) (_Q 17 (_le (_n 64) _v13) (_le (_m 64 _v14) _v13) (_le _v13 (_m 64 _v14)) _cf2)) (_H 21 _cf12 _cf10 _cf45 _cf46 _cf47 _cf48 _cf21 (_le _em20 (_a _v3 _v10))))) (_B 43 (_B 36 (_B 32 (_Y 29 (_le (_a _v3 _v10) (_a _em20 (_n 1))) (_le (_n 16) _v16) (_al (_le _v16 (_n 16)) (_al (_bo (_le (_n 32) _v16) (_le _v16 (_n 32))) (_le (_n 64) _v16)))) (_Q 32 (_p _v17) (_le (_a (_s (_s (_g _v16) _v3) _v10) _em20) _v18) (_al (_le (_a (_a _v3 _v10) _v18) _v13) (_le (_a _v13 _em25) (_a (_a _v3 _v10) _v18))) (_al (_le (_a (_a _v3 _v10) _v18) (_a _v13 _em25)) (_le (_a _v13 _em33) (_a (_a _v3 _v10) _v18))))) (_B 39 (_Y 36 (_al (_le (_a (_a _v3 _v10) _v18) (_s _v13 _em25)) (_le _v13 (_a (_a _v3 _v10) _v18))) (_al (_le (_a (_a _v3 _v10) _v18) (_a _v13 _em33)) (_le (_a _v13 (_m 6 _v16)) (_a (_a _v3 _v10) _v18))) (_le _em33 _v13)) (_Q 39 (_al (_le _v13 _em33) (_le (_m 8 _v16) _v13)) (_al (_le _v13 (_m 8 _v16)) (_le (_m 12 _v16) _v13)) (_al (_le _v13 (_m 12 _v16)) (_le (_m 16 _v16) _v13)) (_al (_le _v13 _em33) (_al (_le (_m 12 _v16) _v13) (_le _v13 _v17)))))) (_B 50 (_B 46 (_Y 43 (_le (_s _v13 _em33) _v17) (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) _em55) (_m 564 _v1)) (_m (-9998) _v2)) (_m 3283 _v4)) (_m 4991 _v6)) (_m (-2092) _v3)) (_m (-1724) _v5)) (_m (-3277) _v13)) (_m 2899 _em61)) (_m 101 _v17)) (_m 380 _v18)) (_n 0)) _0) (_Q 46 _0 _0 _0 _0)) (_H 50 _0 _0 _0 _0 _0 _0 _0 _0)))) (_B 82 (_B 70 (_B 64 (_B 61 (_Y 58 _0 _0 _0) (_Y 61 _0 _0 _0)) (_B 67 (_Y 64 _0 _0 _0) (_Y 67 _0 _0 _0))) (_B 76 (_B 73 (_Y 70 _0 _0 _0) (_Y 73 _0 _0 _0)) (_B 79 (_Y 76 _0 _0 _0) (_Y 79 _0 _0 _0)))) (_B 94 (_B 88 (_B 85 (_Y 82 _0 _0 _0) (_Y 85 _0 _0 _0)) (_B 91 (_Y 88 _0 _0 _0) (_Y 91 _0 _0 _0))) (_B 100 (_B 97 (_Y 94 _0 _0 _0) (_Y 97 _0 _0 _0)) (_B 103 (_Y 100 _0 _0 _0) (_Q 103 _0 _0 _0 _0)))))) (_Ps 0x287a176bcbcea73eba2ee867a0ceaf5822c918ac35cbcbc3251ba550bb438d1771dfcd164f4476251499280050f42ed88745dd0cf4f7c5e7485e22e2cb3f1b8689265252a85daec68bb8efe68b27a23b118a4c00a1ece1a097915a2ee867a7be2d7c45c5967e370d124e6208e2efb376fd5a6c7915a2ee6aba2bead39ffe88b377c6e19309a03914287a376b4da2ee9e795b62d7822c2058aa47487f177dabb738d17759bd20b786d3df803d5c7419cfff045868ba551bb5a6d1774a4d7973ffd27f5a0cd1673ae76182498554f49f346ed69b59ad22f2cfd0cf0647161511d1f05bf5e1dce345ddb83457cfbf42dc5af045808689263e1402850f42ed69b45dd7cf2b6d14b571d0673ffc2c2c58a23cd0bb5a6d1775f3e45992d797576d83b3ffc516182c1527a0a91d23000a1e8ddaf2f3a9cfae42ba0ceaf5822c918ac35cbcbc3249b0047da127653dafe82590ae9efa4ff347af2fab73710ce18dc3459398823a127653cce7023a6c686f9aae8afcd1ebcbc7399886e946e19309ac391447da127653bf4e825a1bf33795b693fcd1ebcbdee56213058ea47400a1e8ddc30e9b190ae9ef8bcea81c45c5967e370d124d41c8f8008fb424d7878e8d04b215d3df49fe68f5e5f56e6e219c31b868b263e2376fd7a6c615062c00a1e8ddbf5e9b190ae9ef8bcea81c45c5967e370d124c7c98823a126bc3bf1efd7a6c686f9aae8afcd1ebcbc7399886e946e193098f860e49f3670d04b66fd22f2cfd0cf0647161fd1d00b498bbe7dfa176cdda41685b8bcefd5a6c6a81a1be08b0d1650e450a1e85db0ce825a1be9e795b62f3aa0608b0a161a91d00287a176d45a6c642ba7be2f3aa071171659f8dc3449320734aa176871a1be3bf9a2c9e88ec4a29300287a376c4390ae9ef8bce90bc45c5967e370d104e6208e2efcdaec43a1bece59aae8afab4e90ba22cddf1b864b262850f46ee3d3437dcab2b6c5e7485c116122c3fa3a3e10fe7e5af0ec43a1becdda416f0da7be2f3a42f649cd0fc4f686303458f85210fe2ea1771e9a1becdda416dbf9fa690bba86867abb6af5822c385d0aa87a176dc9b376dbf9fa72eba41693fb53e90ba1be167b4560c3498d81fd3127cd0bb8f4d3cf48bcb3f433c191c583f476956e4d79749fd6836a7fcf79d4d0df943e2c9d23d2c464932329542ee3d3437dd675e5d21749fd6833459ceb9d8609274aa1771e9a1be3bf9a2c9e88ec462932301fa7a4a150b75f9e613842ca80047da126b759f96e8a19e9ef8bce90bc45c5967e370d144e95441d27f5a0e6876a7e3cfc59ef2a1f8f76c8c75d8d8b083643f8bbf1ebab8f01d8acf64fa416f0da0ce9ef822c2c58b7f1ebe44f2eba417e77a19e833abd62b3ee362ccbb330d72c621864a3679bab762efc7aeae3e44e917f9d6867a0cf0fbabd62b3ce362ca3f6430c9a4c1030b7ea87c7af4d3ba364ff9ce8afa16ead39fff717167ab19868b2629047177e3d7f38d27f88fd5a76a7e5d7f37c5679aab43225c5c5861316fec9bf36dd1457cfbf42dc5af0458086882601047177d427c88dd19a2fcd757ad71f457cfffa459d771d86648e6e1830dd0aa87a20ea13e4471e7cd17e69f99f239a45f1e5a22c88247e18309ab7764bf996917e43e86783430b16fd50fc06fcc7482fcc37d2dd1f2fd427419cfffb511b956916184c010a1877fda08f64ba45f90fa19e0c8e2c0068a0e040c008f3543fcbb1dbe68bf2dcfd33ffe3cb44593241d860a26cf502007e5aa1f651f9669b1ba364fa4ff11fa2bead39f267ffa22cc50330d1c4d81ce42f90da09628062cffa62008f3543f2171dbe68bf2bcfd33ffe3cb44593241d860a26bf502b26fcab4d8c4d0c5ac39a1550fb26d15f3f4e92bf29d0cf576c5679e84ec9d4f91d929116146d5fa04001b213f28d04b1103163a91d00479aa1f9098edf345f93e7e99fff1e5a22c9920ec3051357a810a23ecfcbb25d27ff26d5cb569e92b248448b04251ebf92e9b188c18b507200044090d8102a8fff24d04b1083163553d14287f91ea13a45f2e7a19e833b0762b3b22cb0d4430c944c30351ffe45a09620862cd4a634aa4feb41cd0ed4fc78e2b3de54d1c85b47c83d17160e6c10552b47f8edfe439fa67ffa4feb41ea2cad87430c104d3e20443f9f96c85a417e41e3969b1bc369ef8bce7c98acf08b0c1690e45bf642ec73509fc7f74515f786d06757acfff0459192370c964cbfa6243f8bbec85a4167e9d25742b8ace833abd7ca1e8640a459d321d864a3643f8bac85a416edff8f6e8e41e7e99fff169a19eaedabd688b0e16adde3a6825f8bf9079fa67ff87a38b4341e2dfaa1ec85f8ee905ae5f8e7a6c6fa5ba3e39c6e6833a22c3458d890e4010800a76ffc6f571fc6ba15ce8f0f461600351f204203802d26c8fbf642d20b95ed79749fda9f159ec939a1e1f8d0c7560337061a4c5fa7a288fb3f2db971dbfc676a6cadb179cf933ffc516162c5fa3b4ab72e3b7f8c67e99ffe93fad07a8b2b61d0c3041347881005a4c5df3efe67b482d0b7179e7c34d8c567045858b40722850fb1ac76fa43cadb16bc1160e2c5523a2dfd1e69b1ba333da2be7dfa16e2d7822c043449321fc5df99dd20ba3cd363786d3df746593571d0673ffc1161a2c53259cc76fa43f1af6d2ec8f433d9eb49fd5733e4cfff14592c24fc3a71312a9e8023cd6731dbe677482d0cfa3ecaf357acfff045858b25298895474e1c93e6b39a097485a45e59fa19e0c8e2c4a23a2dfbae69b1ba30f7e41733da416867a7be2d7822c2c5803f2e1f361add734d8dd187bd20b7d2d3df16bec939a1ed4b3b1c9c2c87f17586b482f20ba3ecaf357ada9f159c1164712f0c944c7fa622011d16fd50f61add734d8dd187bd20b786c5af045850b1b261f96eb9a6c6e8cdcf89fa4ff11fab4e7c99ffe28b3612b0d184e6192bfd8edf373e2767e99ffe93fad0668b39d73b0c144c7fa620034c1c93e6bfda096a53a45e59fa19e0c8e2c3fa3a2dfb39700ba6c6e8a2be7dfa16e2d7822c04344932872288fb3f2ddf31dbdcab2b6c5af3f5cf930b0a16288f377cc76f72ae45c4dcaf360ecfff145850b1a89886a4745bf59be18b4d8dd1457cfbf42dc5af0458086892640e5811f6b35a45f1d1a09686783438b21fc5df66ed20b803d5c77ebd363786d0674f7c567045860b207228c966ed2937d3d27f88fd15f55cda9f159e9164d12761d2c993e6c91bb3f7d66b9152935e5d5db7cacf37018b1600042aa7a1551d27cd1bb3f7d3cf48bcb3f433c191c58544745bf6aede73437d66f457cfbf42dc5af045808689262850f46ed1073f7d66b2b6e00f571d0673ffc2c2c58a23cd1bb441cfdf59ae454a4d797576d83b3ffc516182c1527a0a91d1f05bf5e1de73437db83457cfbf42dc5af045808689263e3023ed1bb3f7d7cf9141a185b023ed1bb3f7d7cf9141a1858f843f8bbebc3bce686fb51e905bc369efa296ae3a0ce7ff822c3458f82992dd6e8af9f325bf3f647a19ecf5a4feab99f267ff8a2c96127e1d3898a23cd6eb7457cf915b7f2bcd83b3ffc516142c14a6350f6a0e9184e13e6b75acce917967e86783230ba03a288f346ed1073f7d2b71dfcd164f4476221c9d2ace1a0971e7a2ee3bfcc5c593d168622189d2a8ddc7a686f8efe68b27a23b110a4ca8a551078e8d04b8f3c77f98b8b27a2d0c44313682eae76883bf1e905bf5e9b1c79e93f9ab648b36c8c445932872295bb6493db386825b37f22a4feab9c78f497b12e131a2c37a3a543417573b441d9bb482dfab4d8e3cf49fcd5b2459b646222c9903927cd923767efa4f69e7c8a79ba4fe6ad8222285859474000d2a8ddad3686f8efe68b27a23b110a4da0bab9dba56f39a1becdda41693f9ab6166c3622289939e19220ee959fbe9e7bf3e6abd91eab99f266a78a2c9fd27e22309b056ed923767efa79f22b6fe5799e6e03142c27a620b11d1f29542ed69b437c77f34593d11d888526d05d5ced78779cd0df6a3d20b49fcd5b0b361b11144c9c1f2955bad0bb437c77f34593d11d890526487864b33bb8e86dab76917c78e93fb53f497b12e889a106184d82b76c91bb3f7d667915dff2bccf37018a16c15bb648dd9fbeb33c8aeff95e679b80c50b1f182b76c90bb5a6d667915dff2bccf37018a16291335e1d1073f7d6675f2e41348bde0f433d83b55ccf93353c51649b13f111e4cd9f543d78779cd0df5f2e413522d427353e3cb04598701d88b308cc3059b147e5af0ef39a1bebe5acdf209a416f83b076ad39f266a78a2cf1333111c4c14a22361e6ec978777fcfd359be6d3482cfbfc81fc5b49fda9f3f9d0df0b3da2b061e4cf3732510777fcfd39b4cfbf8f1f207a11e3cb6a7cfe7625c1164991898e26c17cb59be7b33cdd6933cfd20b3f2d5a73e4c342c58284441168a64b75accf369c8be2ba4feab9c78f497b12e13182c000800d2717cb4a4d693436c1d105cc3d1f3c2b76c96eb59ae4549fd5738f1e92f625c262c5d41d050988a5a4d92176b33a45ebe5a1b67c99a9ea63a19eaedb07686f8a2c3c5920295bb1756eb441d66748bdf973f4cfe7750d0cf576d83b145870b3cdcc9543d1077e5cfd366ed6bb975d20ba39d27f6a7cfe744597eb37061c4c9f364b75accf22bf2e579cca679b80c48b0002360a23cd6eb441d6679155375e5d5db60ecfe7145858b987ac15bb64b75bf2e7e9a79f22abb679b80c50ba83b4aadd685da1be3bf9a2c9e88ec4829324013a63607488) 45 ⟨⟨⟨⟨⟨⟨ii,⟨bn,vn⟩⟩,⟨⟨iv,en⟩,⟨eu,so⟩⟩⟩,⟨⟨rr10.1,⟨rr10.2,an⟩⟩,⟨⟨zn,rr14.1⟩,⟨rr14.2,(_w14 lo)⟩⟩⟩⟩,⟨⟨⟨(_w48 lo),⟨rr17.1,rr17.2⟩⟩,⟨⟨(_w132 ge gd),rr21.1⟩,⟨rr21.2,rr22.1⟩⟩⟩,⟨⟨⟨rr22.2,(_w32 ve ii iv en)⟩,⟨rr24.1,rr24.2⟩⟩,⟨⟨(_w94 high),(_w95 high)⟩,⟨(_w96 high ii iv),rr28.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨rr28.2,⟨hh,(_w196 gap)⟩⟩,⟨⟨cn,(_w131 yl tw4)⟩,⟨roundG,round2⟩⟩⟩,⟨⟨rMinus,⟨rPlus,(_w133 lower es ge)⟩⟩,⟨⟨rr39,rr40⟩,⟨rr41,rr42⟩⟩⟩⟩,⟨⟨⟨rr43,⟨rr44,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩,⟨⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.T60
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ugh
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem uDCN (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  let j8:ℚ:=ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
  j8≤y ∧ (y≤25856 ∨ 38464≤y ∨ y≤4*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2)+1728 ∨ 5*j8≤71546+2*y):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←umx (A:=A) (B:=B) (r:=r)]
 obtain ⟨dir,cover⟩:=ucG.uCRW (ucG.A73.uCbS _) A B J e Jn en gPow dPow num S
 refine ⟨by exact_mod_cast dir,?_⟩
 rcases cover with lo|hi|bg|⟨_,_,_,cut⟩
 ·left;exact_mod_cast lo
 ·right;left;exact_mod_cast hi
 ·right;right;left
  rw[←uqq (A:=A) (B:=B) (r:=r)]
  exact_mod_cast bg
 ·right;right;right;exact_mod_cast cut

theorem uCAS (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  59920≤y ∨ (96:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S ≤ 2097152+33*y+8*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←umx (A:=A) (B:=B) (r:=r)]
 rcases ucG.uCRQ A B J e Jn en gPow dPow num S with high|low
 ·left;exact_mod_cast high.2
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low.2
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
theorem uCAS75 (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  (59920≤y ∧ 2097152≤34*y+4*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2)) ∨ (96:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S ≤ 2097152+33*y+8*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←umx (A:=A) (B:=B) (r:=r)]
 rcases ucG.uCRQ A B J e Jn en gPow dPow num S with high|low
 ·left
  constructor
  ·exact_mod_cast high.2
  have qt:=Int.cast_le (R:=ℚ).mpr high.1
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low.2
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
theorem uBT4 (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (wn:(J*e).derivative≠0) (S:Finset L):
  let y:=yDegree (terminalCoordinates A B r)
  (8*65937≤8*y+(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2 ∧
   ∀x:L, ((J.map (algebraMap K L)).rootMultiplicity x≤1 ∨ 31≤(J.map (algebraMap K L)).rootMultiplicity x) ∧
    ((J.map (algebraMap K L)).rootMultiplicity x=0 →
      ((alphaY (C A.eta) B.num B.den).map (algebraMap K L)).rootMultiplicity x=1 →
     2≤((J*e).derivative.map (algebraMap K L)).rootMultiplicity x)) ∨ (96:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S ≤ 2097152+33*y+12*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←umx (A:=A) (B:=B) (r:=r)]
 rcases ucG.uCRR A B J e Jn en gPow dPow num wn S with ⟨high,jet⟩|low
 ·left
  refine ⟨?_,jet⟩
  rw[←uqq (A:=A) (B:=B) (r:=r)]
  exact_mod_cast high
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
open ucn in
private theorem odd65 (D:ubN) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ucP.ulj D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ucP.ulj D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem uAt2 (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def uAAf (D:ubN):Finset L:=
 (urW D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def u4H (D:ubN) (x:L):ℤ:=
 if x∈uAAf D then 1 else 0
theorem uAsh (S:Finset L):
  ((∑ x∈S,u4H D x:ℤ):ℚ)≤terminalCoordinates A B r 20:=by
 unfold u4H
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈uAAf D)⊆uAAf D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(uAAf D).card=(urW D).card:=by
  rw[uAAf,Finset.card_map]
 rw[eq] at le
 change _ ≤ ((urW D).card:ℚ)
 exact_mod_cast le
theorem uACD (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hg:0<ord x (ext (planeMap (A.secondG B)))) (he:ord x (ext (A.terminalY B))=1)
  (ha:0<ord x (ext (planeMap (D.gj 2)))) (hi:ucY D x=0) (hv:udQ D x=0):
  1≤u4H D x:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨me,ai,av⟩:=atSite.site_values
 rw[ai] at hi
 rw[av] at hv
 cases atSite with
 | exterior away =>
  have no:ord x (ext (A.terminalY B))=0:=pr.exteriorY1 rfl hg
  exact False.elim (zero_ne_one (no.symm.trans he))
 | high i atNode two reg =>
  have no:ord x (ext (planeMap (D.gj 2)))=0:=pr.high_leading rfl
  exact False.elim ((ne_of_gt ha) no)
 | exception i atNode ex =>
  let pnt:=data.pointNumbers x m
  change TerminalPointRows .exception pnt at pr
  change pnt.finalSource=1 at he
  change 0<pnt.leading at ha
  have step:2≤pnt.leading ∨ 1≤pnt.middle:=by
   have c:0≤pnt.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using pr.uiX
   have odd:=pr.second_factor
   have split:=pr.first_factor
   have bit:=pr.first_source_simple
   clear * - ha c odd split he bit
   omega
  have native:i∈ujU D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw[urY] at native
  have cond:i∈urW D:=by
   obtain ⟨two,bad⟩:=(Finset.mem_filter.mp native).2
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,bad,?_⟩
   rcases step with high|high
   ·right
    have lead:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 2≤ord x (ext (planeMap (D.gj 2))) at high
     rw[atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at high
     exact_mod_cast high
    exact (odd65 D _).2.trans (uAt2 _ _ D.ucc lead).2
   ·left
    have mid:2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 1≤ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)) at high
     change ord x (ext (planeMap Ndom))=1 at me
     rw[me,atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at high
     omega
    exact (odd65 D _).1.trans (uAt2 _ _ input.bn mid).2
  have mem:x∈uAAf D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
  simp only[u4H,if_pos mem,le_refl]
 | one i atNode one => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i atNode zero => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i atNode three => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
/-- At a site with the third-order credit, the leading order is exactly one. -/
theorem uBN3 {strong:Bool} {j l:ℕ} {i b v k r e w g a z u n d:ℤ}
    (ft:EFrame strong j l i b v k r e w g a z u n d)
    (src:g=0 → (i=1 ∨ v=1) → e=0) :
    g=0 → e=1 → i+v=0:=by
 obtain ⟨ii,_,_,vn,iv,_⟩:=ft.st
 intro g0 he
 have o:=src g0
 clear * - o ii vn iv he
 omega

theorem contactSourceE874 (data:A.TerminalData B r) (x:L) {kind:TerminalSiteKind} {m:ℤ}
 (atx:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)) :
 let n:=data.pointNumbers x m
 let t:=2*n.terminalDenominator+n.finalSource
 (n.firstCoefficient<t → 0<n.secondNumerator → n.finalSource=0 → t<2*n.secondNumerator → n.initialSource=0) ∧
 (n.firstCoefficient<t → 0<n.secondNumerator → n.finalSource=1 → t<2*n.secondNumerator+kind.lowAllowance-1 → n.initialSource=1):=by
 intro n t
 have p (hl:n.firstCoefficient<t) (hg:0<n.secondNumerator):0<n.firstNumerator:=by
  have ss:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
  have dd:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
  have cd:n.secondNumerator=0∨n.secondDenominator=0:=pr.coprime_second
  have cc:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)≤n.firstNumerator+n.secondDenominator:=pr.cross_upper_first
  have fd:0≤n.firstDenominator:=pr.first_denominator_nonneg
  unfold t at hl
  clear * - hl hg ss dd cd cc fd;omega
 constructor
 ·intro hl hg e0 _
  exact uCcH data x m atx pr hg e0 (p hl hg)
 intro hl hg e1 _
 have node:kind.isNode=1:=by
  have cases0:kind.isNode=0∨kind.isNode=1:=by cases kind <;> decide
  exact cases0.resolve_left (fun no=>one_ne_zero (e1.symm.trans (pr.exteriorY1 no hg)))
 exact (pr.originY node).trans (if_pos (p hl hg))

private def e8MarkPaid (b k r w g a:ℤ):ℤ :=
 if b=1 ∧ k=6 ∧ r=7 ∧ w=13 ∧ g=8 ∧ a=4 then 1 else 0

private def e8PurePaid (i v k r e w g a:ℤ):ℤ :=
 if i=0 ∧ v=0 ∧ k=7 ∧ r=7 ∧ e=1 ∧ w=12 ∧ g=8 ∧ a=3 then 1 else 0

private def e8OuterPaid (k r e g a:ℤ):ℤ :=
 if k=7 ∧ r=6 ∧ e=0 ∧ g=8 ∧ a=1 then 1 else 0

private theorem e8SiteBudget {i b v k r e w g a z u n d:ℤ}
    (ft:EFrame false 3 2 i b v k r e w g a z u n d):
    let M:=e8MarkPaid b k r w g a
    let P:=e8PurePaid i v k r e w g a
    let O:=e8OuterPaid k r e g a
    0≤M ∧ 0≤P ∧ 0≤O ∧ 4*M+2*P≤a-a%2 ∧
      4*v-3*i+b+M+2*P+3*O≤2*k-w:=by
 intro M P O
 have outerBound (hk:k=7) (hr:r=6) (he:e=0) (hg:g=8) (ha:a=1):w≤11 ∧ v=0:=by
  have vn:=ft.st.vn
  rcases ft.cases with ⟨h0,_⟩|⟨_,_,hv,far|near|large⟩
  ·omega
  ·obtain ⟨small,_⟩:=far
   have hvn:v≠1:=by intro h;have:=hv h;omega
   have hi:=ft.st.iv
   have ii:=ft.st.ii
   omega
  ·obtain ⟨eq,_⟩:=near
   have hvn:v≠1:=by intro h;have:=hv h;omega
   have hi:=ft.st.iv
   have ii:=ft.st.ii
   omega
  ·obtain ⟨eq,_⟩:=large
   have hvn:v≠1:=by intro h;have:=hv h;omega
   have hi:=ft.st.iv
   have ii:=ft.st.ii
   omega
 have ii:=ft.st.ii
 have bi:=ft.st.bi
 have vn:=ft.st.vn
 have iv:=ft.st.iv
 have ss:=ft.st.so
 have an:=ft.an
 dsimp only [M,P,O,e8MarkPaid,e8PurePaid,e8OuterPaid]
 split <;> split <;> split
 all_goals first | omega | (rename_i h; have ho:=outerBound h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2; omega)

section
set_option maxHeartbeats 7500000
set_option maxRecDepth 10000
variable {i b v k r e w g a z u n D M cr mark pure out fer sy ch:ℤ}
open Int.Internal.Linear.Expr renaming var → qV
open Int.Internal.Linear.Expr renaming mulL → qM
open Int.Internal.Linear.Expr renaming add → qA
open Int.Internal.Linear.Expr renaming num → qN
open ugQ.Formula renaming le → qL
open ugQ.Formula renaming alt → qD
open ugQ.Formula renaming both → qB
open ugQ.Proof renaming step → qS
open ugQ.Proof renaming sum → qT
open Lean.RArray renaming branch → qR
open Lean.RArray renaming leaf → qF
private def rateTable0 : Lean.RArray ugQ.Formula := (_B 22 (_B 11 (_B 5 (_B 2 (_P 0 _uf18 _uf19) (_Y 2 _uf35 _uf20 _uf30)) (_B 8 (_Y 5 _uf33 _uf36 _uf37) (_Y 8 _uf59 _uf165 _uf21))) (_B 16 (_B 13 (_P 11 _uf22 _uf166) (_Y 13 _uf167 _uf23 _uf38)) (_B 19 (_Y 16 _uf39 _uf40 _uf133) (_Y 19 _uf41 _uf42 _uf168)))) (_B 33 (_B 27 (_B 24 (_P 22 _uf169 _uf170) (_Y 24 _uf171 _uf24 _uf25)) (_B 30 (_Y 27 _uf26 _uf172 _uf173) (_Y 30 _uf174 _uf43 _uf90))) (_B 39 (_B 36 (_Y 33 _uf76 _uf77 _uf175) (_Y 36 _uf276 _uf176 _uf177)) (_B 42 (_Y 39 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 44 _v12)) (_m (-24) _v1)) (_m 22 _v17)) _em45) (_m 208 _v26)) (_m (-29) _v5)) (_m (-11) _v7)) _em43) _em69) (_m 24 _v18)) (_m 8 _v19)) (_m 28 _v4)) (_m (-122) _v2)) (_m (-42) _v6)) (_n 0)) _uf91 _uf178) (_Y 42 _uf60 _uf179 _uf180)))))
private def rateTable1 : Lean.RArray ugQ.Formula := (_B 22 (_B 11 (_B 5 (_B 2 (_P 0 _uf18 _uf19) (_Y 2 _uf35 _uf20 _uf30)) (_B 8 (_Y 5 _uf33 _uf36 _uf37) (_Y 8 _uf21 _uf22 _uf44))) (_B 16 (_B 13 (_P 11 _uf78 _uf23) (_Y 13 _uf38 _uf39 _uf40)) (_B 19 (_Y 16 _uf41 _uf42 _uf181) (_Y 19 _uf182 _uf183 _uf79)))) (_B 33 (_B 27 (_B 24 (_P 22 _uf80 _uf81) (_Y 24 _uf184 _uf185 _uf82)) (_B 30 (_Y 27 _uf24 _uf25 _uf26) (_Y 30 _uf83 _uf84 _uf43))) (_B 38 (_B 35 (_P 33 _uf186 _uf45) (_Y 35 _uf187 _uf76 _uf188)) (_B 41 (_Y 38 _uf85 _uf189 _uf277) (_Y 41 _uf61 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 44 _v12)) (_m (-24) _v1)) (_m 22 _v17)) _em45) (_m 208 _v26)) (_m (-15) _v5)) (_m (-11) _v7)) _em43) _em69) (_m 24 _v18)) (_m 8 _v19)) (_m 28 _v4)) (_m (-122) _v2)) (_m (-42) _v6)) (_n 0)) _uf92)))))
private def rateTable2 : Lean.RArray ugQ.Formula := (_B 15 (_B 7 (_B 3 (_Y 0 _uf18 _uf19 _uf20) (_Q 3 _uf59 _uf21 _uf22 _uf44)) (_H 7 _uf190 _uf191 _uf23 _uf192 _uf193 _uf194 _uf195 _uf196)) (_W 15 _uf197 _uf198 _uf24 _uf25 _uf26 _uf106 _uf278 _uf107 _uf199 _uf279 _uf45 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 44 _v12)) (_m (-24) _v1)) (_m 22 _v17)) _em36) (_m 208 _v24)) (_m (-15) _v5)) (_m (-11) _v7)) _em43) _em69) (_m 24 _v18)) (_m 8 _v19)) (_m 28 _v4)) (_m (-122) _v2)) (_m (-42) _v6)) (_n 0)) _uf92 _uf280 _uf281 _uf401))
private def rateTable3 : Lean.RArray ugQ.Formula := (_B 33 (_B 16 (_W 0 _uf18 _uf19 _uf35 _uf20 _uf30 _uf33 _uf36 _uf37 _uf21 _uf22 _uf44 _uf200 _uf78 _uf23 _uf38 _uf39) (_B 24 (_H 16 _uf40 _uf133 _uf41 _uf42 _uf201 _uf79 _uf80 _uf81) (_B 28 (_Q 24 _uf202 _uf203 _uf204 _uf205) (_B 30 (_P 28 _uf206 _uf207) (_Y 30 _uf82 _uf24 _uf86))))) (_B 50 (_B 41 (_H 33 _uf25 _uf26 _uf208 _uf209 _uf93 _uf94 _uf43 _uf45) (_B 45 (_Q 41 _uf84 _uf210 _uf211 _uf77) (_B 47 (_P 45 _uf85 _uf282) (_Y 47 _uf212 _uf83 _uf213)))) (_B 58 (_H 50 _uf214 _uf215 _uf216 _uf217 _uf218 _uf219 _uf220 _uf221) (_B 62 (_Q 58 _uf222 _uf87 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 44 _v12)) (_m (-24) _v1)) (_m 22 _v17)) _em45) (_m 208 _v25)) (_m (-15) _v5)) (_m (-11) _v7)) _em43) _em69) (_m 24 _v18)) (_m 8 _v19)) (_m 28 _v4)) (_m (-122) _v2)) (_m (-42) _v6)) (_n 0)) _uf134) (_B 64 (_P 62 _uf60 _uf62) (_Y 64 _uf108 _uf95 _uf96))))))
private theorem e8Rate0
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8≤r → w≤r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0≤cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1≤cr)
 (markn:0≤mark)
 (puren:0≤pure)
 (outn:0≤out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1≤pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1≤out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i≤fer)
 (ferPar:fer%2=e)
 (ferHi:fer≤r)
 (syLo:0≤sy)
 (syHi:sy≤1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)≤ch)
 (contact2:M-(M-w)%2≤ch) :
 0≤(127)*i+(-24)*b+(-122)*v+(61)*k+(28)*r+(-29)*e+(-42)*w+(-11)*g+(1)*(a-a%2)+(11)*(4*D)+(13)*(g-g%16)+(14)*(if 0<g then e else 0)+(22)*cr+(24)*mark+(8)*pure := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(z)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(e+(-1)*u)/4
  let dq7:ℤ:=(fer)/2
  let dq8:ℤ:=((-1)*fer+r)/2
  let dq9:ℤ:=(dq8)/2
  let dq10:ℤ:=(M+(-1)*w)/2
  let dq11:ℤ:=(g)/8
  have f33L : (-1)*cr≤0 := by clear * - crn;omega
  have f34L : (-1)*mark≤0 := by clear * - markn;omega
  have f35L : (-1)*pure≤0 := by clear * - puren;omega
  have f39L : (2)*dq7+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f40L : (-2)*dq7+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have badL : (1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq5+(-29)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0 := by
   clear * - bad g0
   omega -splitDisjunctions
  have rBitsL : v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0 := by
   clear * - vn iv ii z3
   rcases eq_or_lt_of_le vn with h|h
   ·omega
   ·have eq:v=1:=by omega
    have zz:=z3 eq
    omega
  have dq7HiL : (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7RemL : (2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  exact _uP (_B 32 (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) (_L dq11)) rateTable0 (_Uc 0x311433d8cc832d6d467629d063923de9b044f6e462628a4d51433d8cc832d6ea3f48ff453418e48f7a6f7c8c4c58c5210e23e10da400c3d8cc832d6f44f408d2cb629c1139033a3d2cc832d6f44b404d2cb41bf447d10d0274a7c273061864196b6a33a596c53c90eb09d71f951031519499065ade87e811a59751f9e6e7b9c90e537d71f1316326a64196b723be876809a59751fc90e537d71f13143128521207a59907245a0465ada74e801a59679b9ee724394df5c7c4c60c40c83922cb5b583e47348fd0833cfe48729beb8f898b1888232e0325dc080861e08711f086d20098) ⟨⟨⟨⟨⟨(_w0 ii),(_w0 bn)⟩,⟨(_w18 bi),⟨(_w0 vn),(_w9 iv)⟩⟩⟩,⟨⟨(_w12 eu),⟨(_w19 er),(_w20 er)⟩⟩,⟨(_w0 rn),⟨(_w99 ki),(_w3 so)⟩⟩⟩⟩,⟨⟨⟨(_w0 an),(_w21 zd)⟩,⟨(_w4 zd),⟨(_w5 ord),(_w22 ord)⟩⟩⟩,⟨⟨(_w23 lo),⟨(_w24 lo),(_w76 u)⟩⟩,⟨(_w6 u),⟨(_w7 a),(_w61 g)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w100 g0),(_w25 g0)⟩,⟨(_w101 wi),⟨f33L,f34L⟩⟩⟩,⟨⟨f35L,⟨f39L,f40L⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨badL,⟨(_w49 ii bi bn vn iv),rBitsL⟩⟩,⟨(_w37 u),⟨dq7HiL,dq7RemL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have enon: 0≤e := en
  have f23 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f26 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f26L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f26 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f28L : (-1)*cr≤0 := by clear * - crn;omega
  have f29L : (-1)*mark≤0 := by clear * - markn;omega
  have f30L : (-1)*pure≤0 := by clear * - puren;omega
  have badL : (1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq5+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) rateTable1 (_Uc 0x747a5bea2e9c0ffa3daa4637d855e0d8688280150e2e9c0ffa3bd4869d7a047703a68e7c18a2ab0b830b286e3d1cd013a90d4b7d1bee074d1d37b3cdc082862309874faa75e2e9c916811a3b703fad4690385450c4a26afa8ba68edc0ffa358df61578361a1ca2400b51a0627e62e9c0ffa33e7a841a09ec51822a246d18f3d0682189c1a010d1a072266291a1062e9c91679fa71f03fe8bea699f0628aac2e0c30a1f345b3f4c2108622070fee2e9c91679fc0ff0059f0628aac2e0c20a213457411c11086202e0325dd18f06031878) ⟨⟨⟨⟨⟨(_w0 ii),(_w0 bn)⟩,⟨(_w18 bi),⟨(_w0 vn),(_w9 iv)⟩⟩⟩,⟨⟨(_w12 eu),⟨(_w19 er),(_w20 er)⟩⟩,⟨(_w3 so),⟨(_w0 an),(_w0 zn)⟩⟩⟩⟩,⟨⟨⟨(_w4 gd),(_w5 ord)⟩,⟨(_w22 ord),⟨(_w23 lo),(_w24 lo)⟩⟩⟩,⟨⟨(_w6 u),⟨(_w7 a),(_w102 u)⟩⟩,⟨(_w103 u),⟨(_w26 gd),(_w41 ge gd)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w25 zz),(_w42 f23)⟩,⟨(_w104 far),⟨(_w105 far),f26L⟩⟩⟩,⟨⟨f28L,⟨f29L,f30L⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨(_w0 enon),⟨badL,(_w50 ii bi bn vn iv)⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  let dq0:ℤ:=(g)/8
  let dq1:ℤ:=(a)/2
  let dq2:ℤ:=(n)/2
  let dq3:ℤ:=(g)/16
  let dq4:ℤ:=(fer)/2
  let dq5:ℤ:=(M+(-1)*w)/2
  let dq6:ℤ:=((-1)*e+r)/2
  let dq7:ℤ:=(z)/8
  have f16L : u≤0 := by clear * - near;omega
  have f20L : (-1)*cr≤0 := by clear * - crn;omega
  have f21L : (-1)*mark≤0 := by clear * - markn;omega
  have f22L : (-1)*pure≤0 := by clear * - puren;omega
  have f24L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f25L : (2)*dq4+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f27L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have badL : (1)+(44)*D+(-24)*b+(22)*cr+(2)*dq1+(208)*dq3+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have dq4HiL : (-1)+(-2)*dq4+fer≤0 := by
   clear * -
   unfold dq4
   omega
  have dq4RemL : (2)*dq4+(-1)*fer≤0 ∧ (-2)*dq4+fer≤0 ∨ (1)+(2)*dq4+(-1)*fer≤0 ∧ (-1)+(-2)*dq4+fer≤0 := by
   clear * -
   unfold dq4
   omega
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_B 24 (_H 16 ch cr mark pure out dq0 dq1 dq2) (_B 28 (_Q 24 dq3 dq4 dq5 dq6) (_L dq7)))) rateTable2 (_Uc 0x132a4b9d3ee179d2d7139d1e7439cfd057469f49fd26ee0fb84cf63477c50d585c12895a4bc926050430b82a6fb20eea479d3ee179d2d7139d1e7439cff493b84cf63d23de8bb83d1df143561704a450c13083ba91e74f64ae74b5c4e7479d0e73fd22f48746fcf63477ee0b4d2ec1b0ed85c12894324c9bec83b9d3d92b9d2d7139d1e7439cfea47477f483d1fcf63b82d34bd43ba8251283c) ⟨⟨⟨⟨(_w0 ii),⟨(_w0 bn),(_w0 vn)⟩⟩,⟨⟨(_w0 rn),(_w3 so)⟩,⟨(_w0 an),(_w0 zn)⟩⟩⟩,⟨⟨⟨(_w21 gd),(_w4 gd)⟩,⟨(_w5 ord),(_w7 a)⟩⟩,⟨⟨(_w6 n),(_w26 gd)⟩,⟨(_w106 ge gd),f16L⟩⟩⟩⟩,⟨⟨⟨⟨(_w107 near),(_w108 near)⟩,⟨f20L,f21L⟩⟩,⟨⟨f22L,f24L⟩,⟨f25L,f27L⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,badL⟩⟩,⟨⟨(_w50 ii bi bn vn iv),(_w27 a)⟩,⟨dq4HiL,dq4RemL⟩⟩⟩⟩⟩ (by decide +kernel)
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have f26 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f35 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f38 : (0 ≤ (-g) ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-a) ∨ (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ 0 ≤ (-1)+cr)))))))) := by clear * - cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42 : (0 ≤ (-b) ∨ (0 ≤ (-2)+b ∨ (0 ≤ 5+(-k) ∨ (0 ≤ (-7)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ 12+(-w) ∨ (0 ≤ (-14)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 3+(-a) ∨ (0 ≤ (-5)+a ∨ 0 ≤ (-1)+mark)))))))))))) := by clear * - ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43 : (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ 11+(-w) ∨ (0 ≤ (-13)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 2+(-a) ∨ (0 ≤ (-4)+a ∨ 0 ≤ (-1)+pure)))))))))))))))) := by clear * - pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := lt_of_lt_of_le (by decide : (0:ℤ)<4) ge
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(g)/16
  let dq5:ℤ:=(e+(-1)*u)/4
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f32L : v≤0 ∨ (-1)+a≤0 := by clear * - high ii iv vn;omega
  have f35L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f35 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f37L : (-1)*cr≤0 := by clear * - crn;omega
  have f38L : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   rcases f38 with side0|side1|side2|side3|side4|side5|side6|side7|side8
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side8; omega -splitDisjunctions)))))))))
  have f39L : (-1)*mark≤0 := by clear * - markn;omega
  have f40L : (-1)*pure≤0 := by clear * - puren;omega
  have f42L : b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0 := by
   rcases f42 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side12; omega -splitDisjunctions)))))))))))))
  have f43L : (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0 := by
   rcases f43 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12|side13|side14|side15|side16
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side12; omega -splitDisjunctions))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side13; omega -splitDisjunctions)))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side14; omega -splitDisjunctions))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side15; omega -splitDisjunctions)))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side16; omega -splitDisjunctions)))))))))))))))))
  have f47L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f48L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have badL : (1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq4+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) rateTable3 (_Ud 39 (_Uc 0x2a4f411c13086) (_Ud 48 (_Ud 40 (_Uc 0x29f518fb86dd3bb55853cdc08206) (_Ud 41 (_Uc 0x1e968c7ab1f6aa267011b0a170e326a899a1563e1b7feac79ec6d75daaaeb91861e1630e0386e3441ea56ffd58f3d8d8133e0c8c30f15069451e6e8c7ceb6a5bb7feb09b5ce84fa08e863b3ce0c16310039a900406e3657d963a95bff563cf63604cf83230c3c541a594400e62400e9f471f6ffd58f3d8e247604cf83541d11e431f0694537feb09812c09a18eb8b924e170e3168400e5a4037f6b43a026178631003949005c0244cd18f563d43b750d853cdc082063e3d1331c7dbff563cf634fddae3d28e7573cfee1f3e0ee27927e49b0f1506a055c464bb86410c68109f471f6ffd58f3d8d3f7891dae33e0d50744790c7c1a5947a5a18e38fb7feb099ec69fba00604dc3ed71924f52987868c5a1986202648c7ab1f121b0a79b81038c641f1ec918f563d8af50ed853cdc082062c0bc) (_Ud 52 (_Uc 0xf8f3d2d4d3463e49f926d0c71c7d527b88d013462cfc353fc3c386) (_Ud 45 (_Ud 42 (_Uc 0x4d5f16efe24b1f0d527025813249d817047850c9abe28898f86a93a69ec09a9fe46187848c3a047c47c3549d34f50ed4ff9d5cf3f3e7c8c30f0b18bc) (_Ud 44 (_Uc 0xf8f4ebdbbf5c6d8af02608306c719f1444d1079d4f4af549d71b62bcf9b026d553fcd9b0479287c366943a1e968c7c116c57daaae583630c48410eb8db15e04c106dfdd4ae0d8e31200484808c48231e120231207a5a2e6c578136a83628c484ebe150231207a584808c48494eb8db15e04daa0d8a3120dfd92ee120431207c7a75fa55ae36c578120d8c3120114d36efe24b441ea5651d71b026083605e7573cfc11e1a326aa69a226883d4aca38136ac9466cd9a3c2861d090431dbd7549d71b679d8af025bfba95c1b246240f4ba90ed55c6daef0b0518903e3c240462434a70b0118903d9c24046240f4b9d6ed55c6daef0b0518801cd480658c2c046200731200f8f5c5d71b0260836bbc2c18620072d2016875c6d8af026d506c518801ca480) (_Uc 0x3d2d4d3657e497485d3f73804b5d76ac9477199a3c3063d2df1657e497485d5274fdce012c09dc5f715924e1e1a31a808f4b463ee3bb555cb06c6188c3d2df11f0d967549d3f73804b026493c4961e1631180484608c46231e1182311808f4b92bc09b541b146230f4b7c47c3893d5274fdce3026a7f91861e143118dfd92ee1184311971b85e08c461e96a698f8723ba7ee7009b564a3366cd1e14311923985c08c46157e118231187a5a9a63e1ba469fba00604b5d76ac9477199a3c2c63d2df11f0dd23549d3f7400c09604ee2fb8ac9270f0c18d42301231e9d7c956a1dab960d8c3178090c7549e4ab6b9dbfb3cdd09f679ea57541c1b2c62e0f8f7c53af1f0d5275a9d3f73e6c099d5d023249e24b0f0d18ac))) (_Uc 0xf254d31c7e247b555cb628d11e42361b1ca))))) (_Ud 40 (_Uc 0x1c899a9a68c7c93f24da75e38fdc36e9dbd3e8119f0628f2c2e0d34a) (_Uc 0xf25f1441ea574fe08f40dce4f420d4ff628d11e705c374868b3863e2cafceb752c11e81b9f06cf3918608f201b0d14510039a90040f4b7c595f658ea574fe08f40dcf83679f4c3927e49b0479d170d1c510039890040f4b7c595f5c5ea574fd3f7823d0373e0d9e7b89e49f926c11e40361a3ca808c20046f254d31c7e09335fd083628e22e3c9c3e1b1ca3150c7657d717a95d3f823dea335fea5b3d8e08353fee3f0479487c34714720e05879238fc966727ab96c51e97e81bd71f9f2a1b20a3e0801cb4801c823a9a6cafad0f52ba7f0499afe7c1a10688f270f868b280218ecafad0e7cfd4b047c966f519aff2519f077219ec66cd9a3c3c6390801ca4801c823a18e38fc48f047dc8e7e19f077219ec6a83dc7e08f0d18e01d3ea9a638fc48fa5db2b7a5bba767c1aa1668f3c1b0c1651b9e4a9a638fc48fa59ab0e841b1471171e4e1f0d9051b011f16efe24b441ea5549c097a7d0233e7c9270479b0d878c29357c5113441ea5549cf83679c8c30f208f8789287408f8b77ecafceb69d7d4aa93812f4fa046493c4961e1a32226100230e8400e6a401e96f8b2becb19ca955273e0d9e7230c3c823e1e28a20073120023e2cafae2f52ba7ea93812f4fa0467cf924e08f361b0f18510039690011f1657d6873e7ea5549cf83679c8c30f208f878a28801ca4807a7cf8f4ebd023078418780241e0461e118f078118782d0722669d78f86dffab1e7b1bd3e8119f06461878a834b28a4)))) ⟨⟨⟨⟨⟨⟨(_w0 ii),(_w0 bn)⟩,⟨(_w18 bi),(_w0 vn)⟩⟩,⟨⟨(_w9 iv),(_w12 eu)⟩,⟨(_w19 er),(_w20 er)⟩⟩⟩,⟨⟨⟨(_w3 so),(_w0 an)⟩,⟨(_w0 zn),(_w21 gd)⟩⟩,⟨⟨(_w4 gd),(_w5 ord)⟩,⟨(_w22 ord),(_w23 lo)⟩⟩⟩⟩,⟨⟨⟨⟨(_w24 lo),(_w76 u)⟩,⟨(_w6 u),(_w7 a)⟩⟩,⟨⟨(_w26 gd),(_w41 ge gd)⟩,⟨(_w25 zz),(_w42 f26)⟩⟩⟩,⟨⟨⟨(_w109 high),(_w110 high)⟩,⟨(_w111 high),(_w112 high)⟩⟩,⟨⟨(_w113 high ii iv vn),f32L⟩,⟨f35L,⟨f37L,f38L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f39L,f40L⟩,⟨f42L,f43L⟩⟩,⟨⟨f47L,f48L⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨⟨_Tu,(_w43 gecase)⟩,⟨badL,(_w77 ii bi bn vn iv)⟩⟩,⟨⟨(_w37 u),(_w10 a)⟩,⟨dq6LoL,⟨dq6HiL,dq6RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def shared0Table0 : Lean.RArray ugQ.Formula := (_B 35 (_B 17 (_B 8 (_H 0 _uf18 _uf19 _uf35 _uf20 _uf30 _uf61 _uf33 _uf36) (_B 12 (_Q 8 _uf37 _uf59 _uf165 _uf21) (_B 14 (_P 12 _uf22 _uf166) (_Y 14 _uf167 _uf23 _uf38)))) (_B 26 (_B 21 (_Q 17 _uf39 _uf40 _uf41 _uf109) (_B 23 (_P 21 _uf42 _uf168) (_Y 23 _uf169 _uf170 _uf171))) (_B 30 (_Q 26 _uf46 _uf24 _uf25 _uf26) (_B 32 (_P 30 _uf63 _uf64) (_Y 32 _uf172 _uf173 _uf65))))) (_B 52 (_B 43 (_H 35 _uf66 (_ul (_a (_a _em77 _v13) _em2) (_n 0)) (_ul (_a (_a (_a (_n (-1)) _em87) _em7) _v4) (_n 0)) (_ul (_a _em58 (_m 2 _v30)) (_n 0)) (_ul (_a (_a (_n (-1)) _v29) (_m (-2) _v30)) (_n 0)) _uf283 _uf284 _uf174) (_B 47 (_Q 43 _uf43 _uf90 _uf277 _uf285) (_B 49 (_P 47 (_ud (_ul _v30 (_n 0)) (_ul (_a (_n 1) (_m (-1) _v30)) (_n 0))) (_ud (_ul (_a (_a (_a (_a (_n 1) _v31) (_m 3 _v0)) _em44) (_m (-2) _v2)) (_n 0)) (_ul (_a (_a (_a (_m (-1) _v31) (_m (-3) _v0)) (_m (-2) _v3)) (_m 2 _v2)) (_n 0)))) (_Y 49 _uf286 _uf76 _uf77)))) (_B 61 (_B 56 (_Q 52 _uf223 _uf175 _uf402 _uf276) (_B 58 (_P 56 _uf176 _uf177) (_Y 58 _uf287 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 52 _v12)) (_m (-22) _v1)) _em25) _v17) (_m 16 _v24)) (_m 208 _v26)) (_m (-21) _v5)) (_m (-13) _v7)) _em43) (_m 63 _v3)) _em70) (_m 13 _v19)) (_m 32 _v4)) (_m (-142) _v2)) (_m (-45) _v6)) (_n 0)) _uf91))) (_B 65 (_Q 61 _uf178 _uf60 _uf62 _uf288) (_B 67 (_P 65 _uf179 _uf180) (_Y 67 (_ud (_ub (_ul (_a (_a _em77 _v13) _em2) (_n 0)) (_ul (_a (_a _em87 _em7) _v4) (_n 0))) (_ub (_ul (_a (_a (_a (_n 1) _em77) _v13) _em2) (_n 0)) (_ul (_a (_a (_a (_n (-1)) _em87) _em7) _v4) (_n 0)))) (_ud (_ub (_ul (_a _em58 (_m 2 _v30)) (_n 0)) (_ul (_a _v29 (_m (-2) _v30)) (_n 0))) (_ub (_ul (_a (_a (_n 1) _em58) (_m 2 _v30)) (_n 0)) (_ul (_a (_a (_n (-1)) _v29) (_m (-2) _v30)) (_n 0)))) _uf403))))))
private def shared0Table1 : Lean.RArray ugQ.Formula := (_B 37 (_B 18 (_B 9 (_B 4 (_Q 0 _uf18 _uf19 _uf35 _uf20) (_B 6 (_P 4 _uf30 _uf33) (_Y 6 _uf36 _uf37 _uf21))) (_B 13 (_Q 9 _uf22 _uf44 _uf78 _uf23) (_B 15 (_P 13 _uf38 _uf39) (_Y 15 _uf40 _uf41 _uf42)))) (_B 27 (_B 22 (_Q 18 _uf181 _uf182 _uf183 _uf79) (_B 24 (_P 22 _uf80 _uf81) (_Y 24 _uf184 _uf185 _uf82))) (_B 32 (_B 29 (_P 27 _uf46 _uf24) (_Y 29 _uf25 _uf26 _uf63)) (_B 34 (_P 32 _uf64 _uf106) (_Y 34 _uf93 _uf94 _uf65))))) (_B 56 (_B 46 (_B 41 (_Q 37 _uf66 _uf110 _uf111 _uf112) (_B 43 (_P 41 _uf113 _uf224) (_Y 43 _uf114 _uf225 _uf83))) (_B 51 (_B 48 (_P 46 _uf84 _uf43) (_Y 48 _uf186 _uf45 _uf115)) (_B 53 (_P 51 _uf187 _uf76) (_Y 53 _uf289 _uf290 _uf188)))) (_B 65 (_B 60 (_Q 56 _uf85 _uf189 _uf135 _uf87) (_B 62 (_P 60 _uf61 _uf86) (_Y 62 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 52 _v12)) (_m (-22) _v1)) _em25) _v17) (_m 16 _v24)) (_m 208 _v26)) _em27) (_m (-13) _v7)) _em43) (_m 63 _v3)) _em70) (_m 13 _v19)) (_m 32 _v4)) (_m (-142) _v2)) (_m (-45) _v6)) (_n 0)) _uf92 _uf91))) (_B 70 (_B 67 (_P 65 _uf116 _uf60) (_Y 67 _uf109 _uf62 _uf108)) (_B 72 (_P 70 _uf95 _uf96) (_Y 72 _uf226 _uf117 _uf227))))))
private def shared0Table2 : Lean.RArray ugQ.Formula := (_B 16 (_W 0 _uf18 _uf19 _uf20 _uf30 _uf59 _uf21 _uf22 _uf44 _uf190 _uf191 _uf23 _uf192 _uf193 _uf194 _uf195 _uf196) (_B 24 (_H 16 _uf197 _uf198 _uf46 _uf24 _uf25 _uf26 _uf106 _uf404) (_B 28 (_Q 24 _uf107 _uf291 _uf292 _uf199) (_B 30 (_P 28 _uf45 _uf90) (_Y 30 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 52 _v12)) (_m (-22) _v1)) _em25) _v17) (_m 16 _v22)) (_m 208 _v24)) _em27) (_m (-13) _v7)) _em43) (_m 63 _v3)) _em70) (_m 13 _v19)) (_m 32 _v4)) (_m (-142) _v2)) (_m (-45) _v6)) (_n 0)) _uf134 (_ul (_a _em90 _em7) (_n 0)))))))
private def shared0Table3 : Lean.RArray ugQ.Formula := (_B 51 (_B 25 (_B 12 (_B 6 (_B 3 (_Y 0 _uf18 _uf19 _uf35) (_Y 3 _uf20 _uf30 _uf61)) (_B 9 (_Y 6 _uf33 _uf36 _uf37) (_Y 9 _uf21 _uf22 _uf44))) (_B 18 (_B 15 (_Y 12 _uf200 _uf78 _uf23) (_Y 15 _uf38 _uf39 _uf40)) (_B 21 (_Y 18 _uf133 _uf41 _uf42) (_Q 21 _uf201 _uf79 _uf80 _uf81)))) (_B 38 (_B 31 (_B 28 (_Y 25 _uf202 _uf203 _uf204) (_Y 28 _uf205 _uf206 _uf207)) (_B 34 (_Y 31 _uf82 _uf46 _uf24) (_Q 34 _uf86 _uf25 _uf26 _uf208))) (_B 44 (_B 41 (_Y 38 _uf209 _uf63 _uf64) (_Y 41 _uf93 _uf94 _uf107)) (_B 47 (_Y 44 _uf65 _uf66 _uf110) (_Q 47 _uf293 _uf111 _uf112 _uf117))))) (_B 76 (_B 63 (_B 57 (_B 54 (_Y 51 _uf113 _uf224 _uf114) (_Y 54 _uf225 _uf405 _uf43)) (_B 60 (_Y 57 _uf45 _uf84 _uf210) (_Y 60 _uf406 _uf407 _uf211))) (_B 69 (_B 66 (_Y 63 _uf77 _uf85 _uf408) (_Y 66 (_ud (_ul (_a (_n (-3)) _v28) (_n 0)) (_ul (_a (_n 4) _em78) (_n 0))) _uf294 _uf212)) (_B 72 (_Y 69 _uf83 _uf295 _uf135) (_Q 72 _uf213 _uf214 _uf215 _uf216)))) (_B 89 (_B 82 (_B 79 (_Y 76 _uf115 _uf217 _uf218) (_Y 79 _uf219 _uf220 (_ud (_ul (_a (_n (-8)) _v28) (_n 0)) (_ul (_a (_n 9) _em78) (_n 0))))) (_B 85 (_Y 82 _uf409 (_ud (_ul (_a (_n (-15)) _v16) (_n 0)) (_ul (_a (_n 16) _em12) (_n 0))) _uf296) (_Q 85 _uf221 _uf222 _uf410 _uf411))) (_B 95 (_B 92 (_Y 89 _uf87 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 52 _v12)) (_m (-22) _v1)) _em25) _v17) (_m 16 _v24)) (_m 208 _v25)) _em27) (_m (-13) _v7)) _em43) (_m 63 _v3)) _em70) (_m 13 _v19)) (_m 32 _v4)) (_m (-142) _v2)) (_m (-45) _v6)) (_n 0)) _uf134) (_Y 92 _uf297 _uf116 _uf60)) (_B 98 (_Y 95 _uf62 _uf412 _uf108) (_Q 98 _uf95 _uf96 _uf226 _uf227))))))
private theorem e8SharedRate0
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8≤r → w≤r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0≤cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1≤cr)
 (markn:0≤mark)
 (puren:0≤pure)
 (outn:0≤out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1≤pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1≤out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i≤fer)
 (ferPar:fer%2=e)
 (ferHi:fer≤r)
 (syLo:0≤sy)
 (syHi:sy≤1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)≤ch)
 (contact2:M-(M-w)%2≤ch) :
 0≤(127)*i+(-22)*b+(-142)*v+(63)*k+(32)*r+(-21)*e+(-45)*w+(-13)*g+(8)*(a-a%2)+(13)*(4*D)+(13)*(g-g%16)+(23)*(if 0<g then e else 0)+(1)*cr+(7)*mark+(13)*pure+(2)*ch := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(z)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(e+(-1)*u)/4
  let dq7:ℤ:=(fer)/2
  let dq8:ℤ:=((-1)*fer+r)/2
  let dq9:ℤ:=(dq8)/2
  let dq10:ℤ:=(M+(-1)*w)/2
  let dq11:ℤ:=(g)/8
  have f33L : (-1)*cr≤0 := by clear * - crn;omega
  have f34L : (-1)*mark≤0 := by clear * - markn;omega
  have f35L : (-1)*pure≤0 := by clear * - puren;omega
  have f37L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f38L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f39L : (2)*dq7+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f40L : (-2)*dq7+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f42L : (-1)*sy≤0 := by clear * - syLo;omega
  have f43L : (-1)+sy≤0 := by clear * - syHi;omega
  have f44L : (2)*dq8+fer+(-1)*r≤0 := by clear * - ;omega
  have f45L : (-1)+(-2)*dq8+(-1)*fer+r≤0 := by clear * - ;omega
  have f46L : (-1)*dq8+(2)*dq9≤0 := by clear * - ;omega
  have f47L : (-1)+dq8+(-2)*dq9≤0 := by clear * - ;omega
  have f49L : (-1)*ch+(2)*dq10+w≤0 := by clear * - contact2;omega
  have badL : (1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq5+(-21)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0 := by
   clear * - bad g0
   omega -splitDisjunctions
  have rBitsL : v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0 := by
   clear * - vn iv ii z3
   rcases eq_or_lt_of_le vn with h|h
   ·omega
   ·have eq:v=1:=by omega
    have zz:=z3 eq
    omega
  have dq7LoL : (2)*dq7+(-1)*fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7HiL : (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7RemL : (2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq8RemL : (2)*dq8+fer+(-1)*r≤0 ∧ (-2)*dq8+(-1)*fer+r≤0 ∨ (1)+(2)*dq8+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq8+(-1)*fer+r≤0 := by
   clear * -
   unfold dq8
   omega
  exact _uP (_B 32 (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) (_L dq11)) shared0Table0 (_Uc 0xbeb2de94fa746c598ba641fceceb919326933c4b6f4d823b97231c9a545acb7a53e9d1b166541907fa7bae3e4c9b157a79a4cf12dbd37fe46393c63d07592c0754a7d3a3174d94ba97d11f92edea7d3bf4eb9dad313414d43f413d1e3264c11da4358294fa7462e9907f731a28e79da09e8f1c4a608ecb1880d372c14a7d3a3174d94b92ef4e7d38ee5f451cf3b413d1e354ad5575fcd21b894c11da43101a6e1882aba746541907f731b5e6827c4a6c55a4d6967d4b6e01a5461d9c30aae9d19506ca5c97772fced6989b5e6827aaaebf9a437129b156935a59f52db806951876a0c621b05e1e7e81da746541ba9641fdcb772ba99ed779c62ad1e365ac993751c843be3e3e93938e5128d0749d1b166541907f3b1b1568f1b2d64c9ba8e421df1f1f49c9c726145a0eb2585829d18ba6ca5d4be88fc9773b5a626829cece827a3c64c9ba8ea91e71f9f2035ca61e8231e916a746541b29752fa23f25ddc9f3b5a626829c4aeb8fb2d64c9b156ea3aa4798dcf9218c83cfd03b4e8ca83752c83fb96e257b95d4cf6bbce2e3ecb59326c55ba8ea91e6373e48634082746541e9b641fbd4e79dc96ec55d4c7725c4a6ea3aa4798dcf950c9c51a9a6ba42048431503aa746c598ba641fcec73b3a09e8f19326ea3aa479c7e7c60d72987a08c7a044e8d8b32a0c83f9d8ee4f895d71f65ac99362add47548f31b9f1c319000f474e8d04f174c83f9d8e4b75c8ee4b894dd47548f38fcf8d18d42d07592c0f37d33d8b3d32d71f0a0518c03e0e4d31d03b054218ac) ⟨⟨⟨⟨⟨⟨(_w0 ii),(_w0 bn)⟩,⟨(_w18 bi),(_w0 vn)⟩⟩,⟨⟨(_w9 iv),(_w0 en)⟩,⟨(_w12 eu),(_w19 er)⟩⟩⟩,⟨⟨⟨(_w20 er),(_w0 rn)⟩,⟨(_w99 ki),(_w3 so)⟩⟩,⟨⟨(_w0 an),(_w21 zd)⟩,⟨(_w4 zd),⟨(_w5 ord),(_w22 ord)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w23 lo),(_w24 lo)⟩,⟨(_w6 u),(_w27 a)⟩⟩,⟨⟨(_w7 a),(_w61 g)⟩,⟨(_w100 g0),⟨(_w25 g0),(_w101 wi)⟩⟩⟩⟩,⟨⟨⟨(_w28 mr),f33L⟩,⟨f34L,f35L⟩⟩,⟨⟨f37L,f38L⟩,⟨f39L,⟨f40L,f42L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f43L,f44L⟩,⟨f45L,f46L⟩⟩,⟨⟨f47L,(_w34 M w)⟩,⟨f49L,_Tu⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨badL,(_w49 ii bi bn vn iv)⟩⟩⟩⟩,⟨⟨⟨rBitsL,(_w37 u)⟩,⟨(_w10 a),dq7LoL⟩⟩,⟨⟨dq7HiL,dq7RemL⟩,⟨dq8RemL,⟨(_w10 dq8),(_w197 M w)⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have cPaid : cr≥(if 0<g ∧ e=1 ∧ 0<a ∧ i=0 ∧ v=0 then 1 else 0) := by
   split
   ·rename_i h;exact cre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
   ·exact crn
  have enon: 0≤e := en
  have f23 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f26 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f39 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f26L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f26 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f28L : (-1)*cr≤0 := by clear * - crn;omega
  have f29L : (-1)*mark≤0 := by clear * - markn;omega
  have f30L : (-1)*pure≤0 := by clear * - puren;omega
  have f32L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f33L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f34L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f35L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f36L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f37L : (-1)*sy≤0 := by clear * - syLo;omega
  have f38L : (-1)+sy≤0 := by clear * - syHi;omega
  have f39L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f39 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f40L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f41L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f42L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f44L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have f45L : (-1)*ch+(2)*dq9+w≤0 := by clear * - contact2;omega
  have cPaidL : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   clear * - cPaid
   split at cPaid <;> omega
  have badL : (1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq5+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq7RemL : (2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0 := by
   clear * -
   unfold dq7
   omega
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) shared0Table1 (_Ud 43 (_Ud 47 (_Uc 0x61d) (_Ud 54 (_Uc 0x606e77779eea67899d0230a061b627e750a4753deaf80edc07400d2a7a99e267755d3a3413cf9047c80c7a5dba28fb2e6c5bba9f3b9aa4701db80e712a75c5ea67899dd57288cfc3481d00f62ec3e54602d468063468043468390f3744cd3f3a8581b48ea7c97e9a3bd5f01db80e953bd568119f3e9d196e67c8a3eb0b83132adda8597362ddd4f9dbf3d80edc0738953ae2ef559f0683bc12eea996e68078a3eabcac6a99405a8d00c68d00868d0720abe899a7e6953d42a8db2e6b8bb036c5bba9ef55a04651196e725fc4be7c8a3eb0b831228d4380c80574b4) (_Ud 51 (_Ud 58 (_Uc 0xea9f9a54f50a4756deaf404d3a3413cf83826e273b9bc9231c33a3d2edd4a9c51f4841194467e1cee6a91a40ec5dc137139dcde09190180b51a018d1a010d1a0e409d6dd147d46f757d23ab6e09d7ac5da0265119f86903c137735c98f135b81ec924d234c5c6c91c05a8d1d4a7e69538a3e91c134ebe4bf4d1deaf62eef274704db76ee07923654328140c69c834021a341a012dd147d46f757d254d73bdc0768b7bd567cfb817733c3ce9039446807b1761f2631b9d48a46841a54f50c13e918bf534d46b3e7cf83826dbb7703e91b585c187945c0eba6232eea0823231eead92ee13063130f5987808c4c7529f9d431379f3e924c39dedbb7702f50745bee67879ca233e451f585c188144c231e130231313bda31e8419fbe23083130007f74a9ea162de4c39def5034ded8a34ebdbb75c5e26b702d00f249228f902904300e0) (_Uc 0x3aa7e69d7d42a37a4208d3a3413cf837abe0a340ad16f702d00f047c80ce8f4bb7451f51bd210465119f873b9aa46903c146815a2dee05a01ec5d87c90c05a8d00c68d00868d07204ea7a5dba28fa8deeafa4208ca23704e0a340ad16f702ebd3f0d207403d8bb0f92180b51a3a94fcc51f51bd238269d7c97e9a3bd5f051a0568b7b816c5dde4e8d00f0f950ca45031a720d00868d0683ab753af147d46f606d023288dd5f49535a40f051a0568b7b816807b1761f2431b9d48a46841d42a37c13e918bf534e0a351acf9fb9cd16f702cf9147d617062051707002ba5a0eba62001fdea151bd24987051a8d67cfdce68b7b8167c8a3eb0b830d28c0)) (_Uc 0xea9f9a75e953d42a8da47abf3d420d04f3e0cb73403c11f1c3004fcd2a7a8523d77265a75e8119f867c1cedf9ec136ddbb81ec8d901825ba953d42a8da4704d3af9dbf3d3e0d077825dd532dcd00f147d57958d5028d0204468063468043468391d5fb9dc12086ea53f34a9ea1827d23d76a35a0467cf94467c1c136ddbb81f48dac2e0c3ca2e0d4)))) (_Uc 0x756e8a3e92773548d8bb1bedd379cee2770fa80f868b2805bb50babe91ebb408cf9f3f0cf974de73b347d6834c28275756ea75e28fb036811babe9100fa9ad20762edd379cec3e386370f4bb7451f757d21046807b826c5da3167e19f06e9bce761f70360d38a340cc0574b41c8998a468418a3f04fa462fd4d362ecf8389dc3e74186145c0e1fdc51f48f5b9fa6c5d9f0713b87ce830928c43800b51a0754fcea148f57e7a841a09e7c1c4ee08f8a1818d390680434681874bc)) ⟨⟨⟨⟨⟨⟨(_w0 ii),(_w0 bn)⟩,⟨(_w18 bi),(_w0 vn)⟩⟩,⟨⟨(_w9 iv),(_w12 eu)⟩,⟨(_w19 er),⟨(_w20 er),(_w3 so)⟩⟩⟩⟩,⟨⟨⟨(_w0 an),(_w0 zn)⟩,⟨(_w4 gd),(_w5 ord)⟩⟩,⟨⟨(_w22 ord),(_w23 lo)⟩,⟨(_w24 lo),⟨(_w6 u),(_w7 a)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w102 u),(_w103 u)⟩,⟨(_w26 gd),(_w41 ge gd)⟩⟩,⟨⟨(_w25 zz),(_w42 f23)⟩,⟨(_w104 far),⟨(_w105 far),f26L⟩⟩⟩⟩,⟨⟨⟨(_w28 mr),f28L⟩,⟨f29L,⟨f30L,f32L⟩⟩⟩,⟨⟨f33L,f34L⟩,⟨f35L,⟨f36L,f37L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f38L,f39L⟩,⟨f40L,f41L⟩⟩,⟨⟨f42L,(_w34 M w)⟩,⟨f44L,⟨f45L,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,(_w43 gecase)⟩⟩,⟨⟨(_w0 enon),cPaidL⟩,⟨badL,⟨(_w50 ii bi bn vn iv),(_w49 ii bi bn vn iv)⟩⟩⟩⟩,⟨⟨⟨syBitsL,(_w37 u)⟩,⟨(_w27 a),⟨(_w10 a),dq6LoL⟩⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,⟨(_w27 dq7),(_w10 dq7)⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  let dq0:ℤ:=(g)/8
  let dq1:ℤ:=(a)/2
  let dq2:ℤ:=(n)/2
  let dq3:ℤ:=(g)/16
  let dq4:ℤ:=(fer)/2
  let dq5:ℤ:=(M+(-1)*w)/2
  let dq6:ℤ:=((-1)*e+r)/2
  let dq7:ℤ:=(z)/8
  have f16L : u≤0 := by clear * - near;omega
  have f20L : (-1)*cr≤0 := by clear * - crn;omega
  have f21L : (-1)*mark≤0 := by clear * - markn;omega
  have f22L : (-1)*pure≤0 := by clear * - puren;omega
  have f24L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f26L : (-2)*dq4+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f27L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have f29L : (-1)*ch+(2)*dq5+w≤0 := by clear * - contact2;omega
  have badL : (1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq1+(208)*dq3+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have dq4LoL : (2)*dq4+(-1)*fer≤0 := by
   clear * -
   unfold dq4
   omega
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_B 24 (_H 16 ch cr mark pure out dq0 dq1 dq2) (_B 28 (_Q 24 dq3 dq4 dq5 dq6) (_L dq7)))) shared0Table2 (_Uc 0xf1dadef147c517143c50713fdd0e94fd4df3c5a0fea39daced7bdd07149c4f6e0b9220506f0b7bcf1f267c527147c517143c50713fcf0f3c1b7ee94fd4deae9b5ef13db82e8882c2e0a4ca98ab1adef3c7c99f149c51f145c50f141c4ff3c3cf0694fd4deae9a27ed7bc4f6e0bc220903e1050a1007014f1dadef147c517143c50713fdd0e94fea1f741c526a39dcff3c5b5ef13db82f4883e1b0ca65785bde78f933e2938a3e78b8a1e28389fe7879e0dbf74a7e28b574ee7b6bde27b705c1103a0a50a98ab1adef3c7c99f149c51f3c5c517143c50713fcf0f3c1a53eae9a27f73db5ef13db82f088220f841528401c074d42d56302c2186c) ⟨⟨⟨⟨⟨(_w0 ii),(_w0 bn)⟩,⟨(_w0 vn),(_w9 iv)⟩⟩,⟨⟨(_w0 rn),(_w3 so)⟩,⟨(_w0 an),(_w0 zn)⟩⟩⟩,⟨⟨⟨(_w21 gd),(_w4 gd)⟩,⟨(_w5 ord),(_w7 a)⟩⟩,⟨⟨(_w6 n),(_w26 gd)⟩,⟨(_w106 ge gd),f16L⟩⟩⟩⟩,⟨⟨⟨⟨(_w107 near),(_w108 near)⟩,⟨(_w28 mr),f20L⟩⟩,⟨⟨f21L,f22L⟩,⟨f24L,f26L⟩⟩⟩,⟨⟨⟨f27L,(_w34 M w)⟩,⟨f29L,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨badL,⟨(_w77 ii bi bn vn iv),dq4LoL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have f26 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f35 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f38 : (0 ≤ (-g) ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-a) ∨ (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ 0 ≤ (-1)+cr)))))))) := by clear * - cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42 : (0 ≤ (-b) ∨ (0 ≤ (-2)+b ∨ (0 ≤ 5+(-k) ∨ (0 ≤ (-7)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ 12+(-w) ∨ (0 ≤ (-14)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 3+(-a) ∨ (0 ≤ (-5)+a ∨ 0 ≤ (-1)+mark)))))))))))) := by clear * - ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43 : (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ 11+(-w) ∨ (0 ≤ (-13)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 2+(-a) ∨ (0 ≤ (-4)+a ∨ 0 ≤ (-1)+pure)))))))))))))))) := by clear * - pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f52 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f53 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-e) ∨ (0 ≤ 1+(-2)*g+(-i)+r ∨ 0 ≤ (-1)+sy))))) := by clear * - sy1;first | omega | (by_contra! tmp;have a0:=sy1 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(g)/16
  let dq5:ℤ:=(e+(-1)*u)/4
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f32L : v≤0 ∨ (-1)+a≤0 := by clear * - high ii iv vn;omega
  have f35L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f35 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f37L : (-1)*cr≤0 := by clear * - crn;omega
  have f38L : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   rcases f38 with side0|side1|side2|side3|side4|side5|side6|side7|side8
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side8; omega -splitDisjunctions)))))))))
  have f39L : (-1)*mark≤0 := by clear * - markn;omega
  have f40L : (-1)*pure≤0 := by clear * - puren;omega
  have f42L : b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0 := by
   rcases f42 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side12; omega -splitDisjunctions)))))))))))))
  have f43L : (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0 := by
   rcases f43 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12|side13|side14|side15|side16
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side12; omega -splitDisjunctions))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side13; omega -splitDisjunctions)))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side14; omega -splitDisjunctions))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side15; omega -splitDisjunctions)))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side16; omega -splitDisjunctions)))))))))))))))))
  have f45L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f46L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f47L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f48L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f49L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have f50L : (-1)*sy≤0 := by clear * - syLo;omega
  have f51L : (-1)+sy≤0 := by clear * - syHi;omega
  have f52L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f52 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f53L : (-1)*fer+r≤0 ∨ g≤0 ∨ (2)+(-1)*e≤0 ∨ e≤0 ∨ (-1)+(2)*g+i+(-1)*r≤0 ∨ (1)+(-1)*sy≤0 := by
   rcases f53 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f54L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f55L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f56L : (-1)*dq7+(2)*dq8≤0 := by clear * - ;omega
  have f57L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f59L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have f60L : (-1)*ch+(2)*dq9+w≤0 := by clear * - contact2;omega
  have badL : (1)+(52)*D+(-22)*b+(2)*ch+cr+(16)*dq3+(208)*dq4+(2)*e+(-13)*g+(127)*i+(63)*k+(7)*mark+(13)*pure+(32)*r+(-142)*v+(-45)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq7RemL : (2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0 := by
   clear * -
   unfold dq7
   omega
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) shared0Table3 (_Ud 53 (_Ud 73 (_Uc 0x5abcf5b3cec490c62afd5d402d4243e9d9ad570539ea9ccffb3e2d0cbe15617707d1e7169118abf3d8c2949bc7d487d3b30560a73cb0be0a9ccffb3e2c5a3c64612c1784e81884e0) (_Ud 29 (_Ud 56 (_Uc 0x621) (_Ud 66 (_Ud 69 (_Ud 70 (_Ud 63 (_Uc 0x1d1b17894ecd937be561b3e6d3b7054f87172f0025ad43e1c30aec4d38fa4d1a766de582ab0fa04e39596ee2d1631d87a4aa2c7b2f782ad669db9ff60a8e570e8a5ac0b838a2829d440e80704e4) (_Ud 47 (_Uc 0x226c5e256b7d055dad5e3218b96c11dea6968a183815c2c5433c7d5adf410b655d914ec11dea7c58b458c7c1e83079f5e14f12b5ba43e31fac3ec1197f6296bc2e0e28a3a06b93708232148b1feca62e76a0fe7a1b046d7dfba696b30f838c28e40ac52c) (_Uc 0x17d4f3fb16bd6553b33b4156bfd79f82edafbe1507f409d1e714b5a87c38794be0dd614b2a31fad669db9ff60ab5febcf97f6296bc2e0e2ca3a0089b1540ebe55dad669db9ff60ab5fe5bdf2bd4f8b168d18f41bad95268c63f5acd3b73fec151cae1d14b5817071451d09a104642965521ff653174edc153e1d07f3d0f01a5acc3e0e34a3907a5483d477110218b813b4b85abd2373cec440c62e04252e04453e3c97f82bcc9f41fc1b146b150cf508a5ad6fa085b2aec8a745aef53e2c5a3063d060f3ebc296556b7487c63f587d16b2fec52d785c1c514741f035c9b85c0244907fb3057916e048c31c8158a5888241e9dba4305b87e20c5e060a338d8a8678fba085b2aec15229f01f162d1431f07a0c1e7d78522c78c7e0aac3ed7f97f6296bc2e0e24a3a01c5390bc1084bc1074bc))) (_Ud 101 (_Ud 67 (_Ud 71 (_Uc 0x7150ac52c) (_Ud 47 (_Uc 0x815) (_Ud 47 (_Uc 0x41d) (_Ud 47 (_Uc 0x421) (_Ud 47 (_Uc 0xce2182d8a8678fba085b2aed99229dc2bbd4f8b168b19c2764dc62b586ced070518fcec4d38fa4d1a766de5b32b0fa04e42796ee2d1631d87a0aa23079f5e2c78c7eccc9aeb0f909f0e8a5ac0b83892854d3f1203a0f80714e4) (_Ud 47 (_Uc 0x359) (_Ud 63 (_Uc 0xfd41d1b154246e8a5a766c9bdf2b55b606a6ba1c6a998b977459f377aa6ae2d2231e83d891031a9103d69103189100e88c56b55b606a6bc0c691ba1c6a999f861d9231e8440c5a440f52440c524417021297040c971d89a7508a593469d9b796ccac3e813909e5bb8b460c764aaca934782ad669db9ff6cce830e8a5ac0b838a2829d440e80704e4) (_Uc 0x17d4f3fb16bd6553b33b599438d79f82edafbe1507f409d1e714b5a87c38794be0dd614b2a31fad56d81a9aebcfaa5e871aa665fd8a5af0b838c28e8e6497f7afced41fc1c146b1540ebe55dad56d81a9ae5bdaa5fa0aa67c858b168d18f41bac29657057afd4434c5d9954bf41a08f39a5a903e1930a3a0089b1540ebe42d9576b55b606a6baa5fa0aa67c858b168d18f41bad95268c63f5aadb03535d52fd0553387452d605c1c594741f09a07023d29ec6907a4de889a851dd3b3216f91576805b60ed7fa76e7fdea3f3cb8b162d24317027697091b8b808c5c084a5c10325c0c1e7d7852caa43e31fb32b0fb8565fd8a5af0b838a28e83e170208c852caa43feca62e9dbb327c3a0fe7a18a0e696b30f838d28e4)))))))) (_Uc 0x875)) (_Ud 76 (_Uc 0x76d0ac52c) (_Ud 47 (_Uc 0x81d) (_Ud 47 (_Uc 0x41d) (_Ud 47 (_Uc 0x421) (_Ud 47 (_Uc 0xc1462b4edd6ab70bc12016eb3b84e7c3bda6c619f861d9831e83be97027697091b85e08c5c084a5c0d7a5c12fe9db9ef6e139f0e83f87630d62a8759dc27487d3b36f2ef93b5027607d6ab70bded3555d9633e6c58b16921877d2e04ed2e12370bc118b81094b81af4b83d0ec21aeb9290f8c7e805b61eb55ac3eeb5b8567a1d4f68f3a25a963e0e38a154526f269c7d487d2cf160d317aa0ce1f5aae4d7229d3bb75adc2bbd4f8b1691192040054d3f0e80714e4) (_Ud 47 (_Uc 0x359) (_Ud 57 (_Uc 0x50d) (_Ud 46 (_Uc 0x6bd) (_Ud 46 (_Uc 0x425) (_Ud 46 (_Ud 59 (_Uc 0x1e6e937a226a1237452c9a34b3dbcb4c5cf43b8741217ca732ddc5a406ec889a848dd14b268d3b36f2ee1d0485f409cb77168d1a550a53575091ba29690fe0b70a1c642f97f6296bc2e0e30a1ec48818d4881eb48818c488954f8b818d4246e8a5a43f82dc3a090bf0e8a5ac0b838c288818b4881ea48818a4883a0fc) (_Uc 0x11362d7aa12371d7ee1438d79f217e297409d617bd4f8b168e1855f3ebc291ecd237c15937a0b0bdc2871a3cebcf825a3463a2c5485d09748dd14b4ecd937be6e1438c85f172ee8b3e6ef54d5c5a40621f49818aee170bee9348dd0e354ccfc30ec8189821e498483c2604626062bb86a7f70bd97b631d51348dd0e30c091898aa1c3b046260f3f098118987acc2e046260821262e170be29b48dd0e30c05189817ad113513cda46e8a5b26f7cea4e359dc2283a6ae2d1a313091ba766315dc2871d4fe42fb2f6937f2098a1898444c26046260f8f09811898b1545d1e7cda46e3afdc287196f6d7d90bfc91e74d5c5a386260f67098118981ec48818d488b153a73e6d4246e3afdc287196f6d7d90bfc858b168d188818c48818aee170be06348dd0e354ccfc30ec8188818b4881ea48818a488e64faf706d9373b4cd7024618e84d0f4)) (_Uc 0x3f5))))))))))))) (_Uc 0x3cdaba2c7b60ebcdab2eb09c8aa2ce17585f0025a846c366143cda322c7b61ed83af36f6b920753de064b5a87c365149e013a8076269c7b3d0ccb8569a9b586a21aa26813a3ce096b208c3e6143df9f5e8458fb82df24a7b32e159f167a18d677a8b46838d28e80ad47c0f647c17247c3d1550a458ff6494f665c2b2fec52d785c1c414720f37c68b1e52182a4cbe004b500d86c72809d400024de4d38fa967df24a7dd2fd06b305701f162d1a3056a3e07b23e0b923e2aa148b1fec929e0ab5fe5fd8a5af0b838828e43d11815c51c)) (_Ud 67 (_Uc 0x761) (_Ud 69 (_Uc 0x2257549bd11350865a43e9678b077cc18ed859dbc9ed3555d9634eec58b16921850d390f4) (_Uc 0x1e6f8d390d21f1d9c997f7512d581f0d8e576269d00b50865b636bcda7f657bbda6c61a8863b1f2162c5a3c6553ad33ad21f565db1b5e6ccab2bdcf43e15617707d1e714b5817071a5290aa99d690f96be57bae4e7a1f0ab0bb83e8f38a5ac0b838b293c1e6f8d163e4e31d9d727265f0025a806c36415eaa117c4a9ae57b8ec714b9e86359ae4ed89909e48d4c195415d51c510abf3cfd5d402d4243e9fdc1967c39e5c9cf8b432f85585dc1f479c5a4461e6d26f1ecd21f290dd6b565ccab5c9dc2b90b0ba3ce496be1b0d9a50e46458f75ac82782acb5f832d7273e1d07f3d0c50734b5987c1c6949e1044e4a19690fbd9eacbb636bcd995714faaaecb1b276a99c3a296b02e0e40a208cb92865a43ef6796bed8dae4f14faaaecb1b276a99c3a296b02e0e3ca4f1ecf938dc333cedec30c45194480413b62e7c3993e83f83630cac260a42a03cdf1a2c78ece4cf932f8012d40361b1caec4d3f129fd95ee3b1c52e2e5933f80d2d1432a9d68b1ecbdab2e65595ee4cf8e570e8a5ac0b838929481c7bda4de3ea43ea6bab2f0659f167c391566bde83ee8b48870e29501c7bda4de3ea43ef63ab2e4cf9f167a1dd365399af7a97bd877a8b531718a052383cda322c7904f05596be4cfd0c0696ad0f8649293c58079be34e43487db0f937d0bf265fdd44b5607c364949c013a803aceae82314a14934e675a8ef14b9e86359b83ed85a3cf0968b18b813b4b829511333ad237be60c76c2c94f7b4d8c3510cfc33d0d1e704b470c5c084a5c418f06186010c5c14a4d38f6690fdf3063b61726dcf3ee0faa667e19e868f3925a3865d3d5422c7b3487ef96c2c94f935cfc33d0dd6b6c4e6e324c268c79bf1a889b92865a43f7cb616cbfbd9f14faaaecb1b27679d9f867a1a3ce096921930480f4))))) (_Ud 92 (_Ud 70 (_Uc 0x24de3ea59ec9bc9cef5fa8860a8e579af42ddc5a3460ad47c297897afd443290c15cd4997c0096a50e125013a8007b27a0f82e48f8412a28222a21eaaa252182b10e044b58170e0c5013a802ba3ee8216d3173886782a453e03e2c5a2c63d6d93718af51b544d61b070618fc3d055f3d6cfafbf47dc15937a00a8e565bb8b458c741f1dafd1f53b36f2c15587d0271caf352ddc5a2c6eb4295470505686034b5687c32394741d8aa852a8fb20ad0c0696ad0f864728e4) (_Ud 58 (_Uc 0x3ad1a6f05831d5335e6e1d14b5817070e52aa148d37ecc18ebcdd0479cd2d481f0c9051c9d6aa382b60ebcd929e395c3a296b02e0e20a209514047d7a41eeb7b837057916e048e3220aa852a8fb2d83af374301a5ab43e1920a39108) (_Ud 71 (_Uc 0x7aa34d8ecf10fbb1172d401f0e0a576402d421969fd8ec6b93e6ae179f16cbdb83ea99f2479c5a1436794aa75a34dab2e655ae4e42fc3a296b02e0e1ca520881580824df7e8faf63904f055ab2f751af36eb1bd86d7dc9de83faef7d058b1692195c55469b6c3c8277b5c903f7612d4b918647293cf5469b6c3e4df42fe21f7622e5a803e1c1ca4e3b0d369d9d50670fb6179a90bfc91e704b450c800ec2860ae2840bf2aedfaa1d67d0b55bd8e453e6af61aaaecb19f362c58b470c7a241e9dba8ee7fd8b820c5c09da5c246e2e023170212970f63ac3e8b58c418c5c229ea8d363b3c433c9b627275c63765803e1c1caec805a8432db1b4fee7a31d8dd633ced08b7b4d8c3510f94f2e2c58b488caa75a34dab2ed8d995657bcf2f0e8a5ac0b8388294855469b2d7db1b2bde79787452d605c1c3949e0aeaa21049befd72482782ad597832dd633e1d07f5defa2016d89a196e0fcf2727593654c6047d7bade41396bf065bac67c3916e04923278a87aa34db61f26fa17f10cf26d89c9d718dd9600f87092938027500ec34de86c2db0354cf923cf9a825a2463d1ecb7b1e0bf587daff64ec5c18643194) (_Ud 77 (_Uc 0x15de25ebf510d4d7565d613cd741906bdfbb496a30f870d2bd55454d71d9c84f887dd88b96a00f87072bb0fa42da9ae9fd8ec7753ae4e427b196845ea6fc858b168e1954f5551535c767213e216c4e4eba9de22f64803e1c24aec3e90b6a6bb636bcda7f63b1909ec65a116a99f2162c5a386553d55464e31d9d727885b13d4cdafba46b8170e12576e254d74fec7635c9f35438d97b6bed513409d1e704b510d87382e1b34e55144643ad5454d7565ccabba9d727213d53387452d605c1c514a41102b07aaa88ecf751af3710e044b58170e0e50f7e937aa2a6bab2e3b1909eb09b2d68139f67eec45cb5687c3978461b30e5515c3e155545b0f535c8272d7c84fa1ee9a5a963e1924af56fd725b0f937d0bf93ce2188b96a10f87082938f5508be25b0f535ea8f70acf43ba6ea8b585d4436bece3764b5cc7c6a714a627804ea0088aba8458fba094f664b7be4e15dea7c58b460c7a0bf21c0aba3ee8216d31738867b33a0914e2c58b458c7c326e315ac369dbbac67c383830c7e76bf47d4ecdbcb66561f409f35d04b77168b18ec3d114) (_Uc 0xec3d9a766bcfe6acbda196e0fc835efdd04b51a461f2ca0ad47c06743d93d07c17247c0677b2016a10cbd0cbfad56eb19e76845b85ef69b187c91e7baacf8b169118f42947b3290d4d75e7f35438e0bb265e7936c4e4eb8c6ecb607c3861404ea01d900b50865e86c2db03535f35438d8c354cf923cf7559f162d2031e9d87d4ecdecb5e7f35d4ee0bf3e2e40e567118b5547c3e61415a8f852f13a8bf0af65af3f9ac17705f932f8012d4a1c2ca0f64f41f05c91f10c6517c17f45fd5f114))))) (_Ud 75 (_Uc 0x2b1) (_Ud 66 (_Ud 58 (_Uc 0x1baefd72463f402db075e6d6afaa5aff87452d605c1c5952adfa9aba8452f0526aea9d061d14b581707145003ebc29bf4f8ba7fd4229782dc2a97e83411e734b5207c32714440c6a440f5a440c62443ade11023110316910f3dab808c440c52444ab7eb2b8282ab57d52395c3a296b02e0e24a460751e7c29433c7b3604dc1b6c1daff5e6cf431acd1e714b52838d28bc18e4bc1084bc1074bc95551c156afaa58236bece3787452d605c1c4945e3d9f14fbade865aaaecb187e30c981f8607852a8fb2d83af36a97d0c0696ad0f864928e4) (_Ud 76 (_Uc 0x76d) (_Ud 70 (_Uc 0x296fd654a4305552f8870225ac0b87082809d403b3db6a21b2ba0155abea9e5067e004b458c565b2ba0155abc643172f01a5a2061e0f45f4f630a508b1ecd8138a5cf431acc156bfd1e784b460c5e0c725e08425e083a5e14aa8ad6e521aa5f10b0477aa25ac0b87082809d403b3db6a21f12b5be85abea9e5067b0477a825a3062b2f895adf42d5e3218b96c11dea6968918783d06b9370bc) (_Ud 101 (_Uc 0x87529551290decb54be0bf8870225ac0b87082809d403b3db6a218fba1ecb65fea9422f9417f80f8b168d18acbe2743d96cbf8c862e5b62705f8e5708d4a18783d0601ecf6da886cae86656afaa79419e283825a2c62b2d95d0ccad5e3218b962839a5a2061e0f40d64bc18e4bc1084bc1074bc2054bc4507154710c) (_Ud 69 (_Ud 47 (_Uc 0x81d) (_Ud 47 (_Uc 0x41d) (_Ud 47 (_Uc 0x421) (_Ud 47 (_Uc 0x639) (_Ud 47 (_Uc 0x359) (_Uc 0xc03d9edb510d95d04d5d53ca0cf141c12d143159608a12e3af93563218b962839a5a2063cfd5d556ebd402d35751a9fa76676dc2871af3fc2a0fe813a3ce296b50f87112887d4d0982b2d45d26a218ebe4d5d53c85074d5c5a28626087926120f0981189801f462b5abcb7b631d51340cd5c1864d098ed7eaab6a2a87452d3b326aea9409f41388d357168d18983cfc26046261eb3570118982084985abe29b40cd5c0c62605eb556d357513cda2977c93563218d662839a5a2c626007d4ecc62b5abea7faa597b49bf904c40c9a130aad84c08c4c1f1e1302313003eabaaada8ba3cf9b1d7c9ab2deea9e4283a6ae2d1832684c1ece13023130aad84408c440c6a442baaadd7aa075f26ad79f190d027585c5073e2c5a30657555b4e9cf9b503af93565bdd53c85073e2c5a3064d08818c48875bc2204622062d221e7b5701188818a4881e0f4)))))) (_Uc 0x14aa89486d83af36a97c438112d605c3841404ea01d9edb510d46865fd99aa508be4871dd5f7a9f162d1c31596e4e865fd99190c5cb438db1375cd87b86ba58c3c767b6d4431f7432feccd52845f2141cf8b168c18acb1ecf432feb558c862e5b627371d5266974a18785d0f415c51c)))))) (_Uc 0x52dfacabad63b3aa5fa0c43eec45cb5007c384940126f33ad5976c6e4f39e8c763aa5ed3630d4433f0e0cfe80968f19541d55d433cceb565d6136c6e4f391aa38d66e0fea8798d982a48c606945e0c725e08425e083a5e3636a1d86010c5e14aa8c9c63b3ae4ea97c438112d605c3841452f12a6bcf463b1ae4e3218d667178a0f0968a195415d51c5104494c17d49befd72559793ce0cb3e1f8541fe0cfe8096b50e1852a0607dfae4904f05596bf279aa5f40d2d441f0c92527879b9ec6e4bad7a95f0b547ae4ea97a1c7757b2f6d7db2c7759c431172d5a1c40a1125303cdcf63725d6b209e0abaa3d72754bd0e39e7d4b7402d8c3510eeb3265e22e5a3438894f67c53e09d6f402ea93174619305d14c295511d9c99f54be21c0896b02e1c1ca297899e8c763267c6431acce2fc109689195400937aa2acbc1964cfaa5e7c38e57c2a0ff067f4479d12d54361c38a540c0f54482782acb5f267d52fa180d2d5a1f0c925278b014a34db61f26fa17ea97c43eec45cb5007c384149c013a8014a675df3063b616eb5aa5e845a1c6c61a886a999f867a1a3ce0968f184494c0f41d850c)))))) (_Uc 0x1e6d5d72521f565d613915459c2eb0ba3ce496a20f86cb287232e4a43ed87bdae481d4f6ebbb25ac03e1b24a4f009d40002bae4a59eb09df24a7a11774b9e86359a3ce696a41b07985056a3e07b23e0b923e1e8aa852e4a43fec929e751a3ce296bc2e0e20a3939925fced936d07f0705195d7274262e716b34edcffb8a5c5cb479cd2d1631e8375a818fd6b3936d4433e2cf43e15d77169d071451d07c792ff057a96e857ac2e240c3088aaea8d042da62e708a73e2dd77168918f83d011f5e907b837057c9b645b81238c74220044abaa121fd098b9c935c8a73e2dd77168a18f41bad4243e31fc9aeb0f9f167a1f0aebb8b4e838a28e8480823214b9290ffb298bd075dcd2d501f0c9251c80e8f67b6d44351a08a75abd033422c58b168a195d556dc94ecd937be561b3e6ced172d1e704b5a07c38594565a8268d3b36f2d61f409cf8be15d77168a18ec1e0f49554134782ad667c59e87c2baee2d3a0e24a0a75103a02b14b01c1390fc450621380abf3d8c2949bd4243e9d9c14e796173e2dd77168c185e13a062138124)) ⟨⟨⟨⟨⟨⟨(_w0 ii),⟨(_w0 bn),(_w18 bi)⟩⟩,⟨(_w0 vn),⟨(_w9 iv),(_w0 en)⟩⟩⟩,⟨⟨(_w12 eu),⟨(_w19 er),(_w20 er)⟩⟩,⟨(_w3 so),⟨(_w0 an),(_w0 zn)⟩⟩⟩⟩,⟨⟨⟨(_w21 gd),⟨(_w4 gd),(_w5 ord)⟩⟩,⟨(_w22 ord),⟨(_w23 lo),(_w24 lo)⟩⟩⟩,⟨⟨(_w76 u),⟨(_w6 u),(_w7 a)⟩⟩,⟨⟨(_w26 gd),(_w41 ge gd)⟩,⟨(_w25 zz),(_w42 f26)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w109 high),⟨(_w110 high),(_w111 high)⟩⟩,⟨(_w112 high),⟨(_w113 high ii iv vn),f32L⟩⟩⟩,⟨⟨f35L,⟨(_w28 mr),f37L⟩⟩,⟨⟨f38L,f39L⟩,⟨f40L,f42L⟩⟩⟩⟩,⟨⟨⟨f43L,⟨f45L,f46L⟩⟩,⟨f47L,⟨f48L,f49L⟩⟩⟩,⟨⟨f50L,⟨f51L,f52L⟩⟩,⟨⟨f53L,f54L⟩,⟨f55L,f56L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f57L,⟨(_w34 M w),f59L⟩⟩,⟨f60L,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨(_w43 gecase),⟨badL,(_w77 ii bi bn vn iv)⟩⟩,⟨(_w134 en eu),⟨syBitsL,(_w37 u)⟩⟩⟩,⟨⟨(_w10 a),⟨(_w61 g),dq6LoL⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,(_w10 dq7)⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def shared1Table0 : Lean.RArray ugQ.Formula := (_B 31 (_B 15 (_B 7 (_B 3 (_Y 0 _uf18 _uf19 _uf35) (_Q 3 _uf20 _uf30 _uf61 _uf33)) (_H 7 _uf36 _uf37 _uf59 _uf165 _uf21 _uf22 _uf166 _uf167)) (_W 15 _uf23 _uf38 _uf39 _uf40 _uf41 _uf42 _uf168 _uf169 _uf170 _uf171 _uf46 _uf24 _uf25 _uf26 _uf88 _uf63)) (_B 46 (_B 38 (_B 34 (_Y 31 _uf64 _uf172 _uf173) (_Q 34 _uf65 _uf66 _uf283 _uf284)) (_H 38 _uf174 _uf43 _uf90 _uf285 _uf286 _uf76 _uf77 _uf223)) (_W 46 _uf175 _uf276 _uf176 _uf177 _uf287 _uf413 (_ud (_ul (_a (_n (-2)) _v3) (_n 0)) (_ul (_a (_n 3) _em3) (_n 0))) (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 48 _v12)) (_m (-18) _v1)) _v16) (_m 13 _v17)) (_m 10 _v24)) (_m 224 _v26)) (_m (-26) _v5)) (_m (-12) _v7)) _em43) _em69) _em70) (_m 6 _v20)) (_m 6 _v19)) (_m 31 _v4)) (_m (-132) _v2)) (_m (-44) _v6)) (_n 0)) _uf91 _uf178 _uf60 _uf62 _uf288 _uf179 _uf180 _uf403)))
private def shared1Table1 : Lean.RArray ugQ.Formula := (_B 37 (_B 18 (_B 9 (_B 4 (_Q 0 _uf18 _uf19 _uf35 _uf20) (_B 6 (_P 4 _uf30 _uf33) (_Y 6 _uf36 _uf37 _uf21))) (_B 13 (_Q 9 _uf22 _uf44 _uf78 _uf23) (_B 15 (_P 13 _uf38 _uf39) (_Y 15 _uf40 _uf41 _uf42)))) (_B 27 (_B 22 (_Q 18 _uf181 _uf182 _uf183 _uf79) (_B 24 (_P 22 _uf80 _uf81) (_Y 24 _uf184 _uf185 _uf82))) (_B 32 (_B 29 (_P 27 _uf46 _uf24) (_Y 29 _uf25 _uf26 _uf88)) (_B 34 (_P 32 _uf63 _uf64) (_Y 34 _uf93 _uf94 _uf65))))) (_B 55 (_B 46 (_B 41 (_Q 37 _uf66 _uf110 _uf111 _uf112) (_B 43 (_P 41 _uf113 _uf224) (_Y 43 _uf114 _uf225 _uf83))) (_B 50 (_Q 46 _uf84 _uf43 _uf186 _uf45) (_B 52 (_P 50 _uf115 _uf187) (_Y 52 _uf76 _uf414 _uf289)))) (_B 64 (_B 59 (_Q 55 _uf290 _uf188 _uf85 _uf189) (_B 61 (_P 59 _uf87 _uf61) (_Y 61 _uf86 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 48 _v12)) (_m (-18) _v1)) _v16) (_m 13 _v17)) (_m 10 _v24)) (_m 224 _v26)) _em46) (_m (-12) _v7)) _em43) _em69) _em70) (_m 6 _v20)) (_m 6 _v19)) (_m 31 _v4)) (_m (-132) _v2)) (_m (-44) _v6)) (_n 0)) _uf92))) (_B 69 (_B 66 (_P 64 _uf91 _uf116) (_Y 66 _uf109 _uf62 _uf108)) (_B 71 (_P 69 _uf95 _uf96) (_Y 71 _uf226 _uf117 _uf227))))))
private def shared1Table2 : Lean.RArray ugQ.Formula := (_B 21 (_B 10 (_B 5 (_B 2 (_P 0 _uf18 _uf19) (_Y 2 _uf20 _uf30 _uf33)) (_B 7 (_P 5 _uf59 _uf21) (_Y 7 _uf22 _uf44 _uf190))) (_B 15 (_B 12 (_P 10 _uf191 _uf23) (_Y 12 _uf192 _uf193 _uf194)) (_B 18 (_Y 15 _uf195 _uf196 _uf197) (_Y 18 _uf198 _uf46 _uf24)))) (_B 31 (_B 26 (_B 23 (_P 21 _uf25 _uf26) (_Y 23 _uf88 _uf106 _uf278)) (_B 28 (_P 26 _uf404 _uf107) (_Y 28 _uf291 _uf292 _uf199))) (_B 36 (_B 33 (_P 31 _uf279 _uf45) (_Y 33 _uf90 _uf87 _uf86)) (_B 39 (_Y 36 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 48 _v12)) (_m (-18) _v1)) _v16) (_m 13 _v17)) (_m 10 _v22)) (_m 224 _v24)) _em46) (_m (-12) _v7)) _em43) _em69) _em70) (_m 6 _v20)) (_m 6 _v19)) (_m 31 _v4)) (_m (-132) _v2)) (_m (-44) _v6)) (_n 0)) _uf92 _uf280) (_Y 39 (_ud (_ub (_ul (_a _em6 _em36) (_n 0)) (_ul (_a _v8 (_m (-2) _v22)) (_n 0))) (_ub (_ul (_a (_a (_n 1) _em6) _em36) (_n 0)) (_ul (_a (_a (_n (-1)) _v8) (_m (-2) _v22)) (_n 0)))) _uf281 _uf401)))))
private def shared1Table3 : Lean.RArray ugQ.Formula := (_B 49 (_B 24 (_B 12 (_B 6 (_B 3 (_Y 0 _uf18 _uf19 _uf35) (_Y 3 _uf20 _uf30 _uf61)) (_B 9 (_Y 6 _uf33 _uf36 _uf37) (_Y 9 _uf21 _uf22 _uf44))) (_B 18 (_B 15 (_Y 12 _uf200 _uf78 _uf23) (_Y 15 _uf38 _uf39 _uf40)) (_B 21 (_Y 18 _uf133 _uf41 _uf109) (_Y 21 _uf42 _uf201 _uf79)))) (_B 36 (_B 30 (_B 27 (_Y 24 _uf80 _uf81 _uf202) (_Y 27 _uf203 _uf204 _uf205)) (_B 33 (_Y 30 _uf206 _uf207 (_ul (_a (_a (_m 4 _v26) _em1) _v10) (_n 0))) (_Y 33 (_ul (_a (_a (_a (_n (-3)) (_m (-4) _v26)) _v5) _em4) (_n 0)) _uf82 _uf46))) (_B 42 (_B 39 (_Y 36 _uf24 _uf86 _uf25) (_Y 39 _uf26 _uf88 _uf208)) (_B 45 (_Y 42 _uf209 _uf415 _uf63) (_Q 45 _uf64 _uf93 _uf94 _uf65))))) (_B 73 (_B 61 (_B 55 (_B 52 (_Y 49 _uf66 _uf110 _uf293) (_Y 52 _uf111 _uf112 _uf117)) (_B 58 (_Y 55 _uf113 _uf224 _uf114) (_Y 58 _uf225 _uf43 _uf45))) (_B 67 (_B 64 (_Y 61 _uf84 _uf210 (_ud (_ul (_a (_a (_n (-1)) _v26) _v10) (_n 0)) (_ul (_a (_a (_n 2) _em74) _em4) (_n 0)))) (_Y 64 _uf407 _uf211 _uf77)) (_B 70 (_Y 67 _uf85 _uf282 _uf294) (_Y 70 _uf212 _uf83 _uf295)))) (_B 85 (_B 79 (_B 76 (_Y 73 _uf135 _uf213 _uf214) (_Y 76 _uf215 _uf216 _uf115)) (_B 82 (_Y 79 _uf217 _uf218 _uf219) (_Y 82 _uf220 _uf296 _uf221))) (_B 91 (_B 88 (_Y 85 _uf222 _uf87 _uf59) (_Y 88 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 48 _v12)) (_m (-18) _v1)) _v16) (_m 13 _v17)) (_m 10 _v24)) (_m 224 _v25)) _em46) (_m (-12) _v7)) _em43) _em69) _em70) (_m 6 _v20)) (_m 6 _v19)) (_m 31 _v4)) (_m (-132) _v2)) (_m (-44) _v6)) (_n 0)) _uf134 _uf116)) (_B 94 (_Y 91 _uf60 _uf62 _uf108) (_Q 94 _uf95 _uf96 _uf226 _uf227))))))
private theorem e8SharedRate1
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8≤r → w≤r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0≤cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1≤cr)
 (markn:0≤mark)
 (puren:0≤pure)
 (outn:0≤out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1≤pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1≤out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i≤fer)
 (ferPar:fer%2=e)
 (ferHi:fer≤r)
 (syLo:0≤sy)
 (syHi:sy≤1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)≤ch)
 (contact2:M-(M-w)%2≤ch) :
 0≤(127)*i+(-18)*b+(-132)*v+(61)*k+(31)*r+(-26)*e+(-44)*w+(-12)*g+(5)*(a-a%2)+(12)*(4*D)+(14)*(g-g%16)+(22)*(if 0<g then e else 0)+(13)*cr+(7)*mark+(6)*pure+(6)*out+(1)*ch := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(z)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(e+(-1)*u)/4
  let dq7:ℤ:=(fer)/2
  let dq8:ℤ:=((-1)*fer+r)/2
  let dq9:ℤ:=(dq8)/2
  let dq10:ℤ:=(M+(-1)*w)/2
  let dq11:ℤ:=(g)/8
  have f33L : (-1)*cr≤0 := by clear * - crn;omega
  have f34L : (-1)*mark≤0 := by clear * - markn;omega
  have f35L : (-1)*pure≤0 := by clear * - puren;omega
  have f36L : (-1)*out≤0 := by clear * - outn;omega
  have f37L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f38L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f39L : (2)*dq7+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f40L : (-2)*dq7+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f42L : (-1)*sy≤0 := by clear * - syLo;omega
  have f43L : (-1)+sy≤0 := by clear * - syHi;omega
  have f49L : (-1)*ch+(2)*dq10+w≤0 := by clear * - contact2;omega
  have badL : (1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq5+(-26)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0 := by
   clear * - bad g0
   omega -splitDisjunctions
  have rBitsL : v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0 := by
   clear * - vn iv ii z3
   rcases eq_or_lt_of_le vn with h|h
   ·omega
   ·have eq:v=1:=by omega
    have zz:=z3 eq
    omega
  have dq7LoL : (2)*dq7+(-1)*fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7HiL : (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7RemL : (2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  exact _uP (_B 32 (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) (_L dq11)) shared1Table0 (_Ud 39 (_Uc 0x2a4f40ec14086) (_Ud 57 (_Ud 49 (_Ud 40 (_Uc 0xf5) (_Uc 0xc5455740ecb87660ccbf4b2dc3744ed26b62fe2a7700d2a30d4d1ac140ecb877bbe7ab161d13b70ddedf548ef8fce0a187b53703452b03192e03b9262c1218cb6b70ee7ab161e4ff5fcd13b70ddedf548ef8fce0c187b5370f673cfc863aaacb6b6badc3b3e6d71f420e4ff5fcdc372d8ef1b9c1c315879b9e7e7a390c69fba0062c396d6e1dc9febf9a276e1bbdbea91df1f9c1e3089a5817079f9e8e81d991eea58d7ecc1c9ef151a99ecf5a007069a277557bdbe421e63638c72318a25168661c05e58281da53e5c3c55679d8b0ef77a27754fc3392860a9424d8b4777aaacb6b6bad71f420d94b9e9d053baecb63bc6e7060c560e323e5031afdee76b9d71f420d0334c4d94b9e9d053baecb63bc6e7078c5c07724c1c05e062a2ab970ecc1997e965c55e89da4d6c5fc54ee01a5461a9831e6e79f90c65b5c55ee1dcf4e829b3d6801d5468f1a1065b1df1f9c1c31c079b90c6f73d54ee1dcf4f019a0a6e93997f551c426801a3c669190877e4631406321d20765c3b306e1ba3c6841a2766f5b17e951d536989e45e798c7c7069479ba076431bdcee1db86faa7a0a6cf5a006b43d5468f1a1065b1df1f9c1e31c078178661e6e81d991eea5ca0635fb30727bc546a67b3d6801ba4e79dc1a68f19a46421df918c52183b9260b43d2c140ed29f218cb6b414e2ab3cec5877bad13baa7e19c9833a218dee37b9e0335a1ccbf4b2e4ff5fcdc3744ed26b62fe2a7700d2a30d511ac16f9d14f321d94b93edee345cd1e3420d13b2dad7f370ddedf548ef8fce1018e01d503b6f9d14f321e4fb7b8d173478d08344edc3737ad8bf4a8ea9b4c4f31b9e2231e05e1e6e79fa076647ba9635fbdc727bc546a67b3d6801a2e68f1a10669190877e46314462d0a8)) (_Uc 0x15)) (_Uc 0xad8294f8eef1559e762c3bdde89d82352060a9424d0d14ac0c64b80ee498380bc03d4a0b0529f1ddd9838aacf3b161d13b046a40c2ab8eeecc1997e965a276935b17f153b80695186a58d608eeecc1bd3e79d8b0e5b1df1f9c0e31c05e01ea5037f69086e10d16970ecc1b5d6dfd9f0e965c55ee1f9a46421df1f189631e6e79f9e8e5c3b3069fba59689dc55ee1fa3c6f6f90877e46313461134b02e0dc03d4a03cdcf3f323e5033cec6bf660d3f7400c587348c843bf231898301ea5007724c315ef73b7f7553b876cbda29e8b9a1067fda627aab84460c58070a5a1906019960a53edf3a29e6438d7f1559e762c3bdd689d82352c6155cb8732fd2cb8abd14f7bad13b49ad8bf8a9dc034a8c35346b05be7453cc8793ede9f3cec5877bad13b8abdedf548ef8fce0d18e03cdc8637b8dee7aa9d97b80cd053749d17344eccbf884d003478dedf210efc8c6288c3ab7ce8a7990e35fbdc68b9a3c6841a2766f5b17e951d536989e6373c3c63c0c80e14b42f00f5280f373cfc8637b8cb6b6fecf8752dc587453d7f3510cd23210efc8c63e8d890e280f52803852d0c02a0c4))) ⟨⟨⟨⟨⟨(_w0 ii),⟨(_w0 bn),(_w18 bi)⟩⟩,⟨⟨(_w0 vn),(_w9 iv)⟩,⟨(_w0 en),(_w12 eu)⟩⟩⟩,⟨⟨⟨(_w19 er),(_w20 er)⟩,⟨(_w0 rn),(_w99 ki)⟩⟩,⟨⟨(_w3 so),(_w0 an)⟩,⟨(_w21 zd),(_w4 zd)⟩⟩⟩⟩,⟨⟨⟨⟨(_w5 ord),(_w22 ord)⟩,⟨(_w23 lo),(_w24 lo)⟩⟩,⟨⟨(_w6 u),(_w7 a)⟩,⟨(_w61 g),(_w100 g0)⟩⟩⟩,⟨⟨⟨(_w25 g0),(_w101 wi)⟩,⟨(_w28 mr),f33L⟩⟩,⟨⟨f34L,f35L⟩,⟨f36L,f37L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f38L,⟨f39L,f40L⟩⟩,⟨⟨f42L,f43L⟩,⟨(_w34 M w),f49L⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,badL⟩⟩⟩,⟨⟨⟨(_w49 ii bi bn vn iv),rBitsL⟩,⟨(_w37 u),(_w10 a)⟩⟩,⟨⟨dq7LoL,dq7HiL⟩,⟨dq7RemL,(_w197 M w)⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have cPaid : cr≥(if 0<g ∧ e=1 ∧ 0<a ∧ i=0 ∧ v=0 then 1 else 0) := by
   split
   ·rename_i h;exact cre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
   ·exact crn
  have enon: 0≤e := en
  have f23 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f26 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f39 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f26L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f26 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f28L : (-1)*cr≤0 := by clear * - crn;omega
  have f29L : (-1)*mark≤0 := by clear * - markn;omega
  have f30L : (-1)*pure≤0 := by clear * - puren;omega
  have f31L : (-1)*out≤0 := by clear * - outn;omega
  have f32L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f33L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f35L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f36L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f37L : (-1)*sy≤0 := by clear * - syLo;omega
  have f38L : (-1)+sy≤0 := by clear * - syHi;omega
  have f39L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f39 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f40L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f41L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f42L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f44L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have f45L : (-1)*ch+(2)*dq9+w≤0 := by clear * - contact2;omega
  have cPaidL : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   clear * - cPaid
   split at cPaid <;> omega
  have badL : (1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq5+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq7RemL : (2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0 := by
   clear * -
   unfold dq7
   omega
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) shared1Table1 (_Ud 43 (_Ud 47 (_Uc 0x61d) (_Ud 55 (_Uc 0x606e77779ee4d3899d0230a061891b76132e6c5bba9f049aa46d0fca0ebbd9c934e267755cfc3481c523403c3e4c602d4681d4914fcca2765ce50bd57d8b7934e267755d3a3413cf96c7c11f1e30432740d00868d0311334fcca27606d0234e8d04f48f51a68e9bdb146d8fb886cb9ca165b9922b486245f584cb9b16eea7b43f283aef670f8341de097754cb73403d11f4bf2f1b205016a34043234021a341d04191aef09973606d8b7753dea3aadda1f941d77b7aad0232dccf9447d88d831128d8390c80574b4) (_Uc 0xe93f38492777895d09f41dcf4b148d02b5add46f402d00f0f8f18f374fce1249dddebb932d4b74ebd02392dd09f148d02b5add46f402d00f0f9218d4753da1f411d973941d77b400c341c6321357d4a2748e099f0683bc12eea9b887139ca1e29164f2b1b1851a04088d03a9e969f9944e91b1fcf5083413cf83710d973942cb73245670c10c9d034021a343a3d2edd84c5b90467e1c12775fa40f1318a46953b887139ca1e22a030b22e9f54ebe128dec0da0469201f481dd53710e0d789adc0f943e9246a45f3cac6c81c0ae968701c89abea513a4208cfc3704d207754dc4389ce50f148be7958d8c28d002d468189f99f3e513a4208d3a3413cf836c7dc4389ce50f048a68c10c9d034021a34198eafeae6090430e44cc523420ca2751be09f4906bc4d6c5fa9a7ab79f3ab5c98f7c7c6f8c7c18814387f784a37a47adcfd351acf83710e0d7931dc0fd59e924745c6f817061c70e1fde128de91eb73f4d46b3e0dc43835e4c789adc0fa493d171be05c1871c387f7289d977606cf3f49285bd6e7e9d57f55d9f348fb18f830d2871e96543944ecb9eac69250b7adcfd3aafeabb3e691f631f061a5130f5987808c4c0e2a1e128df137b036811a47adcfd33e0dc43835e4c789adc0fa491d171be05c1881c4c231e13023130387f784a379fbec0d9e7e9100b7adcfd3aafeabb3e511f62360c38a261240574b4470c42e0d8))) (_Uc 0x747a5beb098b7824d523898c6fb403c3e8e3e1a28a00543c262ddebb932d3af408dea34d1e263403cf830f9d061a526afac262ddc13898cf8341de097754d00f0fb3c8c6c594680b229abeb09210467e1a01ee09dd8704bbaa7e7958d8b18d0331d3ea9d7c2606d02348807c03f761c12eea9f9e563630638072266291a1070981b3cfd8b762fdea3aadd4d3898d00f3e0c3e74187946c1c83ae988387f784c0d9e7ec5bc987131a01e7c187ce830a28c00574b402d468189f99f3f092363f9ea1068279f208f8a182193a0680434681874bc)) ⟨⟨⟨⟨⟨⟨(_w0 ii),(_w0 bn)⟩,⟨(_w18 bi),(_w0 vn)⟩⟩,⟨⟨(_w9 iv),(_w12 eu)⟩,⟨(_w19 er),⟨(_w20 er),(_w3 so)⟩⟩⟩⟩,⟨⟨⟨(_w0 an),(_w0 zn)⟩,⟨(_w4 gd),(_w5 ord)⟩⟩,⟨⟨(_w22 ord),(_w23 lo)⟩,⟨(_w24 lo),⟨(_w6 u),(_w7 a)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w102 u),(_w103 u)⟩,⟨(_w26 gd),(_w41 ge gd)⟩⟩,⟨⟨(_w25 zz),(_w42 f23)⟩,⟨(_w104 far),⟨(_w105 far),f26L⟩⟩⟩⟩,⟨⟨⟨(_w28 mr),f28L⟩,⟨f29L,⟨f30L,f31L⟩⟩⟩,⟨⟨f32L,f33L⟩,⟨f35L,⟨f36L,f37L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f38L,f39L⟩,⟨f40L,f41L⟩⟩,⟨⟨f42L,(_w34 M w)⟩,⟨f44L,⟨f45L,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨(_w43 gecase),(_w0 enon)⟩,⟨cPaidL,⟨badL,(_w50 ii bi bn vn iv)⟩⟩⟩⟩,⟨⟨⟨(_w49 ii bi bn vn iv),syBitsL⟩,⟨(_w27 a),⟨(_w10 a),dq6LoL⟩⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,⟨(_w27 dq7),(_w10 dq7)⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have cPaid : cr≥(if 0<g ∧ e=1 ∧ 0<a ∧ i=0 ∧ v=0 then 1 else 0) := by
   split
   ·rename_i h;exact cre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
   ·exact crn
  have gecase: 0<g := by omega
  let dq0:ℤ:=(g)/8
  let dq1:ℤ:=(a)/2
  let dq2:ℤ:=(n)/2
  let dq3:ℤ:=(g)/16
  let dq4:ℤ:=(fer)/2
  let dq5:ℤ:=(M+(-1)*w)/2
  let dq6:ℤ:=((-1)*e+r)/2
  let dq7:ℤ:=(z)/8
  have f16L : u≤0 := by clear * - near;omega
  have f20L : (-1)*cr≤0 := by clear * - crn;omega
  have f21L : (-1)*mark≤0 := by clear * - markn;omega
  have f22L : (-1)*pure≤0 := by clear * - puren;omega
  have f23L : (-1)*out≤0 := by clear * - outn;omega
  have f24L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f25L : (2)*dq4+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f26L : (-2)*dq4+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f27L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have f29L : (-1)*ch+(2)*dq5+w≤0 := by clear * - contact2;omega
  have cPaidL : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   clear * - cPaid
   split at cPaid <;> omega
  have badL : (1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq1+(224)*dq3+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have dq4HiL : (-1)+(-2)*dq4+fer≤0 := by
   clear * -
   unfold dq4
   omega
  have dq4RemL : (2)*dq4+(-1)*fer≤0 ∧ (-2)*dq4+fer≤0 ∨ (1)+(2)*dq4+(-1)*fer≤0 ∧ (-1)+(-2)*dq4+fer≤0 := by
   clear * -
   unfold dq4
   omega
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_B 24 (_H 16 ch cr mark pure out dq0 dq1 dq2) (_B 28 (_Q 24 dq3 dq4 dq5 dq6) (_L dq7)))) shared1Table2 (_Uc 0x4c515c9af74bc6979c8e2bfd61d0b79ebd2a3ab3cf5f75ec512605c1671428a9726bdd2f1a5e2bfd60e7af4a8eacf738e2133d7dd7b1449817059c50f82903f26bdc4b1a5e2bfbb2e2bb4a8eacf3d9d3033d7dd7b1449817059c510028a9726bdd2f1a5e2bf9ebd2a3d5fdc473d7eac375ec24741669412a9002903f26bdd2f1a5e2bf9ebd2a3d5eeec7711e2c33d7d06775ec243c609548025084d5dd78b030218789854b903715bc566e258d2ee239ebf565d58e951d586ebd849e82ce2844) ⟨⟨⟨⟨⟨(_w0 ii),(_w0 bn)⟩,⟨(_w0 vn),⟨(_w9 iv),(_w12 eu)⟩⟩⟩,⟨⟨(_w0 rn),(_w3 so)⟩,⟨(_w0 an),⟨(_w0 zn),(_w21 gd)⟩⟩⟩⟩,⟨⟨⟨(_w4 gd),(_w5 ord)⟩,⟨(_w7 a),⟨(_w6 n),(_w26 gd)⟩⟩⟩,⟨⟨(_w106 ge gd),⟨f16L,(_w107 near)⟩⟩,⟨(_w108 near),⟨(_w28 mr),f20L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f21L,f22L⟩,⟨f23L,⟨f24L,f25L⟩⟩⟩,⟨⟨f26L,f27L⟩,⟨(_w34 M w),⟨f29L,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨(_w43 gecase),cPaidL⟩⟩⟩,⟨⟨badL,⟨(_w50 ii bi bn vn iv),(_w27 a)⟩⟩,⟨(_w10 a),⟨dq4HiL,dq4RemL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·simp only [if_pos (lt_of_lt_of_le (by decide : (0:ℤ)<4) ge)] at bad
  have f26 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f35 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f38 : (0 ≤ (-g) ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-a) ∨ (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ 0 ≤ (-1)+cr)))))))) := by clear * - cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42 : (0 ≤ (-b) ∨ (0 ≤ (-2)+b ∨ (0 ≤ 5+(-k) ∨ (0 ≤ (-7)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ 12+(-w) ∨ (0 ≤ (-14)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 3+(-a) ∨ (0 ≤ (-5)+a ∨ 0 ≤ (-1)+mark)))))))))))) := by clear * - ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43 : (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ 11+(-w) ∨ (0 ≤ (-13)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 2+(-a) ∨ (0 ≤ (-4)+a ∨ 0 ≤ (-1)+pure)))))))))))))))) := by clear * - pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f44 : (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 5+(-r) ∨ (0 ≤ (-7)+r ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-1)+e ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ (-a) ∨ (0 ≤ (-2)+a ∨ 0 ≤ (-1)+out)))))))))) := by clear * - ou1;first | omega | (by_contra! tmp;have a0:=ou1 (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f52 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f53 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-e) ∨ (0 ≤ 1+(-2)*g+(-i)+r ∨ 0 ≤ (-1)+sy))))) := by clear * - sy1;first | omega | (by_contra! tmp;have a0:=sy1 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  have rnon: 0≤r := rn
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(g)/16
  let dq5:ℤ:=(e+(-1)*u)/4
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f32L : v≤0 ∨ (-1)+a≤0 := by clear * - high ii iv vn;omega
  have f33L : (4)*dq5+(-1)*e+u≤0 := by clear * - ;omega
  have f34L : (-3)+(-4)*dq5+e+(-1)*u≤0 := by clear * - ;omega
  have f35L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f35 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f37L : (-1)*cr≤0 := by clear * - crn;omega
  have f38L : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   rcases f38 with side0|side1|side2|side3|side4|side5|side6|side7|side8
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side8; omega -splitDisjunctions)))))))))
  have f39L : (-1)*mark≤0 := by clear * - markn;omega
  have f40L : (-1)*pure≤0 := by clear * - puren;omega
  have f41L : (-1)*out≤0 := by clear * - outn;omega
  have f42L : b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0 := by
   rcases f42 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side12; omega -splitDisjunctions)))))))))))))
  have f43L : (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0 := by
   rcases f43 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12|side13|side14|side15|side16
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side12; omega -splitDisjunctions))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side13; omega -splitDisjunctions)))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side14; omega -splitDisjunctions))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side15; omega -splitDisjunctions)))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side16; omega -splitDisjunctions)))))))))))))))))
  have f44L : (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-5)+r≤0 ∨ (7)+(-1)*r≤0 ∨ (1)+e≤0 ∨ (1)+(-1)*e≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ a≤0 ∨ (2)+(-1)*a≤0 ∨ (1)+(-1)*out≤0 := by
   rcases f44 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side10; omega -splitDisjunctions)))))))))))
  have f45L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f46L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f47L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f48L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f50L : (-1)*sy≤0 := by clear * - syLo;omega
  have f51L : (-1)+sy≤0 := by clear * - syHi;omega
  have f52L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f52 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f53L : (-1)*fer+r≤0 ∨ g≤0 ∨ (2)+(-1)*e≤0 ∨ e≤0 ∨ (-1)+(2)*g+i+(-1)*r≤0 ∨ (1)+(-1)*sy≤0 := by
   rcases f53 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f54L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f55L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f56L : (-1)*dq7+(2)*dq8≤0 := by clear * - ;omega
  have f57L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f59L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have f60L : (-1)*ch+(2)*dq9+w≤0 := by clear * - contact2;omega
  have badL : (1)+(48)*D+(-18)*b+ch+(13)*cr+(10)*dq3+(224)*dq4+(-4)*e+(-12)*g+(127)*i+(61)*k+(7)*mark+(6)*out+(6)*pure+(31)*r+(-132)*v+(-44)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq7RemL : (2)*dq7+fer+(-1)*r≤0 ∧ (-2)*dq7+(-1)*fer+r≤0 ∨ (1)+(2)*dq7+fer+(-1)*r≤0 ∧ (-1)+(-2)*dq7+(-1)*fer+r≤0 := by
   clear * -
   unfold dq7
   omega
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) shared1Table3 (_Ud 57 (_Ud 59 (_Uc 0x885) (_Ud 69 (_Ud 71 (_Ud 78 (_Uc 0x661e51375fe2cb3cee2cf0d4618aa3c4b129351fd59b7bccf878b2e0db6c8def73e6fd18a45db0d5018be3421da237bccf87dd4091863d134) (_Ud 60 (_Uc 0xbe3421dd834d1d25dd409186) (_Ud 72 (_Ud 77 (_Uc 0x40e347339d559b945d16b536def33e1c63b680cf9b176c353860384f40724fc3e3d087338dd87836e7b3327cfeb07081924) (_Ud 64 (_Ud 74 (_Uc 0x1eb6367832a6f8b066aac56671ad7e3799e4eede47db4583865fcc4a0468b4fef556c19537c5833554e3c756bf3db68b060c3c043fbc19537cd5589da27c756bf42bca732e0cf6fdb4583863e3d59b609defb75fcf373d6cf3b46ce203060a181293d11046108) (_Ud 70 (_Uc 0x2289ec6b0d55cbd21b58ace202eb1399c6379a15ef23eda2c1c320838cfe471cd33947d6bb1ceda27409f1d2e3cb833dbd9d04b068c7c1eb6843c956c13b44e7f583a30c562d4e2502315838585608c560f7a561052560f72564166230231583609582f5ac600d6bb355a27c74b8358bf23056b49a583062b0f5b3fbd2fb566c70b609c6f35e4c1d2062b1081655101794f4) (_Ud 51 (_Uc 0xd85416f56bb1cdcf3056f7fa9b62ed86a50c79fa10ed11a4a7d7ac4ebbba48e251031e8337b7ab5d8e6ef7fe92b119ff62ebad30960a1a2d3ebd3eb6f56bba656274957777bfcb8f8a45db0d4d18f41f05999c7d7b7ab5dd32b15a9c6f7f971fa49e86ce8258e41c6147a4e3fbdbd5aed4df609defb46cd4e329cdeff2e3e29176c3538642110d851c7948c7975aed59b497d17bfcb8f8a45db0d4c182053d09410d494c48e3b64e707975aec7377bff49588cffb175d6984b068d38faf471db271e5d6bba64d5538deffd248975a512c4a360e34a3d09410c49417349410b4940ef49410a494) (_Uc 0x7b1b7a6aac5671627538d6233fed62fc98ea7ceb48b070db0b7a9f3ab3692e3a5c7cf77e8b3a0960a18f3f2ceda23609d254c6cfeb578e7bb3cdc092863d3f37a9f38e6eb119ff62ebe3ab4eb274995964a1a2d3ebdbd4f9e99589d255ddf1d2e3e52b67412c1831e8b22102ccce3ebdbd4f9e9935562b538f1d225d6914b1217071651e938fef6f53e7537d8277bed1b3538ca73c74b8f67412c1a3210886c28e3ca463cba7ceacda4be8e3a5c7b3a0960b182053d09410d4943cff1238ed939c1e5d3e7566d25c74b93536c6cb409cff304b1107c3a79479fe2471db27383cb8e6f8e96de793e75a4583064f271f5e8e3b64e3cba7cf4c9aaa71e3a44bad2296242e0e30a3d09410c49417349410b4940ef49410a4940d74cc1b14cc1754cc1744cc)))) (_Uc 0x309))) (_Ud 97 (_Ud 77 (_Uc 0x1038d1ccc19566d4477bccf8718eda033e6c7f3db4583460384f40724fc) (_Ud 73 (_Uc 0x1987761dd7f7c0cf3b8b3c35186) (_Ud 64 (_Ud 63 (_Uc 0x4188dd7716532b15c02681bafeb5dd040cd16b5a458b4346952adc6f699804d0375fd3e7a0819a2d6b48b16868c28f3f2cee523688d82749531bdd4092062504352507c12504312505cd25042d25055525042925035d330f8f2ced82f688d82749531bdd4092063305d53305d133082d331083d6c6cf0654df160cd558ae015afc6f33c9ddb657b68b070c00faf066993554e38056bf42bd5e33eccf3f45af6d160e18129461084a0f4) (_Ud 65 (_Uc 0x1f9415839b9e60ae013cfd16bdb45828619bd655ab97a436a719e804f3f45af6d160b187c3d6f11edeb2ad5cbd21b58acf9b8046f33cd95eda2c1c30e33f91c734ce51f5aed47f447c73b689d027804b833dbd16b536d9d04b080c843c95728da0ee2308315888e23dbd62d4ea3fd5b008de679b2bdb4583062b17a33dee51b41dc461062b07bd2b08292b07b92b20b3118118ac1b04ac17ad63006b5da8fe88fca36d13c025c19ede8b5a9b6ce82583862b06d92b0f8421180384f4) (_Uc 0xf9286b7a9f3d5b169a436a718c76b119ff6373c028b5ad26960e187c52504352510daf5627cf56ac470097267c38c768b5ad2a963088c3a61486a38ed939f363cb8e6f0096de78f3f45ad3e75a4583464f09410c494901c4104625042d2503bd25042925035d3306c53305d53305d133082d3307c0384f4114518))) (_Uc 0x309)))) (_Ud 64 (_Ud 74 (_Uc 0x7f7832a6f8b066aac56a23ad7eb61b6573659edf073be1e793bbdb458446fc0cd5aa23ad7eb61b6573659edf073be1e7957b3fcc583865fcc4a046087f7aab60ca9be2c19aaa71a88eb5f9e5b0cf3f45af6d160f187804a5183d108) (_Ud 70 (_Uc 0x18964a5f56b44ea239a06796c3839e44f6c8def73e6e6cb3dbcff31611190876b8c460863207393214475b0e0e75dbd16b7c3c461863200bd321447839e2430d0318c81794f4) (_Ud 61 (_Uc 0x1d93ebdbd4f9e99538d447340c7f3536cf4367412c720e30a08149410d4949c7d7a38ed938f2e9f3d326aa9c6a238fe644bad2296242e0e34a2504312505cd25042d2503bd25042925035d3306c53305d53305d1331447839df070d0318cc) (_Ud 31 (_Ud 79 (_Uc 0x337b89e969a6b7acf8e6eb119ff62eba88eb61aaf68b59fe62c1c316de150231502d9b7bacda43639b9e511d6c355ed16b3fcc582c62a070b0a8118a8421c2a0462a070b2dbd71b521c461062a05b36f534f5aed59b538d027511cd031fcd4db67412c18315079f85408c542c474d79f0e23063150b11a421504315095588c08c541056abdb7aa419aaa71ac467fdac5f914471fccff334b068c542b36385a9c65b79fde782a1862a13eb0a8118a83e3c2a0462a0f3f435bd9c5cf9b1cdd4475b0cb6f3cabda2d67f98b068c541ece150231503e292821a92879fa1a8e3b64e7cd8f2e39ba88eb6196de7957b45acff3160e189410c49417349410b4940ef49410a494) (_Uc 0x10daf557b471d4bb4d6e533ab5623511d6c32e4cf8718ed16b3fcd52c601187502b99421e2d7494feb074518a42e4c2904629070b0a4118a41764a4e66edb1c2d25074418a43cfcf631ccd3eb58d97ab36a23dda68c5ad865c9f9aabda2d67f98b080c522c469085210c525dae2302314879f9ec69f5ac4c7d25511eed3462d57b1fccb931b2cff344b1507c3a714520247ad59b3fbd4e35e4d3bb130718a42afc290462935a7130118a44354b7199ead588d447d68d6c32e4cf8718ed16b3fcd52c6011874d2930)) (_Uc 0x7e50560e6e7982b511d6c33cfd16bdb4582c6))))) (_Uc 0x309)))))) (_Ud 73 (_Uc 0x1987944d2d7761cf3b8b3c35186) (_Ud 72 (_Uc 0x1c7bde29d4ce35e9d61391fca9ce451b258dc3e1c2ca1c8cceac6799c70759206e29a9ce451b258a06c38514a207ba867e504d47ab52d7338cf3b3dbcf11460963e1b111450b66b2ad338d6bb91908a3162d8f8888287c0f048814d48818f488403ad9d511fa64afbc754db3d0d9d04b1c838928f4556e4eaec1a68e57de3a7a1a48eb48a58e0b838a28f0) (_Ud 97 (_Uc 0x38f7bc53ab30ebd3ac26f81c8fe54e7228d92c6e1f0e1850e46675633d98783ad3477c0e838a6a739146c96281b0e1852881eea19f941351ead661d2d77c0cf3b3dbcf11460963e1b111650b66b2ad661df035aee464228c58b63e2224a1f03c122053522063d221000384f4007d7cea88fa9beb13b30e96bbe0679d9ede8d9c91e94fc533db91475172c403cdc7e8947e0abe7ad9fdf3aa23ea6fbdf68d9b30e57d94e6f81bc8ea6db3a0960f1910556e4eaec1a68ecc395f6f81bc8e7a1a48eb48a58e0b838c28f0) (_Uc 0x38f7bc53ab30f289af4eb09c8fe54e7228d92c6e1f0e1850f368cceac67b30f289c1d69a3d5b679dbc8ea6d9a367f9a258963e0e38a512038ae859d5ae7c3993e7f583838d48ceac67b30f289ca7685fae2a739146096242e1c28a501540f750c29541351cd5589d2d7804f3b3dbd1b345ad6914b1147c366142d98ccf56a527232458f077e9248e6d44e2224a0384f40f048814d48818f4881efcfafb8b14df837d6273ece01949eedf6cad2974a7d2479edd6914b147958fd1297d1e7d63b069a3c1beb139f6694bca2e8b5ca4e88fddbea6dc522ed86a88c781f83378ccf56a88f3dfc1ce88fc1def879e539cff31600930a0384f41efcfafb8333a9bf06fac4e7d9a88f293cf7e94ba53e923cf6f0779fe68962a7978fd1297d1e7cd47760d347837d6273ecd297945d16b949d11f536e29176c354063c0fc5a05ebb89f5ac946d6274b5e012e4d07740cd16bdb4583463e082b405d61aab1395f70096de857b657b68b058c9e0f8800abe7ad9fdf3aa23ea6fbdf68d995f6539c02d95a9b6ce8258386556e4eaec1a68e57dc02d959e86923ad2296382e0e2ca3c110))))) (_Ud 67 (_Uc 0x94bd5a0465f4f63b87b7a82333b5c68579e87163a527077e9248e4d18c81ce4c82954158bb79edf29b91b6ec5be163f9be1e8579e87163cf86b19835a4063200bd32083532252f5681197d3d8ee27d6333a526d71ac5e44bc1deec59fe70960c18c81ce4c82953eb199d2935dbe537236dd8b7c2c7f394fd21b7c3d0af3d0cff304b080c64017a64106a640f879baea7f7ac4a4d47f537e537236dd8b7c2e2cb836db237bdd0037c3c8ab3fcc12c2634e466e2c4a4d47f760d347762e2cb836db237bde81fe6696218f868f28f04e3d53dbd57b066537236dd8b7c2cafb913e7bf94fd0af3d0cff304b078c79fbb16f85a4b227823ded57b434c5a24647168) (_Uc 0x3d59d65174c6cb96cad4db41dd82b3d0f493fce22e58903e1d30a1cbcd47945d7a7306cf3b3dbd62fe99116b536c5db0d4d1950295627ce681ad865cddd6a6dca8683bb0567a1e927f9c45cb1207c3a7143978cce949bb0ebd39837775ca7e90dca8679da15ec15f4176c353c6542c13fbc6674a4d8cf761dc5742cd48b5e9e0db94fd21b22ac5db0d4f18cc60be2cf17c218cc1754cc1744cc761e618b3c330c633081ec6b252f761cd03bb8eee76c8def7950cf3b4c1cbf3176c353c6b04fef199d293633dd87715d0b36b8d7a7bb9e53f486c8ab176c353c632073932176f45ad5f0863200bd321d879862cf0c8318c85f1242e2e754c6c7f3536d7a79374926dfa1fe68962a1b0e96529948aaf60cad865cae2a73a2d7a49fe7496380f870a287bf1b3d57b0656bf5b0d7a7985dd22ae2c76cace3b0d4d19502a8cfef589f3a8fe3f9a9b6bd3c9ba4eb6e94fa317e8ff27f99258943a81438fef589f3a8feb5fad86bd3eb6694fc8fe54e745ad4dbd24ff324b1f0d8711296c155cfef199d8cf5afd21b715d0b3522d0af5e9d523409d29f8b1d29383bf49247290c660e3fbc66760bd47f5afd6c35e9e4d4c1fa453163a2d671d86a78c660baa660ba2663b16f85be0e1a063198a625060bceac678fe6a6db8ae859c1d6481e927f9c2588a230d1652884175c4b129351fe2cb5e9d613836db237bde44522ed86b18d870f2a7232b129351fd8cf8b2dc5742ce0eb4d1e0db6c8def7a1a49fe70962288c34894a2271488cce949c1dea3fb19f29da17eb8a9cfa49fe7496338f870c2940)))) (_Ud 59 (_Uc 0x885) (_Ud 63 (_Uc 0x1062eca206699567d0b3ab4e81fe6696238f8689286ebb80cd32b15a6363799fd67a19fe6696290f838a2a55b8dea8ff4ca6363799fd67a19fe6696290f838a297d3ebee238f2918f2ea3fd3298dd03fccd2c471f0d16512821a9283e09282189282e6928216929d6aca64d52bec8973fcc52c485c1c3942aaa384a08524a2107ad8d9e0ca9be2c19aab15ad7e3799e4eecff3160c197d3ebc19a64d5538d6bf42bd5e33eccff3160b18129461084a100305ee032ec192067f99a588e3e1a18a3c0f4072534) (_Ud 68 (_Uc 0x55f5d4f6306559f42cead37bed1b341dcff3160b18595400f8f566def352dd213fbfd1110719340384f4) (_Ud 66 (_Ud 77 (_Uc 0x175421d8277bccf873fac1d186) (_Ud 62 (_Uc 0xd851c734ce51f51fd11f1cee7bb7c4d02767412c1636c28e39a6728fa8fe88f8e76a71a04f295b3a2c1632c9f91c734ce51f51fd11f1ceda27409cb833dbd9d160c1918686c2b04617ac7334fad6495690d8e77e697067f98b050c3e158e975c40c8e76acfa167569f9a7f98b050c88e23dbd62d4ea3fd5a3799e3fcc58286400ac155f12fe6b17a31e4d47f1cefcd3fcc58286087bde2556d62f463c9a8fe39df9a5c19fe62c1830f0560f7a56019bf9644eea3fa23e39d8de6813ca56ce8b050cb21583dc958066ec2b20b351fd11f1ced02794ad9d160919642b06c12b00cd17aee2c600d47f946dd7f94ad0173ced11f3fcc58306590ac1b64ac0384f4) (_Uc 0xce4199853073d0e5471e4d2473fcc12c123005d4fef0657a7934ff326dfa2258ac6c3a494a6182e0cb19ee2ba16707592067f99a588e3e1a20a512910658cf94ed0bf5c54e73fcc12c721c20a5003dd4307c916cd655b2321fe62c5b1f110c50f81e091029a91031e9100709e83e49e7e86b7aacdc5a690db04e7cda4a7f98d968138a58ce3e1d30a1f149410d4941f049410c494901c4104625042d251087735e2d3609d253fac1d186250429251a23588d213ebe0df578c441863d07c470f5b837c70b5cbd487609c1d18641100))) (_Uc 0x3cdcf6359169a436b15a00680bb19e46dae27f9a258f0b874c283dd430f6358b159c589d1b3d70d2d740ce527447d9d160c183c122053522063d220f3f3d8d62c5671627494b933fcc6cb14b150d874a291c3cfcf63586aac5671627538cb6f42bcff3160b193c40045146276206562b5e9d613912a38f269239fe6496200f870b2a72320cac56c67c1d6481b8a67f98258a0b870929440f750c3d8d61aab97a436b159c589f5bf42bcb833fcc583067bcd2112c2193440104807b1dc06562b3e6d627d6ed307491cff3160b192c)))))) ⟨⟨⟨⟨⟨⟨(_w0 ii),⟨(_w0 bn),(_w18 bi)⟩⟩,⟨(_w0 vn),⟨(_w9 iv),(_w0 en)⟩⟩⟩,⟨⟨(_w12 eu),⟨(_w19 er),(_w20 er)⟩⟩,⟨(_w3 so),⟨(_w0 an),(_w0 zn)⟩⟩⟩⟩,⟨⟨⟨(_w21 gd),⟨(_w4 gd),(_w5 ord)⟩⟩,⟨(_w22 ord),⟨(_w23 lo),(_w24 lo)⟩⟩⟩,⟨⟨(_w76 u),⟨(_w6 u),(_w27 a)⟩⟩,⟨(_w7 a),⟨(_w26 gd),(_w41 ge gd)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w25 zz),⟨(_w42 f26),(_w109 high)⟩⟩,⟨(_w110 high),⟨(_w111 high),(_w112 high)⟩⟩⟩,⟨⟨(_w113 high ii iv vn),⟨f32L,f33L⟩⟩,⟨f34L,⟨f35L,(_w28 mr)⟩⟩⟩⟩,⟨⟨⟨f37L,⟨f38L,f39L⟩⟩,⟨f40L,⟨f41L,f42L⟩⟩⟩,⟨⟨f43L,⟨f44L,f45L⟩⟩,⟨⟨f46L,f47L⟩,⟨f48L,f50L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f51L,⟨f52L,f53L⟩⟩,⟨f54L,⟨f55L,f56L⟩⟩⟩,⟨⟨f57L,⟨(_w34 M w),f59L⟩⟩,⟨f60L,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,⟨(_w43 gecase),(_w0 rnon)⟩⟩,⟨badL,⟨(_w77 ii bi bn vn iv),syBitsL⟩⟩⟩,⟨⟨(_w37 u),⟨(_w10 a),dq6LoL⟩⟩,⟨⟨dq6HiL,dq6RemL⟩,⟨dq7RemL,(_w10 dq7)⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def sharedFinalTable0 : Lean.RArray ugQ.Formula := (_B 30 (_B 15 (_B 7 (_B 3 (_Y 0 _uf18 _uf19 _uf35) (_Q 3 _uf20 _uf30 _uf33 _uf36)) (_H 7 _uf37 _uf59 _uf165 _uf21 _uf22 _uf166 _uf167 _uf23)) (_B 22 (_B 18 (_Y 15 _uf38 _uf39 _uf40) (_Q 18 _uf41 _uf109 _uf42 _uf168)) (_H 22 _uf169 _uf170 _uf171 _uf46 _uf24 _uf25 _uf26 _uf88))) (_B 45 (_B 37 (_B 33 (_Y 30 _uf63 _uf64 _uf172) (_Q 33 _uf173 _uf65 _uf66 _uf283)) (_H 37 _uf284 _uf174 _uf43 _uf90 _uf285 _uf286 _uf76 _uf77)) (_W 45 _uf223 (_ud (_ul (_a (_n 1) _v3) (_n 0)) (_ul _em3 (_n 0))) _uf175 _uf416 _uf402 _uf176 _uf177 _uf287 _uf413 _uf417 _uf91 _uf178 _uf60 _uf288 _uf179 _uf180)))
private def sharedFinalTable1 : Lean.RArray ugQ.Formula := (_B 38 (_B 19 (_B 9 (_B 4 (_Q 0 _uf18 _uf19 _uf35 _uf20) (_B 6 (_P 4 _uf30 _uf33) (_Y 6 _uf36 _uf37 _uf21))) (_B 14 (_B 11 (_P 9 _uf22 _uf44) (_Y 11 _uf78 _uf23 _uf38)) (_B 16 (_P 14 _uf39 _uf40) (_Y 16 _uf41 _uf42 _uf181)))) (_B 28 (_B 23 (_Q 19 _uf182 _uf183 _uf79 _uf80) (_B 25 (_P 23 _uf81 _uf184) (_Y 25 _uf185 _uf82 _uf46))) (_B 33 (_B 30 (_P 28 _uf24 _uf25) (_Y 30 _uf26 _uf88 _uf63)) (_B 35 (_P 33 _uf64 _uf106) (_Y 35 _uf93 _uf94 _uf65))))) (_B 57 (_B 47 (_B 42 (_Q 38 _uf66 _uf110 _uf111 _uf112) (_B 44 (_P 42 _uf113 _uf114) (_Y 44 _uf83 _uf84 _uf43))) (_B 52 (_B 49 (_P 47 _uf186 _uf45) (_Y 49 _uf115 _uf187 _uf76)) (_B 54 (_P 52 _uf414 _uf289) (_Y 54 _uf416 _uf290 _uf188)))) (_B 67 (_B 62 (_B 59 (_P 57 _uf85 _uf189) (_Y 59 _uf277 _uf135 _uf87)) (_B 64 (_P 62 _uf61 _uf86) (_Y 64 _uf417 _uf92 _uf91))) (_B 72 (_B 69 (_P 67 _uf116 _uf62) (_Y 69 _uf95 _uf96 _uf117)) (_B 74 (_P 72 (_ud (_ul (_a (_n (-23)) _v4) (_n 0)) (_ul (_a (_n 24) _em2) (_n 0))) (_ud (_ul (_a (_n (-24)) _v4) (_n 0)) (_ul (_a (_n 25) _em2) (_n 0)))) (_Y 74 (_ud (_ul (_a (_n (-5)) _v29) (_n 0)) (_ul (_a (_n 6) _em58) (_n 0))) (_ud (_ul (_a (_n (-12)) _v10) (_n 0)) (_ul (_a (_n 13) _em4) (_n 0))) (_ud (_ul (_a (_n (-5)) _v23) (_n 0)) (_ul (_a (_n 6) _em21) (_n 0)))))))))
private def sharedFinalTable2 : Lean.RArray ugQ.Formula := (_B 19 (_B 9 (_B 4 (_Q 0 _uf18 _uf19 _uf20 _uf30) (_B 6 (_P 4 _uf33 _uf59) (_Y 6 _uf21 _uf22 _uf44))) (_B 14 (_B 11 (_P 9 _uf190 _uf191) (_Y 11 _uf23 _uf192 _uf193)) (_B 16 (_P 14 _uf194 _uf195) (_Y 16 _uf196 _uf197 _uf198)))) (_B 28 (_B 23 (_Q 19 _uf46 _uf24 _uf25 _uf26) (_B 25 (_P 23 _uf88 _uf106) (_Y 25 _uf278 _uf107 _uf291))) (_B 33 (_B 30 (_P 28 _uf292 _uf199) (_Y 30 _uf279 _uf45 _uf90)) (_B 35 (_P 33 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 886197960 _v12)) _em227) (_m 29009481 _v16)) (_m 373373934 _v17)) (_m 170960000 _v22)) (_m 4225927008 _v24)) _em230) _em231) (_m 2405928125 _v0)) (_m 1130744506 _v3)) (_m 153185516 _v18)) (_m 187600720 _v20)) (_m 199762774 _v19)) (_m 596444673 _v4)) _em238) _em239) (_n 0)) _uf92) (_Y 35 _uf297 _uf280 _uf281)))))
private def sharedFinalTable3 : Lean.RArray ugQ.Formula := (_B 49 (_B 24 (_B 12 (_B 6 (_B 3 (_Y 0 _uf18 _uf19 _uf35) (_Y 3 _uf20 _uf30 _uf61)) (_B 9 (_Y 6 _uf33 _uf36 _uf37) (_Y 9 _uf21 _uf22 _uf44))) (_B 18 (_B 15 (_Y 12 _uf200 _uf78 _uf23) (_Y 15 _uf38 _uf39 _uf40)) (_B 21 (_Y 18 _uf133 _uf41 _uf109) (_Y 21 _uf42 _uf201 _uf79)))) (_B 36 (_B 30 (_B 27 (_Y 24 _uf80 _uf81 _uf202) (_Y 27 _uf203 _uf204 _uf205)) (_B 33 (_Y 30 _uf206 _uf207 _uf82) (_Y 33 _uf46 _uf24 _uf86))) (_B 42 (_B 39 (_Y 36 _uf25 _uf26 _uf88) (_Y 39 _uf208 _uf209 _uf415)) (_B 45 (_Y 42 _uf63 _uf64 _uf93) (_Q 45 _uf94 _uf107 _uf65 _uf66))))) (_B 74 (_B 61 (_B 55 (_B 52 (_Y 49 _uf110 _uf293 _uf111) (_Y 52 _uf112 _uf117 _uf113)) (_B 58 (_Y 55 _uf114 _uf223 _uf405) (_Y 58 _uf43 _uf45 _uf84))) (_B 67 (_B 64 (_Y 61 _uf210 _uf406 _uf211) (_Y 64 _uf77 _uf85 _uf408)) (_B 70 (_Y 67 _uf282 _uf294 _uf212) (_Q 70 _uf83 _uf295 _uf135 _uf213)))) (_B 86 (_B 80 (_B 77 (_Y 74 _uf214 _uf215 _uf216) (_Y 77 _uf115 _uf217 _uf218)) (_B 83 (_Y 80 _uf219 _uf220 _uf409) (_Y 83 _uf296 _uf221 _uf222))) (_B 92 (_B 89 (_Y 86 _uf410 _uf411 _uf87) (_Y 89 (_ul (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 886197960 _v12)) _em227) (_m 29009481 _v16)) (_m 373373934 _v17)) (_m 170960000 _v24)) (_m 4225927008 _v25)) _em230) _em231) (_m 2405928125 _v0)) (_m 1130744506 _v3)) (_m 153185516 _v18)) (_m 187600720 _v20)) (_m 199762774 _v19)) (_m 596444673 _v4)) _em238) _em239) (_n 0)) _uf134 _uf297)) (_B 95 (_Y 92 _uf116 _uf60 _uf62) (_Q 95 _uf412 _uf108 _uf95 _uf96))))))
private theorem e8SharedRateFinal
 (ft:EFrame false 3 2 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (limit:g=8 → 8≤r → w≤r+4+i)
 (mm:Mid72 i k r e w g a M)
 (crn:0≤cr)
 (cre:0<g → e=1 → 0<a → i=0 → v=0 → 1≤cr)
 (markn:0≤mark)
 (puren:0≤pure)
 (outn:0≤out)
 (ma1:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤mark)
 (pu1:i=0 → v=0 → k=7 → r=7 → e=1 → w=12 → g=8 → a=3 → 1≤pure)
 (ou1:k=7 → r=6 → e=0 → g=8 → a=1 → 1≤out)
 (fct:a+M=2*fer+sy)
 (ferLo:-i≤fer)
 (ferPar:fer%2=e)
 (ferHi:fer≤r)
 (syLo:0≤sy)
 (syHi:sy≤1)
 (sy0:fer<r → 0<g → e=0 → r<2*g → sy=0)
 (sy1:fer<r → 0<g → e=1 → r<2*g+i-1 → sy=1)
 (contact1:min (M+w+fer-a-g+((r-fer)/2-((r-fer)/2)%2)) (2*r-e-a)≤ch)
 (contact2:M-(M-w)%2≤ch) :
 0≤(2405928125)*i+(-153185516)*b+(-2199133944)*v+(1130744506)*k+(596444673)*r+(-163895825)*e+(-843997431)*w+(-221549490)*g+(85480000)*(a-a%2)+(221549490)*(4*D)+(264120438)*(g-g%16)+(373373934)*cr+(153185516)*mark+(199762774)*pure+(187600720)*out+(29009481)*ch := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd
 obtain ⟨mr,mo,mt,me,mz⟩:=mm
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have sm:=msm g0
  have thr:=mth g0
  simp only [g0,lt_self_iff_false,if_false] at bad
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(z)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(e+(-1)*u)/4
  let dq7:ℤ:=(fer)/2
  let dq8:ℤ:=((-1)*fer+r)/2
  let dq9:ℤ:=(dq8)/2
  let dq10:ℤ:=(M+(-1)*w)/2
  let dq11:ℤ:=(g)/8
  have f33L : (-1)*cr≤0 := by clear * - crn;omega
  have f34L : (-1)*mark≤0 := by clear * - markn;omega
  have f35L : (-1)*pure≤0 := by clear * - puren;omega
  have f36L : (-1)*out≤0 := by clear * - outn;omega
  have f37L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f38L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f39L : (2)*dq7+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f40L : (-2)*dq7+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f42L : (-1)*sy≤0 := by clear * - syLo;omega
  have f43L : (-1)+sy≤0 := by clear * - syHi;omega
  have f49L : (-1)*ch+(2)*dq10+w≤0 := by clear * - contact2;omega
  have badL : (1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq3+(4225927008)*dq5+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0 := by
   clear * - bad g0
   omega -splitDisjunctions
  have rBitsL : v≤0 ∧ (-1)*v≤0 ∨ (2)+(-1)*r≤0 := by
   clear * - vn iv ii z3
   rcases eq_or_lt_of_le vn with h|h
   ·omega
   ·have eq:v=1:=by omega
    have zz:=z3 eq
    omega
  have dq7LoL : (2)*dq7+(-1)*fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7HiL : (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  have dq7RemL : (2)*dq7+(-1)*fer≤0 ∧ (-2)*dq7+fer≤0 ∨ (1)+(2)*dq7+(-1)*fer≤0 ∧ (-1)+(-2)*dq7+fer≤0 := by
   clear * -
   unfold dq7
   omega
  exact _uP (_B 32 (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) (_L dq11)) sharedFinalTable0 (_Uc 0x30f4f450cf636f9d14f321c6bf629deeb44ed063923f5d30da312b271e0c6671407a9403a8eeecc1d5be811a5967b9a27716f94df22dc4d0cc56f1d69a49d8f7f1996545ce4bb87010c9a9d36e9fb2f727d96d6829d39f173a026965bdd689ddddf16f94dfa692763dfc6680c40f4f323e5033cfc6bf67ef5cf8b8d13b8b7ca6fd3493b1f8319d3e2bcc4f61830a3cdc8637b9d9fb8b9f5cbbbbd0134c4e2e3453d7f3510d13b8b7ca6fd3493b1fc38cfd81bc207b12625ac843c1861038d4badc977020218982f0e0320756f9d14f321d94b74fd97bd71e4fb7b8d1733dcd08344edee75a1e2df29bf4d24ec7e0c6690c546c3d3d08f323dd4b1afe4f78a8d4cf67ad0034b2cf737bad13b8b7ca6fd3493b1efe334462d00f5280cca93d08f0502189c) ⟨⟨⟨⟨⟨(_w0 ii),⟨(_w0 bn),(_w18 bi)⟩⟩,⟨⟨(_w0 vn),(_w9 iv)⟩,⟨(_w12 eu),(_w19 er)⟩⟩⟩,⟨⟨⟨(_w20 er),(_w0 rn)⟩,⟨(_w99 ki),(_w3 so)⟩⟩,⟨⟨(_w0 an),(_w21 zd)⟩,⟨(_w4 zd),(_w5 ord)⟩⟩⟩⟩,⟨⟨⟨(_w22 ord),⟨(_w23 lo),(_w24 lo)⟩⟩,⟨⟨(_w6 u),(_w27 a)⟩,⟨(_w7 a),(_w61 g)⟩⟩⟩,⟨⟨⟨(_w100 g0),(_w25 g0)⟩,⟨(_w101 wi),(_w28 mr)⟩⟩,⟨⟨f33L,f34L⟩,⟨f35L,f36L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f37L,⟨f38L,f39L⟩⟩,⟨⟨f40L,f42L⟩,⟨f43L,(_w34 M w)⟩⟩⟩,⟨⟨⟨f49L,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨⟨_Tu,badL⟩,⟨(_w49 ii bi bn vn iv),rBitsL⟩⟩,⟨⟨(_w37 u),dq7LoL⟩,⟨dq7HiL,dq7RemL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·skip
  have cPaid : cr≥(if 0<g ∧ e=1 ∧ 0<a ∧ i=0 ∧ v=0 then 1 else 0) := by
   split
   ·rename_i h;exact cre h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
   ·exact crn
  have enon: 0≤e := en
  have f23 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f26 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f39 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(u)/4
  let dq5:ℤ:=(g)/16
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f26L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f26 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f28L : (-1)*cr≤0 := by clear * - crn;omega
  have f29L : (-1)*mark≤0 := by clear * - markn;omega
  have f30L : (-1)*pure≤0 := by clear * - puren;omega
  have f31L : (-1)*out≤0 := by clear * - outn;omega
  have f32L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f33L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f34L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f35L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f36L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f37L : (-1)*sy≤0 := by clear * - syLo;omega
  have f38L : (-1)+sy≤0 := by clear * - syHi;omega
  have f39L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f39 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f40L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f41L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f42L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f44L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have cPaidL : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   clear * - cPaid
   split at cPaid <;> omega
  have badL : (1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq3+(4225927008)*dq5+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have splitInt0L : (-23)+r≤0 ∨ (24)+(-1)*r≤0 := by
   clear * -
   omega
  have splitInt2L : (-24)+r≤0 ∨ (25)+(-1)*r≤0 := by
   clear * -
   omega
  have splitInt4L : (-12)+u≤0 ∨ (13)+(-1)*u≤0 := by
   clear * -
   omega
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) sharedFinalTable1 (_Ud 46 (_Uc 0x35d7411c11086) (_Ud 49 (_Uc 0x40f4b4fce132eeec7be2ed8fe7a841b43e9d3a09e7c1a54ec19a01e20223103d2d3f384cbbbb1ef8bb63f9ea106d0fa74e8279f06953b067177c5d680782404c62b363eb09977764dd8f7c5da1f4e9d0034a9d8331bed00f1029e800423f868e2b63eb09977764dd8f7c5da1f4e9d0034a9d8331bee2ef8bad00f04813df58339061a40a2b082266291c265ddf1b9f2dd8f9f1d4d37c5da1f4e9d2a760cdb33408d00f3e0c520426dee66f60c4ca208998a47099777c6e7cb763e7c7534df17687d3a74a9d8336ccd0238bbe2eb3e51207706aa86f60c50a2b08150f099777c6dd8f83dcfd37c5da1f4e9d2a760cdb33408d00f3e0c520426dee66f60c44a20543c265ddf1b763e0f73f4df17687d3a74a9d8336ccd0238bbe2eb3e51207706aa86f60c48a2b0c02d00b51a02191a010d1a0e80b34b0) (_Ud 55 (_Uc 0x1f1b765dbcf934eef3408c291860b34b0) (_Ud 26 (_Uc 0x10d) (_Ud 26 (_Uc 0x38f4b4fce13f2d8fe7a841a09e7c88050c32dd3e7c9bb7e5d9752bd00b6c7f3dd79eef7436c6fb403c9204ce567607f0c9e50ea7a5dba4ddbf2d8fe7baf1dde777ba1b637da1c6805a01e0902e3a9ff87b0c9e5250386e34fcc9bb7e5d9752bd00b6c7f5df3f4ef2747177c5d6807b2408abecb74fe1940a4c0ac0864e8) (_Uc 0xd7784fcd5bf575a75e8119f867c88050ce8f4b7d613f3173a0267e1a01f049ca9690388060c2ce9c84449a86426afa9f3f09f1b408dd937e500f807d207100b182cd2c0e018fac2764df9bc1c6fb403c40a7a00108fe1a20a330753d2cd7726edf9765d4af402e6df427d0775add00f100d18f3735dc9bb7e5d97ab7eaeb52dd3af408d4af402e1e3427d6b7403c40406341d1e96fa9376fcbb2ea57a017173a0267e1ad6e807c1272a5a40e202030b3a721904449a8e9f54ebc9bb7c6d023764df9765e01f481f5f7835ef03703e4e330ace47b86ff3ade373ca3802cd2c063ea4ddbb26fcbb2ea57a017783ad6e37da01e204ce567607f0d185198560e1b8c523420e14f96fca01f3e3a9a67c18a4084dbdccdec1859439133148d08326ee7cb7e67c7534cf83835ef03d7cdb335add00fa5fe5b5bb91c5207706aa85dc1881c560e3d2c7f784fca01f07b9fa67c18a4084dbdccdec18494387f726edf1b3cfdf983dcfd3d7bd4af402d6b73e45207706aa85dc18694166960c3da8608c38f4b2a1e143cefcc1ee7e9bb2ea57c5df175ddfe8059f28903b8355437b061e51393e987c08c4e0e2a1e143d6fcc1ee7e9d5ced65ad6f77fa01777db06e7c8a40ee0d550bb830f289c463c27046272ae7463d0835a6c451062707150e513bb1f07b9fa7573ebd6d65ad6f3e7b06777db06e7c8a40ee0d550bb830f290c3c0ac300b402d468)))))) ⟨⟨⟨⟨⟨⟨(_w0 ii),(_w0 bn)⟩,⟨(_w18 bi),(_w0 vn)⟩⟩,⟨⟨(_w9 iv),(_w12 eu)⟩,⟨(_w19 er),⟨(_w20 er),(_w3 so)⟩⟩⟩⟩,⟨⟨⟨(_w0 an),(_w0 zn)⟩,⟨(_w4 gd),⟨(_w5 ord),(_w22 ord)⟩⟩⟩,⟨⟨(_w23 lo),(_w24 lo)⟩,⟨(_w6 u),⟨(_w7 a),(_w102 u)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w103 u),(_w26 gd)⟩,⟨(_w41 ge gd),(_w25 zz)⟩⟩,⟨⟨(_w42 f23),(_w104 far)⟩,⟨(_w105 far),⟨f26L,(_w28 mr)⟩⟩⟩⟩,⟨⟨⟨f28L,f29L⟩,⟨f30L,⟨f31L,f32L⟩⟩⟩,⟨⟨f33L,f34L⟩,⟨f35L,⟨f36L,f37L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f38L,f39L⟩,⟨f40L,f41L⟩⟩,⟨⟨f42L,f44L⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,(_w43 gecase)⟩⟩⟩,⟨⟨(_w0 enon),cPaidL⟩,⟨badL,⟨(_w50 ii bi bn vn iv),(_w49 ii bi bn vn iv)⟩⟩⟩⟩,⟨⟨⟨syBitsL,(_w10 a)⟩,⟨dq6HiL,⟨dq6RemL,(_w27 dq7)⟩⟩⟩,⟨⟨splitInt0L,splitInt2L⟩,⟨(_w198 dq7),⟨splitInt4L,(_w198 u)⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·skip
  let dq0:ℤ:=(g)/8
  let dq1:ℤ:=(a)/2
  let dq2:ℤ:=(n)/2
  let dq3:ℤ:=(g)/16
  let dq4:ℤ:=(fer)/2
  let dq5:ℤ:=(M+(-1)*w)/2
  let dq6:ℤ:=((-1)*e+r)/2
  let dq7:ℤ:=(z)/8
  have f16L : u≤0 := by clear * - near;omega
  have f20L : (-1)*cr≤0 := by clear * - crn;omega
  have f21L : (-1)*mark≤0 := by clear * - markn;omega
  have f22L : (-1)*pure≤0 := by clear * - puren;omega
  have f23L : (-1)*out≤0 := by clear * - outn;omega
  have f24L : (-1)*fer+(-1)*i≤0 := by clear * - ferLo;omega
  have f25L : (2)*dq4+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f27L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have f29L : (-1)*ch+(2)*dq5+w≤0 := by clear * - contact2;omega
  have badL : (1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq1+(4225927008)*dq3+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have dq4HiL : (-1)+(-2)*dq4+fer≤0 := by
   clear * -
   unfold dq4
   omega
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_B 24 (_H 16 ch cr mark pure out dq0 dq1 dq2) (_B 28 (_Q 24 dq3 dq4 dq5 dq6) (_L dq7)))) sharedFinalTable2 (_Uc 0x4c515c9af74bc697954e7dfabcd0b7abbd2a3a8ecf5f766c510f706aa85dc167153103f26bdc4b1a5e7df9f6e2bb4c0d2a3a8ecf5f766c510f706aa85dc166943e111a3a4c40fc81b8ade2b3712c697abcd58b41dea3b3d7eacbab1d2a3766c510f055a40af60b40a110528ae40dc56f159ba5e34bcaa7579a16f577a5476ffa55ec1db88eecd8221db703aa3b86d12bc207e40dc56f159b8966edb88e6f3cfb715da6069519ebf2a7bb362886136f7337b05a054c40fc81b8ade2b3712cddb711cde79f6e2bb4a8cf5f419e54f766cd10c9701ace7f08a050883e10028a9726bdd2f1a5e7dfbc2eaef4a8e7d7884dc473d7e54f766c510c26dee66f60b3caf081f935ee259bb6e239bcf3efcfb715da6069519ebf2a7bb362886136f7337b059e50f84468e828a97206e2b78acdc4b1a5ef0b9f5e213711cf5fab2eac74a8e54f766c510f7403d2ef60b44a11078) ⟨⟨⟨⟨⟨(_w0 ii),(_w0 bn)⟩,⟨(_w0 vn),(_w9 iv)⟩⟩,⟨⟨(_w12 eu),(_w0 rn)⟩,⟨(_w3 so),⟨(_w0 an),(_w0 zn)⟩⟩⟩⟩,⟨⟨⟨(_w21 gd),(_w4 gd)⟩,⟨(_w5 ord),⟨(_w7 a),(_w6 n)⟩⟩⟩,⟨⟨(_w26 gd),(_w106 ge gd)⟩,⟨f16L,⟨(_w107 near),(_w108 near)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w28 mr),f20L⟩,⟨f21L,f22L⟩⟩,⟨⟨f23L,f24L⟩,⟨f25L,⟨f27L,(_w34 M w)⟩⟩⟩⟩,⟨⟨⟨f29L,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨badL,(_w50 ii bi bn vn iv)⟩,⟨(_w134 en eu),⟨(_w27 a),dq4HiL⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·skip
  have f26 : 0 ≤ e+(-v) := by clear * - ve iv ii en vn;first | omega | (by_contra! tmp;have a0:=ve (by omega);omega)
  have f35 : (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 7+(-r) ∨ 0 ≤ 4+i+r+(-w)))) := by clear * - limit;first | omega | (by_contra! tmp;have a0:=limit (by omega) (by omega);omega)
  have f38 : (0 ≤ (-g) ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-a) ∨ (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ 0 ≤ (-1)+cr)))))))) := by clear * - cre;first | omega | (by_contra! tmp;have a0:=cre (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f42 : (0 ≤ (-b) ∨ (0 ≤ (-2)+b ∨ (0 ≤ 5+(-k) ∨ (0 ≤ (-7)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ 12+(-w) ∨ (0 ≤ (-14)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 3+(-a) ∨ (0 ≤ (-5)+a ∨ 0 ≤ (-1)+mark)))))))))))) := by clear * - ma1;first | omega | (by_contra! tmp;have a0:=ma1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f43 : (0 ≤ (-1)+(-i) ∨ (0 ≤ (-1)+i ∨ (0 ≤ (-1)+(-v) ∨ (0 ≤ (-1)+v ∨ (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 6+(-r) ∨ (0 ≤ (-8)+r ∨ (0 ≤ (-e) ∨ (0 ≤ (-2)+e ∨ (0 ≤ 11+(-w) ∨ (0 ≤ (-13)+w ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ 2+(-a) ∨ (0 ≤ (-4)+a ∨ 0 ≤ (-1)+pure)))))))))))))))) := by clear * - pu1;first | omega | (by_contra! tmp;have a0:=pu1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f44 : (0 ≤ 6+(-k) ∨ (0 ≤ (-8)+k ∨ (0 ≤ 5+(-r) ∨ (0 ≤ (-7)+r ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-1)+e ∨ (0 ≤ 7+(-g) ∨ (0 ≤ (-9)+g ∨ (0 ≤ (-a) ∨ (0 ≤ (-2)+a ∨ 0 ≤ (-1)+out)))))))))) := by clear * - ou1;first | omega | (by_contra! tmp;have a0:=ou1 (by omega) (by omega) (by omega) (by omega) (by omega);omega)
  have f52 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-1)+e ∨ (0 ≤ (-1)+(-e) ∨ (0 ≤ (-2)*g+r ∨ 0 ≤ (-sy)))))) := by clear * - sy0;first | omega | (by_contra! tmp;have a0:=sy0 (by omega) (by omega) (by omega) (by omega);omega)
  have f53 : (0 ≤ fer+(-r) ∨ (0 ≤ (-g) ∨ (0 ≤ (-2)+e ∨ (0 ≤ (-e) ∨ (0 ≤ 1+(-2)*g+(-i)+r ∨ 0 ≤ (-1)+sy))))) := by clear * - sy1;first | omega | (by_contra! tmp;have a0:=sy1 (by omega) (by omega) (by omega) (by omega);omega)
  have gecase: 0<g := by omega
  let dq0:ℤ:=((-1)*e+r)/2
  let dq1:ℤ:=(g)/8
  let dq2:ℤ:=(u)/2
  let dq3:ℤ:=(a)/2
  let dq4:ℤ:=(g)/16
  let dq5:ℤ:=(e+(-1)*u)/4
  let dq6:ℤ:=(fer)/2
  let dq7:ℤ:=((-1)*fer+r)/2
  let dq8:ℤ:=(dq7)/2
  let dq9:ℤ:=(M+(-1)*w)/2
  let dq10:ℤ:=(z)/8
  have f32L : v≤0 ∨ (-1)+a≤0 := by clear * - high ii iv vn;omega
  have f35L : (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-7)+r≤0 ∨ (-4)+(-1)*i+(-1)*r+w≤0 := by
   rcases f35 with side0|side1|side2|side3
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (by clear * - side3; omega -splitDisjunctions))))
  have f37L : (-1)*cr≤0 := by clear * - crn;omega
  have f38L : g≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ a≤0 ∨ (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (1)+(-1)*cr≤0 := by
   rcases f38 with side0|side1|side2|side3|side4|side5|side6|side7|side8
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side8; omega -splitDisjunctions)))))))))
  have f39L : (-1)*mark≤0 := by clear * - markn;omega
  have f40L : (-1)*pure≤0 := by clear * - puren;omega
  have f41L : (-1)*out≤0 := by clear * - outn;omega
  have f42L : b≤0 ∨ (2)+(-1)*b≤0 ∨ (-5)+k≤0 ∨ (7)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ (-12)+w≤0 ∨ (14)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-3)+a≤0 ∨ (5)+(-1)*a≤0 ∨ (1)+(-1)*mark≤0 := by
   rcases f42 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side12; omega -splitDisjunctions)))))))))))))
  have f43L : (1)+i≤0 ∨ (1)+(-1)*i≤0 ∨ (1)+v≤0 ∨ (1)+(-1)*v≤0 ∨ (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-6)+r≤0 ∨ (8)+(-1)*r≤0 ∨ e≤0 ∨ (2)+(-1)*e≤0 ∨ (-11)+w≤0 ∨ (13)+(-1)*w≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ (-2)+a≤0 ∨ (4)+(-1)*a≤0 ∨ (1)+(-1)*pure≤0 := by
   rcases f43 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10|side11|side12|side13|side14|side15|side16
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side10; omega -splitDisjunctions))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side11; omega -splitDisjunctions)))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side12; omega -splitDisjunctions))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side13; omega -splitDisjunctions)))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side14; omega -splitDisjunctions))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side15; omega -splitDisjunctions)))))))))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side16; omega -splitDisjunctions)))))))))))))))))
  have f44L : (-6)+k≤0 ∨ (8)+(-1)*k≤0 ∨ (-5)+r≤0 ∨ (7)+(-1)*r≤0 ∨ (1)+e≤0 ∨ (1)+(-1)*e≤0 ∨ (-7)+g≤0 ∨ (9)+(-1)*g≤0 ∨ a≤0 ∨ (2)+(-1)*a≤0 ∨ (1)+(-1)*out≤0 := by
   rcases f44 with side0|side1|side2|side3|side4|side5|side6|side7|side8|side9|side10
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side5; omega -splitDisjunctions)))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side6; omega -splitDisjunctions))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side7; omega -splitDisjunctions)))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side8; omega -splitDisjunctions))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side9; omega -splitDisjunctions)))))))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side10; omega -splitDisjunctions)))))))))))
  have f45L : (-1)*M+(-1)*a+(2)*fer+sy≤0 := by clear * - fct;omega
  have f46L : M+a+(-2)*fer+(-1)*sy≤0 := by clear * - fct;omega
  have f47L : (2)*dq6+e+(-1)*fer≤0 := by clear * - ferPar;omega
  have f48L : (-2)*dq6+(-1)*e+fer≤0 := by clear * - ferPar;omega
  have f49L : fer+(-1)*r≤0 := by clear * - ferHi;omega
  have f50L : (-1)*sy≤0 := by clear * - syLo;omega
  have f51L : (-1)+sy≤0 := by clear * - syHi;omega
  have f52L : (-1)*fer+r≤0 ∨ g≤0 ∨ (1)+(-1)*e≤0 ∨ (1)+e≤0 ∨ (2)*g+(-1)*r≤0 ∨ sy≤0 := by
   rcases f52 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f53L : (-1)*fer+r≤0 ∨ g≤0 ∨ (2)+(-1)*e≤0 ∨ e≤0 ∨ (-1)+(2)*g+i+(-1)*r≤0 ∨ (1)+(-1)*sy≤0 := by
   rcases f53 with side0|side1|side2|side3|side4|side5
   ·exact (Or.inl (by clear * - side0; omega -splitDisjunctions))
   ·exact (Or.inr (Or.inl (by clear * - side1; omega -splitDisjunctions)))
   ·exact (Or.inr (Or.inr (Or.inl (by clear * - side2; omega -splitDisjunctions))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side3; omega -splitDisjunctions)))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - side4; omega -splitDisjunctions))))))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - side5; omega -splitDisjunctions))))))
  have f54L : (2)*dq7+fer+(-1)*r≤0 := by clear * - ;omega
  have f55L : (-1)+(-2)*dq7+(-1)*fer+r≤0 := by clear * - ;omega
  have f56L : (-1)*dq7+(2)*dq8≤0 := by clear * - ;omega
  have f57L : (-1)+dq7+(-2)*dq8≤0 := by clear * - ;omega
  have f59L : M+(-1)*a+(-1)*ch+(2)*dq8+fer+(-1)*g+w≤0 ∨ (-1)*a+(-1)*ch+(-1)*e+(2)*r≤0 := by clear * - contact1;omega
  have badL : (1)+(886197960)*D+(-153185516)*b+(29009481)*ch+(373373934)*cr+(170960000)*dq3+(4225927008)*dq4+(-163895825)*e+(-221549490)*g+(2405928125)*i+(1130744506)*k+(153185516)*mark+(187600720)*out+(199762774)*pure+(596444673)*r+(-2199133944)*v+(-843997431)*w≤0 := by
   clear * - bad
   omega -splitDisjunctions
  have syBitsL : sy≤0 ∧ (-1)*sy≤0 ∨ (-1)+sy≤0 ∧ (1)+(-1)*sy≤0 := by
   clear * - syLo syHi
   omega
  have dq6LoL : (2)*dq6+(-1)*fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6HiL : (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  have dq6RemL : (2)*dq6+(-1)*fer≤0 ∧ (-2)*dq6+fer≤0 ∨ (1)+(2)*dq6+(-1)*fer≤0 ∧ (-1)+(-2)*dq6+fer≤0 := by
   clear * -
   unfold dq6
   omega
  exact _uP (_B 16 (_W 0 i b v k r e w g a z u n D fer M sy) (_W 16 ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10)) sharedFinalTable3 (_Ud 60 (_Ud 68 (_Ud 55 (_Ud 58 (_Uc 0x3e1) (_Ud 72 (_Uc 0x157bbb3ed9fac6e79dbb461a0c3403ebee161cff7345ebd5ec168c5ac767a1a48e2cda259fbe28755ec1c714eca24777ddc851b45ebd590d68966cb0e49cbf83892a71f5e59223dcb1f9a4efda2f68ad5cf225f80b31a7bf82e60e34a764fafb868c0bb93bf68bda2b573cf43491f80a5992b10f15ec1c69410691809e91832091809c91821c91809a9180ca9180bc9188055eeecfbe469dfaf06308a32680589900c899008899005e990b1ba77f1118c218c640bd28a2fe624823043fbd55b47535f5ccc5833557bbb3eb638d0e797833d5c593c61e021d4c0fef2c39fae662c1ac7e801ac76696c7663cc035d787ebff389b421bd96cf182094016c491044b02a14a0122421db37075637635e2f3dd40924647004d3b118) (_Ud 71 (_Uc 0xeb4a37dc2b783abc1a32eaca259e795e135ec1c414aadcf84c78ade0eaf067a1a48fc052cc958878af60e28a3b1d945f372146409af57c090d68966cb0e49cbf83892a71f5e66ee58fd3bf075783257d5944b3cf2bc26bd838a29d93ebcd1488ce1dc9df83abc1a32eaca259e795e135ec1c59410691809e91832091809c91821c91809a9180ca9180bc9180589900c899008899005e990ec9f5e66ee4efe223e0495f56512cf3caf09af60e24a3210017a5141cbfe6e340ead8e3439e3ecc25164a1821d4c0feff8b998b06b1fa006681d5b1cc034eec254ffc593460825005b1244102a14a004d3b118) (_Uc 0x12a946fb9b3f8246bbcb55944b3cf2bc26bd838828c0f28dc98f6cfe091aef2d56512cf3caf09af60e20a3b3ad28df70adf04a72aca259e795e135ec1c394607dcf84c7c12a47a7ff96d03d5c59f6114ac730d1451d8b675bf370adf04ad8e9cab289679e5784d7b071052abf098f15be095b1d3956512cf3caf09af60e20a3b1241baca37dcb1f9386c1fe5aa45ab289679e5784d7b071253b27d7dc34605dc4738c4740f57167d8452b1cc3451410691809e91832091809c91821c91809a9183e69180bc918058990bb5ab608c64022264017a640172642002acad8391210ff37214704d0539d5cfe0696642840153f868b28feff8b998b06b1f9a270d6c74e5a333dbd48b3c9dd9eae2c9e31717f371a4efc8e75b1cf1f67c059286198d0876cddc5b6cef75024619144010449004d3b118)))) (_Uc 0xeb4b1c3b856f3d5cbf314b3ead626f77070e52ab7069263c56f3d0d2473d5c52cc958878af60e20a3b06eb2c70ee58fc6873d5cbf314b3ead626f77071054aa689c3b86873d5cbf314b3ead626f77070e52fa8ae26af07dda4d7f7503d5cd2cd3d000847f0d14511809e91832091809c91800fafb89abb2cf6935fdcd1b8d0ebbb9f667ab8b268c3910d3b90a31a1cf57346c52cdcd715caf60e20a5ccd523343439fdecb39e10c719044308c04d48c1f348c05e48c400559208869dcb1fa146bd5a7fe7ab9a362966e6b8ae57b071451fde34ae662c1ac7e8019a5b1cc034eed3ff3d5c59306411240825005b021d4c02a14a004d3b1180f84e8)) (_Uc 0x3b2891d4a4cdcfdc4e3a9167ab97e68967d5ac4df7b07145182f711d4a4cdcf263c9c7522cf573d0d12cc26dee677f071451d8ec9ec770b3686b17912e7ab9a59206310741312552cd699c3b856f3d5cbf314b3ead626f7707105181e59ad338498f15bcf572fcc52cfab589bddc1c414764e445873fdc4e3e02ed3ae6ee039eae5f98a59f56b137bb838c2804d3b11831073d3108393103e13a12930c8119d91e7ee23a949b5c6d9bcfd644b8b3609678c9cbc5cc1c5146475a8ea5269afee271c56f769d6a756512cf3caf09af60e28a556e23a949a6be4c7cfd62b79e869238b368967ef8a1d57b071651d8bb5938f80bb4e08f7b58ed3830c4819183201113200bd3209c7890c33086321d91e7ee172eda1b66f3f5912e2cd8259e3272f173071251883a09892a99ad699c3b89c768af2d522d5944b3cf2bc26bd838a28c0f335ad338498f271da2bcb548b56512cf3caf09af60e28a3b082325873f6cde7eb6cfdf23635d737701dea73ced5944b3cf2bc26bd838e2a7222c39fee271df23635d737701d48b56512cf3caf09af60e30a0134ec4613431073d3108393103e13a0dc)) (_Ud 55 (_Ud 58 (_Uc 0x3e1) (_Ud 71 (_Ud 65 (_Ud 74 (_Uc 0x2071a399fc492c1d9f9c63b680cf9b094592c6) (_Ud 76 (_Uc 0x21d) (_Ud 61 (_Uc 0xfca0e8a3639a521d02707425164cf6f164b1864d293f16abed14b4d7e31074c030945933dbc592c62903c52905d9293f282591ef452e310758433cecf3056128b260c520c92526c2a096519d14b8c4f30560e84a2c943148322949f9412c98fa2971883ac219e76bc9b056128259c9828e81ec366145206c2520cdfa291760eaf565fb84a2c9825920617ac7334facb16fe363f9a0e84a2c98b250c520cde5aafb452d35f8c41d300c25164c5928629021ef68696472c793452d35f1b1fcd07425164c593462905d929066f2c8f7a29645d83ac219e765fb84a0964a18a41924a416ccb28ce8a591765fb83a12825920629064529082b2c98fa29670c1a60eaf571484a2c982592c62903612907c) (_Ud 67 (_Uc 0x279) (_Ud 31 (_Uc 0xb6666c620ec8c8128b39291715dfc403940cc90011090021e9010ca4469258e46693bf18eec91b9c1d094d2c96309e246027a461e7e7b1a7d63d19f376922368df010757835ebe0e3465c6cb3d5c12cc03b0494f61d40a3cfd0d1e8cf9bb544a77e0eaf06ed9a23e7b80b268c9c11809c9183a291809a9180ca9180bc9180589900c899008899005e9910ca297789a4963919a4efc63b888f85923739a5930613c48c04f48c3d8d3eb1e8cf9bb48a5de2669a374efe223b2562fc9c0d2c9e311809c9183a291809a9180ca9180bc919b09bb3e1c0431c9b07a8ee1a0431c064012a8a2307b1a7d666bb5690dac7e7cd9a68dc1d5ead0af094593164e18389400fc) (_Uc 0x71d)))))) (_Uc 0x71ef78be03a939ac2723f9539c2564b31eebbdf9fc3859460bfc428c1d956c903714c25b8b96771f2efe3f87482940)) (_Ud 74 (_Uc 0x40e347332c39fa496d17cfce31db4067cdac762cd8259346) (_Ud 72 (_Ud 91 (_Uc 0x148a3a9499b9e5ca7fe82d259cd2cb9d9830e0e57e4752934d7d6374feddd5b2d3ff768d6a7521d02760acf5774b3e274fba1fc3a794a87e2e5d6374fed6cb4ffcf6f635d6a7486db433c7abde3f79d3cb0f065fceb48ff0830e9c51883a0988d698b608c620e7a624abf27786610c624aa5cb9c2cc7a4e778d9956b65a7feaca259e795e135ec1c514a40e3fbc6968aef1735cd273ac0d307e8923ad969ffab9fb0ff0165019f234ffdda3047bdac769c186038c9a0e3fbd1d4d7d273ac0d307e92afbb4eb65a7ffb0dad4e35582593c65c1440c455c1c8ca3bbe9b469a3a7ff4174c5cb33df58339870d1252807c7ac6e6c7b1b69ffbb47179993e7f583848cac5228eefa8518c5e9ffa0b496734b2e7660c383949e7e4752934d7c9bf58dd7ab4ffcf6f768d6a73c7ab8b268c2f58e665cbb686925ac6e9ff9edeed1ad4e90d9e5c0964d18c41d04c46b4c5b04631073d3116375eadaff7a9c5b10631104) (_Ud 76 (_Uc 0x21d) (_Ud 61 (_Uc 0xfc5cb9c2cc78d8ed9fb8be80b9e765fbae24b258db0972e70b31e925e03c0bb6fe88d564964a1918fc5cb9c2cc78d8ed17b086e2f8d768138d560964b1968) (_Ud 50 (_Uc 0x58dd7ab888c610c6) (_Ud 50 (_Uc 0xbd) (_Ud 50 (_Uc 0x111) (_Ud 50 (_Uc 0x5dad5b046) (_Ud 50 (_Uc 0x58dd8d754dddaf701d6a7521c321c6) (_Ud 35 (_Uc 0x179) (_Ud 35 (_Uc 0x7cd) (_Ud 35 (_Uc 0x135) (_Ud 35 (_Uc 0x2914777d2e583f41631b2ce6965cecc187462bf2c769abb2cf6b7d4fecc1b1aecf3056b892c9832a0551e22c39fa7f726a317e8ff2b1db31eb992cc22b072c7f0e9852992aac769abb2cf6b7d30eeadb1aef8156692cf3caf09b7f0716515467f7961cfd0a3363d273160ead73e1c63b680d3bb58ed98f5c496501954520c174777d294d74c5cb33df58339870d0a528148a3bbea146317b07e82c63659cd2cb9d9830e8e527869843659ddaf521d03356c61904) (_Ud 35 (_Uc 0x139) (_Ud 35 (_Uc 0x1385c3b502b456ae79727a1be26923a32eba92cf6e6e646f0e9850cf68018ea6d15a7f660dad9635dac5e813a777915cf3d5cd2c9c32a026eab90067b3e6ed40ad15ab9e9fdc9be8ca8e3c9a48e8cbae24b278ca64e3fbc7a3b502b456ae79877225471e4d247465d71259e9587891ec38714a44e4647a3b502b4579694a6ba12ccf7d60ce41868929409c2e1da8150a368ad5cf18bcf437c4d247465d75259edcdcc8de1d34a4f082ea2e18ea7be97282d259cd2cb9d9830e0e50cf67075354ddf234fecc1b635d6a7486dea73cecf2e04b270ca84019ecf9b1d4c73f7c8d3fb937d1951c793ac1d8d75a9f81dd53246de373c653271fde3d18ea639fbe4661db1aeb53c88a570259a3056a01ec38614a44e4647a31d4f7d294d74c5cb33df58339870d0e52804175170c753df50a318bd05a4b39a5973b3061c20a4f13419ece2c77b01be3e927aa6f18b46ed17af5ec1fa8f69238b360967b056bd6ee1d3ca58dd8d704b1db5869c186030c4e2f5f07184e10c4e1a09c1189c421c2704627012c76e31aa6e69637635d6a7521dea7074a189c3cfcf631ccc7a3383a9cfdea9ba496d17af5f071f9a2cd8259386270f3f19ece0ea70f3aa6e4dfac6ebd7b1aeb539e3d5c59346271843d89d03356c3189c170ce0ea71ffaa6e69a2f58dd7af60fdda35a9d4873d5c59958f8f6730e9c5138bef88608c4e157e13823139b1189608c4e0cf68018ea6a9bc62d1bb45f787af5ec1fa8f69238b360967b056bd6ee1d34a4b067b383a9aa6e4dfb086ed9a23ecc78d7678f5704b260c9c2080924b83fd843c94fef51ed03356c8190c) (_Ud 35 (_Uc 0x13d) (_Ud 35 (_Uc 0x1753d8d63b4d5e0fbb5bea14646da0b496734b2e7660c3859469b3f686ddaf521d03356c619040ab51813c47c) (_Uc 0x5f711456a9b9c2cc7a4e6b09bb6f22295c49668c15a80bf870c2a9128af7d2e583f41631b2ce6965cecc187462872f504a2b54dd98f49ccc1b5b2dc5f1aec8ab3d5c12c9832a026eab8b4004aa603b2a004b29e1a610da1b76bd48740cd5b186412913460568acb960ff2d41622e59cd2cb9d8fe1d20a1cbd3eb28ad53749ccc1b5b2c6bb58bfa64166c12c9832a026eab841753d8cd11cfdf239858d75cddc074c1cbf35c0964d193400954c07654009653c19bd63b41ccfe77c7e56b54dc9bf1a1c5d7166e12c9634333f9a436a9b937eb1bb07eed1ae6ee039f37e69eaee9676bb1588a0c3a694501a610d8c376bd48740cd5b1862803c928066528219959d53726fc687364c6e758ec59b04b248c500cc2500cba50280ead8231402d99456c1baa6e4dfac6ec6bad4e90d9e3d5c592c6281843755d03356c318a020aca2b68ed53734d178d0eb17e4166e12c9431410cc5f6a9b937e343af27906e758ec59b04b250c500cb2500caa504332b19f36b1daa6e4df8d0e2eb8b370964918a01944a04107c))))))))))))))))) (_Ud 73 (_Uc 0x148fc500cb95c54e7cb575259d6493ef8fe1c20a1cbfe2806b63a4e6eecabeb65a72d199edea4591567ab8b270ca80622ae523f0b9636d98b5c54e709512cdd3fc701dc384145c5fc1556c7465d273bc6f817750af60afa1eae0964d195056071ef67f7fc500d273ac0d307e9fca9cf96ae24b268ca2182ff0813294d742599efac19c830d0a528148fc428d40318bd71539f2d5d49675924fbe3f8709293cfdf231270d6c7300dda7465da333dbcf57164b1904) (_Ud 41 (_Uc 0x157ca0f47ad1b3452c723428d4034e5a3341dd702599a63eb7730e9851e7f88b23d68a5937eecf8ab179af2791963400d3bbe02c9e3033240044240087a4020938a0f488c72358fd0a3145d19721ad12cd961c938f61d24a3cfca0f488d63f38d1b8a2ebd7c1c68cb8d967ab825980760929ec3a61518a77eed9a23e7f79e0a461938411087634d217cac401063201913201113200bd3200b932118025514157ca0f47ad1b37c4d14b4d7d0a382548f714d4e7573f8125938608e5043f055f3d8fe214707fa366f89c12a47b8a6a73ab9fc092c9a304f28221840a0f47ad14b4d7dc5b46cd0a382548f4e5a3341dcf5724b32b8f0ac770e9c51eb67f7a3d6925b8b6697ab5e4c1d20641100) (_Ud 41 (_Ud 69 (_Uc 0x444a0f4c7d14b6cee0935ad3926dcf5704b3489a4ece61d28a) (_Ud 31 (_Ud 70 (_Uc 0x97482b34531f488cd277f64ac5f936934b250c8209e246027a461e7e2e19f376931f488c517257c9b73d5c12cd22693b39874a288c04e48c10e48c04d48c06548c05e48c02c4c80644c80444c802f4c802e4c8) (_Uc 0xbe9ec69f5964c7d1b3840d14b157815ebd11f8a780259386066480ce4b97428c8db5ebf62f663d058c6cb39a5973b3061d20a08850420043d203394750a3236d4035ebe0e38bdd0588b96734b2e763f87492882b405d1d4c7cd0adeb17dd9e4739eafb15e5e66cfddebc58c822f00428f7e36799aa01a4e730bbab17f4c8b65d60e9cc529fb6398dcd195006e5400c455cce4cd35acb9636d98b5c42574b3bcee7163d8748287bf1b3ccd49ce6177562fe9918db5e0d197662cf5734b270ca8036aa02b05c5a7d6668aa4afa4e726f03d3f93d5d12cc490773c7f0e9650362a0298020a78415a02e5931f452cd0ade473bb6688fa15fc05930641138)) (_Ud 90 (_Uc 0x2147bf1b3d4133540349ce617748ab5b2e2f7e02c9832a00dca80188ab81308f7e367a8266a4e730bba455b1b6bc1a32ecc59eae2c9a32a00daa80ac1716668aa4afa4e726f02e2ff4fe4f5744b31241dcf1fc3a5940d8a80a600829e0bd6a0964c7d14b34d9fc12e2fa02e79da15f17bf0164e190409762d3d8d4134531f488cd277e857ed2e2f8b258c8241f62d02311809e91879f8b867cdda4c7e05145c62326dcf5704b3489a4ece61d28a2301392304392301352301952301792300913201913201113200bd3200b932118) (_Uc 0x17d283d2233850a3236c81376dd0544b39a5973b1fc384940f6a0804899044899008899005e99005c991b0946e9258a2e8cbbb6fe88d56096481918)))) (_Ud 41 (_Uc 0x645) (_Ud 41 (_Ud 70 (_Ud 50 (_Uc 0xb9) (_Ud 50 (_Uc 0xbd) (_Ud 50 (_Uc 0x111) (_Ud 50 (_Uc 0x634d4673fec320c6) (_Ud 50 (_Uc 0xb1) (_Uc 0x1329a686d46742bc3d10619bd0733f9df1f95ad467a26c9175f6934b250c0ee940698c3519d0af0f4418a00f24a01994a0866567519d223492d0273592c91b9f6934b258c500cc2500cba5031a6a039f0e14863140364940eab85208c50105668b476a33a4466ac958bf26d26964a18a08662fb519d223492d7933592c91b9f6934b258c500cb2500caa504332b19f36a33d13648bafb49a592062806512807c4102ad23013d23270b876a05428c517188c86b44b3658724e3d87482822d3cfc67b3969467a248e776cd11f3dc0592c64e10404925c1ff929fdea3d85230c8611809c91821c91809a918c69b79e7c385218c4602f2466c25922338524b145d19776dfd11aac12c9436c259467488c8bb2fdf69bc8e0c507bdf0e5a2065a0f4)))))) (_Uc 0xa52d02a146d9fc12a47bb6e80b9e775859a36ae7f004b270c0f6a0804899044899008899005e99005c990bee228dd24b204dc5f9114ae04b3460ad407062024a5a17d434a37492c8139114ae04b3460ad407062020a1f01992000110066553350a3500cd6b363cc3ba0a73e5aba62e5994164ce7c3868b281bd5014801053c01a5043f08010f480)) (_Ud 41 (_Uc 0x649) (_Ud 41 (_Ud 50 (_Uc 0xb9) (_Ud 50 (_Uc 0xbd) (_Ud 50 (_Uc 0x111) (_Ud 50 (_Uc 0x47bc32046) (_Ud 50 (_Uc 0x1d93d8ee172ed71ac5e44bb31eba62e59246) (_Ud 61 (_Uc 0xd84b244645d91ce8cbbb6ef89a04e3559259286fc591ef488c8bb33ec813522d0271aaef2383141ef7c3968b1968) (_Ud 35 (_Uc 0x179) (_Ud 35 (_Uc 0x6f3c29046) (_Ud 35 (_Uc 0x135) (_Ud 35 (_Uc 0x439) (_Ud 35 (_Uc 0x139) (_Ud 35 (_Uc 0x405c3b48f7c0a2a8c465ca0b1172ce6965cec7f0e9250cf6801da47bd2231553fb985dd58bd0274eef2232eb659eae2ca032a0188ab8405c3b48f7a4466b5cc2c6daf068cbb31668d8f267aba259e795e133b874e29583cff116488c55257d3fb93781462d003f47f93d5e62e599c400405a2c3a714a61e6e7f78f47691ef81455188cc3b35cfcd3ecd722599ab62e81ec3b8edb27dbc3869ca44e1e7c7a3b49118aa4af94a6ba12ccf7d60ce4186892940202e1da47be05428c55188c62f41622e59cd2cb9d8fe1d28a4f067b39691efa25a37239d7af51ed247e02ccfc53741dc3a59433d9cb48f7d1267d8aaa45bb6688f9ee02c9832708202492e0ff270f253fbd47b47bd5cf0cc9190c) (_Uc 0x71ec668a3de9118aa4afcc3c09a363c99eae89679e5784cee1d30a2e2cd181455188d2739378126dfa1eae09666251484ee1d2ca530c0f3451ef8150a3154623956c903714d75259a89d3f69ec3a594a01a270da1b47bd5cf522d0af0f471866f41ccfe77c7e56b47be8933ec55522c5d7e06964c1824333f9a4368f7d12473a32fe69eaee9676bb1588a0c3a514501a270d8c347bd5cf522d0af0f4718a00f24a01994a0090ccace8f7d13b1b9b27b4925920628066128065d2814070a4118a0090cb06e8f7d122ebed26964718a0270dd5747bd5cf0cc418a020aca2b68ed1ef488cd11cfb19a436a439eae2ccac7c7b39874b28a08662fb47be8933ec55522d793c8373f034b258c500cb2500caa504332b19f368f7d1267d8aaa458bafc0d2c9431403289403e208be9ec69abc1f7692233850a3236c81341512ce6965cec7f0e1651a6cfda1b47bcf3b42bc3d1864102ad4604f11f08c04f48c))))))))))))) (_Ud 41 (_Uc 0x5d9) (_Ud 41 (_Uc 0xe921348e5e9f5a02e668e46409a4e6eead96b894e67abba59a6e2991cfe1d30a5401e55707c0785400f1504006655f8851a806a479b1e61dd0539f2d5d3172cca0b2673e1c345940dea80a400829e00d2821f8132878a821e7f07da39780a96e983a48e248e311809e919385c3b4911a14628b92be435a259b2c39271ec3a4141e2a0846027246087246026a46032a46347e148231188e5b1a67b3a42190831900c89900889908e586408c640172642319cfc428db3b82548f4e486b44b3658724e3d8748283c541114) (_Ud 41 (_Uc 0x7d1) (_Ud 41 (_Ud 69 (_Uc 0x254f5b283cb7f58fd0a368ddb3b825393fad82b4eecf5704b3f086a90e61d34a08e5043f060f283cb7f58fd0a36cee094e486b44b3658724e3d8749282794110c3d6d0878b5dc5b6cecfeb07461900) (_Ud 70 (_Ud 61 (_Uc 0x64d16ccb16fe363a77e5fbed209647187c) (_Ud 50 (_Uc 0xb9) (_Ud 50 (_Uc 0xbd) (_Ud 50 (_Uc 0x111) (_Uc 0x764f63344dbf488d0a3145d19721ad12cd961c938f61d24a193466f41ccfe77c7e56ba253bfb245d7da4d2c94303ba501a630ddaf521c451062803c928066528219959e894efcd93b246e7da4d2c90314033094032e940c69a80e7c388a18c500d92503aae228231404159a2d1d9b7e9119a634e093e1cfeb573f82a599f17b2f0fe1d30a282198bee894efd793c9648dcfb49a5924628065928065528219958cf9ba253bfb245d7da4d2c9031403289403e20815691809e919385c3b46dfa4468518a2e8cb90d68966cb0e49c7b0e925045a79f8cf672d5129df91ceed9a23e7b80b258c9c2080924b83ff253fbd47b1146190c2301392319670a41188c04d48c06548c05e48c02c4c80644c8))))) (_Uc 0x326afa86962dfd24b204e4452b812cd182b501c18809287c0664800047392c5bfa8065ca7282c45cb39a5973b1fc3a394397962dfd40349cddd584cf6fcb642eec6cb3f99d7a0c870ed4a605ef418726831828f8b0d1692a0ec8f3e58b7f204ca535d09667beb06720c34394a06728ebb5690da146a018c5f56d9e768579e87583c5efc0eea9922d6373864f1d9283cb7f428c813ab5cf87e0486b44b3658724e3d8749295401a5043f08010f480))) (_Ud 65 (_Uc 0x1e7f8b45492d63f400cd345eecf8ab179d616813a7779380b280c0cc90011090021e9007b1e8ab1f9c34d1ba77f64ac5f936934b258c8c012a8a0abe7ad9fde925be4f07fa366a3db8a60e9232198b45492ddab486d63f38689c3300dda7465da333d5c593863f074916cd63b374e311564645c0967028de50a0c404143e033240044240087a400e9279fa1a8399cfe911a496391b8b67cd8a2e8cb8d968139eae89679c9071520c3a71427891809e91832091809c9183a291809a918843b79ef93b8b7809fd60e8c31180bc918058990843aed6f93b8b7809fd60e8c319008899005e99005c9903e2301c49f8807e686f454d7c6c734a43a04e67dbb4fc140368ccf6f164e185eb1ccd3ebd1535f1b1c9c35ead027491dda7465da333d5c593861f0f4) (_Uc 0x673a2a6bea01a91e5ca7282c45cb39a5973b1fc3a41403168aa01a7f6eead9688f9edf96c83d5e92cc982a6a3c1876d6eb92c20c393a44427770d9892a0aae8a70a80774fcc2b65a72aca259e795e135ec1c494a40622ae673a2a6bea47972c6db316b884ae96779dce2c7b0e92500c5a2a7f6eeb1b6cc5a23e7b7c809692cceb2997ec18777ce9ee220c393a44427770d9692a0aae8a70dd3f30b1b6bc1a32ecc5ab289679e5784d7b07145290ac1717a28aa4afa4e726f024dbf43d5c12ccc4a2909dc3a5153879fd1535f154623368d347934feb578dc675c8964d194053339d1535f428d403523c62f4e50588b96734b2e763f8749293c))))))))))))))))) (_Ud 58 (_Uc 0x3e1) (_Ud 74 (_Uc 0x40e347331a524b9f9c63b680cf9b3d5c59286) (_Ud 73 (_Uc 0x2fe62482352234972c1fae27abba59de7738b1ec3a314397aab634ad8e939983635d91567ab8b248ca8154788694fee4d3d5d18bf47f91663ad7d01cc3a49400f7b3fbc6930ed83f35cfcd3eccf57a4b35116c195fc3b1a6cc1a770e147290a6182e3494a67ab9a59a7a00108fe1a10a502911a50a318bd83f5c4f5774b3bcee7163d8747293c34c21bb5eb63a90e819ab630c827e556c691b1d6c71a1d0271aac592063d078087530a44692e571539cf5714b3f0064bb5870628c5c434ad8e9fdbba9ffa90e8139eae2967807123f60c38514a80e3fbc695b1cc3b4ffe40d564966d13fa373f870829481c8c8d26d1a68e9ffd03d5cd2cd3d000847f0d105281488d28518c5e9ffae27ab8a59de7738b1ec383949e7e1a6315b1cc034ffcf6f3d5c592064116c) (_Ud 76 (_Uc 0x21d) (_Ud 61 (_Uc 0x3612c45dbb6ef89a04e35582591c6d84b11769dfa04e355b8be2c8e32d1f8dd322edb3b2fdc5933dbcf5716481864d2907d12911cb834db3b491c491062905d929184347bcf3b114318a41924a4519c450462906452905eb2c98f9c3069b677148b267b79eae2c9431481b09488a0cde6e99176bd597ee2c99eae2c8e30bd6399a7d658dbf1b1fcd164cf57164918a41f44a416ccb23963c9a6be363a91fe69eae2c9231482ec9483379647bc8bb610cf3b409c6ab164818a41924a416ccb28ce709eae36397ee2c8e3148322948415964c7ce1834d7ab8a45933d5c592462903612907c) (_Ud 31 (_Ud 65 (_Ud 63 (_Uc 0x10d2c925bb5690dac7e7cd9a300c5933d5c592c60e2500) (_Ud 70 (_Uc 0x86a0e67f3be3f2b5a4963919a4efc63bb246e73d5cd2c9a3012a8a1e7e86d7a68cfe690da497809eae365a04e2967a37b0a73f874b28a0630c3f0462803c92806652810daf4d1959e31c04d933d5c59c48c91d1ec3a414500cc2500cba5002421d4077c9f013fac1d1862806c928011eb6843baaef939fd60e8c3141169ec69f59a2d1d8e47809eae3658b30588786770e9251410cc5f718a77ebc9e4b246e73d5cd2c923012a8a14032c94032a9410ccac67cdc629dfd922eb9eae6964818095450a01944a013c48c04f48c3cfd0daf4b249780af5f0719eae365a04e2967a37b0a73f874b290d1e8cf9bb518b086ed9a23e35d9e3d5c592c604843be4ec69a7fe7c39fd60e8e32d89c11809c9183a291809a918090876f3df27c04feb0746188c05e48c) (_Uc 0x2d9968c64643d5c59c948b8aefe2018a06648008848010f480))) (_Uc 0x1948f7e3679649ce6177562fe990f5734b250ca817169f58d2a47a4e7269eafd3f914b3192c7613d8749294c0a45400c953c)) (_Uc 0x1c7b18d2a47972c1fae27abba59de7738b1ec3a414397a8259273306c6bb42bd82be87ab8b250ca8171634a91e939c9a7ab936fd0599d30b82730e9052981948f7e367a8259273984f577748ab164919501cbc69523d273d6bd3ff3e1cf5726dfa0b33a61704e61d28a5316c0a45400c953c1c7504))))))))) ⟨⟨⟨⟨⟨⟨(_w0 ii),⟨(_w0 bn),(_w18 bi)⟩⟩,⟨(_w0 vn),⟨(_w9 iv),(_w0 en)⟩⟩⟩,⟨⟨(_w12 eu),⟨(_w19 er),(_w20 er)⟩⟩,⟨(_w3 so),⟨(_w0 an),(_w0 zn)⟩⟩⟩⟩,⟨⟨⟨(_w21 gd),⟨(_w4 gd),(_w5 ord)⟩⟩,⟨(_w22 ord),⟨(_w23 lo),(_w24 lo)⟩⟩⟩,⟨⟨(_w76 u),⟨(_w6 u),(_w27 a)⟩⟩,⟨(_w7 a),⟨(_w26 gd),(_w41 ge gd)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w25 zz),⟨(_w42 f26),(_w109 high)⟩⟩,⟨(_w110 high),⟨(_w111 high),(_w112 high)⟩⟩⟩,⟨⟨(_w113 high ii iv vn),⟨f32L,f35L⟩⟩,⟨(_w28 mr),⟨f37L,f38L⟩⟩⟩⟩,⟨⟨⟨f39L,⟨f40L,f41L⟩⟩,⟨f42L,⟨f43L,f44L⟩⟩⟩,⟨⟨f45L,⟨f46L,f47L⟩⟩,⟨⟨f48L,f49L⟩,⟨f50L,f51L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f52L,⟨f53L,f54L⟩⟩,⟨f55L,⟨f56L,f57L⟩⟩⟩,⟨⟨f59L,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,⟨_Tu,(_w43 gecase)⟩⟩,⟨badL,⟨(_w77 ii bi bn vn iv),(_w134 en eu)⟩⟩⟩,⟨⟨syBitsL,⟨(_w37 u),(_w10 a)⟩⟩,⟨⟨(_w61 g),dq6LoL⟩,⟨dq6HiL,dq6RemL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

end

set_option maxHeartbeats 9500000 in
theorem sum_e8 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^2)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f) ∪ (mpol ((alphaY (C A.eta) B.num B.den).map (algebraMap K L)) f⁻¹).roots.toFinset ∪ terminalSupport (ext (planeMap B.den)) ∪ terminalSupport l ∪ terminalSupport Λ
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S ((((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤4 by decide) (log_sum f fn df S ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left))
 have hp:=flex_frame false data input 3 2 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have nn (x:L):0≤u4H D x:=by unfold u4H;split <;> decide
 have tag (x:L):=uAXn data input x (hp x)
 have mn (x:L):0≤mark71 D x:=by unfold mark71;split <;> decide
 have alt:((0≤14*((terminalCoordinates A B r) 10/2)+4*uDegree (terminalCoordinates A B r)-4*yDegree (terminalCoordinates A B r)-10*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-qDegree (terminalCoordinates A B r)+30*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-10*(terminalCoordinates A B r) 5-23*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+0+4*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+2*yDegree (terminalCoordinates A B r)) ∨ (59920≤yDegree (terminalCoordinates A B r) ∧ (0≤15*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-21*yDegree (terminalCoordinates A B r)-7*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-4*qDegree (terminalCoordinates A B r)+26*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-26*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+4*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+2*yDegree (terminalCoordinates A B r)+4*(terminalCoordinates A B r) 20)) ∨ (yDegree (terminalCoordinates A B r)≤59920 ∧ ((0≤4*((terminalCoordinates A B r) 10/2)+8*uDegree (terminalCoordinates A B r)-6*yDegree (terminalCoordinates A B r)-5*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-qDegree (terminalCoordinates A B r)+12*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-11*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6*yDegree (terminalCoordinates A B r)-3*(terminalCoordinates A B r) 9) ∨ ((0≤31262*((terminalCoordinates A B r) 10/2)+16234*uDegree (terminalCoordinates A B r)-15905*yDegree (terminalCoordinates A B r)-23567*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6077*qDegree (terminalCoordinates A B r)+67175*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-4356*(terminalCoordinates A B r) 5-62481*(terminalCoordinates A B r) 6+2735*(terminalCoordinates A B r) 8-2735*((uby.denominator (D.gj 2)).natDegree:ℚ)+6077*0+7118*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+11640*yDegree (terminalCoordinates A B r)+8791*(terminalCoordinates A B r) 20+3687*(terminalCoordinates A B r) 22+6722*(terminalCoordinates A B r) 24+1201*(terminalCoordinates A B r) 25+1636*(terminalCoordinates A B r) 9 ∧ 0≤31262*((terminalCoordinates A B r) 10/2)+16234*uDegree (terminalCoordinates A B r)-15905*yDegree (terminalCoordinates A B r)-23567*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6077*qDegree (terminalCoordinates A B r)+67175*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-4356*(terminalCoordinates A B r) 5-62481*(terminalCoordinates A B r) 6+2735*(terminalCoordinates A B r) 8-2735*((uby.denominator (D.gj 2)).natDegree:ℚ)+6077*0+7118*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+11640*((2097152+33*yDegree (terminalCoordinates A B r)+8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/96)+8791*(terminalCoordinates A B r) 20+3687*(terminalCoordinates A B r) 22+6722*(terminalCoordinates A B r) 24+1201*(terminalCoordinates A B r) 25+1636*(terminalCoordinates A B r) 9 ∧ 0≤(1000009)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-387640)*((terminalCoordinates A B r) 5)+(-360789)*((terminalCoordinates A B r) 6)+(370936)*((terminalCoordinates A B r) 10/2)+(121473)*(uDegree (terminalCoordinates A B r))+(-43360)*(yDegree (terminalCoordinates A B r))+(-312004)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-101)*(qDegree (terminalCoordinates A B r))+(44984)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+(103)*(0)+(121310)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(396578)*((terminalCoordinates A B r) 20)+(316209)*((terminalCoordinates A B r) 22)+(13869)*((terminalCoordinates A B r) 25)+(10455)*((terminalCoordinates A B r) 9) ∧ 0≤(10009)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-6585)*((terminalCoordinates A B r) 5)+(-9998)*((terminalCoordinates A B r) 6)+(5827)*((terminalCoordinates A B r) 10/2)+(2478)*(uDegree (terminalCoordinates A B r))+(4881)*(yDegree (terminalCoordinates A B r))+(-4177)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-801)*(qDegree (terminalCoordinates A B r))+(67)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+(803)*(0)+(1265)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(3146)*(min ((terminalCoordinates A B r) 22) (((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))/4)) ∧ 0≤(10009)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(2)*((terminalCoordinates A B r) 5)+(9640)*((terminalCoordinates A B r) 6)+(1879)*((terminalCoordinates A B r) 10/2)+(1883)*(uDegree (terminalCoordinates A B r))+(-2499)*(yDegree (terminalCoordinates A B r))+(-1875)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-623)*(qDegree (terminalCoordinates A B r))+(625)*(0)+(938)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(3750)*((terminalCoordinates A B r) 20)+(10000)*((terminalCoordinates A B r) 24)+(3750)*((terminalCoordinates A B r) 25) ∧ 0≤(100009)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-367)*((terminalCoordinates A B r) 5)+(-93929)*((terminalCoordinates A B r) 6)+(49647)*((terminalCoordinates A B r) 10/2)+(24851)*(uDegree (terminalCoordinates A B r))+(-7194)*(yDegree (terminalCoordinates A B r))+(-38486)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-8028)*(qDegree (terminalCoordinates A B r))+(6822)*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+(8030)*(0)+(12798)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(23780)*((terminalCoordinates A B r) 20)+(175)*((terminalCoordinates A B r) 24)+(7546)*((terminalCoordinates A B r) 25)+(1734)*((terminalCoordinates A B r) 9) ∧ e8Joint (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∧ e8GlobalPrice (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∧ e8SharedPrice (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)) ∧ (0≤14*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-11*yDegree (terminalCoordinates A B r)-13*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+30*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-8*(terminalCoordinates A B r) 5-17*(terminalCoordinates A B r) 6+4*(terminalCoordinates A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+6*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+18*yDegree (terminalCoordinates A B r)+11*(terminalCoordinates A B r) 20+4*(terminalCoordinates A B r) 22+9*(terminalCoordinates A B r) 25 ∧ 0≤14*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-11*yDegree (terminalCoordinates A B r)-13*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+30*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-8*(terminalCoordinates A B r) 5-17*(terminalCoordinates A B r) 6+4*(terminalCoordinates A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+6*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+18*((2097152+33*yDegree (terminalCoordinates A B r)+8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/96)+11*(terminalCoordinates A B r) 20+4*(terminalCoordinates A B r) 22+9*(terminalCoordinates A B r) 25))))) := by
  have zd:=denSum74 A B r S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have jy:=(uDCN input J e Jn en gPow dPow S).1
  rcases inverse74 A B f df S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
  ·left
   apply ac.pe8c1 dn zd jy
   have pt (x:L) := xe8c174 (hp x) (uqy data input x (hp x)) (tw4 x) (tag x).node (tag x).width
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  right
  by_cases hi:59920≤yDegree (terminalCoordinates A B r)
  ·left
   refine ⟨hi,?_⟩
   apply ac.pe8d dn zd jy (uAsh (A:=A) (B:=B) (r:=r) S)
   have pt (x:L) := xe8d74 (hp x) (uqy data input x (hp x)) (uBOC data input x) (uBBw data input x) (hua x).2.2 (nn x) (uACD data input x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  right
  refine ⟨le_of_not_ge hi,?_⟩
  have jf:=(uCAS input J e Jn en gPow dPow S).resolve_left hi
  have lc:terminalSupport l⊆S:=(Finset.subset_union_right.trans Finset.subset_union_left)
  have nddeg:=ucP.udu
  have nz0:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:=plane_ne input.bn
  have nn':=plane_ne nz0
  have ql:((∑x∈S,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
   rw[ucW l S lc]
   unfold l
   rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
      spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
   rfl
  let mark4 (x:L):ℤ :=
   e8MarkPaid (uem D x) (ord x (ext A.terminalK))
    (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
    (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
    (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
  let purePaid (x:L):ℤ :=
   e8PurePaid (ucY D x) (udQ D x) (ord x (ext A.terminalK))
    (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
    (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
    (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2))))
  let outerPaid (x:L):ℤ :=
   e8OuterPaid (ord x (ext A.terminalK))
    (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
    (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B))))
    (ord x (ext (planeMap (D.gj 2))))
  have siteBudget (x:L) := e8SiteBudget (hp x)
  have mark4non (x:L):0≤mark4 x := (siteBudget x).1
  have purePaidNon (x:L):0≤purePaid x := (siteBudget x).2.1
  have outerPaidNon (x:L):0≤outerPaid x := (siteBudget x).2.2.1
  have mark4le (x:L):mark4 x≤mark71 D x := by
   unfold mark4 e8MarkPaid
   split
   ·rename_i h
    rcases h with ⟨hb,hk,hr,hw,hg,ha⟩
    exact uAGU data input x hb hk hr hw hg ha
   ·unfold mark71
    split <;> decide
  have purePaidLe (x:L):purePaid x≤pure72 D x := by
   unfold purePaid e8PurePaid
   split
   ·rename_i h
    rcases h with ⟨hi,hv,hk,hr,he,hw,hg,ha⟩
    exact uAHU data input x hk hr he hw hg ha hi hv
   ·unfold pure72
    split <;> decide
  have outerPaidLe (x:L):outerPaid x≤out72 D x := by
   unfold outerPaid e8OuterPaid
   split
   ·rename_i h
    rcases h with ⟨hk,hr,he,hg,ha⟩
    exact uAGz data input x hk hr he hg ha
   ·unfold out72
    split <;> decide
  have purePaidCr (x:L):purePaid x≤u4H D x := by
   unfold purePaid e8PurePaid
   split
   ·rename_i h
    rcases h with ⟨hi,hv,hk,hr,he,hw,hg,ha⟩
    exact uACD data input x (by omega) he (by omega) hi hv
   ·unfold u4H
    split <;> decide
  have markCap : ((∑x∈S,mark4 x:ℤ):ℚ)≤terminalCoordinates A B r 22 :=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ => mark4le x))
    (uCWr (A:=A) (B:=B) (r:=r) S)
  have pureCap : ((∑x∈S,purePaid x:ℤ):ℚ)≤terminalCoordinates A B r 24 :=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ => purePaidLe x))
    (uDAh (A:=A) (B:=B) (r:=r) S)
  have outerCap : ((∑x∈S,outerPaid x:ℤ):ℚ)≤terminalCoordinates A B r 25 :=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ => outerPaidLe x))
    (uCdN (A:=A) (B:=B) (r:=r) S)
  have pureCrCap : ((∑x∈S,purePaid x:ℤ):ℚ)≤terminalCoordinates A B r 20 :=
   le_trans (Int.cast_le.mpr (Finset.sum_le_sum fun x _ => purePaidCr x))
    (uAsh (A:=A) (B:=B) (r:=r) S)
  have mnon : 0≤∑x∈S,mark4 x := Finset.sum_nonneg fun x _ => mark4non x
  have pnon : 0≤∑x∈S,purePaid x := Finset.sum_nonneg fun x _ => purePaidNon x
  have onon : 0≤∑x∈S,outerPaid x := Finset.sum_nonneg fun x _ => outerPaidNon x
  have leadBudget : (4:ℚ)*(∑x∈S,mark4 x:ℤ)+2*(∑x∈S,purePaid x:ℤ)≤
      terminalCoordinates A B r 8-((uby.denominator (D.gj 2)).natDegree:ℚ) := by
   have ph (x:L) : 4*mark4 x+2*purePaid x ≤
       ord x (ext (planeMap (D.gj 2)))-ord x (ext (planeMap (D.gj 2)))%2 :=
    (siteBudget x).2.2.2.1
   have hh:=Finset.sum_le_sum (s:=S) fun x _ => ph x
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at hh
   have hq:=Int.cast_le (R:=ℚ).mpr hh
   have ha:=ac.ia
   have hz:=ac.iz
   change ((∑x∈S,ord x (ext (planeMap (D.gj 2))):ℤ):ℚ)=terminalCoordinates A B r 8 at ha
   change ((∑x∈S,ord x (ext (planeMap (D.gj 2)))%2:ℤ):ℚ)=
     ((uby.denominator (D.gj 2)).natDegree:ℚ) at hz
   push_cast at hq ha hz ⊢
   linarith only [hq,ha,hz]
  have mark4cap : ((∑x∈S,mark4 x:ℤ):ℚ) ≤
      min (terminalCoordinates A B r 22)
        ((terminalCoordinates A B r 8-((uby.denominator (D.gj 2)).natDegree:ℚ))/4) :=
   le_min markCap (by
    have pn : (0:ℚ) ≤ ((∑x∈S,purePaid x:ℤ):ℚ) := by exact_mod_cast pnon
    linarith only [leadBudget,pn])
  have resultBudget : ((∑x∈S,mark4 x:ℤ):ℚ)+2*(∑x∈S,purePaid x:ℤ)+3*(∑x∈S,outerPaid x:ℤ)≤
      e8JointBudget (terminalCoordinates A B r) := by
   have ph (x:L) : 4*udQ D x-3*ucY D x+uem D x+mark4 x+2*purePaid x+3*outerPaid x ≤
       2*ord x (ext A.terminalK)-
         (ord x (ext (planeMap (A.secondG B)))-ord x (ext R)) :=
    (siteBudget x).2.2.2.2
   have hh:=Finset.sum_le_sum (s:=S) fun x _ => ph x
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at hh
   have hq:=Int.cast_le (R:=ℚ).mpr hh
   have si:=ac.ii
   have sb:=ac.ib
   have sv:=ac.iv
   have sk:=ac.ik
   have sw:=ac.iw
   have sg:=ac.ig
   change ((∑x∈S,ucY D x:ℤ):ℚ)≤_ at si
   change ((∑x∈S,uem D x:ℤ):ℚ)=_ at sb
   change ((∑x∈S,udQ D x:ℤ):ℚ)=_ at sv
   change 2*((∑x∈S,ord x (ext A.terminalK):ℤ):ℚ)=_ at sk
   change ((∑x∈S,ord x (ext R):ℤ):ℚ)=_ at sw
   change ((∑x∈S,ord x (ext (planeMap (A.secondG B))):ℤ):ℚ)=_ at sg
   push_cast at hq si sb sv sk sw sg ⊢
   unfold e8JointBudget
   linarith only [hq,si,sb,sv,sk,sw,sg]
  let paidCr (x:L):ℤ :=
   if 0<ord x (ext (planeMap (A.secondG B))) ∧ ord x (ext (A.terminalY B))=1 ∧
      0<ord x (ext (planeMap (D.gj 2))) ∧ ucY D x=0 ∧ udQ D x=0 then 1 else 0
  have paidNon (x:L):0≤paidCr x := by unfold paidCr;split <;> decide
  have paidReady (x:L)
    (hg:0<ord x (ext (planeMap (A.secondG B)))) (he:ord x (ext (A.terminalY B))=1)
    (ha:0<ord x (ext (planeMap (D.gj 2)))) (hi:ucY D x=0) (hv:udQ D x=0):
    1≤paidCr x:=by unfold paidCr;rw[if_pos ⟨hg,he,ha,hi,hv⟩]
  have paidCap:((∑x∈S,paidCr x:ℤ):ℚ)≤terminalCoordinates A B r 20:=by
   apply le_trans (Int.cast_le.mpr (Finset.sum_le_sum ?_)) (uAsh (A:=A) (B:=B) (r:=r) S)
   intro x _
   unfold paidCr
   split
   ·rename_i hx
    exact uACD data input x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
   ·exact nn x
  have paidOverlap:((∑x∈S,paidCr x:ℤ):ℚ)≤(ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℚ):=by
   apply Int.cast_le.mpr
   unfold ucG.Mass
   apply Finset.sum_le_sum
   intro x _
   unfold paidCr
   split
   ·rename_i hx
    rw[if_pos hx.1]
    exact hx.2.1.ge
   ·split
    ·exact (hp x).st.en
    ·omega
  have ptCt (x:L) :
   let k:=ord x (ext A.terminalK)
   let e:=ord x (ext (A.terminalY B))
   let r:=2*ord x (ext (A.terminalD B))+e
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let a:=ord x (ext (planeMap (D.gj 2)))
   let z:=ord x (ext (planeMap B.den))
   let i:=ucY D x
   let b:=uem D x
   let v:=udQ D x
   let δ:=ord x (rationalDerivative f/f)
   let M:=ord x l
   let ch:=ord x Λ+M
   let cr:=u4H D x
   let paid:=paidCr x
   let mark:=mark4 x
   let pure:=purePaid x
   let out:=outerPaid x
   (rationalDerivative v₀=0 → 0≤4*k+8*r-6*e-5*w-g+12*i-11*v+a-(a%2)+(4*δ)+2*(g-g%16)+6*(if 0<g then e else 0)-3*M) ∧
   (rationalDerivative v₀≠0 → 0≤31262*k+16234*r-15905*e-23567*w-6077*g+67175*i-4356*b-62481*v+2735*a-2735*(a%2)+6077*(4*δ)+7118*(g-g%16)+2*z+11640*(if 0<g then e else 0)+8791*cr+3687*mark+6722*pure+1201*out+1636*ch ∧ 0 ≤ (1000009)*i+(-387640)*b+(-360789)*v+(370936)*k+(121473)*r+(-43360)*e+(-312004)*w+(-101)*g+(44984)*(a-a%2)+(103)*(4*δ)+(121310)*(g-g%16)+(396578)*cr+(316209)*mark+(13869)*out+(10455)*ch ∧ 0 ≤ (10009)*i+(-6585)*b+(-9998)*v+(5827)*k+(2478)*r+(4881)*e+(-4177)*w+(-801)*g+(67)*(a-a%2)+(803)*(4*δ)+(1265)*(g-g%16)+(3146)*(mark4 x) ∧ 0 ≤ (10009)*i+(2)*b+(9640)*v+(1879)*k+(1883)*r+(-2499)*e+(-1875)*w+(-623)*g+(625)*(4*δ)+(938)*(g-g%16)+(3750)*cr+(10000)*pure+(3750)*out ∧ 0 ≤ (100009)*i+(-367)*b+(-93929)*v+(49647)*k+(24851)*r+(-7194)*e+(-38486)*w+(-8028)*g+(6822)*(a-a%2)+(8030)*(4*δ)+(12798)*(g-g%16)+(23780)*cr+(175)*pure+(7546)*out+(1734)*ch ∧ 0≤(127)*i+(-24)*b+(-122)*v+(61)*k+(28)*r+(-29)*e+(-42)*w+(-11)*g+(1)*(a-a%2)+(11)*(4*δ)+(13)*(g-g%16)+(14)*(if 0<g then e else 0)+(22)*cr+(24)*mark+(8)*pure ∧ 0≤(127)*i+(-22)*b+(-142)*v+(63)*k+(32)*r+(-21)*e+(-45)*w+(-13)*g+(8)*(a-a%2)+(13)*(4*δ)+(13)*(g-g%16)+(23)*(if 0<g then e else 0)+(1)*paid+(7)*mark+(13)*pure+(2)*ch ∧ 0≤(127)*i+(-18)*b+(-132)*v+(61)*k+(31)*r+(-26)*e+(-44)*w+(-12)*g+(5)*(a-a%2)+(12)*(4*δ)+(14)*(g-g%16)+(22)*(if 0<g then e else 0)+(13)*paid+(7)*mark+(6)*pure+(6)*out+(1)*ch ∧ 0≤(2405928125)*i+(-153185516)*b+(-2199133944)*v+(1130744506)*k+(596444673)*r+(-163895825)*e+(-843997431)*w+(-221549490)*g+(85480000)*(a-a%2)+(221549490)*(4*δ)+(264120438)*(g-g%16)+(373373934)*paid+(153185516)*mark+(199762774)*pure+(187600720)*out+(29009481)*ch ∧ 0≤200004*i+(-118455)*b+(-96182)*v+48288*k+25259*r+(-8002)*e+(-31449)*w+(-11966)*g+7097*a+(-7097)*(a%2)+11967*(4*δ)+7307*(g-g%16) ∧ 0≤400004*i+(-284074)*b+(-113029)*v+56198*k+34047*r+(-9171)*e+(-39004)*w+(-15425)*g+2479*a+(-2479)*(a%2)+15426*(4*δ)+10907*(g-g%16)+3323*paid+22362*pure+16513*out ∧ 0≤500004*i+(-251293)*b+(-240297)*v+125540*k+67922*r+(-19236)*e+(-92262)*w+(-25617)*g+6509*a+(-6509)*(a%2)+25618*(4*δ)+29494*(g-g%16)+43669*paid+22649*mark+22903*pure+36011*out):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   let N:=data.pointNumbers x m
   have ft:=hp x
   have mid:=uqy data input x ft
   have me:ord x l=N.middle:=u38 data input x m
   have mm:=uA8z data input x
   have low:-ucY D x≤N.firstCoefficient:=by rw[atx.site_values.2.1];exact pr.uiX
   have fo:N.leading+N.middle=2*N.firstCoefficient+N.initialSource:=pr.first_factor
   have fr:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
   have sr:N.finalSource=0 ∨ N.finalSource=1:=pr.second_source_simple
   have ds:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
   have cn:0≤N.crossPolynomial:=pr.cross_polynomial_nonneg
   have par:N.firstCoefficient%2=N.finalSource:=by clear * - fr sr;omega
   have hi:N.firstCoefficient≤2*N.terminalDenominator+N.finalSource:=by clear * - fr ds cn;omega
   have si:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have s0:0≤N.initialSource:=by omega
   have s1:N.initialSource≤1:=by omega
   have fe:=contactFeeE874 data input x e dPow hf pr ft.gd ft.zd
   have sx:=contactSourceE874 data x atx pr
   dsimp only at sx
   rw[←atx.site_values.2.1] at sx
   dsimp only
   rw[me]
   constructor
   ·intro dn0
    obtain ⟨a0,b0⟩:=fe.1 dn0
    exact xe8df74 ft mid mm fo low par hi s0 s1 a0 b0
   intro dn0
   obtain ⟨a0,b0⟩:=fe.2 dn0
   change min _ _≤ord x Λ+ord x l at a0
   rw[me] at a0
   change _≤ord x Λ+ord x l at b0
   rw[me] at b0
   have vm:udQ D x=1 → N.leading=1 ∧ 2≤N.middle:=by
    rw[atx.site_values.2.2]
    intro he
    have hk:kind=.three:=by clear * - he;cases kind <;> simp [TerminalSiteKind.threeCredit] at he ⊢
    exact ⟨pr.three_leading hk,pr.three_middle hk⟩
   refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   ·exact xe8dn74 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact R75x189 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (tag x).node vm
   ·exact R75x191 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (tag x).node vm
   ·exact R75x192 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (tag x).node vm
   ·exact R75x193 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x)
     (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
     (uBOC data input x) (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (tag x).node vm
   ·exact e8Rate0 ft mid (tag x).width mm (nn x) (uACD data input x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact e8SharedRate0 ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact e8SharedRate1 ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact e8SharedRateFinal ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact e8LinkT77 ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0
   ·exact e8LinkW77 ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0 (tag x).node
   ·exact e8LinkV78 ft mid (tag x).width mm (paidNon x) (paidReady x) (mark4non x)
     (purePaidNon x) (outerPaidNon x)
     (fun hb hk hr hw hg ha => by unfold mark4 e8MarkPaid; rw[if_pos ⟨hb,hk,hr,hw,hg,ha⟩])
     (fun hi hv hk hr he hw hg ha => by unfold purePaid e8PurePaid; rw[if_pos ⟨hi,hv,hk,hr,he,hw,hg,ha⟩])
     (fun hk hr he hg ha => by unfold outerPaid e8OuterPaid; rw[if_pos ⟨hk,hr,he,hg,ha⟩])
     fo low par hi s0 s1 sx.1 sx.2 a0 b0 (tag x).node
  by_cases dlog:rationalDerivative v₀=0
  ·left
   apply ac.pe8df dn jy ql
   have pt (x:L) := (ptCt x).1 dlog
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  right
  constructor
  ·have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S Finset.subset_union_right
   change (∑x∈S,ord x Λ)≤0 at hΛ
   have qln:((∑x∈S,ord x Λ+∑x∈S,ord x l:ℤ):ℚ)≤terminalCoordinates A B r 9:=by
    rw[←ql]
    exact_mod_cast (show (∑x∈S,ord x Λ)+(∑x∈S,ord x l)≤(∑x∈S,ord x l) by omega)
   refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   ·apply (ac.pe8dn dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln ?_).1
    have pt (x:L) := ((ptCt x).2 dlog).1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply (ac.pe8dn dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln ?_).2
    have pt (x:L) := ((ptCt x).2 dlog).1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn189 dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln
    have pt (x:L) := ((ptCt x).2 dlog).2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn191 dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) mark4cap pureCap outerCap qln
    have pt (x:L) := ((ptCt x).2 dlog).2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn192 dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln
    have pt (x:L) := ((ptCt x).2 dlog).2.2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.pe8dn193 dn zd jy jf (uAsh (A:=A) (B:=B) (r:=r) S) markCap pureCap outerCap qln
    have pt (x:L) := ((ptCt x).2 dlog).2.2.2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·apply ac.e8PayJoint dn zd (uAsh (A:=A) (B:=B) (r:=r) S) qln jf mnon pnon onon
      pureCrCap leadBudget resultBudget
    have pt (x:L) :=
      add_nonneg (mul_nonneg (show (0:ℤ)≤2 by decide) ((ptCt x).2 dlog).1)
        (mul_nonneg (show (0:ℤ)≤3 by decide) ((ptCt x).2 dlog).2.2.1)
    have pay:=Finset.sum_le_sum (s:=S) fun x _ => pt x
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
    convert pay using 1 <;> ring
   ·apply ac.pe8GlobalPrice dn (uAsh (A:=A) (B:=B) (r:=r) S) mnon markCap pureCap outerCap qln jf
    have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.1
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
    convert pay using 1 <;> ring
   ·apply ac.pe8SharedPrice dn paidCap mnon paidOverlap jy qln jf leadBudget resultBudget markCap pureCap outerCap
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.1
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1 <;> ring
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.2.1
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1 <;> ring
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.2.2.1
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1 <;> ring
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.2.2.2.1
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1 <;> ring
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.2.2.2.2.1
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1 <;> ring
    ·have pt (x:L):=((ptCt x).2 dlog).2.2.2.2.2.2.2.2.2.2.2
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     simp only [ucG.Mass,NativeAlphaData.terminalY,div_eq_mul_inv] at pay ⊢
     convert pay using 1 <;> ring
  ·
   apply ac.pe8do jy jf (uAsh (A:=A) (B:=B) (r:=r) S) (uCWr (A:=A) (B:=B) (r:=r) S) (uCdN (A:=A) (B:=B) (r:=r) S)
   have pt (x:L) := xe8do74 (hp x) (uqy data input x (hp x)) (uBBw data input x) (uBN3 (hp x) (u26 data input x)) (tag x).node (tag x).width (nn x) (uACD data input x) (mn x) (show 0≤out72 D x by unfold out72;split <;> decide) (uAGz data input x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
 apply ac.e8lo63 alt dn (uAsh (A:=A) (B:=B) (r:=r) S) (uCWr (A:=A) (B:=B) (r:=r) S)
  (uDAh (A:=A) (B:=B) (r:=r) S) (uCdN (A:=A) (B:=B) (r:=r) S)
  (by change 0≤((uo7 D).card:ℚ);positivity)
  (by change 0≤((uiU.spots D).card:ℚ);positivity)
  (by
    change ((u2S D).card:ℚ)≤D.n1
    let one := Finset.univ.filter fun i : BinaryIRSProfile.Index => D.k i=1
    have sub : u2S D ⊆ one := by
     intro i hi
     change i∈Finset.univ.filter (fun i => D.k i=1)
     apply Finset.mem_filter.mpr
     unfold u2S at hi
     exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    unfold ubN.n1
    exact_mod_cast Finset.card_le_card sub)
 ·have pt (x:L):=uCHE (uAP1 data input x) (tag x).node (tag x).width (hp x) (nn x) (uACD data input x) (mn x) ⟨uAGU data input x⟩
    (show 0≤pure72 D x by unfold pure72;split <;> decide)
    (show 0≤out72 D x by unfold out72;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>uAHU data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>uAGz data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHF (uAP1 data input x) (tag x).node (tag x).width (hp x) (nn x) (uACD data input x) (mn x) ⟨uAGU data input x⟩
    (show 0≤pure72 D x by unfold pure72;split <;> decide)
    (show 0≤out72 D x by unfold out72;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>uAHU data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>uAGz data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHG (uAP1 data input x) (tag x).node (tag x).width (hp x) (nn x) (uACD data input x) (mn x) ⟨uAGU data input x⟩
    (show 0≤pure72 D x by unfold pure72;split <;> decide)
    (show 0≤out72 D x by unfold out72;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>uAHU data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>uAGz data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHH (uAP1 data input x) (tag x).node (tag x).width (hp x) (nn x) (uACD data input x) (mn x) ⟨uAGU data input x⟩
    (show 0≤pure72 D x by unfold pure72;split <;> decide)
    (show 0≤out72 D x by unfold out72;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>uAHU data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>uAGz data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCHI (uAP1 data input x) (tag x).node (tag x).width (hp x) (nn x) (uACD data input x) (mn x) ⟨uAGU data input x⟩
    (show 0≤pure72 D x by unfold pure72;split <;> decide)
    (show 0≤out72 D x by unfold out72;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>uAHU data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>uAGz data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem sum_d8 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (hf:rho data=f^(8)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=basicSites A B
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S (Finset.Subset.refl S)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have pt (x:L) :
  let i:=ucY D x
  let b:=uem D x
  let v:=udQ D x
  let k:=ord x (ext A.terminalK)
  let t:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
  let y:=ord x (ext (A.terminalY B))
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (planeMap (D.gj 2)))
  let c:=uf0 3 J x
  0≤3*k+10*t-5*y-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 3 J Jn x
  have hz:=uk9 3 e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have dg:n.secondNumerator%8=0:=hg.2.1
  have dz:n.secondDenominator%8=0:=hz.2.1
  have hc:uf0 3 J x=n.secondNumerator-n.secondNumerator%16 :=
   charge_at 3 (by decide) J Jn gPow x
  have h:=rho_order data x m pr
  rw[hf,ord_pow x fn] at h
  change ((8:ℕ):ℤ)*ord x f=n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection) at h
  have td:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))%8=0:=by omega
  have st:=u6G data input atSite pr
  have es:=evenSite (c:=uf0 3 J x) (P:=8) pr st (.inl rfl)
   (Int.dvd_iff_emod_eq_zero.mpr dg) (by omega) (by omega)
  dsimp only
  rw[ai,av]
  rcases es.cases with wi|⟨wm,wv,wp,gg⟩
  ·exact pd80 st es.an es.cn td wi
  exact pd81 st es.an (by clear * - gg;omega) dg hc td wm wv wp
 apply ac.d8
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 exact pay
end
end
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
section
set_option maxHeartbeats 2800000 in
private theorem uAaZ {H g c:ℤ} (hp:0<H) (mo:g%H=0)
    (cost:c=H*(g/H-(g/H)%2)) (upper:g≤H∨2*H≤g) :
    (g≤2*H ∨ 3*H≤g) ∧ (g≤3*H ∨ 4*H≤g) ∧ (g≤H ∨ 3*H≤g ∨ g≤c) := by
 have dv:=Int.dvd_iff_emod_eq_zero.mpr mo
 have gt3 : g≤2*H ∨ 3*H≤g := by
  by_cases le:g≤2*H
  ·exact Or.inl le
  have t:=Int.le_of_dvd (show 0<g-2*H by omega) (dvd_sub dv (dvd_mul_left _ 2))
  omega
 refine ⟨gt3,?_,?_⟩
 ·by_cases le:g≤3*H
  ·exact Or.inl le
  have t:=Int.le_of_dvd (show 0<g-3*H by omega) (dvd_sub dv (dvd_mul_left _ 3))
  omega
 ·rcases upper with le|ge
  ·exact Or.inl le
  obtain le|gt:=gt3
  ·have eq:=le_antisymm le ge
   rw [eq,Int.mul_ediv_cancel _ hp.ne'] at cost
   norm_num at cost
   omega
  ·exact Or.inr (Or.inl gt)
private theorem uDzJ {p g d:ℤ} (pd:d∣p) (gd:d∣g) :
    (p≤g ∨ g+d≤p) ∧ (p≤g+d ∨ g+2*d≤p) := by
 constructor
 ·by_cases pl:p≤g
  ·exact Or.inl pl
  have :=Int.le_of_dvd (show 0<p-g by omega) (dvd_sub pd gd)
  omega
 ·by_cases pl:p≤g+d
  ·exact Or.inl pl
  have :=Int.le_of_dvd (show 0<p-(g+d) by omega) (dvd_sub pd (dvd_add gd (dvd_refl _)))
  omega
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000
namespace FP3x9P0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 18 (_B 9 (_B 4 (_Q 0 _uf1 _uf9 _uf4 _uf6) (_B 6 (_P 4 _uf2 _uf7) (_Y 6 _uf5 _uf244 _uf245))) (_B 13 (_Q 9 _uf13 _uf27 _uf0 _uf3) (_B 15 (_P 13 _uf16 _uf29) (_Y 15 _uf11 _uf31 _uf99)))) (_B 27 (_B 22 (_Q 18 _uf47 _uf48 _uf49 _uf17) (_B 24 (_P 22 _uf105 _uf69) (_Y 24 _uf51 _uf130 (_up _v15)))) (_B 32 (_B 29 (_P 27 (_up (_a (_a (_a _v9 _em4) _em25) (_n 1))) (_up (_a (_a (_a _em10 _v10) _v11) _em64))) (_Y 29 (_up (_a (_a (_a (_a _v5 _em10) _v10) _v12) _em59)) (_up (_a (_a (_a (_a _em1 _v9) _em4) _em52) (_n 1))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-221) _v0) (_m 24 _v1)) (_m 189 _v2)) _em67) (_m (-63) _v4)) (_m 22 _v5)) _em68) (_m 41 _v7)) (_m (-41) _v11)) (_m (-51) _v12)) (_m (-14) _v13)) (_m (-30) _v15)) (_n (-1)))))) (_B 34 (_P 32 _uf151 _uf10) (_Y 34 _uf15 _uf103 _uf120)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x102f3cfcf47502fe1441d3a765bd7236d1d267243f18461d2ca40be02816afbfc2b07a3c6affb68e087c918553150d4b3f84fc75c8db47499c90fcc1f0e10506337d4b38bfd8df441dd273f1eb133d3d2074cfd2b307cd1854171040502d11bf84fc7478db47499d10fec1f0e1250b84208b841e920820281717fb1be883a7368f1cae6da3cade935cc11877124e1b30a154d96f40ecfdb76ed7238bfd8df441d39b469e56f49af2e4e1d91cac3669420118446222a1fc2883be5e8f1b68e9338a1fd83e1d20a407a3a816a8bb40e8f1b68f17fb1be883be5f2b7a4cf90d874d1854213113d6cf97502fe1ac3d1e395cd26b143f6b270f1250a96cb7a0767cb9fb6eddae47f0ec7f587a4d7f7270f16308040205e79f9e8ea05fc29d3a006a8ba3c6da3821f286794f97502d5f7478fe1749d30307c81902f3cfcf97502d5f7f8560f400d1e34c0c1f286111e53cfc54352cd1e36d1fe1043e38c18cdf52ce2ff637d107749eb133d3d73b95bd267c86c3a60c2a0b8f29e7e7cba81688da7b68f1fc20f9033ca79f9f2ea05a236bfba3c7f0821f2061105c21045c20f490221e53e5c543545d1e3f85f2f07c71831e8ea05aa2ed03c5fec6fa20ef97ae772b7a4cf90d874c185421054b3d1d96f502fe1ac3d7236d1d26b243f74461e24a20058)
  h (by decide +kernel)
end FP3x9P0
namespace FP3x9P1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 6 (_B 3 (_Y 0 _uf1 _uf4 _uf2) (_Y 3 _uf5 _uf0 (_up (_a _v8 (_n 1))))) (_B 9 (_Y 6 _uf50 _uf251 (_up (_a _v7 (_n (-32))))) (_Q 9 (_up _v10) _uf67 (_up _v11) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-221) _v0) (_m 24 _v1)) (_m 189 _v2)) _em67) (_m (-63) _v4)) (_m 22 _v5)) _em68) (_m 41 _v7)) (_m (-41) _v8)) (_m (-51) _v9)) (_m (-14) _v10)) (_m (-30) _v11)) (_n (-1)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0xd581e493933d02348bd1df8c0d13355dc0c286)
  h (by decide +kernel)
end FP3x9P1
namespace FP3x9P2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 21 (_B 10 (_B 5 (_B 2 (_P 0 _uf1 _uf9) (_Y 2 _uf4 _uf6 _uf2)) (_B 7 (_P 5 _uf7 _uf5) (_Y 7 _uf97 _uf98 _uf13))) (_B 15 (_B 12 (_P 10 _uf27 _uf0) (_Y 12 _uf56 _uf58 (_up (_a (_a (_a _v0 _v4) _em0) _v9)))) (_B 18 (_Y 15 _uf3 (_up _em6) _uf17) (_Y 18 (_up (_a (_a (_a _em1 _em6) _em41) (_n 1))) (_up _v11) (_up (_a _v10 (_n 1))))))) (_B 31 (_B 26 (_B 23 (_P 21 (_up (_a (_a (_a _v5 _v8) _v10) _em89)) _uf51) (_Y 23 (_up (_a (_a (_m (-2) _v3) _v6) _v16)) (_up (_a (_a _em44 _em8) _em12)) (_up (_a (_a _em0 _v9) _em40)))) (_B 28 (_P 26 (_up (_a (_a _v7 _em10) _em34)) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-221) _v0) (_m 24 _v1)) (_m 189 _v2)) _em67) (_m (-63) _v4)) (_m 22 _v5)) _em68) (_m 41 _v7)) (_m (-41) _v9)) (_m (-51) _v10)) (_m (-14) _v11)) (_m (-30) _v13)) (_n (-1))))) (_Y 28 _uf119 _uf120 _uf318))) (_B 36 (_B 33 (_P 31 _uf10 (_ud (_up (_a _em12 (_n (-3)))) (_up (_a _v16 (_n 2))))) (_Y 33 _uf247 _uf15 _uf299)) (_B 39 (_Y 36 _uf55 _uf71 _uf89) (_Y 39 _uf129 _uf300 _uf138)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0xaa698191a702fa3569bdae46f49d21bb43041418fbb234d45f809cf4f817d1ab4dede93143720461828a110553234d947683d5f75c8cf7746ade93243648c0091a6a2fc04e7a7b7aede9d4c68d5bd26286ca189026101e8ecb7a83eb91d62f3fbac16b87caeed6bb106486cc187c3cfc8d3517cf4f42ed3a74a1d0034ded883143720461828a40469c04f795ad167a7c0be9bdae46f49d21bb4305142a991a702fb3267a7a6f6b91b107486ed0c1053a973fd9e7e809ac1ec4183430c501196a3a51679fa026b07b1060d0c31282a991a7795b28ed07abeeb919eeef49921b246154c8d3683e3ff57dd7233ddd883243640c7c7ac1eea5afbe817ae3e97fb1060d103138461f1eb07b7ae945a05eb8fa5fec4183440c481304462358bcfeeb05ae1f2bbb5ae945a3c67bbb106286f31b0d1650f879f91a6a2f9e9f981a74e801a6f7557b106286e40f860a2902f3cfc8d3ac6e22b57dcf774e9d723620c90d94302517e9e740bd71f4bfe45f07c71884200f8f583d02fbc9d1e305c51888006b179fdd60b5c3ef2795ddad74a2f647a98cf77620dd0dcd91868d287c1e0a4a8bcf5bd90c120c61d27273cfd01302431870)
  h (by decide +kernel)
end FP3x9P2
namespace FP3x9P3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 82 (_B 41 (_B 20 (_B 10 (_B 5 (_B 2 (_P 0 _uf1 _uf9) (_Y 2 _uf4 _uf6 _uf2)) (_B 7 (_P 5 _uf7 _uf5) (_Y 7 _uf344 _uf345 _uf0))) (_B 15 (_B 12 (_P 10 _uf3 _uf14) (_Y 12 _uf16 _uf29 _uf11)) (_B 17 (_P 15 _uf252 _uf12) (_Y 17 _uf8 _uf52 _uf102)))) (_B 30 (_B 25 (_B 22 (_P 20 _uf53 _uf57) (_Y 22 _uf34 _uf75 (_up (_a _v7 (_n (-32)))))) (_B 27 (_P 25 _uf253 (_up (_a _em19 (_m 32 _v17)))) (_Y 27 (_up (_a _v14 (_m (-32) _v17))) _uf131 _uf152))) (_B 35 (_B 32 (_P 30 _uf254 _uf51) (_Y 32 _uf153 _uf130 (_ud (_up (_a (_a _em0 _v14) (_n (-1)))) (_ud (_up (_a (_a _v7 _em19) (_n (-1)))) (_ud (_up (_a (_a (_a _em1 _em4) _v14) (_n 1))) (_up (_a (_a (_a _em27 _em49) _em32) (_m (-3) _v14)))))))) (_B 38 (_Y 35 (_up _v16) (_up (_a (_a (_m (-2) _v3) _v6) _v19)) (_up (_a (_a _em44 _em8) _em29))) (_Y 38 (_up (_a (_a _v7 (_m (-3) _v14)) (_m (-32) _v18))) (_up (_a (_a _em0 (_m 3 _v14)) (_m 32 _v18))) (_up (_a (_a (_a _em1 _v11) _v12) (_n 2)))))))) (_B 61 (_B 51 (_B 46 (_B 43 (_P 41 (_up (_a (_a _em3 _v4) _v22)) (_up (_a (_a _v3 _em2) _em18))) (_Y 43 (_up (_a (_a (_a _v7 _em4) (_m 2 _v20)) (_n 1))) (_up (_a (_a (_a _em0 _v10) _v11) (_m (-2) _v20))) (_up (_a (_a (_a _v5 _em0) _v10) (_m (-4) _v21))))) (_B 48 (_P 46 (_up (_a (_a (_a (_a _em1 _v7) _em4) (_m 4 _v21)) (_n 1))) (_up (_a (_a (_a (_a _v5 _em0) _v10) _v12) (_m (-4) _v21)))) (_Y 48 (_up (_a (_a (_m (-3) _v4) _em15) _v23)) (_up (_a (_a (_m 3 _v4) _em26) _em21)) (_ud (_up (_a (_a (_a _em1 _v7) _em4) (_n 1))) (_up (_a (_a (_a _v5 _em0) _v10) (_n (-4)))))))) (_B 56 (_B 53 (_P 51 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-221) _v0) (_m 24 _v1)) (_m 189 _v2)) _em67) (_m (-63) _v4)) (_m 22 _v5)) _em68) (_m 41 _v7)) (_m (-41) _v11)) (_m (-51) _v12)) (_m (-14) _v13)) (_m (-30) _v16)) (_n (-1)))) (_ud (_up (_a _em21 (_n 14))) (_up (_a _v23 (_n (-15)))))) (_Y 53 _uf15 _uf10 _uf70)) (_B 58 (_P 56 _uf346 (_ud (_up (_a _em21 (_n 12))) (_up (_a _v23 (_n (-13)))))) (_Y 58 (_ud (_up (_a _em5 (_n 12))) (_up (_a _v15 (_n (-13))))) _uf255 (_ud (_up (_a _em5 (_n 10))) (_up (_a _v15 (_n (-11))))))))) (_B 71 (_B 66 (_B 63 (_P 61 (_ud (_up (_a _em9 (_n (-3)))) (_up (_a _v18 (_n 2)))) (_ud (_up (_a _em18 (_n (-1)))) (_up _v22))) (_Y 63 _uf347 _uf348 _uf349)) (_B 68 (_P 66 _uf238 (_ud (_up (_a _em5 (_n 21))) (_up (_a _v15 (_n (-22)))))) (_Y 68 (_ud (_up (_a _em9 (_n (-5)))) (_up (_a _v18 (_n 4)))) _uf241 (_ud (_up (_a _em31 (_n 15))) (_up (_a _v20 (_n (-16)))))))) (_B 76 (_B 73 (_P 71 (_ud (_up (_a _em9 (_n (-7)))) (_up (_a _v18 (_n 6)))) _uf316) (_Y 73 (_ud (_up (_a _em5 (_n 42))) (_up (_a _v15 (_n (-43))))) (_ud (_up (_a _em9 (_n (-9)))) (_up (_a _v18 (_n 8)))) (_ud (_up (_a _em11 (_n 4))) (_up (_a _v17 (_n (-5))))))) (_B 79 (_Y 76 (_ud (_up (_a _em5 (_n 53))) (_up (_a _v15 (_n (-54))))) (_ud (_up (_a _em9 (_n (-11)))) (_up (_a _v18 (_n 10)))) (_ud (_up (_a _em11 (_n 5))) (_up (_a _v17 (_n (-6)))))) (_Y 79 (_ud (_up (_a _em31 (_n 31))) (_up (_a _v20 (_n (-32))))) (_ud (_up (_a _em9 (_n (-13)))) (_up (_a _v18 (_n 12)))) (_ud (_up (_a _em11 (_n 6))) (_up (_a _v17 (_n (-7))))))))))) (_B 123 (_B 102 (_B 92 (_B 87 (_B 84 (_P 82 (_ud (_up (_a _em5 (_n 74))) (_up (_a _v15 (_n (-75))))) (_ud (_up (_a _em9 (_n (-15)))) (_up (_a _v18 (_n 14))))) (_Y 84 (_ud (_up (_a _em11 (_n 7))) (_up (_a _v17 (_n (-8))))) (_ud (_up (_a _em5 (_n 32))) (_up (_a _v15 (_n (-33))))) (_ud (_up (_a _em5 (_n 64))) (_up (_a _v15 (_n (-65))))))) (_B 89 (_P 87 (_ud (_up (_a _em5 (_n 85))) (_up (_a _v15 (_n (-86))))) (_ud (_up (_a _em9 (_n (-17)))) (_up (_a _v18 (_n 16))))) (_Y 89 (_ud (_up (_a _em11 (_n 8))) (_up (_a _v17 (_n (-9))))) (_ud (_up (_a _em5 (_n 96))) (_up (_a _v15 (_n (-97))))) (_ud (_up (_a _em9 (_n (-19)))) (_up (_a _v18 (_n 18))))))) (_B 97 (_B 94 (_P 92 (_ud (_up (_a _em11 (_n 9))) (_up (_a _v17 (_n (-10))))) (_ud (_up (_a _em5 (_n 106))) (_up (_a _v15 (_n (-107)))))) (_Y 94 (_ud (_up (_a _em9 (_n (-21)))) (_up (_a _v18 (_n 20)))) (_ud (_up (_a _em11 (_n 10))) (_up (_a _v17 (_n (-11))))) (_ud (_up (_a _em18 (_n (-7)))) (_up (_a _v22 (_n 6)))))) (_B 99 (_P 97 (_ud (_up (_a _em18 (_n (-6)))) (_up (_a _v22 (_n 5)))) (_ud (_up (_a _em5 (_n 20))) (_up (_a _v15 (_n (-21)))))) (_Y 99 (_ud (_up (_a _em5 (_n 31))) (_up (_a _v15 (_n (-32))))) (_ud (_up (_a _em5 (_n 52))) (_up (_a _v15 (_n (-53))))) (_ud (_up (_a _em5 (_n 63))) (_up (_a _v15 (_n (-64))))))))) (_B 112 (_B 107 (_B 104 (_P 102 (_ud (_up (_a _em5 (_n 84))) (_up (_a _v15 (_n (-85))))) (_ud (_up (_a _em5 (_n 95))) (_up (_a _v15 (_n (-96)))))) (_Y 104 (_ud (_up (_a _em5 (_n 116))) (_up (_a _v15 (_n (-117))))) (_ud (_up (_a _em9 (_n (-23)))) (_up (_a _v18 (_n 22)))) (_ud (_up (_a _em11 (_n 11))) (_up (_a _v17 (_n (-12))))))) (_B 109 (_P 107 (_ud (_up (_a _em5 (_n 127))) (_up (_a _v15 (_n (-128))))) (_ud (_up (_a _em9 (_n (-25)))) (_up (_a _v18 (_n 24))))) (_Y 109 (_ud (_up (_a _em11 (_n 12))) (_up (_a _v17 (_n (-13))))) (_ud (_up (_a _em5 (_n 138))) (_up (_a _v15 (_n (-139))))) (_ud (_up (_a _em9 (_n (-27)))) (_up (_a _v18 (_n 26))))))) (_B 117 (_B 114 (_P 112 (_ud (_up (_a _em11 (_n 13))) (_up (_a _v17 (_n (-14))))) (_ud (_up (_a _em5 (_n 148))) (_up (_a _v15 (_n (-149)))))) (_Y 114 (_ud (_up (_a _em9 (_n (-29)))) (_up (_a _v18 (_n 28)))) (_ud (_up (_a _em11 (_n 14))) (_up (_a _v17 (_n (-15))))) (_ud (_up (_a _em5 (_n 159))) (_up (_a _v15 (_n (-160))))))) (_B 120 (_Y 117 (_ud (_up (_a _em9 (_n (-31)))) (_up (_a _v18 (_n 30)))) (_ud (_up (_a _em11 (_n 15))) (_up (_a _v17 (_n (-16))))) (_ud (_up (_a _em5 (_n 170))) (_up (_a _v15 (_n (-171)))))) (_Y 120 (_ud (_up (_a _em9 (_n (-33)))) (_up (_a _v18 (_n 32)))) (_ud (_up (_a _em11 (_n 16))) (_up (_a _v17 (_n (-17))))) (_ud (_up (_a _em5 (_n 180))) (_up (_a _v15 (_n (-181)))))))))) (_B 143 (_B 133 (_B 128 (_B 125 (_P 123 (_ud (_up (_a _em9 (_n (-35)))) (_up (_a _v18 (_n 34)))) (_ud (_up (_a _em11 (_n 17))) (_up (_a _v17 (_n (-18)))))) (_Y 125 (_ud (_up (_a _em5 (_n 191))) (_up (_a _v15 (_n (-192))))) (_ud (_up (_a _em9 (_n (-37)))) (_up (_a _v18 (_n 36)))) (_ud (_up (_a _em11 (_n 18))) (_up (_a _v17 (_n (-19))))))) (_B 130 (_P 128 (_ud (_up (_a _em5 (_n 202))) (_up (_a _v15 (_n (-203))))) (_ud (_up (_a _em9 (_n (-39)))) (_up (_a _v18 (_n 38))))) (_Y 130 (_ud (_up (_a _em11 (_n 19))) (_up (_a _v17 (_n (-20))))) (_ud (_up (_a _em5 (_n 212))) (_up (_a _v15 (_n (-213))))) (_ud (_up (_a _em9 (_n (-41)))) (_up (_a _v18 (_n 40))))))) (_B 138 (_B 135 (_P 133 (_ud (_up (_a _em11 (_n 20))) (_up (_a _v17 (_n (-21))))) (_ud (_up (_a _em5 (_n 223))) (_up (_a _v15 (_n (-224)))))) (_Y 135 (_ud (_up (_a _em9 (_n (-43)))) (_up (_a _v18 (_n 42)))) _uf248 (_ud (_up (_a _em30 (_n 5))) (_up (_a _v21 (_n (-6))))))) (_B 140 (_P 138 _uf350 _uf154) (_Y 140 (_ud (_up (_a _em30 (_n 13))) (_up (_a _v21 (_n (-14))))) _uf256 _uf54)))) (_B 153 (_B 148 (_B 145 (_P 143 _uf351 (_ud (_up (_a _em21 (_n 11))) (_up (_a _v23 (_n (-12)))))) (_Y 145 (_ud (_up (_a _em18 (_n (-8)))) (_up (_a _v22 (_n 7)))) _uf149 _uf352)) (_B 150 (_P 148 _uf353 (_ud (_up (_a _em18 (_n (-2)))) (_up (_a _v22 (_n 1))))) (_Y 150 _uf354 _uf355 (_ud (_up (_a _em21 (_n 24))) (_up (_a _v23 (_n (-25)))))))) (_B 158 (_B 155 (_P 153 (_ud (_up (_a _em21 (_n 22))) (_up (_a _v23 (_n (-23))))) (_ud (_up (_a _em21 (_n 23))) (_up (_a _v23 (_n (-24)))))) (_Y 155 (_ud (_up (_a _em5 (_n 25))) (_up (_a _v15 (_n (-26))))) (_ud (_up (_a _em21 (_n 26))) (_up (_a _v23 (_n (-27))))) (_ud (_up (_a _em18 (_n (-14)))) (_up (_a _v22 (_n 13)))))) (_B 161 (_Y 158 (_ud (_up (_a _em21 (_n 37))) (_up (_a _v23 (_n (-38))))) (_ud (_up (_a _em21 (_n 38))) (_up (_a _v23 (_n (-39))))) (_ud (_up (_a _em5 (_n 38))) (_up (_a _v15 (_n (-39)))))) (_Y 161 (_ud (_up (_a _em5 (_n 13))) (_up (_a _v15 (_n (-14))))) (_ud (_up (_a _em21 (_n 25))) (_up (_a _v23 (_n (-26))))) (_ud (_up (_a _em18 (_n (-13)))) (_up (_a _v22 (_n 12)))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 52 (_Ud 53 (_Ud 54 (_Ud 56 (_Uc 0x75d518df33259d0f33d0dc6bd92ee2e38246) (_Ud 57 (_Ud 58 (_Uc 0xd48eae51d9f8e92ba0b7401ac9ec719a0f18d8cf788c2a4943a03527ada1e6edf939eacfa9073ff98be08988186dd3d0741dc4f002b4704101a91d5d05b3eed99b5caca3b495cc43446772958a590a9070e88003527ada1e6edf939ee37a90718798be08988186dd3d0741dc4f002b4703f01a9005b21e682dac9651d9e87185aa763dbac8e88cee52b149650e87c0cea7adbb7e4e78e2130831ef6879a0b6da5a026929a73eb218a27054828f41d0f8f518d05b95ed0133ded39f7a2c352063c00ad1c0ec198d463590d0f3416d6ef6d2c3d43fd02f024a180ad1c08819d42111d088053488) (_Ud 61 (_Ud 28 (_Uc 0xad) (_Ud 34 (_Uc 0x441) (_Ud 34 (_Uc 0x2a59ef6b2a9d69298aee587c63633cb9389e104e151ce03e478018478084474) (_Ud 34 (_Uc 0x75d43cdc23494c9cb346013a22218e) (_Ud 66 (_Uc 0x161) (_Ud 59 (_Uc 0x1008595407494c5772c3e31b19e5c9c4f08270a8e701f23c00c23c1eb72c79e9ebd98e2130a3063e3d01f3f1d05b955d6cf691e1131ead313445d647acac919e85c4c7147adbe6e7a7a3e63884c28c7add65e7a7c62e3884c28c18f8f407cfc7416e557bcce58b844c7ab4c4d117591eb2b2467a17131c51eb72c39e9f4098e2130a3063e3db1f8e82dcaaf407983083aa2e7a1c6a88ccc182d15414c3e3d05b960dc4afe8099ef69cfbd161a9232900fca88a000250fc7416e5578c4cc1259ef2fac9d0ff719d64788b8ccd193c07d5384d0f8f416e10f71591a0267bda73ef4586a48c9803e2962507c7a0b6c23b8594d0133ded39f7a2c352464900714811c005121e72ab97fe4b39e86e35ecaf49189191801b514440743e3d05b16de7cf404cf7b4e7de8b0d48190c) (_Ud 62 (_Uc 0x5200b643cd05b592da43304f438c2d53b1edd647446772958a4c2874) (_Ud 63 (_Uc 0x149eb687993a72c79528b9af666db82262063d6d0f3274da47bd4ca9317c1130e31eb687993a6f9b9528b9a3e66db82262063d6d0f3274eb2f2a51738c5cdb7044c40c7adb63eec9d3962f6972a74d4e5e2598b8cef817898a28f5b43cc9d3961ca945ce81336dc1131031eb6d8fbb274eb332a74d8c6d39789662e33be05e2628a3d6db1f764e9ed2654e9b7a7a72f12cc5c677c0bc4c5147adb63eec9d3bd2ca9d3681b4e5e2598b8cef817898a28f676c7e3a0b6b99c61f7a39822d3b1c6f9da7771af636333461e157c5e105bbcfdc4f3f583b1465d07815c16c416e817713dfd60ec5196811d56458105ba03dc5e6f583b1465702d15414c416e583712bfd60ec5194807e54450105b8c4dc6cff583b1465601f54e134416e10f71591d60ec5193007c52c4a105b611dc2ca7583b1464900714811c1b955401b514440741b850c) (_Uc 0x291d5cfc7495d05ba00da4330564f638cd078c6c67bc461528a1d101f26b2a80eb99a4a62bb8b4ec719e87d8d8cea72b1394501f23c00c23c1eb6d8fbb567e7ff963ca9d357b34e5e2598b8cef817898b28f5b6c7ddab3f3ffb48f7a9953a6a72f12cc5c677c0bc4c5943ab9f8e82dae66acfd0166458b4ec71a9071af63633344e5948e0dcaaa00da8a2203a0dc2862080148eae82d9f76ccdae56d2198292b988688cee52b14b21524e1d100))))))))) (_Uc 0x2a59ef68a78aeeb2a9d6587c63633841385472b11108a7bb86989acaa039e867f18a338a3e1424a1e00611e0f5b964c9cf708c7ab09851874))) (_Uc 0xc91d5ca3b416cfbb4b3c5a73d0d53b1edd647e8b8cca18740c7d7a8c6b21b8282d9f76b77a9d6967b8ef7b1a906aeb8a3338602b4702200c908447422014d22102ca967b32eccdcb2e7dda9d67a1a8ceda7be7e989a233e44df0d894d387573f1d05b3eed993bd5d997666e597322ef5fac7d5db24675d2714c0362634e1d016540d9f33416d253666e597495cc8b841d167ac7cfb38d6919e6b2f1484e71c3a6baf99a4a77ada136b7792ce87fa22a09c8288805942111d08811048802b4703d184031503628ed05b4b3c5a71ede30f7cecfb38d7b1b199630e81ca91006284223a1100a69107ad9f5e967c61f7ada8c6e3ba9068b9b8d628c8a18c83f3113d6cf7b5954eb665e81f3d0d4676d4df3f4c4c519b22630a005b1f8ef99a1e682ddeaeccbd03e7a1a8cea9d8f56989bb8e28ce51b131e50e80aa802d905b4b3d253a07d257322dc77459eb373d0e35ec6c6755337149a2734e1d001d75f3343cd253272cd1804e88886388805542111d08811048802b4703d180))) (_Ud 58 (_Uc 0x19e475781af653435ddbf273d167638cf4354ece8324673646262ca1d5cf9f435ddbf273cf4354ee2598b8cfd84e2620a1705f71080fd6767e3b696809a4a69cfb1c67a1aa77b4dac8e48cea8f854e28f41d175518d0f395ec3d054518f00e548819e42111d0880534888089463512d0f36d2c3d43fd02f024918c8) (_Ud 61 (_Ud 28 (_Uc 0xad) (_Ud 34 (_Uc 0x441) (_Ud 34 (_Uc 0x17d084474) (_Ud 34 (_Uc 0x289f3343cd0d7494c9cb346013a2221ce) (_Ud 66 (_Uc 0x161) (_Ud 59 (_Ud 98 (_Uc 0x1a516deb3f0f415106) (_Ud 29 (_Ud 68 (_Ud 69 (_Uc 0x6d) (_Ud 99 (_Uc 0x1a52ffe59b0f415106) (_Ud 71 (_Ud 72 (_Uc 0x71) (_Ud 73 (_Uc 0xd2b08ee16530f415146) (_Ud 74 (_Ud 75 (_Uc 0x1f1) (_Ud 100 (_Uc 0xd2c21ee2f670f415146) (_Ud 77 (_Ud 78 (_Uc 0x1f5) (_Ud 101 (_Uc 0xd2c626e2b430f415146) (_Ud 80 (_Ud 81 (_Uc 0x1f9) (_Ud 82 (_Uc 0xd2cb06e257f0f415146) (_Ud 83 (_Ud 84 (_Uc 0x2d1) (_Ud 102 (_Uc 0xd2d01ee369f0f415146) (_Ud 88 (_Ud 89 (_Uc 0x475) (_Ud 103 (_Uc 0xd2d02ee36a30f415146) (_Ud 91 (_Ud 92 (_Uc 0x781) (_Ud 93 (_Uc 0xd2de7ee279f0f415146) (_Ud 94 (_Ud 95 (_Uc 0x785) (_Ud 104 (_Uc 0xd2de8ee36a70f415146) (_Uc 0x86bef467a7ef3e3884c28c86bef367a7ef2e3884c28c86bef267a7ef1e3884c28c86bef167a7ef0e3884c28c86bef067a7eefe3884c28c86beef67a7eeee3884c28c86beee67a7eede3884c28c86beed67a7eece3884c28c86beec67a7eebe3884c28c86beeb67a7eeae3884c28c86beea67a7ee9e3884c28c2fb88407cfc7dd2cc8b2c3e358c6c66289fa84e1520e871a5dd1dc6e861e82a28d0c6e7fb9db12138634290834bb9bb8dccc3d05451a0cdcbf72b624270c68220469772771b9187a0a8a3401b8fee36c484e18cfe3f0d2ee2ee37130f4151467d370fdc2d8909c319f07b1a5dc1dc6e061e82a28cf46dffb7db12138633c8f034bb7bb8dbcc3d054519dcdbbf6eb624270c6761d46976e771b7187a0a8a33a1b6fedb6c484e18ce6390d2edaee36d30f4151467136cfdb2d8909c319c06f1a5db1dc6d861e82a28cdc6d7fb5db1213863368d834bb5bb8dacc3d054519acdabf6ab624270c66a1a4))) (_Uc 0x435ef4b3d3e81b1c426146)))) (_Uc 0x435ef4fde9cf4f1c426146)))) (_Uc 0x435e31bdeacf4f1c426146)))) (_Uc 0x435e5873d3e8131c426146)))) (_Uc 0x435e58bad1cf4f1c426146)))) (_Uc 0x435e317bdacf4f1c426146)))) (_Uc 0x435df373d3d1f31c426146)))) (_Uc 0x435da47845cf4f1c426146)))) (_Uc 0x435d7b3a08cf4f1c426146)) (_Uc 0x17d))) (_Ud 62 (_Uc 0x17502f80d90f3592da43304f438c2d53b1edd647446772958a4c2874) (_Ud 22 (_Ud 136 (_Ud 137 (_Uc 0xc50fbfacecfc7168c5b7debe09f591cfe343fc119cae562a30a) (_Uc 0x2114c5b3f1d733690cc1169f7bf520e35e8b8cc918742114f3f36cd0f34a1d7b3deeef6f495cc8b764d647593d1170467484629a06c4d507c2a6a418db3435da47845cf4f8c7d257459cd43341e62e33f61389a224e152ce316e803611ef6f305257310d119dca5629642a39c340a0862dae56c23c63e60a4ae621a233b94ac52c8547390001c52047027d16a4f3f407d0f371be3176d5f7b78c1dd938c2d11704541312242ce43cd0d75ccd59f6d5df3b4aadb4f0548185a51684db3168eb332a631b6d5f4d4e5e2598b8cef817898928c5b666d72ba05cc1495cc43446772958a590a8e708eab22c0378ab8168aa0a60ddaa403f2a2280374b2862d9f8eccdae57189d69660c20e8f5ad471aa2332c68d10019f4fc07d5384d03143efeb3b3f1c5a3843dc6f6704fac8e7f1a1fe08ce572b151a54600f8a58941e7ec23b8594eb07628c9200e290239161e7e5ffcb37583b10663006d451101d228)) (_Uc 0x174c5b3f1d733a00da434a9e307169cd07df0f464e882861d068141005d316d72b690e8278c7d2a78c1d257310d119dca5629642a49c6d98b472c7952bd9d04edabe9a9cb9d0eb87ac8f31719df02f1318504fa62db336b95d017413a4af183988748cee5978a427e42a4248e0df2c600da8a22037aa191618b67e3b336b95b487413d696953c60f083a3d6b51c6a88ccd1a341d10019f4fc)) (_Ud 141 (_Uc 0x4ead0f3435eb4b259c15146) (_Uc 0x1a517ddb3487be99827a1c226a9d8f6eb23a233642a5143a034a3ab8b472c7952bd9cb3eb41c4b31719d20562620a1d5d0d7691e1173d3e31f967d257459cd43341e62e33f61389a224e152ce17ddb308e60c63f2cfef9e2d38f6e683f45c6650c2fbb6567d84730682b169c7b7520e35df2ec4a6e8e2c65cad3ab8c7f7c747ad6a36d4c301c64023c01c52047027d16a50f3168eb2f2a63176d5cc5f044c38c2d28b42d85a3accca98c6db57d3659f4e5e2598b8cef817898a290f3435d59f6d5e82b7ced2ab6d3c1520617ddb3336b95d02f2cf98292b988688cee52b14b21524e4010f3168e30fa0adf3b4aadb4f054718fc11d5645806f15702d15414c1bb54807e5445006e96501f54e1343cfe10f71591d62345193007c52c4a0f3f611dc2ca7588d1464900714811c8b06f963006d451101d06f543238)))))))))) (_Uc 0x101ef68a78aeeb290de587c63633841385472901ef68a7bb86989aca437961f18d8ce104e1520a1e00611e10d7964c9cf7ccc7ab09851874)))) (_Ud 50 (_Uc 0x289c14f0c86f518d44be4433886c244147c7c67054074f0d997df5eb53e45b4f402e22e33a63e32f06c4c59c51c1501cfbb4f0d287494e323426d44b3f8d0ff04672b958abc1b13987015a381e87ad943eed14f429d31359544b4f0e3233f8d0ff4eec33b323151a5205e7ad9f267ddaabe9e1cb264e7c646a41a36692bcb466a182338c3e2638a1d0a382a039f769e1a4a7191c23684da8967f1a1fe08ce572b1578362730e02b4703d1463416db4bac480831d1240027ad9ef6e0a9d69e1b32f4179e86a33b6a6805a233c0b898c2902f05aebe66929939688c8d1804e31c0568e07a488009eb65114f429d31359544bad3c96743fdc67746660c7adcb264e7d69e3d584c28c3a205e0b5d494eb4f272d1191a3009c6380ad1c0f40489463416d44b6d2c3d43fd02f024918e8900d8) (_Ud 34 (_Uc 0x14d) (_Ud 34 (_Uc 0x205e7ad9ef68a78aeeb2a9d69e1961f18d8ce104e1524a122478018478084474) (_Ud 34 (_Uc 0x395) (_Ud 29 (_Ud 55 (_Ud 54 (_Uc 0x7c7b64f0d287416ca3b3d0e11354ec7b7591d119b2152ca) (_Ud 147 (_Uc 0x817911e51d9f8e9e1efb7593ac8fc882338a3e1224a) (_Ud 148 (_Uc 0x20203e7e3a786943b32f7b9c64f0898f56989a22eb23d65648cf42e2638a435d7b3a08cf4f8c9c7ab0986190d7691e1173d3e3271eac2618680d8fc74f0d28771bd8478c9cc1841d517520e35446668dccb63f1d64b611eb538c9cc1841d1eb46ce35446660c7c406c7e3a786c23c237193983083aa2e7a1c6a88ccc1a4801c520472017ff2cda02664fa73e0a0c3318036a28884016deb3f404cc9f4e7c141866201614200ad1c0f4) (_Ud 28 (_Uc 0xad) (_Uc 0x79fb628ecfc7495d3c34a1f7ef593d8e3341e31b19ef11854b29b21aeedf939ee37a9075abe9a9cba00712cc5c677b066262ca6c2d1af674119535abe9a9cba00712cc5c677b0662628a6c2d1b48f08b9535abe9a9cba00712cc5c677b0662628a3cfdb1f8e9e1a50ee37b08e60deee2d3b1c6a41c6bd8d8ccd180714811c1c058c01b5144406fd620161420f43cfd46395eeb12820c784b9ccb6592eb5328ecf438c2d53b1edd647446772958a4a2901f4f0d003435f7eb665d64b846ef73495cc8bdf9d647593d1170467484629a06c4d507c2a7a479fb64f0d003592da43846f7e3305257310d119dca5629642a59c090d75ece8233d3e5a7520e32b317c11312336435da47845cf4f846e5a7520e32bd354b7894919d08562630a6c86bbe6e7a7a3e708dcb4ea41c657a6a96f129233a10ac4c614d90d78c5ef6b3d3e11b969d4838caf4d52de2524674215898c29b21af2c5d68e7a7cb4ea41c657a6a96e9ddc4b31719f582f131851e7ed8fc74f0e583306f77169d8e38cadf3b4eee35ec6c6668c0fca88a01e7f189b8ad0eb12828cca03ea9c26879fc21ee2f67ac4a0a33200f8a58941e7ec23b8594eb12828c9200e290238380b18036a28880dfac44b0817f32d9a43df7cc13d0e30b54ec7b7591d119dca56292ca950161420f4920f8))))) (_Uc 0x40407cfc74f0d287dfcca3b3d0e1138d5119e8361528a)) (_Uc 0x102f108a78aeeb2a80e9e1961f18d8ce104e1520a122478018478))))))) (_Ud 54 (_Ud 145 (_Ud 61 (_Ud 28 (_Uc 0xad) (_Ud 50 (_Uc 0x205e7ad9f76e0a4aea75a786bd9f0367a1ac9e805a2338b2318e05c4c61c009eb651c14f0e10b272c119ee363209c739100c89c1416cfbb53ad99be05eb1f542db53046788d8c8d18967067a2a59f267ddaabebd9d6be7a7df0ea41a36692bcb466a182338c3e2634a1d35d8c3e10bbe1d09b512cfe343fe11504e089083910416c5b7ad6eb13820d361f9889eb67bdb82a75af67c099e86a33b6a6805a233c0b898b2b113d6cfaf7054eb691f80fe45b4f402e22e33a63e32f06c4c51d889eb651c1611dc2897c886710d8488280714811cc44f5b28b2c21672bbe7e989867b1719722720e3d6da47e02cf4fbe0c7ab098618740075d43ce80bbe0c9cb446468c02718e47105b2fff807ac4f0835013e003aea1e65ffa897c0192ce7a1a20d2069e006d451109d033d3d6d7b3ad7cf4fbdfc7ab098618740075d43ce10bbdfc9cb446468c02718e44105b16deb5bac4c0834d9381a8009eb67d7b82a75a786bd9efffc8b69e805c45c674c7c65e0d898b3902f05aec2177bd939688c8d1804e31c8802d777fbad7d02f3d3f64f4e7d44b43fc09286416c5b7ad6eb13220d364d081782d745b7512f7f7259cf43441a40d32003aea1e62dba8977bd92ce7a1a20d20635260058508) (_Uc 0x2b200b6772d05b494e82f495cc8b71dd167acdcf438d7b1b19d54cdc52689cd38741d948805642111d088110488))) (_Uc 0x6227ad9ef6e0a9d6ccbd05e7a1a8ceda9a01688cf02e262ca)) (_Uc 0x101f264eba80e7ddbb96ccb9e86b27be7e9898a338a3e31644c59c2a59f76aafa9d6ccbc647c119528d9a4af2d19a8608ce30f898c287405a4757772d05b3eed2533d0d5db897b1b19dcb2f189a2720e1d03147054073eed2538c8d09b5bbcfe343fc119cae562af06c4e59c4402d21088e844088244015a381e8a31a0b7c0fd60d041a84)) (_Uc 0x4080f93aeee5a1ae7dda9d6ccb9e86aedcb47c1ba62688ce22e329a23189a7203ebdc1495ddcb21bd997847dc77459d44b43fcfb32467a898d28c805b43200679fb6772d2533d0d5db897b1b19dcb2f189a2724e1d076522016d08447422044122102270486f16dd44be0ccfe343fcfb32467fc462a28ac45c121bd7b3e0bf82b3d0d4676d3d00b44678171314562289c121be10b272c119ee363209c63910a300144e090de2dba897c1392ce87fb8cee8cca1a880585083200ad1c0f4)))
  h (by decide +kernel)
end FP3x9P3

theorem payF3x9P {j:ℕ} {i b v k r e w g a z u n D:ℤ} {height c y:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:5≤j) (mid:Middle69 i v k r e w g a)
 (tw:(e+u)%4≤1)
 (hb:32≤height) (hd:32∣height) (lower:g≤0∨height≤g) (upper:g≤height∨2*height≤g)
 (gt3:g≤2*height ∨ 3*height≤g) (cd:g≤height ∨ 3*height≤g ∨ g≤c) (cn:0≤c) (cg:g-height≤c)
 (yl: -((e+u)%2)≤y) (rise:g=height → height+2≤e+u → 3*height≤2*(y+e+u))  (sp:2*w≤r+2*i ∨ w+e≤r+g+i) (evD:u=0 → D%2=0):
 0 ≤ (221)*i+(-24)*b+(-189)*v+(92)*k+(63)*r+(-22)*e+(-53)*w+(-41)*g+(41)*D+(14)*c+(51)*y+(15)*(a-a%2) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ma⟩:=mid
 have gd:32∣g:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ hj) gd
 have zd:32∣z:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ hj) zd
 norm_num at cs ord
 by_contra! bad
 have mZ0 := ii
 have mZ1 := _w39 bi
 have mZ2 := bn
 have mZ3 := vn
 have mZ4 := _w29 iv
 have mZ5 := en
 have mZ6 := _w2 eu
 have mZ7 := _w16 er
 have mZ8 := _w17 er
 have mZ9 := rn
 have mZ10 := _w8 ki
 have mZ11 := _w15 so
 have mZ12 := an
 have mZ13 := _w78 ord
 have mZ14 := _w114 ord
 have mZ15 := _w30 lo
 have mZ24 := cn
 have mZ25 : 0 ≤ y + (1) := by clear * - yl;omega
 have mZ26 := _w79 an
 have mZ31 : 0 ≤ (-221)*i + (24)*b + (189)*v + (-92)*k + (-63)*r + (22)*e + (53)*w + (41)*g + (-41)*D + (-51)*y + (-14)*c + (-30)*(a/2) + (-1) := by clear * - bad;omega
 have mZ33 := _w51 e
 have mZ34 := _w186 ii
 have mZ36 := _w185 r e
 have mZ48 : 0 ≤ (-2)*k + w + (2*k-w) := by clear * - ii;omega
 have mZ49 : 0 ≤ (2)*k + (-1)*w + (-1)*(2*k-w) := by clear * - ii;omega
 have mZ54 : (0 ≤ (-1)*(2*k-w) + (-3) ∨ 0 ≤ (2*k-w) + (2)) := by clear * - ii;omega
 have mZ59 : (0 ≤ (-1)*(2*k-w) ∨ 0 ≤ (2*k-w) + (-1)) := by clear * - ii;omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,mode9⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f68 : 0 ≤ (-1)*z + u + D + (-2)*((u-z)/2) := by clear * - lo zd;omega
  have f72 : 0 ≤ (-1)*e + z + (-1)*u + (4)*((e+u-z)/4) + (1) := by clear * - tw yl zd;omega
  exact FP3x9P0.cert (_B 16 (_W 0 i b v k r e w g a z u D y c ((r-e)/2) (a/2)) (_P 16 ((u-z)/2) ((e+u-z)/4))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,mZ3⟩⟩,⟨⟨mZ4,mZ5⟩,⟨mZ6,⟨mZ7,mZ8⟩⟩⟩⟩,⟨⟨⟨mZ9,mZ10⟩,⟨mZ11,mZ12⟩⟩,⟨⟨mZ13,mZ14⟩,⟨mZ15,⟨(_w46 sh),(_w57 sp)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w53 g0),(_w13 g0)⟩,⟨(_w54 wi),(_w55 z3 vn ii iv)⟩⟩,⟨⟨(_w199 zl),(_w56 mz)⟩,⟨mZ24,⟨mZ25,mZ26⟩⟩⟩⟩,⟨⟨⟨(_w62 z u),f68⟩,⟨(_w200 tw yl zd),⟨f72,mZ31⟩⟩⟩,⟨⟨_Tu,mZ33⟩,⟨mZ34,⟨_Tu,mZ36⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by clear * - ge;omega
  have mZ39 : 0 ≤ g + (-32) := by clear * - ge gd;omega
  rcases mode9 with far|near|high
  ·have f35 : 0 ≤ r + (-1)*g := by clear * - far;omega
   have f40 : 0 ≤ i + (2)*r + (-1)*w := by clear * - far;omega
   exact FP3x9P1.cert (_B 8 (_H 0 i b v k r e w g) (_Q 8 D y c (a/2))) ⟨⟨⟨mZ0,⟨mZ2,mZ4⟩⟩,⟨mZ6,⟨mZ11,mZ15⟩⟩⟩,⟨⟨f35,⟨f40,mZ39⟩⟩,⟨⟨mZ24,mZ25⟩,⟨mZ26,mZ31⟩⟩⟩⟩
  ·have f35 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
   have f36 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
   have f37 : 0 ≤ i + r + (-1)*g + D := by clear * - near;omega
   have f38 : 0 ≤ u := by clear * - near;omega
   have f39 : 0 ≤ (-1)*u := by clear * - near;omega
   have f42 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
   have f50 : 0 ≤ (-1)*e + (-1)*u + (4)*((e+u)/4) + (1) := by clear * - tw;omega
   have f61 : 0 ≤ e + u + y + (-4)*((e+u)/4) := by clear * - yl tw;omega
   have f68 : 0 ≤ (-1)*g + D + (-2)*((D-g)/2) := by clear * - evD near gd;omega
   have f69 : 0 ≤ g + (-1)*D + (2)*((D-g)/2) := by clear * - evD near gd;omega
   exact FP3x9P2.cert (_B 16 (_W 0 i b v k r e w g u D y c ((r-e)/2) (a/2) ((e+u)/4) ((D-g)/2)) (_L (2*k-w))) ⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,⟨mZ3,mZ4⟩⟩⟩,⟨⟨mZ5,mZ6⟩,⟨mZ7,⟨mZ8,mZ9⟩⟩⟩⟩,⟨⟨⟨mZ10,mZ11⟩,⟨f35,⟨f36,f37⟩⟩⟩,⟨⟨f38,⟨f39,f42⟩⟩,⟨f50,⟨mZ24,mZ25⟩⟩⟩⟩⟩,⟨⟨⟨⟨f61,mZ26⟩,⟨mZ48,⟨mZ49,f68⟩⟩⟩,⟨⟨f69,mZ31⟩,⟨mZ36,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨mZ33,mZ54⟩,⟨_Tu,⟨mZ34,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,mZ59⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩
  ·have f13 : 0 ≤ z := by clear * - zn;omega
   have f33 : 0 ≤ (-1)*z := by clear * - zz;omega
   have f34 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
   have f35 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
   have f36 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
   have f37 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
   have f38 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
   have f39 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
   have f40 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
   have f47 : 0 ≤ height + (-32) := by clear * - hb;omega
   have f48 : 0 ≤ (-1)*height + (32)*(height/32) := by clear * - hd;omega
   have f49 : 0 ≤ height + (-32)*(height/32) := by clear * - hd;omega
   have f50 : (0 ≤ (-1)*g ∨ 0 ≤ g + (-1)*height) := by clear * - lower;omega
   have f51 : (0 ≤ (-1)*g + height ∨ 0 ≤ g + (-2)*height) := by clear * - upper;omega
   have f53 : (0 ≤ (-1)*g + height ∨ (0 ≤ g + (-3)*height ∨ 0 ≤ (-1)*g + c)) := by clear * - cd;omega
   have f55 : 0 ≤ (-1)*g + c + height := by clear * - cg;omega
   have f58 : (0 ≤ (-1)*g + height + (-1) ∨ (0 ≤ g + (-1)*height + (-1) ∨ (0 ≤ (-1)*e + (-1)*u + height + (1) ∨ 0 ≤ (2)*e + (2)*u + (2)*y + (-3)*height))) := by clear * - rise;omega
   have f78 : 0 ≤ g + (-3)*height + (-32)*((g-3*height)/32) := by clear * - gd hd;omega
   have f79 : 0 ≤ (-1)*g + (3)*height + (32)*((g-3*height)/32) := by clear * - gd hd;omega
   have f84 : 0 ≤ (-1)*e + D + y + (2) := by clear * - lo tw yl eu en;omega
   have f87 : 0 ≤ (-1)*k + r + (k-r) := by clear * - ii;omega
   have f88 : 0 ≤ k + (-1)*r + (-1)*(k-r) := by clear * - ii;omega
   have f91 : 0 ≤ (-1)*g + u + D + (-2)*((u-g)/2) := by clear * - gd lo;omega
   have f92 : 0 ≤ e + (-1)*g + u + (-4)*((e+u-g)/4) := by clear * - tw gd;omega
   have f93 : 0 ≤ (-1)*e + g + (-1)*u + (4)*((e+u-g)/4) + (1) := by clear * - tw gd;omega
   have f95 : 0 ≤ (-3)*r + (2)*g + (3*r-2*g) := by clear * - ii;omega
   have f96 : 0 ≤ (3)*r + (-2)*g + (-1)*(3*r-2*g) := by clear * - ii;omega
   have f101 : (0 ≤ (-1)*e + g + (-1)*u + (1) ∨ 0 ≤ e + (-1)*g + u + (-4)) := by clear * - tw gd;omega
   exact FP3x9P3.cert (_B 16 (_W 0 i b v k r e w g a z u D y c height ((r-e)/2)) (_H 16 (a/2) (height/32) ((g-3*height)/32) (2*k-w) ((u-g)/2) ((e+u-g)/4) (k-r) (3*r-2*g))) ⟨⟨⟨⟨⟨⟨⟨mZ0,mZ1⟩,⟨mZ2,⟨mZ3,mZ4⟩⟩⟩,⟨⟨mZ5,mZ6⟩,⟨mZ7,⟨mZ8,mZ11⟩⟩⟩⟩,⟨⟨⟨mZ12,f13⟩,⟨mZ13,⟨mZ14,mZ15⟩⟩⟩,⟨⟨(_w47 an),f33⟩,⟨f34,⟨f35,f36⟩⟩⟩⟩⟩,⟨⟨⟨⟨f37,f38⟩,⟨f39,⟨f40,mZ39⟩⟩⟩,⟨⟨f47,f48⟩,⟨f49,⟨f50,f51⟩⟩⟩⟩,⟨⟨⟨f53,mZ24⟩,⟨f55,⟨mZ25,f58⟩⟩⟩,⟨⟨mZ26,⟨mZ48,mZ49⟩⟩,⟨f78,⟨f79,f84⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f87,f88⟩,⟨(_w62 g u),⟨f91,f92⟩⟩⟩,⟨⟨f93,(_w200 tw yl gd)⟩,⟨f95,⟨f96,f101⟩⟩⟩⟩,⟨⟨⟨mZ31,_Tu⟩,⟨mZ34,⟨mZ33,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨mZ59,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨mZ54,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩⟩⟩
namespace FP3x9K0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 12 (_B 6 (_B 3 (_Y 0 _uf1 _uf4 _uf2) (_Y 3 _uf7 _uf13 _uf27)) (_B 9 (_Y 6 _uf0 _uf3 _uf16) (_Y 9 _uf29 _uf11 _uf31))) (_B 18 (_B 15 (_Y 12 _uf47 _uf48 _uf49) (_Y 15 _uf17 _uf105 _uf155)) (_B 21 (_Y 18 _uf156 _uf356 _uf257) (_Y 21 _uf132 (_up (_a _v3 (_n 1))) _uf358))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x1aab3abce85fa37e7afbe86abf821102c828f3778ed0bf547d567478d83b4e1df4355fc112860f0231100f37559d78b579d0bf46fe5ab3d7df4355fd508da10a41651c79bbc7685faa3eccfaacf7c7b7b6fa1aafe089431e6eaf3a17ea8fa0367d5df1ededbe86abf82250c281e6e85faa3e7d5f08694fa97ec1da70e0b9230a103982808c79baacebc5abcea8fae76c1dd0675b19e8e94f82172c6130500f02311002c96bc13046035567579d0bf3d7d12f7d0ef8b9426091051e6eab3af16af3a1672d5a646dedd6c67a3a546e85fe2e0b2ca0b383b04c1184813044)
  h (by decide +kernel)
end FP3x9K0
namespace FP3x9K1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 8 (_H 0 _uf4 _uf6 _uf2 _uf7 _uf0 _uf3 _uf67 _uf31) (_B 12 (_Q 8 _uf8 _uf50 _uf74 _uf32) (_B 14 (_P 12 (_up (_a _v12 (_n (-16)))) (_up (_a _v11 _em100))) (_Y 14 (_ud (_up _em0) (_up (_a _v7 _em14))) (_up (_a (_a _v10 _v12) (_n 1))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-9) _v0) (_m 16 _v2)) (_m (-8) _v3)) (_m (-5) _v4)) _em73) _v6) (_m 7 _v7)) (_m (-7) _v9)) _em4) (_n (-1))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x966a4bad9d09396cd13f436d1df0400720a966a4bad9d09396ccf47a83d1df436c102460a195b03811838adad56720ee1db96aeb67424e5b33d1d0db477cd0822072ca656c0e0460e01c)
  h (by decide +kernel)
end FP3x9K1
namespace FP3x9K2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 16 (_W 0 _uf4 _uf6 _uf2 _uf7 _uf157 _uf158 _uf0 _uf3 _uf16 _uf130 (_up (_a (_a _v10 _v12) (_m (-2) _v17))) _uf360 _uf12 _uf8 _uf58 _uf159) (_B 24 (_H 16 (_up _v10) _uf258 _uf160 _uf32 _uf361 (_up (_a _v15 (_n (-16)))) (_up (_a _v15 (_m (-16) _v18))) (_up (_a _em5 (_m 16 _v18)))) (_B 28 (_Q 24 _uf161 _uf162 _uf131 _uf152) (_B 30 (_P 28 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-9) _v0) (_m 16 _v2)) (_m (-8) _v3)) (_m (-5) _v4)) _em73) _v6) (_m 7 _v7)) (_m (-7) _v12)) _em7) (_n (-1)))) _uf71) (_Y 30 _uf151 (_ud (_up (_a _em12 (_n 31))) (_up (_a _v16 (_n (-32))))) _uf259)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x966123be6d14f742d1bfe14d0573d7c10e120e24a5dcc1a0461a2595e2d2b3848d14f742d1bf3d7e5b7415c50e120e28a96578b692eb6fadccfa3be5ddd3453dd0b46fcf5f96dd05714384820e2a595e2ef9b848d14f96fd1bf3d7e5b7415c50e120e28aadad5675e2da4b96ee5ab3e8eb6fbe5d1bb515ef93e13ddcf9bfcf5f96dd057143848212286c200cdb5e2e123453dd0b5e1f84b46fd1033d7e5b7415c50e120e30a1f3847569c100861e0745dcc1a0461a048)
  h (by decide +kernel)
end FP3x9K2
namespace FP3x9K3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 17 (_B 8 (_H 0 _uf4 _uf6 _uf2 _uf7 _uf0 _uf3 _uf14 _uf16) (_B 12 (_Q 8 _uf29 _uf11 _uf12 _uf8) (_B 14 (_P 12 _uf52 _uf53) (_Y 14 (_up (_a (_a _v5 _v10) _em35)) _uf32 (_up (_a _v14 (_n (-16)))))))) (_B 25 (_H 17 (_up (_a _v14 (_m (-16) _v16))) (_up (_a _em19 (_m 16 _v16))) _uf363 _uf260 (_up (_a (_a (_a _em1 _em4) _em20) (_n 1))) _uf261 _uf364 _uf163) (_B 29 (_Q 25 (_up (_a (_a (_a (_a _v5 _v10) _v12) _v14) _em35)) _uf262 _uf365 _uf358) (_B 31 (_P 29 (_ud (_up (_a _em5 (_n 19))) (_up (_a _v15 (_n (-20))))) _uf10) (_Y 31 _uf15 _uf366 _uf101)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x4b3249be8f7cfc65e8eff0b696dd06eb7d821c286336c83b7d1d06bb75d1df3d3e8378cdeb77668f02e1cb0b86c50c9674b241dbe8ec4bdf4e82ba41ecd1a35e8ef9e9e687282e0c2ca96483b7d1e32f415d087668d1af477cf4f3439417061451076fa3c4776cdbd2ee8fc24f7d1a6c6df3b3468d79e9e0e020c34a17084336e493be7d06b88ed4275c0e9ef404e8378cdeb776f7d90d9a3100739aace41dbe8e835dbf68ef9e9f41bc66f5bbb3478170e585c362864c387c1e25920edf478cbd057483f8578ccdbef477cf4f3439417061650e83626de0b0230b12c9076fa3c65e82ba41ecd1d3668ef9e9e687282e0c28a4dbc1604616068)
  h (by decide +kernel)
end FP3x9K3

theorem edgeK6 {j:ℕ} {i b v k r e w g a z u n D h height c y:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:6 ≤ j) (mid:Middle69 i v k r e w g a) (gap:h=16 ∨ h=32 ∨ 64 ≤ h) (zy0:g=0 → (0 ≤ e+u-z → -(e+u-z) ≤ y) ∧ (e+u-z<0 → e+u-z-2 ≤ y))
 (tw:(e+u)%4 ≤ 1)
 (lower:g ≤ 0 ∨ height ≤ g)
 (upper:g ≤ height ∨ 2*height ≤ g)
 (gt3:g ≤ 2*height ∨ 3*height ≤ g)
 (gt4:g ≤ 3*height ∨ 4*height ≤ g)
 (cd:g ≤ height ∨ 3*height ≤ g ∨ g ≤ c)
 (cn:0 ≤ c)
 (cg:g-height ≤ c)
 (es:4*h=height)
 (hh:16 ≤ h)
 (hs:16∣h)
 (yl:-h-(e+u)%2 ≤ y)
 (ny0:u=0 → 0<n → n-h-(n+e)%2 ≤ y)
 (roundG:e+u+y ≤ g ∨ g+2*h ≤ e+u+y)
 (round2:e+u+y ≤ g+2*h ∨ g+4*h ≤ e+u+y)
 (rMinus:e+u+y ≤ g-2*h ∨ g ≤ e+u+y)
 (rPlus:e+u+y ≤ g+4*h ∨ g+6*h ≤ e+u+y) :
 0 ≤ (9)*i+(-16)*v+(8)*k+(5)*r+(2)*e+(-1)*w+(-7)*g+(7)*D+(1)*y := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 have gd:64∣g := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd:64∣z := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) zd
 norm_num at cs ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f30 : 0 ≤ g := by clear * - g0;omega
  have f31 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f32 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f34 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f37 : (0 ≤ k + (-1)*r + w + D ∨ 0 ≤ (-1)*k + r + (-1)*w + D) := by clear * - zl;omega
  have f50 : (0 ≤ (-1)*e + z + (-1)*u + (-1) ∨ 0 ≤ e + (-1)*z + u + y) := by clear * - zy0 g0;omega
  have f51 : (0 ≤ e + (-1)*z + u ∨ 0 ≤ (-1)*e + z + (-1)*u + y + (2)) := by clear * - zy0 g0;omega
  have f73 : (0 ≤ (-1)*e + z + (-1)*u + (-3) ∨ 0 ≤ e + (-1)*z + u) := by clear * - tw zd;omega
  have f75 : (0 ≤ (-1)*e + z + (-1)*u + (-1) ∨ (0 ≤ e + (-1)*z + u + (-1) ∨ (0 ≤ e + (-1) ∨ 0 ≤ D))) := by clear * - tw zd lo en eu;omega
  have f82 : 0 ≤ r + (-1)*e := by clear * - en er rn eu;omega
  have f83 : 0 ≤ k + (1) := by clear * - ki ii iv vn;omega
  have f89 : 0 ≤ (-9)*i + (16)*v + (-8)*k + (-5)*r + (-2)*e + w + (7)*g + (-7)*D + (-1)*y + (-1) := by clear * - bad;omega
  exact FP3x9K0.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 a z u D) (_L y))) ⟨⟨⟨⟨f0,⟨f2,f4⟩⟩,⟨f5,⟨f9,f10⟩⟩⟩,⟨⟨f11,⟨f12,f20⟩⟩,⟨f21,⟨f22,f28⟩⟩⟩⟩,⟨⟨⟨f30,⟨f31,f32⟩⟩,⟨f34,⟨f37,f50⟩⟩⟩,⟨⟨f51,⟨f73,f75⟩⟩,⟨f82,⟨f83,f89⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f33 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f34 : 0 ≤ r + (-1)*g := by clear * - far;omega
  have f35 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
  have f42 : 0 ≤ g + (-16) := by clear * - ge gd;omega
  have f43 : 0 ≤ h + (-16) := by clear * - hh;omega
  have f47 : 0 ≤ height + (-4)*h := by clear * - es;omega
  have f49 : (0 ≤ (-1)*g ∨ 0 ≤ g + (-1)*height) := by clear * - lower;omega
  have f56 : 0 ≤ y + h + (1) := by clear * - yl;omega
  have f62 : 0 ≤ (-9)*i + (16)*v + (-8)*k + (-5)*r + (-2)*e + w + (7)*g + (-7)*D + (-1)*y + (-1) := by clear * - bad;omega
  exact FP3x9K1.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 a D y height) (_L h))) ⟨⟨⟨⟨f2,f3⟩,⟨f4,f5⟩⟩,⟨⟨f11,f12⟩,⟨f22,f28⟩⟩⟩,⟨⟨⟨f33,f34⟩,⟨f35,f42⟩⟩,⟨⟨f43,f47⟩,⟨f49,⟨f56,f62⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f23 : 0 ≤ u + D + (-2)*(u/2) := by clear * - lo;omega
  have f25 : 0 ≤ (-1)*u + (2)*(u/2) + (1) := by clear * - ii;omega
  have f32 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f33 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f35 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
  have f36 : 0 ≤ i + r + (-1)*g + D := by clear * - near;omega
  have f37 : 0 ≤ u := by clear * - near;omega
  have f38 : 0 ≤ (-1)*u := by clear * - near;omega
  have f40 : (0 ≤ r + w + (-2)*g + (-1)*a + n ∨ 0 ≤ i + r + (-2)*g + (2)*n) := by clear * - near;omega
  have f44 : 0 ≤ g + (-16) := by clear * - ge gd;omega
  have f45 : 0 ≤ (-1)*n + y + h + (1) := by clear * - ny0 near;omega
  have f46 : 0 ≤ h + (-16) := by clear * - hh;omega
  have f47 : 0 ≤ h + (-16)*(h/16) := by clear * - hs;omega
  have f48 : 0 ≤ (-1)*h + (16)*(h/16) := by clear * - hs;omega
  have f49 : 0 ≤ (-1)*height + (4)*h := by clear * - es;omega
  have f50 : 0 ≤ height + (-4)*h := by clear * - es;omega
  have f52 : (0 ≤ (-1)*g ∨ 0 ≤ g + (-1)*height) := by clear * - lower;omega
  have f53 : (0 ≤ (-1)*g + height ∨ 0 ≤ g + (-2)*height) := by clear * - upper;omega
  have f65 : 0 ≤ (-9)*i + (16)*v + (-8)*k + (-5)*r + (-2)*e + w + (7)*g + (-7)*D + (-1)*y + (-1) := by clear * - bad;omega
  exact FP3x9K2.cert (_B 16 (_W 0 i b v k r e w g a z u n D y height h) (_Y 16 ((r-e)/2) (u/2) (h/16))) ⟨⟨⟨⟨⟨f2,f3⟩,⟨f4,f5⟩⟩,⟨⟨f7,f8⟩,⟨f11,f12⟩⟩⟩,⟨⟨⟨f20,f22⟩,⟨f23,f25⟩⟩,⟨⟨f32,f33⟩,⟨f35,f36⟩⟩⟩⟩,⟨⟨⟨⟨f37,f38⟩,⟨f40,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩,⟨⟨⟨f49,f50⟩,⟨f52,f53⟩⟩,⟨⟨f65,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f32 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f33 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f34 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
  have f36 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
  have f40 : 0 ≤ e + u + (-4)*((e+u)/4) := by clear * - ii;omega
  have f42 : 0 ≤ g + (-16) := by clear * - ge gd;omega
  have f43 : 0 ≤ h + (-16) := by clear * - hh;omega
  have f44 : 0 ≤ h + (-16)*(h/16) := by clear * - hs;omega
  have f45 : 0 ≤ (-1)*h + (16)*(h/16) := by clear * - hs;omega
  have f46 : 0 ≤ (-1)*height + (4)*h := by clear * - es;omega
  have f47 : 0 ≤ height + (-4)*h := by clear * - es;omega
  have f48 : 0 ≤ (-1)*e + (-1)*u + (4)*((e+u)/4) + (1) := by clear * - tw;omega
  have f49 : (0 ≤ (-1)*g ∨ 0 ≤ g + (-1)*height) := by clear * - lower;omega
  have f50 : (0 ≤ (-1)*g + height ∨ 0 ≤ g + (-2)*height) := by clear * - upper;omega
  have f56 : 0 ≤ y + h + (1) := by clear * - yl;omega
  have f57 : 0 ≤ e + u + y + h + (-4)*((e+u)/4) := by clear * - yl tw;omega
  have f58 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y + (-2)*h ∨ 0 ≤ e + (-1)*g + u + y) := by clear * - rMinus;omega
  have f59 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y ∨ 0 ≤ e + (-1)*g + u + y + (-2)*h) := by clear * - roundG;omega
  have f62 : 0 ≤ (-9)*i + (16)*v + (-8)*k + (-5)*r + (-2)*e + w + (7)*g + (-7)*D + (-1)*y + (-1) := by clear * - bad;omega
  exact FP3x9K3.cert (_B 16 (_W 0 i b v k r e w g a z u D y height h ((e+u)/4)) (_L (h/16))) ⟨⟨⟨⟨⟨f2,f3⟩,⟨f4,f5⟩⟩,⟨⟨f11,f12⟩,⟨f13,f20⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f32,f33⟩⟩,⟨⟨f34,f36⟩,⟨f40,⟨f42,f43⟩⟩⟩⟩⟩,⟨⟨⟨⟨f44,f45⟩,⟨f46,f47⟩⟩,⟨⟨f48,f49⟩,⟨f50,f56⟩⟩⟩,⟨⟨⟨f57,f58⟩,⟨f59,f62⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩
namespace Seed6K0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 16 (_W 0 _uf1 _uf9 _uf4 _uf6 _uf2 _uf7 _uf5 _uf13 _uf27 _uf0 _uf3 _uf16 _uf29 _uf11 _uf322 _uf31) (_B 24 (_H 16 _uf47 _uf48 _uf49 _uf17 _uf68 _uf105 _uf69 _uf155) (_B 28 (_Q 24 _uf156 _uf51 _uf163 _uf257) (_B 30 (_P 28 _uf132 _uf367) (_Y 30 (_up (_a _em19 (_n 16))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-257) _v0) (_m 25 _v1)) (_m 220 _v2)) (_m (-71) _v3)) (_m (-112) _v4)) (_m 47 _v5)) (_m 40 _v6)) (_m 71 _v7)) (_m (-65) _v11)) (_m (-6) _v12)) _em97) _em40) (_n (-1)))) _uf138)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0xf29e7e985b2865d59e870958c26885f62e0f20a0c79da6168ffab16bb3db9eeebc256c258c27485cb184c40a5fa616ac5f0c67d9b0967d5aece309a2172861d1e53d6d30b2eae44257c2fb4968862548c2e414fa583008c300b8f29e7e849a616ca197567a18c26885dd0a905203ded30b47fcbabe85767184fa2e17a72307905098814bf3dee5c3775cfb32eacfab692df4b668c10f9633e960c0230c02e078f29e7e985b286ad59e86ac5c8a6c258c27485ca1901e76985ab568ff9e86ac5c8a6bb3b096309d2172c6131e53d6d30b562d19b6fbd84b91095b4960fc749c2e5142a5a97e7bdcb86eeb9f66ac5a336df7b096a7db496087ec24e1730a0f05c794f3f424d30b739cf433f8cbab184e90b923002985b9ceac5ad2e8cdb7dec25d07ea7db4960fd81185e48f824b385c0c8019e7e985b286821975741d8c26885c918326168ffa086ac5ad2e8cfb09741d8c26885ca184c79530b562d697467d19b6fbd84b3d0e12b692c1f863e172ca17058794f3f424d30b469d5ab3d0cbab184e90b9233ca985a34eac5ad2e8cdb7dec259e87095b4960fc31f0b9650b82c425eb4b83810c2c0d8190033cfd30b650d5172eae83b184d10b9233e960d8230b82a9a126985b286ad59fee7a1ab168cdb7df19d92202c614031e76985ab568ffab16bb3b09741d8c26885ca19f4b06c1185c1306c794f5b4c2d58b466dbef612e44256d2583f1d270d9450a96a5f9ef72e1bbae7d9ab168cdb7dec25a9f6d25821fb09386cc283c1b05471ecf7b03821880)
  h (by decide +kernel)
end Seed6K0
namespace Seed6K1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 7 (_B 3 (_Y 0 _uf1 _uf4 _uf5) (_Q 3 _uf0 _uf3 _uf67 (_up (_a (_a _em6 _em23) (_n 1))))) (_H 7 _uf8 _uf50 _uf251 _uf32 (_up _v11) (_up (_a (_a _v10 _v12) (_n 1))) (_up (_a _em16 (_n 16))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-257) _v0) (_m 25 _v1)) (_m 220 _v2)) (_m (-71) _v3)) (_m (-112) _v4)) (_m 47 _v5)) (_m 40 _v6)) (_m 71 _v7)) (_m (-65) _v9)) (_m (-6) _v10)) _em79) _em48) (_n (-1))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x70e76f7ce5fc37f0d71199e9e8d9ce56abbf0ceab9820e346)
  h (by decide +kernel)
end Seed6K1
namespace Seed6K2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 21 (_B 10 (_B 5 (_B 2 (_P 0 _uf1 _uf9) (_Y 2 _uf4 _uf6 _uf2)) (_B 7 (_P 5 _uf5 (_up (_a (_a _em2 _v5) _em65))) (_Y 7 (_up (_a (_a _v4 _em1) (_m (-2) _v17))) _uf13 _uf0))) (_B 15 (_B 12 (_P 10 _uf3 _uf14) (_Y 12 _uf16 _uf29 _uf249)) (_B 18 (_Y 15 _uf12 _uf8 _uf56) (_Y 18 _uf58 _uf159 (_up _v10))))) (_B 31 (_B 26 (_B 23 (_P 21 _uf258 _uf160) (_Y 23 _uf17 _uf32 (_up (_a (_a (_a _em14 _v13) _v16) (_n 1))))) (_B 28 (_P 26 (_up (_a _v16 (_n (-16)))) (_up (_a _em5 _em33))) (_Y 28 (_up (_a _v15 _em83)) (_ud (_up _em0) (_up (_a _v7 _em5))) (_ud (_up (_a _em0 _v15)) (_up (_a _v7 _em40)))))) (_B 36 (_B 33 (_P 31 (_up _v14) (_up (_a (_a _em0 _v14) _v15))) (_Y 33 (_ud (_up (_a (_a (_a (_a _em1 _v7) _em4) _em7) _em64)) (_up (_a (_a (_a _v5 _em0) _v10) _v13))) (_up (_a _em12 (_n 16))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-257) _v0) (_m 25 _v1)) (_m 220 _v2)) (_m (-71) _v3)) (_m (-112) _v4)) (_m 47 _v5)) (_m 40 _v6)) (_m 71 _v7)) (_m (-65) _v12)) (_m (-6) _v13)) _em89) (_m (-2) _v18)) (_n (-1)))))) (_B 39 (_Y 36 _uf128 _uf151 (_ud (_up (_a _em16 (_n 63))) (_up (_a _v12 (_n (-64)))))) (_Y 39 _uf10 _uf55 _uf126)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x1e53d2e33345bcfe75edcf3b3d0d40b546c231422514ad7ce20b84314880f4b8cccf9f6bdd73f770d00b546cfe7713cf3ba63cf4308c5089c5208cccf9fa7ada4f73cd00b3f9dc4f8fed94340cd51b3d0c2314227143c063d2e3333e7d16f3f9dc4f3ceda3b4f6d40b546c23306006fb345bcfe7713e1eb3cee2fb4e7dc6754ed40b546c23346281046667cfb5eeb9fa14e8b79fcf363b2873e9aa367a18462844d289c2605ce1ee7102021894e1dcf7b03821890407a59f5ef41a486d7ba2de7bddf57c8a8177d7ab1611d11f109a5108a3183a08c3a3ca7a59e9e7bdb5eeb9fa14f4c7a2df7d59e86da3ab1611aa1134a518c1d0461d058)
  h (by decide +kernel)
end Seed6K2
namespace Seed6K3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 36 (_B 18 (_B 9 (_B 4 (_Q 0 _uf1 _uf9 _uf4 _uf6) (_B 6 (_P 4 _uf2 _uf7) (_Y 6 _uf5 _uf157 _uf158))) (_B 13 (_Q 9 _uf0 _uf3 _uf14 _uf16) (_B 15 (_P 13 _uf29 _uf11) (_Y 15 (_up (_a (_a _v10 _v11) (_m (-2) _v17))) _uf360 (_up (_a _v8 (_m (-2) _v18))))))) (_B 27 (_B 22 (_Q 18 _uf249 _uf12 _uf8 _uf52) (_B 24 (_P 22 _uf102 _uf53) (_Y 24 _uf57 _uf34 _uf75))) (_B 31 (_Q 27 (_up (_a (_a _v5 _v10) (_m (-4) _v19))) _uf32 (_up (_a _v15 (_n (-16)))) _uf161) (_B 33 (_P 31 _uf162 (_up (_a (_a (_a _em1 _em4) _em82) (_n 1)))) (_Y 33 _uf131 _uf152 (_ud (_up (_a _em0 (_m 3 _v14))) (_up (_a _v7 _em89)))))))) (_B 54 (_B 45 (_B 40 (_Q 36 _uf254 _uf51 _uf153 (_up (_a (_a _v12 _v15) (_n 1)))) (_B 42 (_P 40 (_up (_a (_a (_a (_a _v5 _v10) _v12) _v15) (_m (-4) _v19))) _uf369) (_Y 42 _uf370 (_ud (_up (_a (_a (_a (_a _em1 _v7) _em4) _em16) _em20)) (_up (_a (_a (_a (_a _v5 _em0) _v10) _v12) (_m (-6) _v15)))) (_up (_a _em5 (_n 16)))))) (_B 49 (_Q 45 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-257) _v0) (_m 25 _v1)) (_m 220 _v2)) (_m (-71) _v3)) (_m (-112) _v4)) (_m 47 _v5)) (_m 40 _v6)) (_m 71 _v7)) (_m (-65) _v11)) (_m (-6) _v12)) _em97) (_m (-2) _v18)) (_n (-1)))) _uf128 (_ud (_up (_a _em7 (_n 12))) (_up (_a _v13 (_n (-13))))) (_ud (_up (_a _em3 (_n 41))) (_up (_a _v3 (_n (-42)))))) (_B 51 (_P 49 _uf70 _uf15) (_Y 51 _uf366 _uf10 (_ud (_up (_a _em2 (_n 44))) (_up (_a _v4 (_n (-45))))))))) (_B 63 (_B 58 (_Q 54 (_ud (_up (_a _em29 (_n 19))) (_up (_a _v19 (_n (-20))))) (_ud (_up (_a _em11 (_n 39))) (_up (_a _v17 (_n (-40))))) (_ud (_up (_a _em12 (_n 22))) (_up (_a _v16 (_n (-23))))) (_ud (_up (_a _em7 (_n 28))) (_up (_a _v13 (_n (-29)))))) (_B 60 (_P 58 _uf371 (_ud (_up (_a _em7 (_n 21))) (_up (_a _v13 (_n (-22)))))) (_Y 60 (_ud (_up (_a _em29 (_n 21))) (_up (_a _v19 (_n (-22))))) (_ud (_up (_a _em3 (_n 42))) (_up (_a _v3 (_n (-43))))) (_ud (_up (_a _em29 (_n 20))) (_up (_a _v19 (_n (-21)))))))) (_B 68 (_B 65 (_P 63 (_ud (_up (_a _em12 (_n 21))) (_up (_a _v16 (_n (-22))))) _uf372) (_Y 65 (_ud (_up (_a _em3 (_n 44))) (_up (_a _v3 (_n (-45))))) (_ud (_up (_a _em11 (_n 43))) (_up (_a _v17 (_n (-44))))) (_ud (_up (_a _em2 (_n 43))) (_up (_a _v4 (_n (-44))))))) (_B 70 (_P 68 (_ud (_up (_a _em7 (_n 37))) (_up (_a _v13 (_n (-38))))) (_ud (_up (_a _em11 (_n 127))) (_up (_a _v17 (_n (-128)))))) (_Y 70 (_ud (_up (_a _em7 (_n 50))) (_up (_a _v13 (_n (-51))))) (_ud (_up (_a _em7 (_n 141))) (_up (_a _v13 (_n (-142))))) (_ud (_up (_a _em3 (_n 127))) (_up (_a _v3 (_n (-128)))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 33 (_Uc 0x426c21046) (_Ud 41 (_Uc 0x41011236ec11c68ef4a1eeac7f2268b68c4e1528a40447a36fc47bd287bab1fc89a2da3138548287bb8d0cfdf0e431b118cac9ac668b7b9d640bb04697ba3667d5b8d6c6585a68d88c658cd16f73ac817608d2f746cf88b3eadc6b632c2d34658ce5cb466efb743ddc7f436d8cb0d08185f7287b7ac6640bb04697bd0867e9a2dee75aa1616c6361530a37031f267b78b5640bb04697bf10f423f10682185a58c681d0321102d69a8817911e8dbb046fa7bd287bab1fc89a2da31385492902f8021e9205d823902df2b46ccfab0b4a18c8300e4310789c44faf564d52b58cd16f73ac8174bdd1b33eadc6b632e3470b4e183223dbc5ab3f7c8174bde347a11d12b71ad8cb0b4c186441185ab3f7d0f7972d0db632cff7befcf4f3d0d3abadfc516aa0d38a58cd0f7972efbb3ebd5934bddc7f436d013472d5d7054c18e0154e32b26a95a36e97bcb8f4219fa67d9aa16b4fca0fc3fb32708b7664e293ca3710463dbd01b16acfdf43dd58fbefcf4f3d0d3abadfc516aa0d34a58ce5cbbeed19bbedd0f771fd0db632d0130d4a18e017dca1edea95ac668dba5ef2e3d0867e9b3268b7b9d6a8585b18d854e28dc1910147a552b205d2f75d0cfb3406cfab71ad516d509c405946c188440b5a6a0f12505ab3f7c8177d3d003406d58faded3bb542c116e01f0a965110817f3221e954ac8178cfd1b33eac2d24633102f8021e954ac817902df2b46ccfab0b4a18c8300bc2254b8) (_Ud 46 (_Uc 0x895) (_Ud 59 (_Uc 0xb5601f267db8b567efa36efa7a50f099a21e93bf14e88b822db4306944405aa19753edc5ab3f7d1b7690d0db49dcfab445dddb145b50d860c28880b545f73e4cfb7491c5ab3f7e133443d277bf2d043445dddbadfc2d3862205f78cac9a30e6eba36f5c3d00e7e9df96aebad3e7efa4ee08b4e18687a6807e28cfaf3f4d59344ad0ff1048190c17dca1edef4aa568dbd70f4039fa693baa1616c636152ca191080b54f3f3edc5ab7cae133443efc73ded5db04300a925110821902a5c63fdd52b7d4d67bbf0cf4fe27d4933d0d69f639f89b49dc516c61f069e505aaf29f267dba0362d59fbf7e19e9fc4baf768219e86a9da4ee08b4e1888401e97d4f8933cfd01344895acf687f87a48c7e147a552b46dd2f77d3d287400d01b7d4d67b49dd50b0b631b0a9a5205fcc883edde954ad1b7902d1b33ead53b49dc2d306300017a5f2bae0d1b3a13d753edcfab54ec1b28640447bd2a95a36f425acf693bf2268b68c4e1524a3e0c83d0f0) (_Uc 0xaa620fb741ad1b743df8bb549cfab445cfb30b550c545c2e59c2a9883edd06b466d1b743df8b7e2ccfab445cfb30b550c545c2e61c8088f1eede433f7d0f7ac9d1b7e44d16d189c2a4942a9883edcdd768fd1b7e2bcfab776cf4354ee13788b8b7f8f860c288c1eede433f7c470c60cba9f6e6ebb47e7efa36f69fa1b709b9f5688bbbb628b6a1b0c1a51182a9941eeeb8f3f7d1b780dcfd384de4273ecd50b045bf87c2a614817911e3ddd71e7efa36f01b9fa709bc846e33aa1688b7b04e1530a481144710111e3ddd71e7efa1efc55a36fc89a2da313854928a82b0901eee34309021890154c41f6e2d5a36f4d39f56eed9e86a9da4ef11716ff1f0c1651103ddc6867ef88c18c2fb883edc5ab46de133443d277973cfab445dddb145b50d860c288840447bd28dbbea6b3da4ef2e7f2268b68c4e1524a3c1181e345f7107db8b568dbc697099d70e887a4eeaedbbb608b7d0a9851103c6c03e4cfb716ad1b78d2e133443d277bf1d397576c516cf1f0c49c9c2e61c44208817911ef4a36efa7c696fa9acf693bf2268b68c4e1528a41195937a51b78d2df53ae2cfb3406cfab71ad277545b7e27101a506287b7a036f4a36f1a5bea6b3da4ef5c5aa1616c6361530a19102f8020fb77a51b77cae34bae0d1b33ead53b49dc2d3463d0c83c110)))))
  h (by decide +kernel)
end Seed6K3

theorem edgeK64x6 {j:ℕ} {i b v k r e w g a z u n D h height c y:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:6 ≤ j) (mid:Middle69 i v k r e w g a) (gap:h=16 ∨ h=32 ∨ 64 ≤ h) (zy0:g=0 → (0 ≤ e+u-z → -(e+u-z) ≤ y) ∧ (e+u-z<0 → e+u-z-2 ≤ y))
 (bound:h=16) (tw:(e+u)%4 ≤ 1)
 (lower:g ≤ 0 ∨ height ≤ g)
 (upper:g ≤ height ∨ 2*height ≤ g)
 (gt3:g ≤ 2*height ∨ 3*height ≤ g)
 (gt4:g ≤ 3*height ∨ 4*height ≤ g)
 (cd:g ≤ height ∨ 3*height ≤ g ∨ g ≤ c)
 (cn:0 ≤ c)
 (cg:g-height ≤ c)
 (es:4*h=height)
 (hh:16 ≤ h)
 (hs:16∣h)
 (yl:-h-(e+u)%2 ≤ y)
 (ny0:u=0 → 0<n → n-h-(n+e)%2 ≤ y)
 (roundG:e+u+y ≤ g ∨ g+2*h ≤ e+u+y)
 (round2:e+u+y ≤ g+2*h ∨ g+4*h ≤ e+u+y)
 (rMinus:e+u+y ≤ g-2*h ∨ g ≤ e+u+y)
 (rPlus:e+u+y ≤ g+4*h ∨ g+6*h ≤ e+u+y) :
 0 ≤ (257)*i+(-25)*b+(-220)*v+(71)*k+(112)*r+(-47)*e+(-40)*w+(-71)*g+(65)*D+(4)*c+(6)*y+(1)*(a-a%2) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 have gd:64∣g := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd:64∣z := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) zd
 norm_num at cs ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f30 : 0 ≤ g := by clear * - g0;omega
  have f31 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f32 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f34 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f35 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f37 : (0 ≤ k + (-1)*r + w + D ∨ 0 ≤ (-1)*k + r + (-1)*w + D) := by clear * - zl;omega
  have f38 : (0 ≤ (-1)*r ∨ (0 ≤ r + (-2) ∨ (0 ≤ (-1)*w ∨ 0 ≤ w + (-2)))) := by clear * - mz;omega
  have f50 : (0 ≤ (-1)*e + z + (-1)*u + (-1) ∨ 0 ≤ e + (-1)*z + u + y) := by clear * - zy0 g0;omega
  have f51 : (0 ≤ e + (-1)*z + u ∨ 0 ≤ (-1)*e + z + (-1)*u + y + (2)) := by clear * - zy0 g0;omega
  have f65 : 0 ≤ c := by clear * - cn;omega
  have f67 : 0 ≤ y + h + (1) := by clear * - yl;omega
  have f75 : (0 ≤ (-1)*e + z + (-1)*u + (-1) ∨ (0 ≤ e + (-1)*z + u + (-1) ∨ (0 ≤ e + (-1) ∨ 0 ≤ D))) := by clear * - tw zd lo en eu;omega
  have f82 : 0 ≤ r + (-1)*e := by clear * - en er rn eu;omega
  have f85 : (0 ≤ w ∨ 0 ≤ k + (-1)) := by clear * - sh an g0 rn;omega
  have f90 : 0 ≤ (-1)*h + (16) := by clear * - bound;omega
  have f91 : 0 ≤ (-257)*i + (25)*b + (220)*v + (-71)*k + (-112)*r + (47)*e + (40)*w + (71)*g + (-65)*D + (-6)*y + (-4)*c + (-2)*(a/2) + (-1) := by clear * - bad;omega
  exact Seed6K0.cert (_W 0 i b v k r e w g a z u D y c h (a/2)) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f9⟩⟩⟩,⟨⟨⟨f10,f11⟩,⟨f12,f20⟩⟩,⟨⟨f21,f22⟩,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨⟨f30,f31⟩,⟨f32,f34⟩⟩,⟨⟨f35,f37⟩,⟨f38,f50⟩⟩⟩,⟨⟨⟨f51,f65⟩,⟨f67,f75⟩⟩,⟨⟨f82,f85⟩,⟨f90,⟨f91,_Tu⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f33 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f34 : 0 ≤ r + (-1)*g := by clear * - far;omega
  have f39 : 0 ≤ i + (2)*r + (-1)*w := by clear * - far;omega
  have f42 : 0 ≤ g + (-16) := by clear * - ge gd;omega
  have f54 : 0 ≤ c := by clear * - cn;omega
  have f56 : 0 ≤ y + h + (1) := by clear * - yl;omega
  have f63 : 0 ≤ (-1)*h + (16) := by clear * - bound;omega
  have f64 : 0 ≤ (-257)*i + (25)*b + (220)*v + (-71)*k + (-112)*r + (47)*e + (40)*w + (71)*g + (-65)*D + (-6)*y + (-4)*c + (-2)*(a/2) + (-1) := by clear * - bad;omega
  exact Seed6K1.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 a D y c) (_P 12 h (a/2)))) ⟨⟨⟨f0,⟨f2,f6⟩⟩,⟨⟨f11,f12⟩,⟨f22,f27⟩⟩⟩,⟨⟨⟨f33,f34⟩,⟨f39,f42⟩⟩,⟨⟨f54,f56⟩,⟨f63,f64⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f32 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f33 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f34 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
  have f35 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
  have f36 : 0 ≤ i + r + (-1)*g + D := by clear * - near;omega
  have f37 : 0 ≤ u := by clear * - near;omega
  have f38 : 0 ≤ (-1)*u := by clear * - near;omega
  have f40 : (0 ≤ r + w + (-2)*g + (-1)*a + n ∨ 0 ≤ i + r + (-2)*g + (2)*n) := by clear * - near;omega
  have f41 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
  have f44 : 0 ≤ g + (-16) := by clear * - ge gd;omega
  have f45 : 0 ≤ (-1)*n + y + h + (1) := by clear * - ny0 near;omega
  have f46 : 0 ≤ h + (-16) := by clear * - hh;omega
  have f49 : 0 ≤ (-1)*height + (4)*h := by clear * - es;omega
  have f50 : 0 ≤ height + (-4)*h := by clear * - es;omega
  have f52 : (0 ≤ (-1)*g ∨ 0 ≤ g + (-1)*height) := by clear * - lower;omega
  have f53 : (0 ≤ (-1)*g + height ∨ 0 ≤ g + (-2)*height) := by clear * - upper;omega
  have f57 : 0 ≤ c := by clear * - cn;omega
  have f58 : 0 ≤ (-1)*g + c + height := by clear * - cg;omega
  have f61 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y + (-2)*h ∨ 0 ≤ e + (-1)*g + u + y) := by clear * - rMinus;omega
  have f66 : 0 ≤ (-1)*h + (16) := by clear * - bound;omega
  have f67 : 0 ≤ (-257)*i + (25)*b + (220)*v + (-71)*k + (-112)*r + (47)*e + (40)*w + (71)*g + (-65)*D + (-6)*y + (-4)*c + (-2)*(a/2) + (-1) := by clear * - bad;omega
  exact Seed6K2.cert (_B 16 (_W 0 i b v k r e w g a z u n D y c height) (_Y 16 h ((r-e)/2) (a/2))) ⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f6,f7⟩,⟨f8,⟨f9,f11⟩⟩⟩⟩,⟨⟨⟨f12,f13⟩,⟨f20,⟨f21,f27⟩⟩⟩,⟨⟨f32,⟨f33,f34⟩⟩,⟨f35,⟨f36,f37⟩⟩⟩⟩⟩,⟨⟨⟨⟨f38,f40⟩,⟨f41,⟨f44,f45⟩⟩⟩,⟨⟨f46,f49⟩,⟨f50,⟨f52,f53⟩⟩⟩⟩,⟨⟨⟨f57,f58⟩,⟨f61,⟨f66,f67⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f1 : 0 ≤ i + (-1)*b := by clear * - bi;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f23 : 0 ≤ u + D + (-2)*(u/2) := by clear * - lo;omega
  have f25 : 0 ≤ (-1)*u + (2)*(u/2) + (1) := by clear * - ii;omega
  have f26 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f32 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f33 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f34 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
  have f35 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
  have f36 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
  have f37 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
  have f38 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
  have f39 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
  have f40 : 0 ≤ e + u + (-4)*((e+u)/4) := by clear * - ii;omega
  have f42 : 0 ≤ g + (-16) := by clear * - ge gd;omega
  have f43 : 0 ≤ h + (-16) := by clear * - hh;omega
  have f46 : 0 ≤ (-1)*height + (4)*h := by clear * - es;omega
  have f47 : 0 ≤ height + (-4)*h := by clear * - es;omega
  have f48 : 0 ≤ (-1)*e + (-1)*u + (4)*((e+u)/4) + (1) := by clear * - tw;omega
  have f49 : (0 ≤ (-1)*g ∨ 0 ≤ g + (-1)*height) := by clear * - lower;omega
  have f50 : (0 ≤ (-1)*g + height ∨ 0 ≤ g + (-2)*height) := by clear * - upper;omega
  have f52 : (0 ≤ (-1)*g + (3)*height ∨ 0 ≤ g + (-4)*height) := by clear * - gt4;omega
  have f53 : (0 ≤ (-1)*g + height ∨ (0 ≤ g + (-3)*height ∨ 0 ≤ (-1)*g + c)) := by clear * - cd;omega
  have f54 : 0 ≤ c := by clear * - cn;omega
  have f55 : 0 ≤ (-1)*g + c + height := by clear * - cg;omega
  have f56 : 0 ≤ y + h + (1) := by clear * - yl;omega
  have f57 : 0 ≤ e + u + y + h + (-4)*((e+u)/4) := by clear * - yl tw;omega
  have f59 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y ∨ 0 ≤ e + (-1)*g + u + y + (-2)*h) := by clear * - roundG;omega
  have f60 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y + (2)*h ∨ 0 ≤ e + (-1)*g + u + y + (-4)*h) := by clear * - round2;omega
  have f61 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y + (4)*h ∨ 0 ≤ e + (-1)*g + u + y + (-6)*h) := by clear * - rPlus;omega
  have f63 : 0 ≤ (-1)*h + (16) := by clear * - bound;omega
  have f64 : 0 ≤ (-257)*i + (25)*b + (220)*v + (-71)*k + (-112)*r + (47)*e + (40)*w + (71)*g + (-65)*D + (-6)*y + (-4)*c + (-2)*(a/2) + (-1) := by clear * - bad;omega
  exact Seed6K3.cert (_B 16 (_W 0 i b v k r e w g a z u D y c height h) (_Q 16 ((r-e)/2) (u/2) (a/2) ((e+u)/4))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f11,f12⟩,⟨f13,f20⟩⟩,⟨⟨f21,f22⟩,⟨f23,⟨f25,f26⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27,f32⟩,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,⟨f38,f39⟩⟩⟩⟩,⟨⟨⟨f40,f42⟩,⟨f43,f46⟩⟩,⟨⟨f47,f48⟩,⟨f49,⟨f50,f52⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f53,f54⟩,⟨f55,f56⟩⟩,⟨⟨f57,f59⟩,⟨f60,⟨f61,f63⟩⟩⟩⟩,⟨⟨⟨f64,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩⟩


namespace JetHigh6K0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 12 (_B 6 (_B 3 (_Y 0 _uf1 _uf4 _uf2) (_Y 3 _uf7 _uf5 _uf13)) (_B 9 (_Y 6 _uf0 _uf3 _uf16) (_Y 9 _uf29 _uf11 _uf31))) (_B 18 (_B 15 (_Y 12 _uf47 _uf48 _uf49) (_Y 15 _uf17 _uf68 _uf105)) (_B 21 (_Y 18 _uf373 _uf155 _uf156) (_Y 21 _uf51 _uf132 _uf263))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x6a07e85fa37e9a59ebf5c9bbbeabfea138d23091250b622201a81fa17e8dfa6967afd726eefaafee84e30f8489285b1110480081fabce85fa37f505afd67afa696eefaafe284cb18480081fabce85fa37ebbbbd067afa696eefaafe284cb184000a2ba17ea8fa69711b9ebf5c9bbbeabfba138c3e0b28a00bc5aa3e9a5a17e7afa60711bbbbeabfea138d23059450580145742fd777547d34b88dde6b777d57f142650c2207806aaceaf3a17e9a59ebe897bbbf7c5ba14864ac264957e782808c2801aab3af16af3a1669a59ebf5b19e8f2e99a17859382ca2afcf050118500b04c)
  h (by decide +kernel)
end JetHigh6K0
namespace JetHigh6K1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 9 (_B 4 (_Q 0 _uf1 _uf4 _uf2 _uf5) (_B 6 (_P 4 _uf0 _uf3) (_Y 6 (_up (_a (_a (_a (_a _v3 _em2) _v6) _v8) _em10)) (_up (_a (_a (_a (_a _em3 _v4) _em8) _em6) _v9)) (_up (_a _v10 (_n 1)))))) (_B 13 (_Q 9 (_up _em6) _uf50 _uf251 _uf32) (_B 15 (_P 13 (_up _v12) (_up (_a (_a _v11 _v13) (_n 1)))) (_Y 15 (_ud (_up (_a (_a (_a (_a _em1 _v7) _em10) _em14) _em48)) (_up (_a (_a (_a _v5 _em0) _v9) _v11))) (_up (_a _v13 (_n (-32)))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-177) _v0) (_m (-15) _v1)) (_m 214 _v2)) (_m (-57) _v3)) (_m (-93) _v4)) (_m 39 _v5)) (_m 34 _v6)) (_m 57 _v7)) (_m (-54) _v10)) (_m (-3) _v11)) _em100) (_n (-1))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0xd581efd7e31d0b344fd71f477f8c3bf4cf97044b180d581e493bf5d0b344fefd3e2fcf93becd1df1423281cb283c)
  h (by decide +kernel)
end JetHigh6K1
namespace JetHigh6K2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 14 (_B 7 (_B 3 (_Y 0 _uf1 _uf4 _uf2) (_Q 3 _uf5 _uf157 _uf158 _uf0)) (_B 10 (_Y 7 _uf3 _uf8 _uf56) (_Q 10 _uf58 (_up (_a (_a (_a _v0 _v4) _em0) _v11)) _uf14 _uf12))) (_B 21 (_B 17 (_Y 14 (_ud (_up (_a (_a (_a (_a _v4 _v6) _em26) _em6) _v10)) (_up (_a (_a (_a _v0 _v4) _em26) _em49))) _uf17 (_up (_a (_a (_a _em4 _v12) _v15) (_n 1)))) (_Q 17 _uf161 _uf51 _uf153 (_ud (_up (_a (_a (_a (_a _em1 _v7) _em10) _em16) _em40)) (_up (_a (_a (_a _v5 _em0) _v9) _v12))))) (_H 21 _uf264 (_ud (_up (_a (_a (_a _em46 (_m (-2) _v9)) _em53) (_m 8 _v15))) (_up (_a (_a (_a (_m 4 _v5) _em39) _em24) (_m (-9) _v15)))) _uf54 _uf132 (_up (_a _v7 _em35)) _uf263 _uf89 _uf375)))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x3560741bd04bbf6d457975d1b374de5d3068a1b8db96aefdb720cf376f6cffb515c0a2061c38d7581f8d303c3186c00b03a0de8dfa0967cf9ebee9bcba6286a5049250b80160741bd51f848f8cfbebd08374dcf53974cf5f14352824c28020c6a8fa0967af9e8e83dba6f2e9f196286a62e1928a1603c034ffb418d04b848cf5f3d1dd374cecf63143594461428a1400d581d78b412e123420e98755dcf5f509cf631435e824b2838)
  h (by decide +kernel)
end JetHigh6K2
namespace JetHigh6K3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 56 (_B 28 (_B 14 (_B 7 (_B 3 (_Y 0 _uf1 _uf4 _uf6) (_Q 3 _uf2 _uf7 _uf5 _uf157)) (_B 10 (_Y 7 _uf158 _uf0 _uf3) (_Q 10 _uf14 _uf16 _uf29 _uf11))) (_B 21 (_B 17 (_Y 14 (_up (_a _v8 (_m (-2) _v17))) _uf148 _uf12) (_Q 17 _uf8 _uf52 _uf102 _uf53)) (_B 24 (_Y 21 _uf57 _uf34 _uf75) (_Q 24 _uf376 _uf32 (_up (_a _v15 (_m (-16) _v19))) (_up (_a _em5 (_m 16 _v19))))))) (_B 42 (_B 35 (_B 31 (_Y 28 _uf161 _uf162 _uf377) (_Q 31 _uf131 _uf152 _uf254 _uf51)) (_B 38 (_Y 35 _uf153 (_up (_a (_a _v12 _v15) (_n 1))) (_up (_a (_a (_a (_a _v5 _v10) _v12) _v15) (_m (-4) _v18)))) (_Q 38 (_ud (_up (_a (_a (_a (_a _em1 _v7) _em4) _em16) _em40)) (_up (_a (_a (_a _v5 _em0) _v10) _v12))) _uf369 _uf370 _uf264))) (_B 49 (_B 45 (_Y 42 (_ud (_up (_a (_a (_a _em46 _em63) _em53) (_m 9 _v15))) (_up (_a (_a (_a (_m 4 _v5) _em49) _em24) (_m (-10) _v15)))) (_ud (_up (_a (_a (_a _em46 _em63) _em53) (_m 10 _v15))) (_up (_a (_a (_a (_m 4 _v5) _em49) _em24) (_m (-11) _v15)))) (_ud (_up (_a (_a (_a _em46 _em63) _em53) (_m 11 _v15))) (_up (_a (_a (_a (_m 4 _v5) _em49) _em24) (_m (-12) _v15))))) (_Q 45 (_ud (_up (_a _em5 (_n 32))) (_up (_a _v15 (_n (-64))))) _uf15 _uf54 _uf10)) (_B 52 (_Y 49 _uf263 _uf70 (_ud (_up (_a _em3 (_n 82))) (_up (_a _v3 (_n (-83)))))) (_Q 52 (_ud (_up (_a _em3 (_n 83))) (_up (_a _v3 (_n (-84))))) (_ud (_up (_a _em3 (_n 166))) (_up (_a _v3 (_n (-167))))) (_ud (_up (_a _em29 (_n 4))) (_up (_a _v19 (_n (-5))))) (_ud (_up (_a _em3 (_n 208))) (_up (_a _v3 (_n (-209)))))))))) (_B 84 (_B 70 (_B 63 (_B 59 (_Y 56 (_ud (_up (_a _em29 (_n 5))) (_up (_a _v19 (_n (-6))))) (_ud (_up (_a _em3 (_n 249))) (_up (_a _v3 (_n (-250))))) (_ud (_up (_a _em29 (_n 6))) (_up (_a _v19 (_n (-7)))))) (_Q 59 (_ud (_up (_a _em3 (_n 291))) (_up (_a _v3 (_n (-292))))) (_ud (_up (_a _em29 (_n 7))) (_up (_a _v19 (_n (-8))))) (_ud (_up (_a _em3 (_n 165))) (_up (_a _v3 (_n (-166))))) (_ud (_up (_a _em7 (_n 6))) (_up (_a _v13 (_n (-7))))))) (_B 66 (_Y 63 (_ud (_up (_a _em9 (_n 39))) (_up (_a _v18 (_n (-40))))) (_ud (_up (_a _em12 (_n 44))) (_up (_a _v16 (_n (-45))))) (_ud (_up (_a _em9 (_n 79))) (_up (_a _v18 (_n (-80)))))) (_Q 66 (_ud (_up (_a _em9 (_n 43))) (_up (_a _v18 (_n (-44))))) (_ud (_up (_a _em14 (_n 3))) (_up (_a _v11 (_n (-4))))) (_ud (_up (_a _em7 (_n 23))) (_up (_a _v13 (_n (-24))))) (_ud (_up (_a _em9 (_n 42))) (_up (_a _v18 (_n (-43)))))))) (_B 77 (_B 73 (_Y 70 (_ud (_up (_a _em3 (_n 85))) (_up (_a _v3 (_n (-86))))) (_ud (_up (_a _em14 (_n 2))) (_up (_a _v11 (_n (-3))))) (_ud (_up (_a _em3 (_n 86))) (_up (_a _v3 (_n (-87)))))) (_Q 73 (_ud (_up (_a _em2 (_n 85))) (_up (_a _v4 (_n (-86))))) _uf371 _uf126 (_ud (_up (_a _em3 (_n 87))) (_up (_a _v3 (_n (-88))))))) (_B 80 (_Y 77 (_ud (_up (_a _em12 (_n 42))) (_up (_a _v16 (_n (-43))))) _uf125 (_ud (_up (_a _em3 (_n 84))) (_up (_a _v3 (_n (-85)))))) (_Q 80 (_ud (_up (_a _em3 (_n 89))) (_up (_a _v3 (_n (-90))))) (_ud (_up (_a _em14 (_n 9))) (_up (_a _v11 (_n (-10))))) (_ud (_up (_a _em9 (_n 85))) (_up (_a _v18 (_n (-86))))) (_ud (_up (_a _em3 (_n 172))) (_up (_a _v3 (_n (-173))))))))) (_B 98 (_B 91 (_B 87 (_Y 84 (_ud (_up (_a _em14 (_n 7))) (_up (_a _v11 (_n (-8))))) (_ud (_up (_a _em14 (_n 6))) (_up (_a _v11 (_n (-7))))) (_ud (_up (_a _em3 (_n 173))) (_up (_a _v3 (_n (-174)))))) (_Q 87 (_ud (_up (_a _em14 (_n 5))) (_up (_a _v11 (_n (-6))))) (_ud (_up (_a _em9 (_n 86))) (_up (_a _v18 (_n (-87))))) (_ud (_up (_a _em3 (_n 176))) (_up (_a _v3 (_n (-177))))) (_ud (_up (_a _em3 (_n 177))) (_up (_a _v3 (_n (-178))))))) (_B 94 (_Y 91 _uf250 (_ud (_up (_a _em9 (_n 87))) (_up (_a _v18 (_n (-88))))) (_ud (_up (_a _em3 (_n 180))) (_up (_a _v3 (_n (-181)))))) (_Q 94 (_ud (_up (_a _em9 (_n 109))) (_up (_a _v18 (_n (-110))))) (_ud (_up (_a _em3 (_n 225))) (_up (_a _v3 (_n (-226))))) _uf378 (_ud (_up (_a _em3 (_n 222))) (_up (_a _v3 (_n (-223)))))))) (_B 105 (_B 101 (_Y 98 (_ud (_up (_a _em9 (_n 108))) (_up (_a _v18 (_n (-109))))) (_ud (_up (_a _em3 (_n 221))) (_up (_a _v3 (_n (-222))))) (_ud (_up (_a _em14 (_n 4))) (_up (_a _v11 (_n (-5)))))) (_Q 101 (_ud (_up (_a _em3 (_n 218))) (_up (_a _v3 (_n (-219))))) (_ud (_up (_a _em9 (_n 107))) (_up (_a _v18 (_n (-108))))) (_ud (_up (_a _em3 (_n 217))) (_up (_a _v3 (_n (-218))))) (_ud (_up (_a _em14 (_n 8))) (_up (_a _v11 (_n (-9))))))) (_H 105 (_ud (_up (_a _em14 (_n 11))) (_up (_a _v11 (_n (-12))))) (_ud (_up (_a _em9 (_n 106))) (_up (_a _v18 (_n (-107))))) (_ud (_up (_a _em3 (_n 213))) (_up (_a _v3 (_n (-214))))) (_ud (_up (_a _em3 (_n 214))) (_up (_a _v3 (_n (-215))))) (_ud (_up (_a _em14 (_n 10))) (_up (_a _v11 (_n (-11))))) (_ud (_up (_a _em3 (_n 90))) (_up (_a _v3 (_n (-91))))) (_ud (_up (_a _em3 (_n 88))) (_up (_a _v3 (_n (-89))))) (_ud (_up (_a _em7 (_n 13))) (_up (_a _v13 (_n (-14))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 38 (_Uc 0xd0c95a3e98740ad1ab57edde3bc68c6164e1224a) (_Ud 31 (_Uc 0xa61c1f046) (_Ud 42 (_Uc 0x1ed324fbb40ae15e37e3fbbc68c6164e1220a) (_Ud 39 (_Ud 43 (_Uc 0x3cdcc940ae154add23343eccc3bc68c6164e1224a28bd3ab8550fb3eeccc3a15ef1a31859384882a853efe1543eccc3a15ef1a31859384872858367d02b8550fb3eed53f330ef1a318593848828a9f0f8118a2f4ead02b43ecfbbbfaef36a6a67d0a6b45e05c6308958ae30f898b3a85359c743237ccc3bc68c6164e1218aa14d67895d743142ccc33ddc918f51f090e51b02c0a8464b7427efeb448ce4b533e8535a2d9139431a87a5a1a6e43f1eead985428c82145e9d5a05687d9f777f3de6d4d4cfa14d68bc0b8c6112b15c61f131671f7e178230b0517a19650a92e87d9987c799e767c18a3194184945e1684007264a4f77f3f1de9099f06ab9b6a6a67d0a6b459a2bc44e614801e968d5b90fc75ab66150a31f8641f05c3dac8fbb40ae1554fccc3bc68c6164e1220a3cdcc940ad2b7255c743237d5fb779ef1a318593848a28f3732502b4adc9575d0da4f57edf574b7eb8b3ddc918f51f091851b1e1047407d0d3237d84f721eb83427cba30a8a18f43cdcc940ad0cb57ed2b7255df574b7eb7b3ddc918f51f0916516942a0564abc266c6f91beafdbbcf78d18c2c9c2449542a0564abf1cefa9b49eafdbeae96f9eee48c7a8f848a28f014823a03e93db09ee43dfc6c6f91bfc71a13e5d185460c7650a81592aede3dfbed27abf6faba5be7bb9231ea3e1228a3a05208e80fa4f6c27b90ed29b1be46fd32e84f9746151831c942a0564abbc9eba3b49eafdbeae96f9eee48c7a8f848a28e014823a03e93db09ee438e8646fbc9684f9746151631b942a0564abc4aeba1b49eafdbeae96f9eee48c7a8f848a28d814823a03e86991be93db09ee43c96e84f9746151631a942a056865abf64abbeae96fcdbe7bb9231ea3e1224a2d05208e80fc2a93db09ee43c3c684f9746151431a05c78411d01f85584f721e33f427cba30a8918cc320c0) (_Uc 0xf04c946ad64357ed6d34b7d4afbc68c6164e1224a)) (_Ud 43 (_Uc 0x1ed324fbb40ae157d5d0f7bc68c6164e1220a) (_Ud 48 (_Uc 0x1047424d01f349d51b613c983569d0f788b8c741b0a94500411d093182d6431b4d84f260d5a7664e22e31d06c2a5154299ce369abf64abcbb778d18c2c9c24394501081129093060b28584f844f791463c85462880) (_Ud 22 (_Ud 66 (_Ud 46 (_Uc 0x3c9182d6436c635b68fd0f73f8d423628c918d215d43e1428e18c902b434c8df6c48f73f8d37b628c918e8361428a432d0fb7d7e34f448c2c1462d063229fe15bfbd5b323def1a318593848829142c2853efd68f2a7db143def1a31859384872bc9182d61973ca7bde622e31a0230a8c51003ba86cbd494fe44da1f71abbbd6108cae7bb9231ea3e1224a2d3a9359db177af90f237d0f7909d31b3ddea2e31a20ac2451407887280fa4f6e45c84684fb8e692bbeb679dab4f2d1a017c85b22b3862006cd4d1204b00f10d944692d0804a1942a87dc6aeef5c14e9cfaae616103248580c44cca7f855b123de427195cf770463d0d8489286226653fa356d8f1f6b0fa637c81a83eda9a1ee1898301e27a5a03ed8b91e2ddb8e692bf1fefad9e76e6dca132c62006cd4d1304b00f124ecfbf6c5c8f8d4ca143dd61f5afd167508e51896310094208f0aa4f687dc14e9cf82a30c9201e26c3a356b0a4f6e47ada7211a25e4854109105100902382a118d3d123977c78b0546191808d5144410c) (_Uc 0x1e6e649f7eb47953e95bb6287bde34630b270912507280fa56ed8bebf1a994287b9f06897ca31b80ac285141fc86ca79ba26653f913695ba1f6ef584298dc6be7bb9231ea3e122ca2d0b0d889994ff0aa56ed891ef1aba6367bb8231e86c24514c0f4b182d61977dc8f5b4d31b44bc90a821224a4611c607a5a03ee45c69e8918b7698dd0be897d45c2b2848a293c08d5140e460b2852b75afd64fde4518f8118507292843080)) (_Ud 46 (_Ud 44 (_Ud 68 (_Ud 80 (_Uc 0x3c451b0e815a1a693dbec63c591ee08c681b0a9051e9680fa196b0a4f665bbec6823a25e08541224a2d080) (_Ud 73 (_Uc 0x3261543ee0a74e7e36355cc2c1c6) (_Ud 74 (_Ud 32 (_Ud 45 (_Uc 0x469) (_Ud 81 (_Ud 82 (_Uc 0x3d2d0d3a18f91356cc2b146) (_Ud 83 (_Uc 0x54223a1d0c6b69dfe63c582a38c87dae86d27dfee891f236160c31b108dfee891dfe7c8b8b76897d45c2b284872950) (_Ud 85 (_Uc 0x1d22fd747142f017086b9f3ddc918f51f090e51c1088e86b0dffeb69d0de89792150424394ca117eba18a1780de02e109eee48c7a8f848728d800748bf5d1c50b77ac21e52cf772463d47c2439470422d29b1beb0d0ceb69e01e8979215042441487dae8ed27e026891f28e160c31c108e026891e01fca18b76897d45c2b284872990630f4b1d0e867e4fd5b30ac5198822fd743142ddeb08700b3ddc918f51f090e51b000e917eba38a175cd843c9d9eee48c7a8f848728e0844743585c8f5b4f93744bc90a82121ca6108bf5d0c50be4ceb9b084f772463d47c243946c003b429aceba38a1610f25e7bb9231ea3e121ca38211694d8df5863675b4f00744bc90a821220a43ed747693e81b448f92b0b0618e084681b448f007e49c5bb44bea2e159424394c02f87a58e871b3de86ad985628cbc50a6b3ae862858435cb9eee48c7a8f848728d88447435863675b4e86b44bc90a82121ca43ed53f5d0da4fc00d1230b0618d8845c87c00d12316ee86b44bea2e159424394642e87a5a1a71b3f246ad985628cb82d86c3a1a6b0a4f6e47ada7c8fa25e48541091052d08e4223a1ac3433ada72f1a25e48541090e521f6ba1b49efafc63689185830c6c422e45c6368918b772f1a25f5170aca121ca431643d2d0d3a19ef3b56cc2b1465815c361d0d358527bbffd6d3bfed12f242a084882958) (_Uc 0x748bf5d1c50bc07c21e55cf772463d47c24394700a845a53637e8635b4f0271e2c1520643ed747693f02b448eba30b0618e084702b448f027c08c5bb44bea2e159424394d03387a58e87431f2a6ad985628ccc117eba18a17ca7e03e109eee48c7a8f848728d8)))) (_Uc 0xe9b3e815ae8e285d74e4c1aae7cb9a1eff1718d109c5849470003a45fae8e285e05e10f2de7bb9231ea3e121ca3805422d29b1bf2f3ada781b8f160a903117eba38a17cb5f2ce109eee48c7a8f848728e0847033448f037e58c5bb44bea2e159424394da36108cbcf819a2462ddf2be897d45c2b2848729ac3d2c743979f95b56cc2b1466a1a422fd743142f02f086f1a318593848628d8))) (_Uc 0xf1)) (_Uc 0xf2249d9f7e86994232b9fc7bcba31f0230a8e510051794fe44da1f6108caf1b19eee48c7a8f848828b41e4493b3efd0d328531b3f8f797463e046151ca200a2f29fc89b43ec214c6f97b3ddc918f51f0910516807887280fa056869a4f698df2ee3c591ee08c681b0a92500407cfbf432ca143edc73495df5b3ced167de4313062d0801b35346e12c)))) (_Uc 0x142953e87d9f7610de34630b27090c5792849a03e65b8b7687bcb9e7f1a846c71e2918c77517854a2880)) (_Uc 0x792849a03e693aa364c1ab4e87bc45c63a0d85482bc9424c60b590c6d3260d5a7664e22e31d06c2a415429f7eb4799ce369abf72edde34630b270910514042044a4279230594253da84687bc6b711718d01185472880)) (_Uc 0x3cdc91424d01f349d51b4adc983569d0f788b8c741b0a9451e6e48a126305ac86369a56e4c1ab4ecc9c45c63a0d854a28f37324fbf5a3cce71b4d5fb976d2b7bc68c6164e1228a280840894840fe76203e86994295ba63653def311718d011854828f37174a7f226d2b743ec214c6f03b3ddc918f51f09145169e0f4b407d02b434d31ba1cc78b23dc118d0361524a607a5a03e865ac265bd0e698da25e08541224a2d1bc2c039424d01f4adccb78d4ca143dd6bf593d423806c634b466142ca4a080))) (_Ud 47 (_Ud 67 (_Ud 75 (_Ud 66 (_Uc 0xa2f4eaca9f525d68f6c50f7bc68c6164e1220ad96ca356b0a56f5d594f7bcc45c6340461520a196ca356b0d75653da84687bc6b711718d01185492893b525db1722c5bb43ddc73495df5b3ced167508f03fac6c9c68c2daa68581276a4bb62e478b7687bb8e692bbeb679da2cea11e07f58d938d186054d11c15751808d5142e0801dd43653cdd1334ead02b226d2b7525d0fb77ac218d7cf772463d47c246145a03fa49da92ed8b9171a994287bb8e692bbeb679da2cea11ca313462005b54d055d460b82c3622669d5a0570aa56ea4bb6247bc6ae7bb8231e86c245940fe9276a4bb62e47c6a650a1eee39a4aefad9e768b3a84728c4d18801815342e01fd607a5db28d5ac32efb91eb69a25e48541091251008c239e0f4bb6634f448e85f1e2c151c64f023545138) (_Uc 0x8a8c424ed946ad6431b4d4973e0cba3664dd18e91f0a945145e9d599ce369abf6a4bad1f2edde34630b270912514042044a42080240145e9d5953e87d9f7610de34630b27090e50c424ed9525ccb716ed0f7e5fcfe3508f10f8c6968cc2a514400be21fe80407d0cb28549743edc73495df5b3ced167de4313062d0801753ab85685b8d8d2134e7d5730b081934f07a5db2815a1a6fb18f1647b8231a06c2a41479b8ba9d5a05644da56ea4ba1f610e0767bb9231ea3e122ca2d05f10e6d9434d27b722d6d37d8c78b054818f4b407d0cb58527b32ddf634ead12f042a09125168401702f8f83d2ed940ad0d3a1cc78b23dc118d0361520a607a5a03e865ac265bd0e69d5a25e08541224a2d0806f140700b0)) (_Uc 0x22a31093339c6d357ed497195cf833f8e22e31c4230a9251081129083060b585497195ebab3f8f797463e0461520a20012d01e7a940ac89b525d0fb8d5ddeb0846573ddc918f51f091451685803fbb060b2852b7525c6573f8f797463e0461520a20012d01e7a940ac89b525d0fb909c657ae6c213ddc918f51f0914516858025a03c945e8159136a4ba1f6108caf1b19eee48c7a8f848928b407f439b650d349edf63427e3675b4ce4b054918f4b407d0cb58527b32de10f7d8f90744bc10a8245145a100a01607a5a356d8c6ce15883210b6072305a4f6e47ada7211a13e8978caeda982a50c901708e03fbb101f525dc8b8d3d1238d4ca143de5df195d12facdf61b18d1199848d288046023545138)) (_Uc 0x196c9a4ea8dbebe4c1ab4e87bc45c63a0d854828627566738da6afdbebe4c1c45c6370d85472884089484100480ea53ab434d70f614d4af43ecfbb7d7c21bc68c6164e122ca0ff480ea53ab40ac89b525d0fb7d7c21bc68c6164e1224a2d0b0)) (_Uc 0x8a8c424ed946ad6431b4f0433e0cba3664c518e91f0a1453417568f4eacce71b4d5fb976ef1a318593848928a021022521093b81ad1ab287043593f791463e046141ca3e7c2f04617080)))))))))
  h (by decide +kernel)
end JetHigh6K3

theorem jetKHigh6 {j:ℕ} {i b v k r e w g a z u n D h height c y:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:6 ≤ j) (mid:Middle69 i v k r e w g a) (gap:h=16 ∨ h=32 ∨ 64 ≤ h) (zy0:g=0 → (0 ≤ e+u-z → -(e+u-z) ≤ y) ∧ (e+u-z<0 → e+u-z-2 ≤ y))
 (tw:(e+u)%4 ≤ 1)
 (lower:g ≤ 0 ∨ height ≤ g)
 (upper:g ≤ height ∨ 2*height ≤ g)
 (gt3:g ≤ 2*height ∨ 3*height ≤ g)
 (gt4:g ≤ 3*height ∨ 4*height ≤ g)
 (cd:g ≤ height ∨ 3*height ≤ g ∨ g ≤ c)
 (cn:0 ≤ c)
 (cg:g-height ≤ c)
 (es:4*h=height)
 (hh:16 ≤ h)
 (hs:16∣h)
 (yl:-h-(e+u)%2 ≤ y)
 (ny0:u=0 → 0<n → n-h-(n+e)%2 ≤ y)
 (roundG:e+u+y ≤ g ∨ g+2*h ≤ e+u+y)
 (round2:e+u+y ≤ g+2*h ∨ g+4*h ≤ e+u+y)
 (rMinus:e+u+y ≤ g-2*h ∨ g ≤ e+u+y)
 (rPlus:e+u+y ≤ g+4*h ∨ g+6*h ≤ e+u+y) 
 (hb6:32≤h)
 (gate8:2*(2*e+u+D)≤8*h∨9*h≤2*(2*e+u+D))
 (gate9:2*(2*e+u+D)≤9*h∨10*h≤2*(2*e+u+D))
 (gate10:2*(2*e+u+D)≤10*h∨11*h≤2*(2*e+u+D))
 (gate11:2*(2*e+u+D)≤11*h∨12*h≤2*(2*e+u+D)) :
 0 ≤ (177)*i+(15)*b+(-214)*v+(57)*k+(93)*r+(-39)*e+(-34)*w+(-57)*g+(54)*D+(4)*c+(3)*y := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 have gd:64∣g := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd:64∣z := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) zd
 norm_num at cs ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f30 : 0 ≤ g := by clear * - g0;omega
  have f31 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f32 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f34 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f35 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f37 : (0 ≤ k + (-1)*r + w + D ∨ 0 ≤ (-1)*k + r + (-1)*w + D) := by clear * - zl;omega
  have f39 : (0 ≤ (-1)*v ∨ (0 ≤ (2)*k + (-1)*r + (2)*w + (-2) ∨ 0 ≤ k + (2)*w + (-1))) := by clear * - mt iv ii;omega
  have f50 : (0 ≤ (-1)*e + z + (-1)*u + (-1) ∨ 0 ≤ e + (-1)*z + u + y) := by clear * - zy0 g0;omega
  have f51 : (0 ≤ e + (-1)*z + u ∨ 0 ≤ (-1)*e + z + (-1)*u + y + (2)) := by clear * - zy0 g0;omega
  have f65 : 0 ≤ c := by clear * - cn;omega
  have f82 : 0 ≤ r + (-1)*e := by clear * - en er rn eu;omega
  have f100 : 0 ≤ (-177)*i + (-15)*b + (214)*v + (-57)*k + (-93)*r + (39)*e + (34)*w + (57)*g + (-54)*D + (-3)*y + (-4)*c + (-1) := by clear * - bad;omega
  exact JetHigh6K0.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 a z u D) (_P 12 y c))) ⟨⟨⟨⟨f0,⟨f2,f4⟩⟩,⟨f5,⟨f6,f9⟩⟩⟩,⟨⟨f11,⟨f12,f20⟩⟩,⟨f21,⟨f22,f28⟩⟩⟩⟩,⟨⟨⟨f30,⟨f31,f32⟩⟩,⟨f34,⟨f35,f37⟩⟩⟩,⟨⟨f39,⟨f50,f51⟩⟩,⟨f65,⟨f82,f100⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f32 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f34 : 0 ≤ r + (-1)*g := by clear * - far;omega
  have f39 : 0 ≤ i + (2)*r + (-1)*w := by clear * - far;omega
  have f42 : 0 ≤ g + (-16) := by clear * - ge gd;omega
  have f54 : 0 ≤ c := by clear * - cn;omega
  have f56 : 0 ≤ y + h + (1) := by clear * - yl;omega
  have f58 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y + (-2)*h ∨ 0 ≤ e + (-1)*g + u + y) := by clear * - rMinus;omega
  have f62 : 0 ≤ h + (-32) := by clear * - hb6;omega
  have f73 : 0 ≤ (-177)*i + (-15)*b + (214)*v + (-57)*k + (-93)*r + (39)*e + (34)*w + (57)*g + (-54)*D + (-3)*y + (-4)*c + (-1) := by clear * - bad;omega
  exact JetHigh6K1.cert (_B 8 (_H 0 i b v k r e w g) (_B 12 (_Q 8 z u D y) (_P 12 c h))) ⟨⟨⟨⟨f0,f2⟩,⟨f4,f6⟩⟩,⟨⟨f11,f13⟩,⟨f20,⟨f21,f22⟩⟩⟩⟩,⟨⟨⟨f32,f34⟩,⟨f39,f42⟩⟩,⟨⟨f54,f56⟩,⟨f58,⟨f62,f73⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f33 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f34 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
  have f35 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
  have f36 : 0 ≤ i + r + (-1)*g + D := by clear * - near;omega
  have f37 : 0 ≤ u := by clear * - near;omega
  have f38 : 0 ≤ (-1)*u := by clear * - near;omega
  have f40 : (0 ≤ r + w + (-2)*g + (-1)*a + n ∨ 0 ≤ i + r + (-2)*g + (2)*n) := by clear * - near;omega
  have f41 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
  have f45 : 0 ≤ (-1)*n + y + h + (1) := by clear * - ny0 near;omega
  have f49 : 0 ≤ (-1)*height + (4)*h := by clear * - es;omega
  have f57 : 0 ≤ c := by clear * - cn;omega
  have f58 : 0 ≤ (-1)*g + c + height := by clear * - cg;omega
  have f61 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y + (-2)*h ∨ 0 ≤ e + (-1)*g + u + y) := by clear * - rMinus;omega
  have f65 : 0 ≤ h + (-32) := by clear * - hb6;omega
  have f66 : (0 ≤ (-4)*e + (-2)*u + (-2)*D + (8)*h ∨ 0 ≤ (4)*e + (2)*u + (2)*D + (-9)*h) := by clear * - gate8;omega
  have f75 : 0 ≤ r + (-1)*e := by clear * - er en eu rn;omega
  have f81 : 0 ≤ g + (-4)*h := by clear * - near lower ge es;omega
  have f85 : 0 ≤ (-177)*i + (-15)*b + (214)*v + (-57)*k + (-93)*r + (39)*e + (34)*w + (57)*g + (-54)*D + (-3)*y + (-4)*c + (-1) := by clear * - bad;omega
  exact JetHigh6K2.cert (_B 16 (_W 0 i b v k r e w g a u n D y c height h) (_L ((r-e)/2))) ⟨⟨⟨⟨f0,⟨f2,f4⟩⟩,⟨⟨f6,f7⟩,⟨f8,f11⟩⟩⟩,⟨⟨f12,⟨f33,f34⟩⟩,⟨⟨f35,f36⟩,⟨f37,f38⟩⟩⟩⟩,⟨⟨⟨f40,⟨f41,f45⟩⟩,⟨⟨f49,f57⟩,⟨f58,f61⟩⟩⟩,⟨⟨⟨f65,f66⟩,⟨_Tu,f75⟩⟩,⟨⟨f81,f85⟩,⟨_Tu,_Tu⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f26 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f32 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f33 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f34 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
  have f35 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
  have f36 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
  have f37 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
  have f38 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
  have f39 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
  have f40 : 0 ≤ e + u + (-4)*((e+u)/4) := by clear * - ii;omega
  have f42 : 0 ≤ g + (-16) := by clear * - ge gd;omega
  have f44 : 0 ≤ h + (-16)*(h/16) := by clear * - hs;omega
  have f45 : 0 ≤ (-1)*h + (16)*(h/16) := by clear * - hs;omega
  have f46 : 0 ≤ (-1)*height + (4)*h := by clear * - es;omega
  have f47 : 0 ≤ height + (-4)*h := by clear * - es;omega
  have f48 : 0 ≤ (-1)*e + (-1)*u + (4)*((e+u)/4) + (1) := by clear * - tw;omega
  have f49 : (0 ≤ (-1)*g ∨ 0 ≤ g + (-1)*height) := by clear * - lower;omega
  have f50 : (0 ≤ (-1)*g + height ∨ 0 ≤ g + (-2)*height) := by clear * - upper;omega
  have f53 : (0 ≤ (-1)*g + height ∨ (0 ≤ g + (-3)*height ∨ 0 ≤ (-1)*g + c)) := by clear * - cd;omega
  have f54 : 0 ≤ c := by clear * - cn;omega
  have f55 : 0 ≤ (-1)*g + c + height := by clear * - cg;omega
  have f56 : 0 ≤ y + h + (1) := by clear * - yl;omega
  have f57 : 0 ≤ e + u + y + h + (-4)*((e+u)/4) := by clear * - yl tw;omega
  have f58 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y + (-2)*h ∨ 0 ≤ e + (-1)*g + u + y) := by clear * - rMinus;omega
  have f59 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y ∨ 0 ≤ e + (-1)*g + u + y + (-2)*h) := by clear * - roundG;omega
  have f60 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y + (2)*h ∨ 0 ≤ e + (-1)*g + u + y + (-4)*h) := by clear * - round2;omega
  have f62 : 0 ≤ h + (-32) := by clear * - hb6;omega
  have f64 : (0 ≤ (-4)*e + (-2)*u + (-2)*D + (9)*h ∨ 0 ≤ (4)*e + (2)*u + (2)*D + (-10)*h) := by clear * - gate9;omega
  have f65 : (0 ≤ (-4)*e + (-2)*u + (-2)*D + (10)*h ∨ 0 ≤ (4)*e + (2)*u + (2)*D + (-11)*h) := by clear * - gate10;omega
  have f66 : (0 ≤ (-4)*e + (-2)*u + (-2)*D + (11)*h ∨ 0 ≤ (4)*e + (2)*u + (2)*D + (-12)*h) := by clear * - gate11;omega
  have f68 : (0 ≤ (-1)*h + (32) ∨ 0 ≤ h + (-64)) := by clear * - gap hb6;omega
  have f73 : 0 ≤ (-177)*i + (-15)*b + (214)*v + (-57)*k + (-93)*r + (39)*e + (34)*w + (57)*g + (-54)*D + (-3)*y + (-4)*c + (-1) := by clear * - bad;omega
  exact JetHigh6K3.cert (_B 16 (_W 0 i b v k r e w g a z u D y c height h) (_Q 16 ((r-e)/2) (a/2) ((e+u)/4) (h/16))) ⟨⟨⟨⟨⟨⟨f0,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨f8,⟨f11,f12⟩⟩,⟨⟨f13,f20⟩,⟨f21,f22⟩⟩⟩⟩,⟨⟨⟨f26,⟨f27,f32⟩⟩,⟨⟨f33,f34⟩,⟨f35,f36⟩⟩⟩,⟨⟨f37,⟨f38,f39⟩⟩,⟨⟨f40,f42⟩,⟨f44,f45⟩⟩⟩⟩⟩,⟨⟨⟨⟨f46,⟨f47,f48⟩⟩,⟨⟨f49,f50⟩,⟨f53,f54⟩⟩⟩,⟨⟨f55,⟨f56,f57⟩⟩,⟨⟨f58,f59⟩,⟨f60,f62⟩⟩⟩⟩,⟨⟨⟨f64,⟨f65,f66⟩⟩,⟨⟨f68,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨f73,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩⟩


namespace JetLow6K0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 30 (_B 15 (_B 7 (_B 3 (_Y 0 _uf1 _uf4 _uf6) (_Q 3 _uf2 _uf7 _uf5 _uf344)) (_H 7 _uf345 _uf13 _uf27 _uf0 _uf3 _uf14 _uf16 _uf29)) (_B 22 (_B 18 (_Y 15 _uf11 _uf123 _uf124) (_Q 18 _uf148 _uf31 _uf47 _uf48)) (_H 22 _uf49 _uf17 _uf68 _uf105 _uf69 _uf376 (_up (_a (_a (_a _v9 _em4) _em47) (_n 1))) (_up (_a (_a (_a _em10 _v10) _v11) (_m (-2) _v19)))))) (_B 45 (_B 37 (_B 33 (_Y 30 _uf155 _uf156 _uf377) (_Q 33 (_up (_a (_a _v12 _v13) (_n 1))) (_ud (_up (_a (_a (_a (_a _em1 _v7) _em4) _em16) _em48)) (_up (_a (_a (_a _v5 _em0) _v10) _v12))) (_ud (_up (_a (_a (_a _em1 _v7) _em4) _em16)) (_up (_a (_a (_a (_a _v5 _em0) _v10) _v12) _em48))) _uf356)) (_H 37 (_ud (_up (_a (_a (_a _em1 _v9) _em4) (_n 1))) (_up (_a (_a (_a _v5 _em10) _v10) (_n (-4))))) _uf257 (_ud (_up (_a (_a _em1 _v9) _em4)) (_ud (_up (_a (_a (_a _v5 _em10) _v10) (_n (-2)))) (_ud (_up _em1) (_up _v11)))) _uf132 (_up (_a _v3 (_n 1))) _uf367 _uf15 _uf10)) (_W 45 (_up (_a _v13 (_n (-32)))) (_up (_a (_a (_a (_a (_m (-8) _v5) (_m (-4) _v10)) _em79) _v13) _em41)) (_ud (_up _v14) (_up (_a (_a (_a _em46 _em63) _em53) _v14))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-12) _v0) (_m (-10) _v1)) (_m 21 _v2)) (_m (-10) _v3)) (_m (-8) _v4)) (_m 9 _v5)) _em13) (_m 9 _v7)) _em10) (_m 5 _v10)) _em79) _em16) (_m (-5) _v14)) (_m (-6) _v17)) (_n (-1)))) _uf378 _uf151 _uf259 _uf101 _uf70 _uf233 _uf247 _uf301 _uf354 _uf128 _uf239 (_ud (_up (_a _em19 (_n (-8)))) (_up (_a _v14 (_n 7)))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 47 (_Ud 34 (_Uc 0xd0f4f450c947309d4076d6d55f5bbd7774b8c302c6) (_Ud 49 (_Ud 19 (_Uc 0x687a7a11e613b6b67b9a4cef55b92731718521324a1344f372c4e5306e535c5c6e8d86038c2e78296a236965ca29ac30244a315b12d446d08b9499394d61812251ca183c14dfd11b947b9ba36935b5be183225244641c4a6c4b4f9f60de5264e535860489472bc26fe7f59ee6e4bca820d26b6b7c3088b89491192712800b133f0dc9760de5268736860488c82868d8969f3e83bca4c9cf739b4302446414341132341e6e589b466c1bca4c9d3439b4302446414580b83203d2641183ec9ea8479f2ec07a63ec75b6b6ba5a9eee7dc6d694bb927b17184191828d28f5423d2d1f5cbb795825a21f823bece94b86058c460faa3e1e6e9bf8fae8a1ca97af05b92cd08f63ad26b5a1d3770c0d121a508aa701ea847a5a3ebca97ad67b8dade4f63ad2974ddc303063d52d952f5acf69bbd0ee79dbc96b2de0aede9a9eea8c201b051a5575eb2db34f259acaf82b84830c6c1e6e847b01f2a5ebc14f04f669d037e62d6874ddd4f7450d23f4a5c3034268147208aa701b86a1e6e847a5a3eb976f2abb33e8cf4b8dad2974ddc30306340cc07a4c83d508f3e5d80f615cbb7629db5b5d2dcfb8dad297724d9181a31ea847a5ac2b976ec53cac12d10fc11df674a5d9181831183ea8f8407a11e96ca97ad67b4dde8773cecf73499cd180a132ca1a14d83301e9320ac24078) (_Uc 0x1a1e9e847984edad9ee6933bd56e49923004264942688c2c4d837520d2e371fd04f5d2e6d0c09119250b879ba6fe3ebca3dcd96b501e6d0c09119050729bf9fd6c2b9ee6971b8fecb5ae9736860488ca2b626fe88dae36971b8ff379ae96a7bcdaa8c362e23806c1451c00b133f0ed4b725d837e64e54da18122324a17068d89bfa0eeb8da5c6e3fcde6ba5a9ef36aa30d8b88e01b051470d044c8d13e985808c4e1e96e3ff31e90383220c4e1e6e9bfae36c2bb92f298a7593dd1b49adadf2461147c4fc88cb389c3cdd37f5c6d85768cd8374b8dc7f9bcd8a75d2e6d2461c88cc28b02b0a84b2c1a046d896a116c1bca4c9ca6b0c09128e50c1e137f3facf73469dd1b94935b9aed6f860488ca2894f0537f446cfc3949a1cda1812231ca005899f868d3a80f293439b43024464142e0d1e0a5a965a0ef28a6b0c09128c56c4b508b41de5264e535860489472860f0537f41de51ee6e8da4d6d6f860c8949119071283422360d0231e6e589aa26a03ca4c9d3439b43024464142e0d03203d2641183ec901e847984edad9ee6b27a4d6de1b92648c258f89092880f423cc274b8cf73593d26bc18c30c448488c8388c1f547c24078)) (_Uc 0x343d3d14348fc68b6d6e347499deab724c918143782345a23696590ee535860489462b60d1688da11643ba64e535860489472860f0468b446c8773dce6d0c0912922318e25360d167cfb06e43ba64e535860489472bc0d167f59ee68d390ee935b9aed6f860488c92894003459f3e7e19ee68d3a80e43bcda18122324a1a360d167cfa0ee43ba64e7b9cda18122320a1a0f371a2cf9f544d40721dd3273dce6d0c09119250d02e1184079e9e345b6b71a39ee7ccdb786e49923024264944078d1643b9ee6b27a4d7831860488f10f0e711911d83e08c3e0fb27a9e9e847f30e98fb6b71a3a9ee91ff32e935b786e49ec5c615e462434a3d468b1f5cbb721ddabf7d9d2970c09121051ea345b0ae5dbb14e43bb57efb3a52ec8c3e2e2424a2b08c24223b07c1187c13078))) (_Uc 0x684a39cf688d9ee6873ba36d99a5c69bb860684ca2880f251cc27446cf73509d2e34ddc30443241432101e4a3984f5dba5c69bb9ee694b861084c828903d50632c4d74b8dcf9af8b8d2970c310cc21320e3d4f4f418cb135d2d327578dd1b4b8d3770c0a186407a4c8170f53d3d0634dfd9abc19c7d7949bb9ee618020d28a3cdd0634b626f66ad8371f5e526ee7b98600834a28981c1d0634b54076d8c7d7410d207949bb86050c4c3666130231300f499079b928ec07b0ae5dbb14eba5a5fee8db6669bba5c6c8c0c18f53d3c9474dff067615d74b48ccf73509d3774b8cd18445c26614d10634b626f60dd74b3dcd4274b8d3770c110c945130407a0c696a236db1ca4ddcf730c010c9051ea7a7a0c6969f3edb1ca4ddd3274d0c30286170986ccc260462606407a4c82b0f5423cf97603d74be6ad10f8dad2e34ddd4f7450d23f4a5c3034267147aa11e968fae5dbae97cd3acf71b5a52efb5a6ee181831ea968fae8a1a47eba5d0ee79df346887a5c6933a6ee181a320c67cbb01f5d7c966b2ba11e98fb1d6a13a5c61e1631b022a9c0781ea4a39f2ec07ae97ccfacf6971a6eea7ba28691fa52e181a1334a3b0e807a4c83d49474b58575d2e8773ced2333dcd4274ddd2e33461117099850d0a6c03d26415848098407928e613b6b6aafaddee499ee694b92309c6c264947a928e613a63ec75b6b6aafadde94bb926a7bec5c6106460a2ca13088))
  h (by decide +kernel)
end JetLow6K0
namespace JetLow6K1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 13 (_B 6 (_B 3 (_Y 0 _uf1 _uf4 _uf6) (_Y 3 _uf2 _uf7 _uf5)) (_B 9 (_Y 6 _uf0 _uf3 _uf14) (_Q 9 _uf16 _uf29 _uf11 _uf252))) (_B 20 (_B 16 (_Y 13 _uf31 _uf12 _uf8) (_Q 16 _uf50 _uf74 _uf32 _uf260)) (_B 23 (_Y 20 _uf261 _uf163 _uf262) (_Q 23 _uf253 _uf379 _uf380 _uf381))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x1a2f16abbc6eea779ea6c07b7ee7afcbde9c5e0de48681069850fba2878440c81b55de3773f6dbf73d7f073b7cd367343511706965069e1103206d5778ddd4ef3d4d80f4c0e87b3d7f06b24344834c2bc220640daaef1bba9de7a9b01f43d9ebe981e0e7837921a6432694220fba2878440c81b55de37753be87b3d7f9b7e6cd13f4d9c1a3060d058d8bc5aaef1bba4d6a8fa9de7a9b01edfbd0f69b3e0d68a1b0764868f187dd14064)
  h (by decide +kernel)
end JetLow6K1
namespace JetLow6K2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 10 (_B 5 (_B 2 (_P 0 _uf4 _uf6) (_Y 2 _uf2 _uf7 _uf27)) (_B 7 (_P 5 _uf0 _uf3) (_Y 7 _uf16 _uf130 _uf148))) (_B 15 (_B 12 (_P 10 _uf58 _uf159) (_Y 12 (_up _v10) _uf160 _uf32)) (_B 18 (_Y 15 _uf361 _uf162 _uf131) (_Y 18 _uf264 (_up (_a (_a (_a (_a (_m (-8) _v5) (_m (-4) _v10)) _em100) _v15) _em33)) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-12) _v0) (_m (-10) _v1)) (_m 21 _v2)) (_m (-10) _v3)) (_m (-8) _v4)) (_m 9 _v5)) _em13) (_m 9 _v7)) _em10) (_m 5 _v10)) _em100) _em7) (_m (-5) _v16)) (_m (-6) _v17)) (_n (-1))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x12cad27841aac783fb3e6ab9adeec77c65ec4ff387cdfe0ef83d92143c696cc1104611259558f9bbc1fd57363be32f627d067c1ed5d35bdd093c1de90a120a38a96cc1104611034)
  h (by decide +kernel)
end JetLow6K2
namespace JetLow6K3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 18 (_B 9 (_B 4 (_Q 0 _uf4 _uf6 _uf2 _uf7) (_B 6 (_P 4 _uf5 _uf0) (_Y 6 _uf3 _uf14 _uf16))) (_B 13 (_Q 9 _uf29 _uf11 _uf252 _uf12) (_B 15 (_P 13 _uf8 _uf52) (_Y 15 _uf53 _uf32 (_up (_a _v14 (_m (-16) _v17))))))) (_B 27 (_B 22 (_Q 18 (_up (_a _em19 (_m 16 _v17))) _uf363 _uf260 _uf261) (_B 24 (_P 22 _uf364 _uf163) (_Y 24 _uf262 _uf365 _uf253))) (_B 31 (_Q 27 _uf379 _uf380 (_ud (_up (_a (_a _em0 _em19) _v15)) (_up (_a (_a (_a (_a (_a _em46 _v7) _em63) _em53) _v14) _v15))) _uf381) (_B 33 (_P 31 _uf103 _uf10) (_Y 33 (_ud (_up (_a _em5 (_n 143))) (_up (_a _v15 (_n (-144))))) (_ud (_up (_a _em3 (_n 80))) (_up (_a _v3 (_n (-81))))) _uf241)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x965563202e87f62cd057463d80b574d2978c0f08b243cc870c2a5c305411854336d563202d1bb9c2d8b3415d18f574d2978c0d9a341ac10f0366952caac6405a376839df4e82ba31eae9a52f181b346835821e06cd2a59558c80b62cd057483d1bb574d2978c0d9a341ac10f0366155b5aaceab190172dda3776f5f3a77d1a6c721ddcfe94bc606cd1a0d648781b40a1608c336d563579da4b62cd057463d1bb5a1d193470f0834a5f9cf668c1e3c622259558c80b62cd057463d1bbb55f087668d5d33d1c1e441c61442100bc3aac6058430f866daac6af3d0fec59aba7ce5f38eabfa02f845921e2c6336d03f558c80ba1fd8b3602d057463d32b41ad5d33d1c1e441c694320e92e182a08c2a4b2ab1901743fb166c05ae7f843a8c6ae99e8e0f220e2ca18070)
  h (by decide +kernel)
end JetLow6K3

theorem jetKLow6 {j:ℕ} {i b v k r e w g a z u n D h height c y jj:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:6 ≤ j) (mid:Middle69 i v k r e w g a) (gap:h=16 ∨ h=32 ∨ 64 ≤ h) (zy0:g=0 → (0 ≤ e+u-z → -(e+u-z) ≤ y) ∧ (e+u-z<0 → e+u-z-2 ≤ y))
 (tw:(e+u)%4 ≤ 1)
 (lower:g ≤ 0 ∨ height ≤ g)
 (upper:g ≤ height ∨ 2*height ≤ g)
 (gt3:g ≤ 2*height ∨ 3*height ≤ g)
 (gt4:g ≤ 3*height ∨ 4*height ≤ g)
 (cd:g ≤ height ∨ 3*height ≤ g ∨ g ≤ c)
 (cn:0 ≤ c)
 (cg:g-height ≤ c)
 (es:4*h=height)
 (hh:16 ≤ h)
 (hs:16∣h)
 (yl:-h-(e+u)%2 ≤ y)
 (ny0:u=0 → 0<n → n-h-(n+e)%2 ≤ y)
 (roundG:e+u+y ≤ g ∨ g+2*h ≤ e+u+y)
 (round2:e+u+y ≤ g+2*h ∨ g+4*h ≤ e+u+y)
 (rMinus:e+u+y ≤ g-2*h ∨ g ≤ e+u+y)
 (rPlus:e+u+y ≤ g+4*h ∨ g+6*h ≤ e+u+y) 
 (hb6:32≤h)
 (jlo:4*(2*e+u+D)≤4*jj+h)
 (jz:0≤jj∨2*(2*e+u+D)≤jj)
 (jo:g+h≤jj∨2*(2*e+u+D)-g-h≤jj) :
 0 ≤ (12)*i+(10)*b+(-21)*v+(10)*k+(8)*r+(-4)*e+(-2)*w+(-9)*g+(4)*D+(1)*y+(3)*(a-a%2)+(21)*z+(5)*(jj-e-4*z-u) := by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩ := ft
 obtain ⟨sh,mth,msm,ml⟩ := mid
 have gd:64∣g := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) gd
 have zd:64∣z := dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ hj) zd
 norm_num at cs ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f7 : 0 ≤ (-1)*r + e + (2)*((r-e)/2) := by clear * - er;omega
  have f8 : 0 ≤ r + (-1)*e + (-2)*((r-e)/2) := by clear * - er;omega
  have f9 : 0 ≤ r := by clear * - rn;omega
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f23 : 0 ≤ u + D + (-2)*(u/2) := by clear * - lo;omega
  have f25 : 0 ≤ (-1)*u + (2)*(u/2) + (1) := by clear * - ii;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f30 : 0 ≤ g := by clear * - g0;omega
  have f31 : 0 ≤ (-1)*g := by clear * - g0;omega
  have f32 : 0 ≤ i + r + (-1)*w := by clear * - wi;omega
  have f34 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - z3 vn ii iv;omega
  have f35 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*w) := by clear * - z3 vn ii iv;omega
  have f37 : (0 ≤ k + (-1)*r + w + D ∨ 0 ≤ (-1)*k + r + (-1)*w + D) := by clear * - zl;omega
  have f38 : (0 ≤ (-1)*r ∨ (0 ≤ r + (-2) ∨ (0 ≤ (-1)*w ∨ 0 ≤ w + (-2)))) := by clear * - mz;omega
  have f41 : 0 ≤ e + u + (-4)*((e+u)/4) := by clear * - ii;omega
  have f46 : 0 ≤ z + (-1)*u + (2)*((u-z)/2) + (1) := by clear * - ii;omega
  have f47 : 0 ≤ (-1)*z + u + D + (-2)*((u-z)/2) := by clear * - lo zd;omega
  have f50 : (0 ≤ (-1)*e + z + (-1)*u + (-1) ∨ 0 ≤ e + (-1)*z + u + y) := by clear * - zy0 g0;omega
  have f51 : (0 ≤ e + (-1)*z + u ∨ 0 ≤ (-1)*e + z + (-1)*u + y + (2)) := by clear * - zy0 g0;omega
  have f59 : 0 ≤ (-1)*e + (-1)*u + (4)*((e+u)/4) + (1) := by clear * - tw;omega
  have f67 : 0 ≤ y + h + (1) := by clear * - yl;omega
  have f69 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y + (-2)*h ∨ 0 ≤ e + (-1)*g + u + y) := by clear * - rMinus;omega
  have f70 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y ∨ 0 ≤ e + (-1)*g + u + y + (-2)*h) := by clear * - roundG;omega
  have f73 : (0 ≤ (-1)*e + z + (-1)*u + (-3) ∨ 0 ≤ e + (-1)*z + u) := by clear * - tw zd;omega
  have f74 : (0 ≤ (-1)*e + z + (-1)*u + (1) ∨ 0 ≤ e + (-1)*z + u + (-4)) := by clear * - tw zd;omega
  have f75 : (0 ≤ (-1)*e + z + (-1)*u + (-1) ∨ (0 ≤ e + (-1)*z + u + (-1) ∨ (0 ≤ e + (-1) ∨ 0 ≤ D))) := by clear * - tw zd lo en eu;omega
  have f76 : (0 ≤ (-1)*e + z + (-1)*u ∨ (0 ≤ e + (-1)*z + u + (-2) ∨ (0 ≤ (-1)*e ∨ 0 ≤ D))) := by clear * - tw zd lo en eu;omega
  have f82 : 0 ≤ r + (-1)*e := by clear * - en er rn eu;omega
  have f83 : 0 ≤ k + (1) := by clear * - ki ii iv vn;omega
  have f85 : (0 ≤ w ∨ 0 ≤ k + (-1)) := by clear * - sh an g0 rn;omega
  have f89 : 0 ≤ h + (-32) := by clear * - hb6;omega
  have f90 : 0 ≤ (-8)*e + (-4)*u + (-4)*D + h + (4)*jj := by clear * - jlo;omega
  have f91 : (0 ≤ jj ∨ 0 ≤ (-4)*e + (-2)*u + (-2)*D + jj) := by clear * - jz;omega
  have f95 : 0 ≤ (-12)*i + (-10)*b + (21)*v + (-10)*k + (-8)*r + (9)*e + (2)*w + (9)*g + (-1)*z + (5)*u + (-4)*D + (-1)*y + (-5)*jj + (-6)*(a/2) + (-1) := by clear * - bad;omega
  exact JetLow6K0.cert (_B 16 (_W 0 i b v k r e w g a z u D y h jj ((r-e)/2)) (_Q 16 (u/2) (a/2) ((e+u)/4) ((u-z)/2))) ⟨⟨⟨⟨⟨f0,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,f7⟩⟩⟩,⟨⟨⟨f8,f9⟩,⟨f10,f11⟩⟩,⟨⟨f12,f13⟩,⟨f20,f21⟩⟩⟩⟩,⟨⟨⟨f22,⟨f23,f25⟩⟩,⟨⟨f27,f28⟩,⟨f30,f31⟩⟩⟩,⟨⟨⟨f32,f34⟩,⟨f35,f37⟩⟩,⟨⟨f38,f41⟩,⟨f46,f47⟩⟩⟩⟩⟩,⟨⟨⟨⟨f50,⟨f51,f59⟩⟩,⟨⟨f67,f69⟩,⟨f70,f73⟩⟩⟩,⟨⟨⟨f74,f75⟩,⟨f76,f82⟩⟩,⟨⟨f83,f85⟩,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨⟨f89,f90⟩,⟨f91,f95⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f0 : 0 ≤ i := by clear * - ii;omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f28 : (0 ≤ k + (2)*w + (-2)*g + (-1)*a ∨ 0 ≤ (2)*k + (-1)*r + (2)*w) := by clear * - sh;omega
  have f32 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f33 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f34 : 0 ≤ r + (-1)*g := by clear * - far;omega
  have f35 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
  have f42 : 0 ≤ g + (-16) := by clear * - ge gd;omega
  have f47 : 0 ≤ height + (-4)*h := by clear * - es;omega
  have f49 : (0 ≤ (-1)*g ∨ 0 ≤ g + (-1)*height) := by clear * - lower;omega
  have f56 : 0 ≤ y + h + (1) := by clear * - yl;omega
  have f58 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y + (-2)*h ∨ 0 ≤ e + (-1)*g + u + y) := by clear * - rMinus;omega
  have f62 : 0 ≤ h + (-32) := by clear * - hb6;omega
  have f63 : 0 ≤ (-8)*e + (-4)*u + (-4)*D + h + (4)*jj := by clear * - jlo;omega
  have f64 : (0 ≤ jj ∨ 0 ≤ (-4)*e + (-2)*u + (-2)*D + jj) := by clear * - jz;omega
  have f68 : 0 ≤ (-12)*i + (-10)*b + (21)*v + (-10)*k + (-8)*r + (9)*e + (2)*w + (9)*g + (-1)*z + (5)*u + (-4)*D + (-1)*y + (-5)*jj + (-6)*(a/2) + (-1) := by clear * - bad;omega
  exact JetLow6K1.cert (_B 16 (_W 0 i b v k r e w g a z u D y height h jj) (_L (a/2))) ⟨⟨⟨⟨f0,⟨f2,f3⟩⟩,⟨f4,⟨f5,f6⟩⟩⟩,⟨⟨f11,⟨f12,f13⟩⟩,⟨⟨f20,f21⟩,⟨f22,f27⟩⟩⟩⟩,⟨⟨⟨f28,⟨f32,f33⟩⟩,⟨⟨f34,f35⟩,⟨f42,f47⟩⟩⟩,⟨⟨f49,⟨f56,f58⟩⟩,⟨⟨f62,f63⟩,⟨f64,f68⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f10 : 0 ≤ i + k := by clear * - ki;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f35 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
  have f36 : 0 ≤ i + r + (-1)*g + D := by clear * - near;omega
  have f37 : 0 ≤ u := by clear * - near;omega
  have f40 : (0 ≤ r + w + (-2)*g + (-1)*a + n ∨ 0 ≤ i + r + (-2)*g + (2)*n) := by clear * - near;omega
  have f44 : 0 ≤ g + (-16) := by clear * - ge gd;omega
  have f45 : 0 ≤ (-1)*n + y + h + (1) := by clear * - ny0 near;omega
  have f50 : 0 ≤ height + (-4)*h := by clear * - es;omega
  have f52 : (0 ≤ (-1)*g ∨ 0 ≤ g + (-1)*height) := by clear * - lower;omega
  have f65 : 0 ≤ h + (-32) := by clear * - hb6;omega
  have f66 : 0 ≤ (-8)*e + (-4)*u + (-4)*D + h + (4)*jj := by clear * - jlo;omega
  have f71 : 0 ≤ (-12)*i + (-10)*b + (21)*v + (-10)*k + (-8)*r + (9)*e + (2)*w + (9)*g + (-1)*z + (5)*u + (-4)*D + (-1)*y + (-5)*jj + (-6)*(a/2) + (-1) := by clear * - bad;omega
  exact JetLow6K2.cert (_B 16 (_W 0 i b v k r e w g a z u n D y height h) (_P 16 jj (a/2))) ⟨⟨⟨⟨f2,f3⟩,⟨f4,⟨f5,f10⟩⟩⟩,⟨⟨f11,f12⟩,⟨f20,⟨f22,f27⟩⟩⟩⟩,⟨⟨⟨f35,f36⟩,⟨f37,⟨f40,f44⟩⟩⟩,⟨⟨f45,⟨f50,f52⟩⟩,⟨f65,⟨f66,f71⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f2 : 0 ≤ b := by clear * - bn;omega
  have f3 : 0 ≤ v := by clear * - vn;omega
  have f4 : 0 ≤ (-1)*i + (-1)*v + (1) := by clear * - iv;omega
  have f5 : 0 ≤ e := by clear * - en;omega
  have f6 : 0 ≤ (-1)*e + (1) := by clear * - eu;omega
  have f11 : 0 ≤ (3)*i + (-1)*b + (-4)*v + (2)*k + (-1)*w := by clear * - so;omega
  have f12 : 0 ≤ a := by clear * - an;omega
  have f13 : 0 ≤ z := by clear * - zn;omega
  have f20 : 0 ≤ k + (-1)*r + w + z + (-1)*u := by clear * - ord;omega
  have f21 : 0 ≤ (-1)*k + r + (-1)*w + (-1)*z + u := by clear * - ord;omega
  have f22 : 0 ≤ D + (1) := by clear * - lo;omega
  have f27 : 0 ≤ (-1)*a + (2)*(a/2) + (1) := by clear * - an;omega
  have f32 : 0 ≤ (-1)*z := by clear * - zz;omega
  have f33 : 0 ≤ (-1)*v + e := by clear * - ve iv ii en;omega
  have f34 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
  have f36 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
  have f42 : 0 ≤ g + (-16) := by clear * - ge gd;omega
  have f44 : 0 ≤ h + (-16)*(h/16) := by clear * - hs;omega
  have f45 : 0 ≤ (-1)*h + (16)*(h/16) := by clear * - hs;omega
  have f46 : 0 ≤ (-1)*height + (4)*h := by clear * - es;omega
  have f47 : 0 ≤ height + (-4)*h := by clear * - es;omega
  have f49 : (0 ≤ (-1)*g ∨ 0 ≤ g + (-1)*height) := by clear * - lower;omega
  have f50 : (0 ≤ (-1)*g + height ∨ 0 ≤ g + (-2)*height) := by clear * - upper;omega
  have f56 : 0 ≤ y + h + (1) := by clear * - yl;omega
  have f58 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y + (-2)*h ∨ 0 ≤ e + (-1)*g + u + y) := by clear * - rMinus;omega
  have f59 : (0 ≤ (-1)*e + g + (-1)*u + (-1)*y ∨ 0 ≤ e + (-1)*g + u + y + (-2)*h) := by clear * - roundG;omega
  have f62 : 0 ≤ h + (-32) := by clear * - hb6;omega
  have f63 : 0 ≤ (-8)*e + (-4)*u + (-4)*D + h + (4)*jj := by clear * - jlo;omega
  have f64 : (0 ≤ jj ∨ 0 ≤ (-4)*e + (-2)*u + (-2)*D + jj) := by clear * - jz;omega
  have f66 : (0 ≤ (-1)*g + (-1)*h + jj ∨ 0 ≤ (-4)*e + g + (-2)*u + (-2)*D + h + jj) := by clear * - jo;omega
  have f68 : 0 ≤ (-12)*i + (-10)*b + (21)*v + (-10)*k + (-8)*r + (9)*e + (2)*w + (9)*g + (-1)*z + (5)*u + (-4)*D + (-1)*y + (-5)*jj + (-6)*(a/2) + (-1) := by clear * - bad;omega
  exact JetLow6K3.cert (_B 16 (_W 0 i b v k r e w g a z u D y height h jj) (_P 16 (a/2) (h/16))) ⟨⟨⟨⟨⟨f2,f3⟩,⟨f4,f5⟩⟩,⟨⟨f6,f11⟩,⟨f12,⟨f13,f20⟩⟩⟩⟩,⟨⟨⟨f21,f22⟩,⟨f27,f32⟩⟩,⟨⟨f33,f34⟩,⟨f36,⟨f42,f44⟩⟩⟩⟩⟩,⟨⟨⟨⟨f45,f46⟩,⟨f47,f49⟩⟩,⟨⟨f50,f56⟩,⟨f58,⟨f59,f62⟩⟩⟩⟩,⟨⟨⟨f63,f64⟩,⟨f66,f68⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩


end
set_option maxHeartbeats 4300000 in
theorem uD2G (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (j7:6≤j) (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4≤1) :
  Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let y₀:=ext (A.terminalY B)
 let M:=y₀*f
 let G:=ext (planeMap (A.secondG B))
 let h:ℤ:=2^j
 have hb:64≤h:=show (2:ℤ)^6≤2^j from pow_le_pow_right₀ (by decide) j7
 have fn:f≠0:=u3X.nz df
 have yn:y₀≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B)
 have mn:M≠0:=mul_ne_zero yn fn
 have mo (x:L):ord x M=ord x y₀+ord x f:=ord_mul x yn fn
 have hp:=at_frame data input j 0 (by omega) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have charges (x:L):
    0≤uf0 j J x∧ord x G-h≤uf0 j J x∧
    (ord x G≤0∨h≤ord x G)∧(ord x G≤h∨2*h≤ord x G):=by
  have t:=uk9 j J Jn x
  dsimp only at t
  rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
  exact t.2.2.2
 let base:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 by_cases dz:rationalDerivative M=0
 ·let S:=base
  have ac:=account data input j J e Jn en gPow dPow df₂ S Finset.subset_union_left
  have dn:=log_sum f fn df S Finset.subset_union_right
  have pt (x:L):=uAoz (hp x) (by omega) (uqy data input x (hp x)) (by
   have ht:=tw x
   have ev:ord x M%2≠1:=fun ho=>(uq2 x mn ho).1 dz
   rw[mo] at ev
   change (ord x y₀+ord x f)%4≤1 at ht
   change (ord x y₀+ord x f)%4=0
   omega)
  apply ac.uACq dn
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 have aux (x:L) :
   (ord x G≤2*h ∨ 3*h≤ord x G) ∧ (ord x G≤3*h ∨ 4*h≤ord x G) ∧
   (ord x G≤h ∨ 3*h≤ord x G ∨ ord x G≤uf0 j J x):=by
  have t:=uk9 j J Jn x
  dsimp only at t
  rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
  exact uAaZ (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
 have hdv16:16∣h:=show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)
 have hdv64:64∣h:=show (2:ℤ)^6∣2^j from pow_dvd_pow _ j7
 let cut:ℕ:=j-1
 have lowcut:j-2≤cut:=by unfold cut;omega
 have highcut:cut≤j-1:=le_rfl
 rcases u84 (rationalDerivative M) cut with ⟨R₁,form⟩|⟨l,lj,R₁,dr,form⟩
 ·let S:=base ∪ (terminalSupport (rationalDerivative M) ∪ terminalSupport M)
  have ac:=account data input j J e Jn en gPow dPow df₂ S
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
  have yn₁:=u3X.sum_first mn dz S
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  have rn:R₁≠0:=by intro z;apply dz;rw[form,z,zero_pow (by positivity)]
  have yr (x:L): -((ord x y₀+ord x f)%2)≤ord x (rationalDerivative M)-ord x M:=by
   rw[←mo];have b:=ugV x mn dz;omega
  have hd:2*(2:ℤ)^cut=h:=by
   rw[mul_comm,←pow_succ,show j-1+1=j by omega]
  have rising (x:L) (_:ord x G=h) (large:h+2≤ord x y₀+ord x f) :
    3*h≤2*(ord x (rationalDerivative M)-ord x M+ord x y₀+ord x f):=by
   have dv:(2:ℤ)^cut∣ord x (rationalDerivative M):=by
    rw[form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
    exact dvd_mul_right _ _
   have gt:(2:ℤ)^cut∣h:=by rw[←hd];exact dvd_mul_left _ _
   have lo:=ugV x mn dz
   rw[mo] at lo ⊢
   have step:=Int.le_of_dvd (show 0<ord x (rationalDerivative M)-h by omega) (dvd_sub dv gt)
   omega
  have evD (x:L) (zero:ord x f=0):ord x (rationalDerivative f / f)%2=0:=by
   have nn:rationalOdd f≠0:=by
    intro z
    apply df
    rw[rationalDerivative,z,zero_pow (by decide)]
   rw[ord_div x df fn,zero,sub_zero,rationalDerivative,ord_pow x nn]
   norm_num
   <;>omega
  have pt (x:L):=payF3x9P (hp x) (by omega) (uqy data input x (hp x)) (tw x)
    (height:=h) (by omega) (dvd_trans (by decide : (32:ℤ)∣64) hdv64) (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (yr x) (rising x) (uBOC data input x) (evD x)
  apply ac.uACp dn yn₁
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 ·obtain ⟨F₀,deg6,branch6⟩:=JetK6.branch6 (A:=A) (B:=B) (l:=l) (j:=j) (f:=f) (R₁:=R₁) (by omega) J e en gPow dPow df dz form
  let S:=((base ∪ terminalSupport (ext (planeMap B.den))) ∪ terminalSupport F₀) ∪ (terminalSupport (rationalDerivative R₁) ∪ terminalSupport M)
  have fee6:(∑ x∈S,ord x F₀)≤0:=by
   rw[ucW F₀ S (by intro x hx;dsimp only[S];simp[hx])]
   exact deg6
  have ac:=account data input j J e Jn en gPow dPow df₂ S
    (by intro x hx;dsimp only [S,base];simp[hx])
  have dn:=log_sum f fn df S (by intro x hx;dsimp only [S,base];simp[hx])
  have yn₁:=u3X.sum_power mn dz dr l form S
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  let d:ℤ:=2^l
  let X₁:=ext (planeMap e)
  let U₁:=(X₁^(2^(j-l)))^2
  have dy:rationalDerivative y₀=(U₁^2)^(2^l):=by
   have der₂ (p:K[X]):(p^2).derivative=0:=by
    rw[pow_two,derivative_mul,mul_comm (derivative p) p]
    exact CharTwo.add_self_eq_zero _
   have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
   have dy₀:(alphaY (C A.eta) B.num B.den).derivative=B.den^4:=by
    simp only[alphaY,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
   change rationalDerivative (ext (algebraMap K[X] E (alphaY (C A.eta) B.num B.den)))=_
   rw[uh8,ufU,dy₀,dPow,map_pow,map_pow,map_pow,map_pow]
   change (X₁^(2^j))^4=(((X₁^(2^(j-l)))^2)^2)^(2^l)
   simp only[←pow_mul]
   congr 1
   calc
    _ = (2^(j-l)*2^l)*4:=by rw[←pow_add,show j-l+l=j by omega]
    _ = _:=by ring
  let tax (x:L):=(2:ℤ)^l*ord x (rationalDerivative R₁)-ord x M
  have yl (x:L): -d-(ord x y₀+ord x f)%2≤tax x:=by
   have b:=u3X.uAcw x mn dz dr l form
   unfold tax;rw[←mo];omega
  have ny (x:L) (u0:ord x f=0) (_:0<ord x (f+1)) :
    ord x (f+1)-d-(ord x (f+1)+ord x y₀)%2≤tax x:=by
   have b:=u3X.near_bound x yn df dr l form dy
   unfold tax;rw[mo,u0,add_comm (ord x (f+1)) (ord x y₀)];omega
  have zy (x:L) (_:ord x G=0) :
    let m:=ord x y₀+ord x f-ord x (ext (planeMap B.den))
    (0≤m → -m≤tax x) ∧ (m<0 → m-2≤tax x):=by
   have dv:2*(2:ℤ)^l∣(2:ℤ)^j:=by
    rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
   have t:=u3X.small_zero x mn dz dr l form _ (dvd_trans dv (hp x).zd)
   dsimp only[tax];rw[←mo];exact t
  have ep:1≤d:=show 0<(2:ℤ)^l by positivity
  have rnd (x:L):let p:=ord x y₀+ord x f+tax x;
                 (p≤ord x G ∨ ord x G+2*d≤p) ∧ (p≤ord x G+2*d ∨ ord x G+4*d≤p):=by
   have dv:2*d∣(2:ℤ)^j:=by
    unfold d
    rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
   have ds:2∣ord x (rationalDerivative R₁):=by
    have rn:rationalOdd R₁≠0:=by intro h;apply dr;rw[rationalDerivative,h,zero_pow (by decide)]
    rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
   have dd:2*d∣ord x y₀+ord x f+tax x:=by
    unfold tax
    rw[←mo,add_sub_cancel,mul_comm (2:ℤ) d]
    exact mul_dvd_mul_left _ ds
   have rr:=uDzJ dd (show 2*d∣ord x G from dvd_trans dv (hp x).gd)
   dsimp only
   clear * - rr
   omega
  by_cases edge:l+2=j
  ·have hh:4*d=h:=by
    change (2:ℤ)^2*2^l=2^j
    rw[←pow_add,show 2+l=j by omega]
   have rnew (x:L):let p:=ord x y₀+ord x f+tax x;
                  (p≤ord x G-2*d ∨ ord x G≤p) ∧ (p≤ord x G+4*d ∨ ord x G+6*d≤p):=by
    have dv:2*d∣(2:ℤ)^j:=by
     unfold d
     rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
    have ds:2∣ord x (rationalDerivative R₁):=by
     have rn:rationalOdd R₁≠0:=by intro h;apply dr;rw[rationalDerivative,h,zero_pow (by decide)]
     rw[rationalDerivative,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
    have dd:2*d∣ord x y₀+ord x f+tax x:=by
     unfold tax
     rw[←mo,add_sub_cancel,mul_comm (2:ℤ) d]
     exact mul_dvd_mul_left _ ds
    have gg:2*d∣ord x G:=dvd_trans dv (hp x).gd
    have rn:=(uDzJ dd (dvd_sub gg (dvd_refl (2*d)))).1
    have rp:=(uDzJ dd (dvd_add gg (dvd_mul_of_dvd_right (dvd_refl (2*d)) (2:ℤ)))).1
    dsimp only
    clear * - rn rp
    omega
   have xf:=denSum74 A B r S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
   have alt:((0≤167*((terminalCoordinates A B r) 10/2)+248*uDegree (terminalCoordinates A B r)-104*yDegree (terminalCoordinates A B r)-83*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-167*qDegree (terminalCoordinates A B r)+452*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+70*(terminalCoordinates A B r) 5-503*(terminalCoordinates A B r) 6+15*(terminalCoordinates A B r) 8-15*((uby.denominator (D.gj 2)).natDegree:ℚ)+144*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+69*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+23*0)):=by
    have d16:16∣d:=by clear * - hh hdv64;omega
    have d16p:16≤d:=by clear * - hh hb;omega
    have pt (x:L):=xzh74 (hp x) j7 (tw x)
      (height:=h) (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.1 (aux x).2.2 (charges x).1 (charges x).2.1 hh d16p d16 (yl x) (ny x)
      (rnd x).1 (rnd x).2 (rnew x).1 (rnew x).2
    unfold tax at pt
    apply ac.pzh dn xf yn₁
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] using pay
   have d16:16∣d:=by clear * - hh hdv64;omega
   have d16p:16≤d:=by clear * - hh hb;omega
   have gap:d=16 ∨ d=32 ∨ 64≤d:=by
    rcases (show l≤3 ∨ l=4 ∨ l=5 ∨ 6≤l by omega) with h0|h0|h0|h0
    ·have hp:d≤8:=show (2:ℤ)^l≤2^3 from pow_le_pow_right₀ (by decide) h0
     omega
    ·left;unfold d;rw[h0];decide
    ·right;left;unfold d;rw[h0];decide
    ·right;right;exact show (2:ℤ)^6≤2^l from pow_le_pow_right₀ (by decide) h0
   have pt (x:L):=R75x126 (hp x) j7 (uqy data input x (hp x)) gap (zy x) (tw x)
      (height:=h) (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.1 (aux x).2.2 (charges x).1 (charges x).2.1 hh d16p d16 (yl x) (ny x)
      (rnd x).1 (rnd x).2 (rnew x).1 (rnew x).2
   unfold tax at pt
   have pk6 (x:L):=edgeK6 (hp x) j7 (uqy data input x (hp x)) gap (zy x) (tw x)
      (height:=h) (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.1 (aux x).2.2 (charges x).1 (charges x).2.1 hh d16p d16 (yl x) (ny x)
      (rnd x).1 (rnd x).2 (rnew x).1 (rnew x).2
   unfold tax at pk6
   have newK : (0≤177*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+15*(terminalCoordinates A B r) 5-214*(terminalCoordinates A B r) 6+57*((terminalCoordinates A B r) 10/2)+93*uDegree (terminalCoordinates A B r)-39*yDegree (terminalCoordinates A B r)-34*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-57*qDegree (terminalCoordinates A B r)+4*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4) ∨ 0≤12*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+10*(terminalCoordinates A B r) 5-21*(terminalCoordinates A B r) 6+10*((terminalCoordinates A B r) 10/2)+8*uDegree (terminalCoordinates A B r)-4*yDegree (terminalCoordinates A B r)-2*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-9*qDegree (terminalCoordinates A B r)+3*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))+21*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2) ∨ 0≤257*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-25*(terminalCoordinates A B r) 5-220*(terminalCoordinates A B r) 6+71*((terminalCoordinates A B r) 10/2)+112*uDegree (terminalCoordinates A B r)-47*yDegree (terminalCoordinates A B r)-40*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-71*qDegree (terminalCoordinates A B r)+4*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+1*((terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ))):=by
    by_cases bound:d=16
    ·right;right
     have pt6 (x:L):=edgeK64x6 (hp x) j7 (uqy data input x (hp x)) gap (zy x) bound (tw x)
        (height:=h) (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.1 (aux x).2.2 (charges x).1 (charges x).2.1 hh d16p d16 (yl x) (ny x)
        (rnd x).1 (rnd x).2 (rnew x).1 (rnew x).2
     unfold tax at pt6
     apply ac.addJetSixty6 dn yn₁
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt6 x)
     simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] using pay
    have d32:32≤d:=by clear * - bound gap;omega
    have l5:5≤l:=by
     by_contra! lt
     have up:d≤16:=show (2:ℤ)^l≤2^4 from pow_le_pow_right₀ (by decide) (by omega)
     clear * - up d32
     omega
    rcases branch6 l5 with big6|small6
    ·left
     have pt6 (x:L):=jetKHigh6 (hp x) j7 (uqy data input x (hp x)) gap (zy x) (tw x)
        (height:=h) (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.1 (aux x).2.2 (charges x).1 (charges x).2.1 hh d16p d16 (yl x) (ny x)
        (rnd x).1 (rnd x).2 (rnew x).1 (rnew x).2 d32
        (JetK6.jump6 (big6 x) 8) (JetK6.jump6 (big6 x) 9) (JetK6.jump6 (big6 x) 10) (JetK6.jump6 (big6 x) 11)
     unfold tax at pt6
     apply ac.addJetHigh6 dn yn₁
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt6 x)
     simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] using pay
    ·right;left
     have dv6:d∣(2:ℤ)^j:=pow_dvd_pow _ (by omega : l≤j)
     have si (x:L):=small6 x (ord x G) (dvd_trans dv6 (hp x).gd)
     have pt6 (x:L):=jetKLow6 (e:=ord x y₀) (z:=ord x (ext (planeMap B.den))) (u:=ord x f) (jj:=ord x F₀+ord x y₀+4*ord x (ext (planeMap B.den))+ord x f) (hp x) j7 (uqy data input x (hp x)) gap (zy x) (tw x)
        (height:=h) (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.1 (aux x).2.2 (charges x).1 (charges x).2.1 hh d16p d16 (yl x) (ny x)
        (rnd x).1 (rnd x).2 (rnew x).1 (rnew x).2 d32
        (si x).1 (si x).2.1 (si x).2.2
     have can6 (a b c e:ℤ):a+b+c+e-b-c-e=a:=by clear * - a b c e;omega
     simp only[can6] at pt6
     unfold tax at pt6
     apply ac.addJetLow6 dn yn₁ xf fee6
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt6 x)
     simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] using pay
   apply ac.uAQK alt dn yn₁ newK
   ·have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pk6 x)
    simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] using pay
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] using pay
  have es:8*d=h ∨ 16*d≤h:=by
   by_cases hj:l+3=j
   ·left
    change (2:ℤ)^3*2^l=2^j
    rw[←pow_add,show 3+l=j by omega]
   right
   change (2:ℤ)^4*2^l≤2^j
   rw[←pow_add]
   exact pow_le_pow_right₀ (by decide) (by omega)
  have pt (x:L):=uBSs (hp x) (by omega) (uqy data input x (hp x)) (tw x)
    (height:=h) (by omega) hdv16 (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 ep es (yl x) (ny x) (zy x) (rnd x).1 (rnd x).2
  unfold tax at pt
  apply ac.uAQI dn yn₁
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
set_option maxHeartbeats 5600000 in
theorem uCSV (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4≤1) 
  (zr:∀ x:L, (ord x (ext (A.terminalY B))+ord x f)%2=0 ∨
     (ord x (ext (A.terminalY B))+ord x f-1)%8=0)
  (pick:Z5.uAQw (ext (A.terminalY B)) f) : uADN (terminalCoordinates A B r):=by
 let y₀:=ext (A.terminalY B)
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have sp:=uAX9 J e en gPow dPow
 have fn:f≠0:=Z5.nz df
 have mo (x:L):ord x (y₀*f)=ord x y₀+ord x f:=ord_mul x sp.nz fn
 have near (x:L) (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x (ext (planeMap (A.secondG B)))) :
   Z5.Near y₀ f x:=by
  have t:=hp x
  refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
  have nn:B.den≠0:=by rw[dPow];exact pow_ne_zero _ en
  dsimp only[y₀]
  rw[z5dy67,ord_pow x (extN5 nn)]
  rcases t.cases with l|r
  ·exact False.elim ((ne_of_gt hg) l.1)
  rw[r.2.1,mul_zero]
 obtain ⟨L₀,deg,yl,ny⟩:=pick
 let S₀:=S ∪ terminalSupport L₀
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀
    (Finset.subset_union_left.trans Finset.subset_union_left)
 have dn:=log_sum f fn df S₀ (Finset.subset_union_right.trans Finset.subset_union_left)
 have dy:(∑ x∈S₀,ord x L₀)≤0:=by
  rw[ucW _ S₀ Finset.subset_union_right]
  exact deg
 have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have pt (x:L):=
  uCST (hp x) (tw x) (zr x)
    (y:=ord x L₀) (by have hx:=yl x;rw[mo] at hx;exact hx)
    (fun hu hn hg => ⟨Z5.near_D df x hu,ny x (near x hu hn hg) _ (hp x).gd⟩)
    (uAXn data input x (hw x)).node (uqy data input x (hp x))
 apply uCSS ac dn dy
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
 simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay


private theorem uDF0 {x:ℕ→ℚ} {z:ℚ} {i b v k t e w g a z0 c d y sp zh:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (dy:y≤0)
  (pa:721*(db:ℤ)+373*dp ≤ 443*k+294*(2*t+e)-115*e-128*(g-w)-311*g+900*i-328*b-891*v+179*d+132*y)
  (pb:0 ≤ 1729*k+1271*(2*t+e)-1226*e-813*(g-w)-887*g+6000*i-2073*b-6000*v+45*d+842*y)
  (pc:0 ≤ 1828*k+1172*(2*t+e)-455*e-514*(g-w)-1272*g+6000*i-2179*b-6000*v+717*d+555*y)
  (pd:8700*(db:ℤ)+4850*dp ≤ 3002*k+1925*(2*t+e)-751*e-847*(g-w)-2088*g+6000*i-956*b-5999*v+1174*d+914*y)
  (pe:0 ≤ 2125*k+2119*(2*t+e)-2114*e-1311*(g-w)-1064*g+3474*i-25*b-1509*v+5*d+1060*y)
  (pf:0 ≤ 4*k+(2*t+e)-e-(g-w)-2*g+12*i-4*b-8*v+2*y+2*sp)
  (hsp:(sp:ℚ)=x 23) (dz:zh≤0)
  (pg:106*(db:ℤ)+62*dp-49*dt ≤ 38*k+24*(2*t+e)-10*e-6*(g-w)-32*g+75*i-75*v+13*d+5*y+15*zh ∨
    908*(db:ℤ)+481*dp+41*dt ≤ 359*k+122*(2*t+e)-43*e-68*(g-w)-219*g+662*i-160*b-578*v+79*d+140*y ∧
      (uADN x ∨ uAn7 x db dp dt)):
  uARB x z db dp dt:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have dy:=Int.cast_le (R:=ℚ).mpr dy
 have pa:=Int.cast_le (R:=ℚ).mpr pa
 have pb:=Int.cast_le (R:=ℚ).mpr pb
 have pc:=Int.cast_le (R:=ℚ).mpr pc
 have pd:=Int.cast_le (R:=ℚ).mpr pd
 have pe:=Int.cast_le (R:=ℚ).mpr pe
 have pf:=Int.cast_le (R:=ℚ).mpr pf
 push_cast at dn dy pa pb pc pd pe pf
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pa,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pb,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pc,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pd,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pe,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pf,dy,hsp]
 ·have dz:=Int.cast_le (R:=ℚ).mpr dz
  push_cast at dz
  rcases pg with pg|⟨pg,fork⟩
  ·left
   have pg:=Int.cast_le (R:=ℚ).mpr pg
   push_cast at pg
   linarith only[ii,iv,ik,ir,ie,iw,ig,pg,dn,dy,dz]
  ·right
   refine ⟨?_,fork⟩
   have pg:=Int.cast_le (R:=ℚ).mpr pg
   push_cast at pg
   linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pg,dn,dy]

private theorem uAk1 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]

set_option maxHeartbeats 5600000 in
theorem uCDD (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)
  (bc:rationalDerivative (ux6 A B)≠0)
  (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4≤1) :
  Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∨ uoJ A B r:=by
 let y₀:=ext (A.terminalY B)
 let S:=basicSites A B ∪ terminalSupport (rationalDerivative f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have sp:=uAX9 J e en gPow dPow
 have fn:f≠0:=Z5.nz df
 have mo (x:L):ord x (y₀*f)=ord x y₀+ord x f:=ord_mul x sp.nz fn
 have tw' (x:L):ord x (y₀*f)%4≤1:=by rw[mo];exact tw x
 have ce (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 5 J x=g-g%64:=by
  have t:=uk9 5 J Jn x
  dsimp only at t
  rw[←gPow] at t
  have ce:=t.2.2.1
  have g0:=t.2.1
  clear * - ce g0
  dsimp only
  norm_num at ce g0 ⊢
  omega
 rcases Z5.uDij76 sp df tw' with ⟨R₀,form⟩|⟨T₀,deg,alt⟩
 ·let M:=y₀*f
  have mn:M≠0:=mul_ne_zero sp.nz fn
  by_cases dz:rationalDerivative M=0
  ·have ac:=account data input 5 J e Jn en gPow dPow df₂ S Finset.subset_union_left
   have dn:=log_sum f fn df S Finset.subset_union_right
   have pt (x:L):=uAoz (hp x) (by decide) (uqy data input x (hp x)) (by
    have ht:=tw x
    have ev:ord x (y₀*f)%2≠1:=fun ho=>(uq2 x mn ho).1 dz
    rw[mo] at ev
    change (ord x y₀+ord x f)%4≤1 at ht
    change (ord x y₀+ord x f)%4=0
    omega)
   left;apply ac.uACq dn
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
  let S₅:=S ∪ (terminalSupport (rationalDerivative M) ∪ terminalSupport M)
  have ac:=account data input 5 J e Jn en gPow dPow df₂ S₅
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have dn:=log_sum f fn df S₅ (Finset.subset_union_right.trans Finset.subset_union_left)
  have dy:=u3X.sum_first mn dz S₅
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  have rn:R₀≠0:=by intro z;apply dz;rw[show M=y₀*f from rfl,form,z,zero_pow (by positivity)]
  let G:=ext (planeMap (A.secondG B))
  let h:ℤ:=32
  have charges (x:L):
     0≤uf0 5 J x∧ord x G-h≤uf0 5 J x∧
     (ord x G≤0∨h≤ord x G)∧(ord x G≤h∨2*h≤ord x G):=by
   have t:=uk9 5 J Jn x
   dsimp only at t
   rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
   exact t.2.2.2
  have aux (x:L) :
    (ord x G≤2*h ∨ 3*h≤ord x G) ∧ (ord x G≤3*h ∨ 4*h≤ord x G) ∧
    (ord x G≤h ∨ 3*h≤ord x G ∨ ord x G≤uf0 5 J x) := by
   have t:=uk9 5 J Jn x
   dsimp only at t
   rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
   exact uAaZ (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
  have hdv16:32∣h:=by decide
  have hb:32≤h:=by decide
  have evD (x:L) (zero:ord x f=0):ord x (rationalDerivative f / f)%2=0:=by
   have nn:rationalOdd f≠0:=by
    intro z
    apply df
    rw[rationalDerivative,z,zero_pow (by decide)]
   rw[ord_div x df fn,zero,sub_zero,rationalDerivative,ord_pow x nn]
   norm_num
   <;>omega
  have pt (x:L):=payF3x9P (hp x) (by decide) (uqy data input x (hp x)) (tw x)
    (height:=h) (by omega) hdv16 (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (y:=ord x (rationalDerivative M)-ord x M)
   (by
    change -((ord x y₀+ord x f)%2)≤_
    rw[←mo];have lo:=ugV x mn dz
    change ord x M-ord x M%2 ≤ ord x (rationalDerivative M) at lo
    change -((ord x M)%2)≤_
    omega)
   (by
    intro _ hi
    have dv:(16:ℤ)∣ord x (rationalDerivative M):=by
     rw[show M=y₀*f from rfl,form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
     exact dvd_mul_right _ _
    have lo:=ugV x mn dz
    change 34≤ord x y₀+ord x f at hi
    change 96≤2*(ord x (rationalDerivative M)-ord x M+ord x y₀+ord x f)
    have mm:ord x M=ord x y₀+ord x f:=mo x
    clear * - dv lo hi mm
    omega) (uBOC data input x) (evD x)
  left;apply ac.uACp dn dy
  have pay:=Finset.sum_le_sum (s:=S₅) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 let S' := S ∪ terminalSupport T₀
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S'
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have dn:=log_sum f fn df S' (Finset.subset_union_right.trans Finset.subset_union_left)
 have dy:(∑ x∈S',ord x T₀)≤0:=by
  rw[ucW _ S' Finset.subset_union_right]
  exact deg
 have near (x:L) (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x (ext (planeMap (A.secondG B)))) :
   Z5.Near y₀ f x:=by
  have t:=hp x
  refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
  have nn:B.den≠0:=by rw[dPow];exact pow_ne_zero _ en
  dsimp only[y₀]
  rw[z5dy67,ord_pow x (extN5 nn)]
  rcases t.cases with l|r
  ·exact False.elim ((ne_of_gt hg) l.1)
  rw[r.2.1,mul_zero]
 rcases alt with ⟨⟨yl,ny⟩,big,aux,auxdeg,round,roundN,pick⟩|⟨⟨yl,ny⟩,fork76⟩
 ·right
  intro cut pole root tn cn pn moved
  right;left
  let S₂:=((S' ∪ terminalSupport aux) ∪ terminalSupport (ext (planeMap root)) ∪ terminalSupport (ext (planeMap cut))) ∪ terminalSupport (ext (planeMap pole))
  have le:S'⊆S₂:=Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have ac₂:=account data input 5 J e Jn en gPow dPow df₂ S₂
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans le))
  have dn₂:=log_sum f fn df S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans le))
  have dy₂:(∑ x∈S₂,ord x T₀)≤0:=by
   rw[ucW _ S₂ (Finset.subset_union_right.trans le)]
   exact deg
  have dz₂:(∑ x∈S₂,ord x aux)≤0:=by
   rw[ucW _ S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))]
   exact auxdeg
  have ts:=uAk1 tn S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=uAk1 cn S₂ (Finset.subset_union_right.trans Finset.subset_union_left)
  have ps:=uAk1 pn S₂ Finset.subset_union_right
  have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let e:=ord x (ext (A.terminalY B))
    let r:=2*ord x (ext (A.terminalD B))+e
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let b:=uem D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    let y:=ord x T₀
    let zh:=ord x aux
    721*ord x (ext (planeMap cut))+373*ord x (ext (planeMap pole)) ≤
      443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*d+132*y ∧
    0 ≤ 1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*d+842*y ∧
    0 ≤ 1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*d+555*y ∧
    8700*ord x (ext (planeMap cut))+4850*ord x (ext (planeMap pole)) ≤
      3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*d+914*y ∧
    0 ≤ 2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*d+1060*y ∧
    0 ≤ 4*k+r-e-w-2*g+12*i-4*b-8*v+2*y+2*upo A B x ∧
    (big=false → 106*ord x (ext (planeMap cut))+62*ord x (ext (planeMap pole))-49*ord x (ext (planeMap root)) ≤ 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*d+5*y+15*zh) ∧
    (big=true → 908*ord x (ext (planeMap cut))+481*ord x (ext (planeMap pole))+41*ord x (ext (planeMap root)) ≤ 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*d+140*y):=by
   obtain ⟨kind,site⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have node:=(uAXn data input x (hw x)).node
   rw[ai,av] at ft
   rw[ai] at node
   dsimp only
   rw[ai,av]
   have bz:kind=.zero → uem D x=0:=by
    intro eq
    have st:TerminalSiteAt D x .zero:=eq ▸ site
    exact up1 st
   have nn:0≤ord x (ext (planeMap cut)):=by
    rw[ucj];exact Int.natCast_nonneg _
   have low:=yl x
   rw[mo] at low
   have hm:=moved data x m kind site pr
   have mid:=uqy data input x (hp x)
   rw[ai,av] at mid
   have pt0:=uDF3 pr hm ft bz nn (tw x) low
   have pt1:=pt0 (fun hu hn hg=>⟨Z5.near_D df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node
   have pt2:=uDF6 pr hm ft bz nn (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node mid (uAk2 data x df hf pr)
   have zr:=round x
   rw[mo] at zr
   have pt3:=uDF7 pr hm ft bz nn (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node mid (uAk2 data x df hf pr)
      (big:=big) (zh:=ord x aux) zr (fun hu hn hg=>roundN x (near x hu hn hg))
   refine ⟨pt1.1,pt1.2.1,pt1.2.2,pt2.1,pt2.2,?_,pt3⟩
   unfold upo
   rw[ai,av]
   exact uDF5 ft (tw x) low (fun hu hn hg=>⟨Z5.near_D df x hu,
     ny x (near x hu hn hg) _ (hp x).gd⟩) node
  have pa:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).1)
  have pb:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.1)
  have pc:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.1)
  have pd:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.1)
  have pe:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.1)
  have pf:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.1)
  have sg:terminalSupport (ext (planeMap (A.secondG B)))⊆S₂:=by
   intro x hx
   apply le
   simp only [S',S,basicSites,Finset.mem_union,hx,true_or]
  have paid:=uACI A B S₂ sg
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pa pb pc pd pe pf
  rw[paid] at pf
  refine uDF0 ac₂ dn₂ dy₂ pa pb pc pd pe pf rfl dz₂ ?_
  cases hb:big
  ·left
   have pg:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.2.1 hb)
   simpa only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps,ts] using pg
  ·right
   constructor
   ·have pg:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.2.2 hb)
    simpa only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps,ts] using pg
   rcases pick hb with light|h3
   ·left
    apply uCSV data input J e Jn en gPow dPow df₂ f df hf tw _ light
    intro x
    have zr:=round x
    rw[mo,hb] at zr
    simpa only[Z5.usl,if_true] using zr
   right
   by_cases dlog:rationalDerivative (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0
   ·left
    exact uCT2 data input J e Jn en gPow dPow df₂ f df hf h3 cut pole root tn cn pn moved dlog
   have dz:=not_ne_iff.mp dlog
   right
   by_cases db₀:rationalDerivative (uuL A B)≠0
   ·left
    exact uCEP data input J e Jn en gPow dPow df₂ f df hf cut pole root tn cn pn moved h3 dz db₀
   right
   exact uCEI data input J e Jn en gPow dPow df₂ f df hf cut pole root tn cn pn moved h3 dz (not_ne_iff.mp db₀)
 ·let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
  let v₀:=l*ext data.direction
  let Λ:=rationalDerivative v₀/v₀
  let χ:=rationalDerivative (ux6 A B)
  let J₃:=J^4
  let e₃:=e^4
  have gp:A.secondG B=J₃^(2^3):=by rw[gPow];unfold J₃;rw[←pow_mul];rfl
  have dp:B.den=e₃^(2^3):=by rw[dPow];unfold e₃;rw[←pow_mul];rfl
  let S₀:=basicSites A B ∪ terminalSupport (rationalDerivative f/f) ∪ terminalSupport Λ ∪ terminalSupport l ∪ terminalSupport χ ∪ terminalSupport T₀
  have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
  have fn:=Z5.nz df
  have dn:=log_sum f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
  have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
  have nddeg:=ucP.udu
  have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:=plane_ne input.bn
  have nn':=plane_ne nn
  have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
   rw[ucW l S₀ lc]
   unfold l
   rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
      spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
   rfl
  left;apply Bill.z5PayYes73
  rcases fork76 with ⟨lowAt,_⟩|⟨mod8At,_⟩
  ·left
   have pt (x:L) :
     let k:=ord x (ext A.terminalK)
     let y:=ord x (ext (A.terminalY B))
     let t:=2*ord x (ext (A.terminalD B))+y
     let g:=ord x (ext (planeMap (A.secondG B)))
     let w:=g-ord x (ext R)
     let i:=ucY D x
     let v:=udQ D x
     let d:=ord x (rationalDerivative f/f)
     0≤28*i-54*v+14*k+32*t-16*y-28*g+14*d-ord x l+14*(ord x T₀):=by
    obtain ⟨kind,atx⟩:=ujT D input.cap x
    obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atx
    obtain ⟨_,ai,av⟩:=atx.site_values
    let N:=data.pointNumbers x m
    have md:=uqy data input x (hp x)
    have ft:=hp x
    rw[ai,av] at ft md
    have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
     have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
     have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
     omega
    have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
    have me:ord x l=N.middle:=u38 data input x m
    have sp:=uAV2 data input x atx pr
    dsimp only
    rw[ai,av]
    have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
     have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
     obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
     have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
     have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
      unfold v₀
      rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
     rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
     omega
    have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).2 bc
    have res:=uZ5low76 ft md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
      (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee (tw x)
       (show (if 8≤(ord x (ext (A.terminalY B))+ord x f)%16 then (-8:ℤ) else if 4≤(ord x (ext (A.terminalY B))+ord x f)%16 then -4 else 0)≤ord x T₀ by have tm:=yl x;rw[mo] at tm;exact tm)
       (Z5.uCa8 df x) (Z5.near_D df x) (fun hu hn hg=>ny x (near x hu hn hg))
       (lowAt x)
    rw[me]
    exact res
   have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
   have pp:=Int.cast_le (R:=ℚ).mpr pay
   have dd:=Int.cast_le (R:=ℚ).mpr dn
   simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
   have yg:(∑x∈S₀,ord x T₀)≤0:=by
    rw[ucW _ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
    exact deg
   have hh:=Int.cast_le (R:=ℚ).mpr yg
   simp only[Int.cast_zero] at hh
   linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pp,dd,ql,hh]
  ·right
   have pt (x:L) :
     let k:=ord x (ext A.terminalK)
     let y:=ord x (ext (A.terminalY B))
     let t:=2*ord x (ext (A.terminalD B))+y
     let g:=ord x (ext (planeMap (A.secondG B)))
     let w:=g-ord x (ext R)
     let i:=ucY D x
     let v:=udQ D x
     let d:=ord x (rationalDerivative f/f)
     0≤14*i-34*v+7*k+24*t-11*y-4*w-13*g+7*d-3*(ord x l)+6*(ord x T₀):=by
    obtain ⟨kind,atx⟩:=ujT D input.cap x
    obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atx
    obtain ⟨_,ai,av⟩:=atx.site_values
    let N:=data.pointNumbers x m
    have md:=uqy data input x (hp x)
    have ft:=hp x
    rw[ai,av] at ft md
    have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
     have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
     have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
     omega
    have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
    have me:ord x l=N.middle:=u38 data input x m
    have sp:=uAV2 data input x atx pr
    dsimp only
    rw[ai,av]
    have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
     have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
     obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
     have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
     have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
      unfold v₀
      rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
     rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
     omega
    have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).2 bc
    have res:=uZ5high78 ft md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
      (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee (tw x)
       (show (if 8≤(ord x (ext (A.terminalY B))+ord x f)%16 then (-8:ℤ) else if 4≤(ord x (ext (A.terminalY B))+ord x f)%16 then -4 else 0)≤ord x T₀ by have tm:=yl x;rw[mo] at tm;exact tm)
       (Z5.uCa8 df x) (Z5.near_D df x) (fun hu hn hg=>ny x (near x hu hn hg))
       (by have hy8:=mod8At x;rw[mo] at hy8;exact hy8)
    rw[me]
    exact res
   have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
   have pp:=Int.cast_le (R:=ℚ).mpr pay
   have dd:=Int.cast_le (R:=ℚ).mpr dn
   simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
   have yg:(∑x∈S₀,ord x T₀)≤0:=by
    rw[ucW _ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
    exact deg
   have hh:=Int.cast_le (R:=ℚ).mpr yg
   simp only[Int.cast_zero] at hh
   linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pp,dd,ql,hh]
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000
namespace FPHigh78Y0
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 38 (_B 19 (_B 9 (_B 4 (_Q 0 _uf1 _uf4 _uf6 _uf2) (_B 6 (_P 4 _uf7 _uf5) (_Y 6 _uf265 _uf266 _uf13))) (_B 14 (_B 11 (_P 9 _uf27 _uf0) (_Y 11 _uf3 _uf16 _uf29)) (_B 16 (_P 14 _uf11 (_up (_a (_a _em6 _em47) (_n 1)))) (_Y 16 _uf31 _uf99 _uf47)))) (_B 28 (_B 23 (_Q 19 _uf48 _uf49 _uf17 _uf68) (_B 25 (_P 23 _uf105 _uf69) (_Y 25 _uf373 (_up (_a _v0 _v13)) _uf164))) (_B 33 (_B 30 (_P 28 _uf268 _uf269) (_Y 30 (_up _v15) (_up _v16) _uf270)) (_B 35 (_P 33 _uf382 _uf271) (_Y 35 (_up (_a (_a _v6 _em7) _em72)) (_up (_a (_a _em8 _v13) _em94)) (_up (_a _v15 (_m (-2) _v20)))))))) (_B 57 (_B 47 (_B 42 (_Q 38 (_up (_a (_a _em5 (_m 2 _v20)) (_n 1))) (_up (_a (_a _em3 _v4) (_m (-2) _v22))) (_up (_a (_a (_a _v3 _em2) _em36) (_n 1))) _uf383) (_B 44 (_P 42 _uf384 _uf272) (_Y 44 _uf273 (_up _v19) (_up (_a (_a _v9 _em4) _v23))))) (_B 52 (_B 49 (_P 47 (_up (_a (_a _em10 _v10) _em21)) (_up (_a (_a _em10 _v10) _em57))) (_Y 49 (_up (_a (_a (_a _v9 _em4) _em45) (_n 1))) (_up (_a (_a (_a _em10 _v10) _v11) _em57)) (_up (_a (_a (_a (_a _em1 _v9) _em4) (_m 4 _v25)) (_n 3))))) (_B 54 (_P 52 (_up (_a (_a (_a (_a _v5 _em10) _v10) _v12) (_m (-4) _v25))) (_up (_a (_a _em10 _v17) (_m (-2) _v26)))) (_Y 54 (_up (_a (_a _v9 _em11) (_m 2 _v26))) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-162) _v0) (_m 154 _v2)) (_m (-76) _v3)) (_m (-49) _v4)) (_m 24 _v5)) _em13) (_m 75 _v7)) (_m (-29) _v11)) (_m (-47) _v12)) _em48) (_m (-2) _v19)) (_n (-1)))) _uf385)))) (_B 66 (_B 61 (_Q 57 (_ud (_up (_a _em21 (_n (-2)))) (_up (_a _v23 (_n 1)))) _uf386 _uf387 _uf10) (_B 63 (_P 61 _uf274 _uf372) (_Y 63 _uf15 (_ud (_up _em31) (_up (_a _v20 (_n (-1))))) _uf346))) (_B 71 (_B 68 (_P 66 _uf348 _uf259) (_Y 68 _uf388 _uf275 _uf231)) (_B 73 (_P 71 (_ud (_up (_a _em74 (_n (-2)))) (_up (_a _v26 (_n 1)))) _uf128) (_Y 73 _uf353 _uf54 _uf255))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 16 (_Ud 21 (_Uc 0x22918297ab967b9abfe2fdb4b6b2fa0c7747c6848c04c8c030ae3545cf7317eda5b597d063ba3e342061805bd1805113c02d93d0a811c5ed14bcbbf850cf3b4aecf73696d063b86c6961718925577784bce2b21aef61f8a305ca8c1f07e000a7a22012888e21cd3a997acbeb0da28691fb4aeaa1c3ced2da0c770d8d0c1b2914bda574a9d32f597d74f4aef097467da3b84fd5d7496c373860b9518420fc0014f4440a4) (_Ud 25 (_Uc 0x7b38a867b780aa35a7b6c2dc6fe83186fa07c5e4947b38a867b780aa35a7b6c2db6ce83186f70d8bc9285c02a524ca45435fdcf6f01585b8dfd0630df40f8bc82b29150d7f73dbc05616db67418c37b86c5e4142e015292088005433dbc054b9d85b3dcd89b418c37d06c5e49401293dbc054b9cf730dee2e1718a170f374a4f6f22535f4b9d3175efcf73531d063146f2c7c645941d2a186973ac36aa1aea6909afbe79ba47e967a0c6179632187e1ece949ede44a5cebdfae9ed1dcebe1b92321029292252e797dda5f6bbe4af3dcd06f146f08b8a2904008478a867b78bf6e11a6bf2f9a5ce7b9bedea9fa4b668de38f840d28e41e54ec490f0188a1a11e7c99fb6eddb14e2fdcfc72f9c27ea85a4b648dcd1846d3b0e8) (_Uc 0x1e9694a0869a191298ba466d2b86e40c0c4880a407d3a02d9a7b99a378e3e1914a503d61b5d4e3833cdd2134d0d06f3466051052187a24994a52821a6865dfc2a6d2da0c770d8d0818f674a50434d0c05503e153261ee2e332063d1283f04c53cdd293efc894b3d40f4c5d7bf3dcd4c7e7ad0638e3e339323179850752068a187e1ece949f7e02a59ea07ae9ed1dc6f6aebb05e1b96321029292252cf503e5f76bbe4af3dcc9878e3e33f46c5e514821e80140b3efc05708d35f51ae1433cecf73af2d063e0b8c8d171854c502c05708d35f4b9cf737dbd50b54fcd1bed11864a28f02124f8987a5d3a2fdcfc72f99ee709faa1692d9a37da230c9453da8a1d3b11fb14e02e11f5dfa0df8646332463b0e839058003464))) (_Ud 21 (_Ud 41 (_Uc 0x128ec19ad317695d2bb193d06f0dfc8f8c472841110342b90464609430409390f00e45080f4504400f43f110) (_Ud 42 (_Ud 24 (_Uc 0xf673d3e9d545da0717ee14f597ebd3590d8338ded1178e1d8cb496c37406423cf933f6da07851d17b5c3eb1b40ad32f97ed65faf1d033af4de8b4afef5f445d25b0de98f8d94286d1480e0503d103af4e37b0cc418f416f401e9e66f8bf6973acbe8d1f3e6573aa7e92d86f98d8b8b28f0440d40f851f9ef43fc101463d12bb851e13f43fc101064412c) (_Ud 24 (_Ud 43 (_Uc 0x1ece449a8d69edb0b71bf95d6a17c7b907c5e08a89284d917033100335a8d6a078c9f0a5a0dea17c7b7b2719a22a24a3d12400449a5cec2d9ee6c4d95d6a17c7b1c462f44544941da80224e14f4b9da5f2b9e3878e2c77390b8b91151251e6e449a5ce98b9ee6c4d95d6a17c7b48aa388c204941649f87022807687620409f886238920a4a2e1e1949abebfb912c2dc6fe575a85f1ee41f17822a24a13545c0cc4011270a7a81e573b05f1c3c7163b9d22ae86c204941d69e6e571977698b9ee6837a85ec178ee688aa28f84092851fb644cbf6a07ac369dbb4be7b9b76efb7aa16c17c2af1c5c7a1bef118a9028fc450e00cb40ed3cdcae32252e74c5e15b3dcc7734afd11b42361024a0204fc430f0470f449044) (_Uc 0xf67224d46b4f6d85b8dfcaeb8f720f8bc11590509b22e06ea0066b51ad40f193e14b41be3dbd938cd1159051e89200224d2e7616cf73626caeb8f6388c5e88ac8283350ed4f37224d2e74c5cf73626caeb8f6915c7118408282c93f1143803b17b466b4b3ecd856cf732bae1578f618f8bd1151250102860019adc234b9e15b193e14b41be1578f6ea4e2e4454514721f88e2482928b8786526afafee44b0b71bf95d71ee41f17822b20a13545c186afa65f0a7acbed2f95ce92dc70eb87c5ae815c71628de7c8c5c69400cdf22614f51ad40f193d06f8e1d70f8b5d02b8e2c51bf309c666947a066a7806ea1d6865a79b95c644a5ce98bb2fe7b9a98e28de51b0810501da040a187e1e08e1e6e571977698b9ee6837b05e3b9a22b8a3e1020a147ed9132fda81eb0da76ed2f9ee6ddbbedea85b05f0abd7971ef05c5782462a40a3f1143d0e049044)) (_Uc 0xf07a5a816ae59ee6981b1360282372063cdc52f572c898b8d5ff96bda570dd10b9050b9e0f4ba755cb3dcd303014371c61100991444f00b64f4ca452f4b2d32f597d2bb6dad06f496c773e22318822b28a3d9c52f4b2cbbb4aedb6b41bd82f1dce648c6208ac928f4ca452f4b2d32f597d2bb6dad06f50bd25b1dcf888c6208a8b28f6714bd2cb22546b503db6b852d06f50be3db32319822a2ca3d0f6714bd2cb2252e74aedb6b852d06f50be3db32318822a2ca3c0ac44060))) (_Uc 0x1148822206857208c9e6e335a5ce98baf7e95d8c9ea63a0de28dee24e3124a1824fc430409390f00e4508154e97772fba576d77c95e327930f1c7c67a6463124a411003d110))) (_Uc 0x312202901f4e80b669ee61bd21014a503d7538e0d4f73cdd2134d0d06f3466051052187a24994a52821b6d65dfc2a6d2da0c7747c6840c7b3a52821b6d602a81f0a9930f717199031e894098a329d3efda574a9c89a21eae3467cf730de908145075279ba527df977698baf7e7b9a98e4c3c71f19c91f0812501a27e1ece949f7e02a81eba7b476edd930f71719923210860ca74fbf46ee13b708e88365dd7bf193d70f531e03faf3d06f146f7b27171e51c820aa08801e82c001a320c4a55173dbcf7317eda5b597d063ba3e34246194e9eded2ba54e44d10f571a33e7b986f4840a283a53cdd293dbcbbb4c5d7bf3dcd4c7261e38f8ce48f8409280d13f0f674a4f6f2eed7bf5d3da3b76ed4c7261ee2e332864210c194e9ede8ddc276e11d106cbbaf7e327ae1ea63c07f5e7a0de28def64e2e3ca390415411003d064)))
  h (by decide +kernel)
end FPHigh78Y0
namespace FPHigh78Y1
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 17 (_B 8 (_H 0 _uf1 _uf4 _uf2 _uf7 _uf5 _uf265 _uf266 _uf0) (_B 12 (_Q 8 _uf3 (_up (_a _v7 (_m (-16) _v19))) _uf390 _uf16) (_B 14 (_P 12 _uf11 _uf12) (_Y 14 _uf8 _uf50 _uf74)))) (_B 26 (_B 21 (_Q 17 (_up (_a (_a (_a _em1 _em4) (_m 4 _v21)) (_n 3))) _uf32 (_up (_a _v0 _v13)) _uf164) (_B 23 (_P 21 _uf268 _uf269) (_Y 23 (_up _v15) _uf270 _uf271))) (_B 30 (_Q 26 (_up (_a (_a _v15 _v17) (_n 1))) _uf272 (_up (_a (_a (_a _v5 _v10) _v12) (_m (-4) _v21))) _uf273) (_B 32 (_P 30 (_up _v20) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-162) _v0) (_m 154 _v2)) (_m (-76) _v3)) (_m (-49) _v4)) (_m 24 _v5)) _em13) (_m 75 _v7)) (_m (-29) _v11)) (_m (-47) _v12)) _em48) (_m (-2) _v20)) (_n (-1))))) (_Y 32 _uf392 _uf275 _uf154)))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Uc 0x103f8e4d4cb698cfdb6fdfa0faf5fa0b562d2b38e3cf7f3ebcd0fc71f0d9e50040fd4cb698cfdb46fdb6f3dfd2b38e3ee6b3ebebd7564c10d9c30800103f532d06f698cfdb6fdcf53c28f09faa5d10f4ace38f3dfc1fb8b82cf280d40fd4cb3d4d2b38e3e497712d1bf6dbcf7f07cb180d532d06fe81cf534ace38fadcd023e80d5c7e7fdd2f3dfc1fb8b82ce288800ab3a0ded319fb67a9e146959c71fcfd9f467bfa25f84fd52f229c21faf1384102884be4d03fa78f9f7048418801006c)
  h (by decide +kernel)
end FPHigh78Y1
namespace FPHigh78Y2
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 53 (_B 26 (_B 13 (_B 6 (_B 3 (_Y 0 _uf1 _uf4 _uf6) (_Y 3 _uf2 _uf7 _uf5)) (_B 9 (_Y 6 (_up (_a (_a _em2 _v5) _em47)) (_up (_a (_a _v4 _em1) (_m (-2) _v19))) _uf13) (_Q 9 _uf0 _uf3 _uf14 (_up (_a _v7 (_m (-16) _v20)))))) (_B 19 (_B 16 (_Y 13 (_up (_a _em0 (_m 16 _v20))) _uf16 _uf29) (_Y 16 _uf130 (_up (_a _v8 _em94)) _uf393)) (_B 22 (_Y 19 _uf12 _uf8 _uf56) (_Q 22 _uf58 _uf159 (_up _v10) _uf258)))) (_B 39 (_B 32 (_B 29 (_Y 26 (_up (_a _v11 (_n (-1)))) _uf160 _uf17) (_Y 29 _uf32 _uf164 (_up (_a _v0 _v15)))) (_B 35 (_Y 32 (_up (_a (_a _v4 _em5) _em64)) (_up (_a (_a _em2 _v15) _em25)) (_up _v16)) (_Q 35 (_up _v17) (_up (_a _em11 (_n 1))) (_up (_a (_a (_a _em6 _em19) _em34) _v17)) (_up (_a (_a (_a _v8 _v14) _em40) _em11))))) (_B 46 (_B 42 (_Y 39 (_up (_a (_a _v6 _em19) _em45)) (_up (_a (_a _em8 _v14) _em57)) (_up (_a _v18 _em80))) (_Q 42 (_up (_a _em9 _em90)) (_up (_a (_a _v16 _v18) (_n 1))) (_up (_a _v16 _em84)) (_up (_a (_a _em12 _em37) (_n 1))))) (_B 49 (_Y 46 (_ud (_up _em12) (_ud (_up (_a _em0 _v16)) (_ud (_up (_a _em12 _em37)) (_up (_a (_a _em12 _em9) (_n (-1))))))) _uf394 _uf395) (_Q 49 (_ud (_up _em0) (_ud (_up (_a _v5 (_n (-1)))) (_ud (_up (_a _v8 (_n (-1)))) (_ud (_up (_a _v4 _em26)) (_ud (_up (_a _v3 _em2)) (_ud (_up (_a (_a _v3 _em2) (_m 2 _v26))) (_up (_a _v14 (_n (-2)))))))))) (_ud (_up (_a (_a (_a (_a (_a (_a (_a (_a _v4 _v5) _v6) _em0) _em6) _em10) _em83) _v17) _v18)) (_up (_a (_a (_a _v7 _em4) _em16) _v18))) (_ud (_up (_a (_a (_a _em0 _v10) _v12) _em9)) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a _v4 _v5) _v6) _em26) _em6) _em10) _v10) _v12) _em83) _v17))) (_up (_a _v13 (_n 3)))))))) (_B 80 (_B 66 (_B 59 (_B 56 (_Y 53 (_up (_a (_a (_a _em1 _em14) (_m 4 _v22)) (_n 3))) (_ud (_up (_a _em4 (_n (-1)))) (_ud (_up (_a _v10 (_n (-1)))) (_up (_a (_a _v5 _v13) (_m (-4) _v22))))) (_up _v21)) (_Y 56 (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-162) _v0) (_m 154 _v2)) (_m (-76) _v3)) (_m (-49) _v4)) (_m 24 _v5)) _em13) (_m 75 _v7)) (_m (-29) _v12)) (_m (-47) _v13)) _em51) _em94) (_n (-1)))) _uf355 _uf274)) (_B 62 (_Y 59 _uf347 _uf255 _uf397) (_Q 62 _uf398 (_ud (_up (_a _em31 (_n 1))) (_up (_a _v20 (_n (-2))))) (_ud (_up (_a _em18 (_n 7))) (_up (_a _v22 (_n (-8))))) (_ud (_up (_a _em31 (_n 2))) (_up (_a _v20 (_n (-3)))))))) (_B 73 (_B 69 (_Y 66 (_ud (_up (_a _em18 (_n 11))) (_up (_a _v22 (_n (-12))))) (_ud (_up (_a _em31 (_n 3))) (_up (_a _v20 (_n (-4))))) _uf388) (_Q 69 _uf15 _uf154 (_ud (_up _em30) (_up (_a _v21 (_n (-1))))) (_ud (_up (_a _em14 (_n 14))) (_up (_a _v11 (_n (-15))))))) (_B 76 (_Y 73 (_ud (_up (_a _em14 (_n 31))) (_up (_a _v11 (_n (-32))))) (_ud (_up (_a _em14 (_n 30))) (_up (_a _v11 (_n (-31))))) (_ud (_up (_a _em14 (_n 46))) (_up (_a _v11 (_n (-47)))))) (_Q 76 (_ud (_up (_a _em14 (_n 62))) (_up (_a _v11 (_n (-63))))) _uf352 _uf54 (_ud (_up (_a _em30 (_n 2))) (_up (_a _v21 (_n (-3))))))))) (_B 93 (_B 86 (_B 83 (_Y 80 (_ud (_up (_a _em14 (_n 13))) (_up (_a _v11 (_n (-14))))) _uf386 (_ud (_up (_a _em74 (_n 1))) (_up (_a _v26 (_n (-2)))))) (_Y 83 _uf10 (_ud (_up _em38) (_up (_a _v24 (_n (-1))))) _uf385)) (_B 89 (_Y 86 _uf275 _uf375 (_ud (_up (_a _em38 (_n 1))) (_up (_a _v24 (_n (-2)))))) (_Q 89 _uf387 _uf349 _uf256 (_ud (_up (_a _em18 (_n 15))) (_up (_a _v22 (_n (-16)))))))) (_B 100 (_B 96 (_Y 93 (_ud (_up (_a _em18 (_n 19))) (_up (_a _v22 (_n (-20))))) (_ud (_up (_a _em31 (_n 5))) (_up (_a _v20 (_n (-6))))) (_ud (_up (_a _em18 (_n 23))) (_up (_a _v22 (_n (-24)))))) (_Q 96 _uf399 (_ud (_up (_a _em18 (_n 27))) (_up (_a _v22 (_n (-28))))) (_ud (_up (_a _em31 (_n 7))) (_up (_a _v20 (_n (-8))))) (_ud (_up (_a _em18 (_n 31))) (_up (_a _v22 (_n (-32))))))) (_B 103 (_Y 100 _uf400 _uf55 (_ud (_up (_a _em14 (_n 15))) (_up (_a _v11 (_n (-16)))))) (_Q 103 (_ud (_up (_a _em14 (_n 47))) (_up (_a _v11 (_n (-48))))) (_ud (_up (_a _em14 (_n 63))) (_up (_a _v11 (_n (-64))))) (_ud (_up (_a _em14 (_n 79))) (_up (_a _v11 (_n (-80))))) (_ud (_up (_a _em38 (_n 2))) (_up (_a _v24 (_n (-3)))))))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 27 (_Uc 0x4c3d2d194caf0a7429cc228fd0f4268c9c87f08cf708c366143369b03349b030f7b3fdd32bc29d0a7414db73308a393b75edd1167ebc238af1386ce2866d360669360cc) (_Ud 51 (_Ud 50 (_Uc 0xc3d3d11fef491536dcd29b5d5d8e7308a39e87d0b9fae88e362e0e3ca19b4d819a4d8) (_Ud 57 (_Uc 0x304f9c408086) (_Ud 54 (_Uc 0x669) (_Ud 54 (_Uc 0x66d) (_Ud 58 (_Ud 59 (_Uc 0x61a7a59f5e891a28e5e3ab6e909b1ee97bd42ed33a166c79c2be919a2a682998047090db1123451cbc756dd213550d49b7ddd0bf63ce15f48cd0533d0c38b8b858f290c615efab6f447a166ba7a246e4db1e688dacaecd383660c846c448d1472f1d5b7484d59f526df7342fd8f3857d233414cf430e2e2e163ca411857beadbb0be859ae56891b936c79a236b2bb34e0d9832007a59f5e891a28e5e3ab6e909b1ee97bd42ee37a936ef7a17ec79c2be919a0a61c2431f8c10a7af7d5b7592d123726d8f3446d657669c1b2c63e0f4) (_Ud 60 (_Ud 68 (_Uc 0x783d2c99b1e9cfd766dfa37276d153449cc123898138bcb292bbafaddf334fc30106266c8b33f5dc9f48cd01b287d9b7afad15743bc11c163188853a28ecd7a576a7b8ffec05a2a68299a7e6011c48a56312ca310f4ba4da1af0669ba3274459faee4fa466cdbd7d697be4a839a24f7887088c621e6f49d4369ac8b33f5dc9f48cd9b71dacf1449d11c4b91858c28f37a48398f4e7ebb93ea79b36e9e39e767fba2a68c99e2893de288e24c8c2c8147dba14ebabba868a3978e807b93ea4fb36e3879fee5d3abde877ae76b89eca08e121918530c43cde935a68a3ee27ebb93e9199436cdb8c0688e25c8c2c594620fc262291e2920a683991667ebd156e31f42819a2a68c9de26091c1c328879b9f6e9958f4ec2f96295da9e7451a9ee80d91de829b8c67a198647191707205159e3138f4eef78da95db8c6a79d1474539e76a7f9f666011c5f1f0a1c51f9e0d2414c7a73f5e8a3a27d4c33c438b8b8589294041ccd374aed75b53cda6f1ffd193af9d7bb639c53b024c193c014905341cc7a73f5d4f366cd01b23bd193bc4f1047178d858d29381499591662cff42819a5aefbda1668a9eca48e0b18526564598b3fd0a06696bd136621631b411c163268122a6030627dc5543526df771b52bb34fcfb3c2bc923963218861ae9e2cfa93f44bcc06909d7c679b81248c840482960a4cac8b37dcc6d167fa140cd2d7e89fa23669ee8f924c1904d8995ee2acfa9367499a7e7d9a5af303d1267eb8238306430d72b167d49fc2ce603484ebe33cdc0924640023d4a12418313ee2e37a936ef78da95d9a7e7d9e15e491cb18fc430d64b167d49fc2ae603484ebe33cdc092463e07214810c334dc59f588cf37e851935eed0730989191c46114) (_Ud 70 (_Ud 69 (_Ud 83 (_Uc 0x2186be1aeb6a4f8e1ecfde4a0b0e3178e807a93e387b8f67bdaeaeaf786240c7b3a14e8a3b35ec7ba3469e39e767fbb0168a9a2ae610ef047070c621ece8538e4ecd7a78e79d9feec05a2a68aba2166011c183188853a93eda1acae298831887b39f6e853aeaeea1b4d65e3a01e8d1a93e3879fee5d3abde877ae76b89eca08e1218c46b4c530463107e1310f4) (_Ud 72 (_Uc 0x721) (_Ud 62 (_Uc 0x592f0ab980c530c6) (_Ud 63 (_Uc 0x1a1f6e80d9097b8b8dea4dbbde36a3463018a38963e0e2ca) (_Ud 84 (_Uc 0x1096459af868d1bef6588ed6cfdb9ce7d9a24e6011c1a3159e8a39166be1a34744dc2c685f92a6cfdb9ce7d9ae26893eca08e0f19340915302b3d14722cd7c37ddd0bf468e897254d9fb739cfb35c4d127d9411c1e3218120a58567a28e459af86fb9a17e8d1d7de4a9b3f6e739f66b89a24fb282383c641061097b8af86cfdb9ce7d9ab3ea4da346893cc0f4499fae08e0e186d540023d4a124ca4ff7189f714b5df7b42cd153d95663442c11c1631266313ee296bd136621631b5663442c382864d02454c0933189f717ddc6d4b5e89730b31a2161c143218120a584998c4fb8bee636a5af5f798598d10b0e0a190402855c17bcf4b189f71567d49b4b5e607a24cfd7598d10b0e0c186d540023d4a00a15712441cd9af34dc68f69bc9532b4c230248191c3d9c84b22cd8f7617cb1468d9b31dad2f73087782383064e0f4) (_Uc 0x24cc84bdc5f7b42cd153d958fb598d0ef047050c4999097b8d136621631b58fb598d0ef0e0a193409153024cc84bdc5f771b689730c7dacc687787050c860482961266425ee2fb98db5f79863ed66343bc382864100a15705ef3d2c84bdc559f526e607a24cfd763ed66343bc383061b550008f52802855c493293ded32b5d5d1472f1d00f617cb1527d2132e9d5ef30cd9b1f6877ae7608e121938)))))) (_Uc 0x79b9ef749757451cbc7403cfd766bcbcb48cc8ef71ed5ef43bcf4330c8e26a4e1644a)) (_Uc 0x34406d32b1e9d85f2c51a353cca1f70cc60344712e46162ca6880da6563d3bbde36a346a799e774539870cc60314712c7c2c6947e783487a73f5d1a3a27d4c330e198c0628e258f858a29406880dd241cc7a73f5d4f323bd19330c7d8c0778a23893230b1a520e669ba9e6d37a9ee3ffa3270b3b62ebddb1ce29d81260ca82b00099b1e9cfd7468d4f366cd01b23bcf1449d11c4b91858b2938))) (_Uc 0xf06936e68a3b36e5e1f47e99bc2068a99e2893a23897230b18529be753a66e170630c3edcff7189d85f42cd4f3287d2d72f0cf43047178d838b28acf189ddef42fd4f34b5e8a72f0cf4b3cecff73c438b8b838c28fcf06925af44fa986619b72f0c60314712c7c2c494a034406c84b617d0b3468d4f3287cbc3180d11c4b91858a29a2036425bbde85fa346a799e77453982f0c60314712c7c2c6147e7824cda34744fa98660bc3180c51c4b1f0b105280839a576a7991fed37a9ee3ffe176e9595a29d81258c882385c6176853c3be17063170a6fa66e17043170b600266d4f366cd01b287d9b72f0c60344712e461624a4e1a203749b73451d9b7c2dc8efaf6e88b3f5cf1449d11c4b91858d2a8b3726d00fafce7171ede9748cc4e2065a061ef749757451d9b366de8b3726d00f3f5c9db2e9d5ef30c8e2804e283ca4e164d87db9336a799e77455a9ee8a9a0a6db9d7b6e319e87445ecb08e331b071e5289b099b537d337527d21371ede9748cd153414cc17867a18238bc6c2c714a4fd166e4da01ec2716dcc201c659118))) (_Ud 28 (_Ud 69 (_Ud 62 (_Uc 0xacf178d01b429c72714cd4f323bcf1047178d8389287050f34f673edd0ab429d29b5d5c8d592d1a3527dc33524d2132e9d5ef43bd73b5c4cfd7526c38c3231aa850a3288024208e9646853a0e69eac96cd3aeb6a61a32647fb1ce61181260ca8238264a20ac1702b49707b3928694daeae299ac968d1a93ee19a926909974eaf7a1deb9da9361c61918d50285194401210474b23429d8d592d9a75d6d4c3464c8ff639cc23024b19504710c374ac59f6c5cf37e851935eed07309891910560b83c118) (_Ud 63 (_Uc 0x178c727596c8d71bddef1b511b40cf210e2e2e162ca) (_Ud 64 (_Uc 0xbc6829994ec2f962b95f467dce421c5c5c2c5145678bc6829b6e6653a9be99bc206c2fa1668a99fae9e39e208e2f1b071c5079a28fb741cc8d4f57c3617d0b338cd3c7276d713454d193bc7652471342717a051ece8819fee99591a9eb1eec2f962b95f728c98fbea4da0a6839de21c2231e85c0ad25c0a4cad8d2357c3617cb138cd3c7276d153464ef13048e2684e2f38a3d9d1033fdd32b74ac8d63dd85f2c572bee51931f7d49b414d073bc4384463d0b83c14c) (_Ud 65 (_Uc 0x178c727596c8d567df731b511b40cf210e2e2e162ca) (_Ud 66 (_Uc 0x7b4fb73fdc627329e88f2c574fee7210e2e2e0e28a) (_Ud 67 (_Uc 0x178c727596c8d550df771b511b40cf210e2e2e162ca) (_Ud 60 (_Ud 46 (_Uc 0x65002f1a036469b16d33a1668a9eca8d1a5ae301a23897230b1850692861acb6badd0df92c25e8198a638cca2536adba5ae387b8f6a49aeaeaf7b2ae2292329876072995b1a46b4ce588b3fd0a2a68c9de26091c183220861b1ab2d8d1e4a995a61181238c383a1568a3a78f0b3e1ae859ae76e33b0168a9a0a66291c581189cd2849d641ed3fdc627329f0d32c70cfee7210e2e2e1624a630499621ed3fdd32b6348d23ff0cb2c6597ee4adc8438b8b858c29841255803d4ff74cad8d2348ff859ebfb2c70c7669d49b5decad718cf430e2a2e1640a5f04915e0b2363468f7ded0b3859f0c3ee4ad14ec092865d048d4d0b23635a6742cc68f859f0bfee4ad14ec092865c14c47150) (_Uc 0x3cd0194349430d29b468d75b4b5e86fc9612f71ed4935d5d5ef0a0c19940e532b41cc8d4f5a672c459fe85153464ef13048e0d1910430d073596d3d1a3c9532b4c2302481801e9e8558e4e9e3e1ae859b0168a99e208e2f1b0b145093ac83da7db9fee313994f869963867f73908717170714531824cb10f69f6e7fba65683991a9e91ff8659632cbf7256e421c5c5c1c714c2092ac03da7db9fee995a0e646a7a47fd7f658e18fdc95b90871717071c52f8248af0591a0e69e8d1efbda1670b3e187dc95a29d81258cba091a9a1646839a7ad33a166347c2cf85ff72568a76049632e0a6238a8170310ab429d0536dcd93f840d80b451d543c8438b8b858b28b8)) (_Uc 0xc3edc5e3414db73329d4df4cde103699d0b3454cfd73c411c5e360e38a)))))))) (_Ud 68 (_Ud 59 (_Ud 60 (_Ud 46 (_Uc 0x14560c6acb695d91fe4a995a29d81240c8e0c1a1748e0e52d92d69e3d7ee36d74e788717170b1052f0995ba5646ab6ec7bbef6588e1e8c98fbf2f3aef691998414d073bc438446690707296c96b858c6d4f1eba33c438b8b858829341a45a01c1ca5b550df771b496b4f1f210e2e2e1620a43085542068d670707296d59f7dcc6d25ad3c7c8438b8b858829042145001a25240d34fc2134f81c25983d14c) (_Uc 0xf3414560839acb69ea57647f92a6568a760492323830685d23839f6e52d92d69e3d7ee36d74e78871717071252f0995994eadbb1eefbd9623878fbf2f3aef6919a0a660383466907073edca5b25ae1631b53c7ae8cf10e2e2e0e24a4d06916807073edca5b550df771b496b4f1f210e2e2e0e24a43085542068d6707073edca5b567df731b496b4f1f210e2e2e0e24a41085140068949034d3f084d3e0709660f4530b815a4b8)) (_Uc 0x2b6ea6fa66ec2716dcc20186)) (_Uc 0x3cdc5e3406d0a7451c533362dc9f454d0533c411c5e36162ca)) (_Uc 0x1e6e7db92868a38e8e5e58ed678a24e88e25c8c1c4941869d9e0fb7429cca75f0d1a34f1c9db5c4d153449f6524713027179852982f1a036853bbe68a38a666c5b1ee3efb93e50d82382c6250ddf3451d65b27adc9f1dac7df3008e091929b56dc70f71ecf7b5d5d5ef0c47194c3b0f4f250d147596d03327ad1572f2ca1b43bc11c1431887a792868aba28eb2da066299979650da1de08e0a18c43d2c9436d0d783451c9eb4bdcbcb43bc382463105e3406d0a7750da6b14ccd8b63dd2f72f2ca1b43bc11c18312868a3acb64f597963b5a5ee610ef047048c4a1a536babba868a38a66adb9796387974eaf7a1deb9d98047070ca61d8621286d69a28eb2d9e764f5a5ee5e5943687782382863107e1310f4))) (_Ud 69 (_Ud 60 (_Ud 46 (_Uc 0x1a1f6e80dd2634533468d4f323bd1933c5127bc511c4991838d2818506058d66bd75b69bebe75eec9532b4c23024919504f02ed4e00e53b0f673edd0a74a6d7572351a3527c70f3fdcba730e19a926af7a1deb9dae267eb82384c6531180e6931a2998b3fd0a2a68c9de26091c1432201c9f6e853b1a46af86badb62ebdd93b6b89a2a656eca48e2804e2f38aca4ff7a43a3943e96bacc7601a1de08e09181d55718d66bd75b69bc7ff464db175eed8e7affc53b024b19600394ec3d9e931a3a3b1eecd98ed68c98fbe61b175eed8e7047068c0729d81cea989c1e81c9f6e853b1a46af8634793b6b89a2a656eca48e2804e2f30aca4ff7266c747287d663c37d0ef047040c0eaab8c6b35e347b4de3ff95b86d8a76049033500729d87b3d263474763dc8ff66cc76b2b47df3008e0b180e53b0399531383d10c3467d8d464c68f639cc23024719504710c3467d8d464d2bb5d6db175eed8e714ec0928644158) (_Uc 0x79ad101ba48398a669ea346a7991de8c99e2893de288e24c8c2c6940c28302839b35e9eaeb6d37d7cebdd92a6569846049432a09e05da9c01ca761ecf4929b5d5c533468d49f1c3cff72e9cc3866a49abde877ae7608e10194c46039a48398a669e8b3fd0a2a68c9de26091c1632201c9f6e853a0e646a7abe1aeb6d8baf764edae268a995bb29238a0138bcf28933a43a3943e96bacc7601a1de08e08181d557107366bd3d5d6da6f1ffd1936c5d7bb639ebff14ec093065800e53b0f67a48398e8e9eb1eecd98ed68c98fbe61b175eed8e7047070c0729d81cea989c1e81c9f6e853a0e646a7abe18d1e4edae268a995bb29238a0138bcd28933266c747287d663c37d0ef047038c0eaab8839b35e9e8d1ed378ffe56e1b629d81248cd401ca761ecf490731d1d3d63dd9b31dad1931f7cc31f6893de208e0e180e53b0399531383d10c3467d0734f51931a3d8e7308c092065411c132510560b815a4b8)) (_Uc 0x187fbd21c9c53353cc8ef3c411c5e361620a1c1518)) (_Uc 0x6c3edd32b467d0a7451c533727d233454d0533c411c5e360e30a)))))))) (_Uc 0x30f4f447fbd2454db734a6d757639cc228e7a19fae88e362e0e38a19b4d819a4d8)))
  h (by decide +kernel)
end FPHigh78Y2
namespace FPHigh78Y3
open ugQ
private def tbl : Lean.RArray ugQ.Formula := (_B 40 (_B 20 (_B 10 (_B 5 (_B 2 (_P 0 _uf1 _uf4) (_Y 2 _uf6 _uf2 _uf7)) (_B 7 (_P 5 _uf5 _uf265) (_Y 7 _uf266 _uf0 _uf3))) (_B 15 (_B 12 (_P 10 _uf14 (_up (_a _v7 (_m (-16) _v19)))) (_Y 12 _uf390 _uf16 _uf29)) (_B 17 (_P 15 _uf11 (_up (_a (_a _v10 _v11) (_m (-2) _v20)))) (_Y 17 (_up (_a (_a _em4 (_m 2 _v20)) (_n 1))) _uf393 _uf12)))) (_B 30 (_B 25 (_B 22 (_P 20 _uf8 _uf52) (_Y 22 _uf102 _uf53 _uf57)) (_B 27 (_P 25 _uf34 _uf75) (_Y 27 (_up (_a (_a (_a _em1 _em4) (_m 4 _v22)) (_n 3))) _uf32 (_up (_a _v0 _v13))))) (_B 35 (_B 32 (_P 30 _uf164 _uf268) (_Y 32 _uf269 (_up _v15) (_up _v16))) (_B 37 (_P 35 _uf270 _uf382) (_Y 37 _uf271 (_up (_a (_a _v6 _em7) _em45)) (_up (_a (_a _em8 _v13) _em57))))))) (_B 60 (_B 50 (_B 45 (_B 42 (_P 40 (_up (_a _v17 _em80)) (_up (_a _em11 _em90))) (_Y 42 (_up (_a (_a _v15 _v17) (_n 1))) (_up (_a _v15 _em84)) (_up (_a (_a _em5 _em37) (_n 1))))) (_B 47 (_P 45 (_ud (_up _em5) (_ud (_up (_a _em0 _v15)) (_ud (_up (_a _em5 _em37)) (_up (_a (_a _em5 _em11) (_n (-1))))))) _uf394) (_Y 47 _uf395 _uf383 _uf384))) (_B 55 (_B 52 (_P 50 _uf272 (_up (_a (_a (_a _v5 _v10) _v12) (_m (-4) _v22)))) (_Y 52 _uf273 (_up _v21) (_up (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (-162) _v0) (_m 154 _v2)) (_m (-76) _v3)) (_m (-49) _v4)) (_m 24 _v5)) _em13) (_m 75 _v7)) (_m (-29) _v11)) (_m (-47) _v12)) _em48) _em94) (_n (-1)))))) (_B 57 (_P 55 (_ud (_up (_a _em9 (_n 5))) (_up (_a _v18 (_n (-6))))) _uf10) (_Y 57 (_ud (_up (_a _em9 (_n 4))) (_up (_a _v18 (_n (-5))))) (_ud (_up (_a _em18 (_n 4))) (_up (_a _v22 (_n (-5))))) _uf15)))) (_B 70 (_B 65 (_B 62 (_P 60 (_ud (_up (_a _em31 (_n 9))) (_up (_a _v20 (_n (-10))))) _uf351) (_Y 62 _uf154 (_ud (_up (_a _em38 (_n (-8)))) (_up (_a _v24 (_n 7)))) (_ud (_up (_a _em31 (_n 10))) (_up (_a _v20 (_n (-11))))))) (_B 67 (_P 65 _uf256 _uf398) (_Y 67 (_ud (_up (_a _em9 (_n 6))) (_up (_a _v18 (_n (-7))))) _uf399 (_ud (_up (_a _em18 (_n 2))) (_up (_a _v22 (_n (-3)))))))) (_B 75 (_B 72 (_P 70 _uf400 (_ud (_up (_a _em38 (_n (-7)))) (_up (_a _v24 (_n 6))))) (_Y 72 _uf274 (_ud (_up (_a _em38 (_n (-5)))) (_up (_a _v24 (_n 4)))) _uf54)) (_B 77 (_P 75 (_ud (_up (_a _em9 (_n 10))) (_up (_a _v18 (_n (-11))))) _uf392) (_Y 77 _uf350 (_ud (_up (_a _em38 (_n (-11)))) (_up (_a _v24 (_n 10)))) _uf397))))))
theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c tbl) : False :=
 _uP c tbl (_Ud 50 (_Ud 49 (_Ud 55 (_Uc 0xb206c9e6fe8f6f5f1e8bb3ced90385dd1f7a960596364f79faf08d8e18f8244b4b77dcb5344ac1814609267d4e6cb4b77de17b4e0d67fe9ec1805882869d4102891a65040aa42f1400fc2d061ede84da3ee829a737043b4d6869c9ce8219f0692dcc16933c737c8d8c9018b41c34b43d0f80af4f03b00313a0640294e003f4e405242e10af4f03b00313a00fd3900a5380c0) (_Uc 0x5d451227cbbe2d4ec1f78615f3e0e16f499db5f402de63046270c960cf492d8deec81b4e751b5f481d8a327bc61b6463207c2e614d3d2036923b4d64f3d9a8219636daf9fae30d923130614750c1f946401e924769ad9075f1cf3ba8821aa870a99636daf9fae30d92313c64a007a461d25b641d7c73cec9e769cdb5f3e0c9ef186d118c51f069a50d06cfa736f990763fcf3b728d1af8e5d383211cb4f5a7e39b54fc11b1e31ece8239f6e9cda89ec7f9fee4f3ad9f45fa06e7eb9f56903ad3760dc6768bb9a3685938c122aa2d9e881966e81ba19760b9231054728c009b5243d9d0473edd44f63fcff7279d6cfc3cf0efc3ad0373f5cfab481d69b533d2270da10f8c122a84b85ed383b04d133561d39b56bd8ff84bc312864806a141028147038d300b40084da3ee829a736869c9ce92db1fe7fba9667c193df305a4cf1cdf236324062d02952d0f498c8f97426d44f63fd5437e2cfa36d7cfd72c0c61b8463b8461534a460e069e901b7d52cd7e1da736d7cf83378de3344630c7c1a615311036484da736f9f8346bcb03211d17754fcd1b483631c1230a9872281cb2426df2e9e8d7aea6f0abc6fbfd81e9c3b6be30d8231386073510431083a0f8)) (_Ud 55 (_Uc 0x15109250c3411fd0e070b5bbef0b9a06f1cdd16eb199e6ef0abc668c00838a3d03793c0ec00c4e805442e10de4f03b00313a00a5380c0) (_Ud 66 (_Uc 0x4c9f4f9747ddf16a6ba7a35e5819a36da230a925752ac9a3eef974faf0ec0f8e0c7ff46bd3873e0d69f046c0838d28622667cbab2684da3eea27e1ce7d1bf0e7ebc7065819a36da230a9a52203f28c803d248ed35a3ef52bc37e1e1531ffd0432c6cfd7046c68c9400f48c3a0368fba4b752cd7e1da733e0c9ef146d247c1a614341f0010473e5d1f7414df16a6fc19fee8d7b6bec91c9ce8959f061b1e334f480da3eefaa584679de1fed399f061b5c5c1a5947c3da8239f6e7fba1368fba0a6fb0fb46bc6fb8ced17754fe11b5789c2a7149a309f4b537e0d1af986de1335c082063cdd047f4fa17748cd1f7a95e1e1fe79da25658d8a36a8b8ccd28396484dbe986de1c3ed1af578df7f47dd0538ced17754fc11b1e32687c0a42762608a072c909b7cba7a35eba9bc2af1befe8fbcc1787bd691910d181cd4410c) (_Uc 0xba8a244f977c5a9d83ef0c2be7c1a3ee1b143258567a48ed35a3ee92daf8e7fbd4b350432c6e60bc3df98f918d19a7a406d24769ad1f71bdd903a882196367eb82363061474e84307e5190f673edd24747dd9075f1cf3ba8821aa86b67c2a6d35a40e9c39fae1b20325003d230e8fba4b6c83af8e79dd45b3d0373e0c9ef146d247c1a694340c44ccf97564d1f7513c6f7550df8b3e8cfd72d3d69f046c68c03d1ede8fba89ec83af8e79d93cefc59f467eb9f061b5c5c1a6943223003d23ee92db1fe7fb93ced39d9a7c193de28da48f834b28f37f4f990763fcf3b3fde17747dc9e769ccf830dae2e0d30a148239f6ea27b1feefbaa86ba9a426b67af5fd47b5ce84fa1ce9c3ad3eb4d9fae08d9318f673e5df320ec7f9e767fbd45ebfa8ba73e7ef0d8c193c77dd1f78e5d383a8ba9bb669cdb18ec7fa426a67a756121a3270861b23e5d19359fd8ff77dd753484d6cf40ddf8f44accd7020e188535b3d1032cdd0377e3cfab0c071838d300b4a2dd09b58cc2d0c62d02952d0f498c8f97426d1f7513d8ff550df8b3e8cfd72c0cd1b6d11854c29183b10c380f8)))) (_Ud 49 (_Ud 55 (_Uc 0x1b27a59f6e9cda89e5a5b2071cba706a67b2ae8fbc10f51043776d20754fcfd7046c90d425c2f69c18dc6ac3a736b3fc25e189030d3be0913e5d29b2d2e17340dd1333e0d69fb09d67fa4624838c28c0410f37f494dd176c81c2ee91990a750f3b52ccb1b447da6b211cfd7646d50d861028f4b564d09b2d2f0e385ed383533d12b4e6dacb09cb1828919069985ce60f432cb375f1d0373eac301c6301041c442a91902f1400fc3b0b40424b41c350cb85ccb375f1d0373eac30186300b43d00d53c0f800c4e803f4e40294e0) (_Uc 0x3a42c10b743552b3d593426d39b7ce51ad9f45fa06f0259fee37dad3760dc6768bbc51f1b50c9c61862661540e3d9d0473edcf6f4e6d44f641c9e75b3e8bf3ced12b5a6ec1b8ced177481d3873f5e51b40e56304ca193c1227cba536b67a06f45fcc369099f06935ad3f613a99eb3fb5973171884e8146004da924c1b8cf97564da6b4a6c6f7550df8b3e8cfd73e0d69f85be617984d67fbc6c6368d8391280208fe8f6f4a6d44f641c9e77e2cfa33ced12b3e0cfd785be617984d67f9c6c6315958352286446067a3fdd29b7d52cd7e1da733e0d11f85be617984d67fb8b8c6a64e0d3ca0c75140e591f2e381be5d3d1af5d4de1578df7f85be617984d67f646278c86210981ece823966ea27b20e429aa86b67e1e7877e1d679d9feea67b5973f7ad3e903a70e7eb9a36b60ac60a141c6981d4ab269cdbe641dca3a90bda706b67d826ad79e76895a35e5a7a70e4238236a06c62915d49ede9cdbe641dca3a90bda706b67d826ad79e768d7a70e8059f069d5aa5628da9c8c630c7c1a99c32240350cc1e865ad9e881966e81b9f56180e31808205028e0c44ccf97564d29b513c6f7214c847550df8b3e8cfd72d3d69f046c78c01047f47b7a536a27b20e42993cefc59f4679da2567c1908e7eb9a36d63e0d40a1911800d403d431082d01092d01a12d0f43a0f8)) (_Uc 0x3a42c10b7435519e8ff74a6df54b35f8769ce39b432d00b3e0d11f54ac51b431f069e5063a8a789f4f971c0d753784f83509e39b432c118143789f4f971c0d753784f83509ec2759fd9189431808626033d1feefaa59afc3b4e67c19bc6f19a232863e0d2ca98881b2426d39b7cfc1a35e581908e8bbaa7e68db58f8c3048c2a61c8a793e929b513c6f7214c847550d12bea5fa932d3cfd7046c68c01ea1086006be4fa4a6d44f1bdc853211d54344ae4c32d3cfd7046c60c01ea10861805a02125a03425a1e8741f00a484930b9d16eb19966ebe3a06efc79f56181031e806a9e07600627401fa72014a7000b206c9e967db9ede9cda89e5a5b2071cba706a67b2ae8fbc10f51043481d53f3f5c364861a54f40354f03e00313a06403f4e40294e0300dc)))
  h (by decide +kernel)
end FPHigh78Y3

theorem payHighY78 {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn H y:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4≤j) (mid:Middle69 i v k r e w g a)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:0<g → e=0 → a=0 → r<2*g → k<r → (r-k)%2=1 → 2≤m)
 (par:(m-w)%2=0)
 (pay:u55 i r e w g a z u D H xx0 yn)
 (tw: -((e+u)%4)≤y) (nw:u=0 → 4*((e+n)/4)≤e+y)  (sp:2*w≤r+2*i ∨ w+e≤r+g+i):
 0 ≤ (162)*i+(-154)*v+(76)*k+(49)*r+(-24)*e+(-2)*w+(-75)*g+(29)*D+(47)*y+(2)*m+(a-a%2) := by
 unfold u55 at pay
 obtain ⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay
 dsimp only at qrel
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ma⟩:=mid
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) zd
 norm_num at cs ord
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have f40 : (0 ≤ (-1)*v ∨ (0 ≤ (2)*k + (-1)*r + (2)*w + (-2) ∨ 0 ≤ k + (2)*w + (-1))) := by clear * - mt iv ii;omega
  have f65 : (0 ≤ (-1)*r + (-1)*e + (-1)*w + (2)*g + a + z + (-1)*u + (-1)*D + (4)*xx0 + (-1)*yn ∨ 0 ≤ (-1)*r + (-1)*e + (-1)*w + g + a + z + (4)*xx0 + (-1)*yn + (-1)*H) := by clear * - qrel;omega
  have f78 : 0 ≤ z + (-1)*u + (u-z) := by clear * - ii;omega
  have f79 : 0 ≤ (-1)*z + u + (-1)*(u-z) := by clear * - ii;omega
  have f82 : 0 ≤ (-1)*z + u + D + (-2)*((u-z)/2) := by clear * - lo zd;omega
  have f84 : 0 ≤ (-1)*e + z + (-1)*u + (4)*((e+u-z)/4) + (3) := by clear * - ii;omega
  have f85 : 0 ≤ e + (-1)*z + u + y + (-4)*((e+u-z)/4) := by clear * - tw zd;omega
  have f86 : 0 ≤ (-1)*z + H + (-2)*((H-z)/2) := by clear * - qh zd;omega
  have f87 : 0 ≤ z + (-1)*H + (2)*((H-z)/2) := by clear * - qh zd;omega
  have f88 : 0 ≤ (-162)*i + (154)*v + (-76)*k + (-49)*r + (24)*e + (2)*w + (75)*g + (-29)*D + (-47)*y + (-2)*m + (-2)*(a/2) + (-1) := by clear * - bad;omega
  exact FPHigh78Y0.cert (_B 16 (_W 0 i b v k r e w g a z u D y m t xx0) (_B 24 (_H 16 yn H ((r-e)/2) (a/2) (xx0/2) ((m-w)/2) ((r-k)/2) (u-z)) (_Y 24 ((u-z)/2) ((e+u-z)/4) ((H-z)/2)))) ⟨⟨⟨⟨⟨⟨ii,bn⟩,⟨vn,(_w29 iv)⟩⟩,⟨⟨en,(_w2 eu)⟩,⟨(_w16 er),⟨(_w17 er),rn⟩⟩⟩⟩,⟨⟨⟨(_w8 ki),(_w15 so)⟩,⟨an,⟨(_w78 ord),(_w114 ord)⟩⟩⟩,⟨⟨(_w30 lo),(_w47 an)⟩,⟨(_w46 sh),⟨(_w57 sp),(_w53 g0)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w13 g0),(_w54 wi)⟩,⟨(_w55 z3 vn ii iv),(_w82 z3 vn ii iv)⟩⟩,⟨⟨(_w199 zl),(_w56 mz)⟩,⟨f40,⟨(_w8 ml),(_w8 tl)⟩⟩⟩⟩,⟨⟨⟨(_w117 rt),(_w118 rt)⟩,⟨xx,⟨yn₀,(_w2 yn₁)⟩⟩⟩,⟨⟨(_w156 factor),(_w119 factor)⟩,⟨(_w157 par),⟨(_w158 par),(_w45 xx0)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(_w35 xx0),(_w120 k r)⟩,⟨(_w62 k r),f65⟩⟩,⟨⟨(_w159 qrel),(_w121 qrel)⟩,⟨(_w122 tw),⟨(_w79 an),f78⟩⟩⟩⟩,⟨⟨⟨f79,(_w120 z u)⟩,⟨(_w62 z u),⟨f82,f84⟩⟩⟩,⟨⟨f85,f86⟩,⟨f87,⟨f88,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f35 : 0 ≤ r + (-1)*g := by clear * - far;omega
  have f36 : (0 ≤ r + w + (-2)*g ∨ 0 ≤ i + r + (-2)*g) := by clear * - far;omega
  have f78 : 0 ≤ (-162)*i + (154)*v + (-76)*k + (-49)*r + (24)*e + (2)*w + (75)*g + (-29)*D + (-47)*y + (-2)*m + (-2)*(a/2) + (-1) := by clear * - bad;omega
  exact FPHigh78Y1.cert (_B 16 (_W 0 i b v k r e w g a z u D y m t xx0) (_B 20 (_Q 16 yn H ((r-e)/2) (g/16)) (_P 20 (a/2) ((e+u)/4)))) ⟨⟨⟨⟨⟨ii,bn⟩,⟨(_w29 iv),en⟩⟩,⟨⟨(_w2 eu),(_w16 er)⟩,⟨(_w17 er),(_w15 so)⟩⟩⟩,⟨⟨⟨an,(_w160 gd)⟩,⟨(_w161 gd),(_w78 ord)⟩⟩,⟨⟨(_w30 lo),(_w13 zz)⟩,⟨(_w162 ve iv ii en),⟨f35,f36⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w163 e u),(_w164 ge gd)⟩,⟨(_w8 ml),(_w8 tl)⟩⟩,⟨⟨(_w117 rt),(_w118 rt)⟩,⟨xx,⟨(_w2 yn₁),(_w119 factor)⟩⟩⟩⟩,⟨⟨⟨(_w165 qlo),(_w121 qrel)⟩,⟨(_w201 tw),(_w122 tw)⟩⟩,⟨⟨(_w79 an),f78⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f26 : 0 ≤ a + (-2)*(a/2) := by clear * - an;omega
  have f35 : 0 ≤ (-1)*k + r + (-1)*w := by clear * - near;omega
  have f36 : 0 ≤ k + (-1)*r + w := by clear * - near;omega
  have f37 : 0 ≤ i + r + (-1)*g + D := by clear * - near;omega
  have f38 : 0 ≤ u := by clear * - near;omega
  have f39 : 0 ≤ (-1)*u := by clear * - near;omega
  have f40 : 0 ≤ n + (-1) := by clear * - near;omega
  have f41 : (0 ≤ r + w + (-2)*g + (-1)*a + n ∨ 0 ≤ i + r + (-2)*g + (2)*n) := by clear * - near;omega
  have f42 : (0 ≤ (-1)*v ∨ 0 ≤ r + (-2)) := by clear * - near ii iv;omega
  have f66 : (0 ≤ (-1)*g ∨ (0 ≤ e + (-1) ∨ (0 ≤ a + (-1) ∨ (0 ≤ r + (-2)*g ∨ (0 ≤ k + (-1)*r ∨ (0 ≤ k + (-1)*r + (2)*((r-k)/2) ∨ 0 ≤ m + (-2))))))) := by clear * - special an en;omega
  have f74 : (0 ≤ (-1)*u + (-1) ∨ (0 ≤ u + (-1) ∨ 0 ≤ e + y + (-4)*((e+n)/4))) := by clear * - nw;omega
  have f80 : 0 ≤ (-162)*i + (154)*v + (-76)*k + (-49)*r + (24)*e + (2)*w + (75)*g + (-29)*D + (-47)*y + (-2)*m + (-2)*(a/2) + (-1) := by clear * - bad;omega
  exact FPHigh78Y2.cert (_B 16 (_W 0 i b v k r e w g a z u n D y m t) (_B 24 (_H 16 xx0 yn H ((r-e)/2) (g/16) (a/2) ((e+n)/4) (xx0/2)) (_Y 24 ((m-w)/2) (H/2) ((r-k)/2)))) ⟨⟨⟨⟨⟨⟨ii,⟨bn,vn⟩⟩,⟨(_w29 iv),⟨en,(_w2 eu)⟩⟩⟩,⟨⟨(_w16 er),⟨(_w17 er),rn⟩⟩,⟨⟨(_w15 so),an⟩,⟨zn,(_w160 gd)⟩⟩⟩⟩,⟨⟨⟨(_w161 gd),⟨(_w78 ord),(_w114 ord)⟩⟩,⟨(_w30 lo),⟨f26,(_w47 an)⟩⟩⟩,⟨⟨(_w13 zz),⟨(_w162 ve iv ii en),f35⟩⟩,⟨⟨f36,f37⟩,⟨f38,f39⟩⟩⟩⟩⟩,⟨⟨⟨⟨f40,⟨f41,f42⟩⟩,⟨(_w164 ge gd),⟨(_w8 ml),(_w8 tl)⟩⟩⟩,⟨⟨(_w117 rt),⟨(_w118 rt),xx⟩⟩,⟨⟨yn₀,(_w2 yn₁)⟩,⟨(_w156 factor),(_w119 factor)⟩⟩⟩⟩,⟨⟨⟨(_w157 par),⟨(_w158 par),(_w202 qh)⟩⟩,⟨⟨(_w203 qh),(_w165 qlo)⟩,⟨(_w45 xx0),(_w35 xx0)⟩⟩⟩,⟨⟨(_w204 qodd),⟨(_w120 k r),(_w62 k r)⟩⟩,⟨⟨f66,(_w159 qrel)⟩,⟨(_w121 qrel),(_w122 tw)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(_w163 e n),⟨f74,(_w79 an)⟩⟩,⟨f80,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,⟨_Tu,_Tu⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩⟩
 ·have gpos:0<g:=by omega
  have f35 : 0 ≤ r + w + (-2)*g + (-1)*a := by clear * - high;omega
  have f36 : 0 ≤ (-1)*r + (-1)*w + (2)*g + a := by clear * - high;omega
  have f37 : 0 ≤ i + (-4)*v + (2)*r + (-1)*w := by clear * - high;omega
  have f38 : 0 ≤ (5)*i + (4)*r + (-2)*e + (-5)*w + (4)*g + (2) := by clear * - high;omega
  have f39 : (0 ≤ (-1)*v ∨ 0 ≤ a + (-1)) := by clear * - high ii iv;omega
  have f40 : (0 ≤ (-1)*v ∨ 0 ≤ (-1)*a + (1)) := by clear * - high ii iv;omega
  have f65 : (0 ≤ (-1)*r + (-1)*e + (-1)*w + (2)*g + a + z + (-1)*u + (-1)*D + (4)*xx0 + (-1)*yn ∨ 0 ≤ (-1)*r + (-1)*e + (-1)*w + g + a + z + (4)*xx0 + (-1)*yn + (-1)*H) := by clear * - qrel;omega
  have f78 : 0 ≤ (-162)*i + (154)*v + (-76)*k + (-49)*r + (24)*e + (2)*w + (75)*g + (-29)*D + (-47)*y + (-2)*m + (-2)*(a/2) + (-1) := by clear * - bad;omega
  exact FPHigh78Y3.cert (_B 16 (_W 0 i b v k r e w g a z u D y m t xx0) (_B 24 (_H 16 yn H ((r-e)/2) (g/16) (u/2) (a/2) ((e+u)/4) (xx0/2)) (_Y 24 ((m-w)/2) (H/2) ((r-k)/2)))) ⟨⟨⟨⟨⟨⟨ii,bn⟩,⟨vn,⟨(_w29 iv),en⟩⟩⟩,⟨⟨(_w2 eu),(_w16 er)⟩,⟨(_w17 er),⟨(_w15 so),an⟩⟩⟩⟩,⟨⟨⟨zn,(_w160 gd)⟩,⟨(_w161 gd),⟨(_w78 ord),(_w114 ord)⟩⟩⟩,⟨⟨(_w30 lo),(_w52 lo)⟩,⟨(_w35 u),⟨(_w47 an),(_w13 zz)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(_w162 ve iv ii en),f35⟩,⟨f36,⟨f37,f38⟩⟩⟩,⟨⟨f39,f40⟩,⟨(_w163 e u),⟨(_w164 ge gd),(_w8 ml)⟩⟩⟩⟩,⟨⟨⟨(_w8 tl),(_w117 rt)⟩,⟨(_w118 rt),⟨xx,yn₀⟩⟩⟩,⟨⟨(_w2 yn₁),(_w156 factor)⟩,⟨(_w119 factor),⟨(_w157 par),(_w158 par)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(_w202 qh),(_w203 qh)⟩,⟨(_w165 qlo),⟨(_w45 xx0),(_w35 xx0)⟩⟩⟩,⟨⟨(_w204 qodd),(_w120 k r)⟩,⟨(_w62 k r),⟨f65,(_w159 qrel)⟩⟩⟩⟩,⟨⟨⟨(_w121 qrel),(_w201 tw)⟩,⟨(_w122 tw),⟨(_w79 an),f78⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩,⟨⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩,⟨⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩,⟨⟨_Tu,_Tu⟩,⟨_Tu,⟨_Tu,_Tu⟩⟩⟩⟩⟩⟩⟩

end
set_option maxHeartbeats 9200000 in
theorem high_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (j4:4≤j) (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)) :
  Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∨ uoJ A B r:=by
 let y:=(alphaY (C A.eta) B.num B.den).map jK
 let a:=(jK A.eta)^2
 let P:=mpol y f
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let χ:=rationalDerivative (ux6 A B)
 let J₃:=J^(2^(j-3))
 let e₃:=e^(2^(j-3))
 have gp:A.secondG B=J₃^(2^3):=by
  rw[gPow];unfold J₃;rw[←pow_mul,←pow_add,show j-3+3=j by omega]
 have dp:B.den=e₃^(2^3):=by
  rw[dPow];unfold e₃;rw[←pow_mul,←pow_add,show j-3+3=j by omega]
 let S₀:=basicSites A B ∪ terminalSupport (rationalDerivative f/f) ∪ terminalSupport Λ ∪ terminalSupport l ∪ terminalSupport χ ∪ P.roots.toFinset
 have ac:=account data input j J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have fn:=Z5.nz df
 have dn:=log_sum f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have nddeg:=ucP.udu
 have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
 have nz:=plane_ne input.bn
 have nn':=plane_ne nn
 have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
  rw[ucW l S₀ lc]
  unfold l
  rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
     spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  rfl
 have hp:=at_frame data input j 0 (by omega) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have yn:y≠0 :=
  (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr (uic (c:=C A.eta) B.coprime).ne_zero
 have ty:twist a y=0:=by
  have hh:y=alphaY (C (jK A.eta)) (B.num.map jK) (B.den.map jK):=by
   simp only[y,alphaY,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  rw[hh];exact tw_Y _ _ _
 have ey (x:L):ord x (ext (A.terminalY B))=(y.rootMultiplicity x:ℤ) :=
  ucj _ _
 by_cases dlog:rationalDerivative v₀=0
 case neg =>
  left;apply Bill.hPayNon73
  have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
  change (∑ x∈S₀,ord x Λ)≤0 at hΛ
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    0≤10009*(i)-1408*(uem D x)-8131*(v)+3162*(k)+2835*(t)-1142*(y)-1083*(w)-3021*(g)+3158*(d)+737*(ord x Λ+ord x l):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAV2 data input x atx pr
   dsimp only
   rw[ai,av]
   have fee:=uAsG data input x e₃ dp hf pr dlog N.middle le_rfl
   have mm:=uA8z data input x
   rw[ai] at mm
   have vm:kind.threeCredit=1 → N.leading=1 ∧ 2≤N.middle:=by
    intro he
    have hk:kind=.three:=by clear * - he;cases kind <;> simp [TerminalSiteKind.threeCredit] at he ⊢
    exact ⟨pr.three_leading hk,pr.three_middle hk⟩
   have res:=R75x131 ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp fee.1 fee.2 mm vm
   simpa only [sub_eq_add_neg,neg_mul] using res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have hh:=Int.cast_le (R:=ℚ).mpr hΛ
  simp only[Int.cast_zero] at hh
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hh]
 by_cases bc:χ=0
 ·left;apply Bill.hPayNo73
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    0≤800*(i)-1452*(v)+400*(k)+800*(t)-400*(y)-775*(g)+400*(d):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAV2 data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
    rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
    omega
   have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).1 bc
   have res:=uBRq ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,pp,dd]
 by_cases zero:twist a P=0
 ·have tw (x:L):(ord x (ext (A.terminalY B))+ord x f)%4≤1:=by
   rw[ey];exact (tw_local yn fn x a).1 zero
  obtain jh|jh|jh : j=4∨j=5∨6≤j:=by omega
  ·subst j
   let G:=ext (planeMap (A.secondG B))
   let h:ℤ:=16
   have charges (x:L):
      0≤uf0 4 J x∧ord x G-h≤uf0 4 J x∧
      (ord x G≤0∨h≤ord x G)∧(ord x G≤h∨2*h≤ord x G):=by
    have t:=uk9 4 J Jn x
    dsimp only at t
    rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
    exact t.2.2.2
   have aux (x:L) :
     (ord x G≤2*h ∨ 3*h≤ord x G) ∧ (ord x G≤3*h ∨ 4*h≤ord x G) ∧
     (ord x G≤h ∨ 3*h≤ord x G ∨ ord x G≤uf0 4 J x) := by
    have t:=uk9 4 J Jn x
    dsimp only at t
    rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
    exact uAaZ (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
   have hdv16:16∣h:=by decide
   have hb:16≤h:=by decide
   have pt (x:L):=uBSt (hp x) (by decide) (uqy data input x (hp x)) (tw x)
     (height:=h) (by omega) hdv16 (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (by rfl)
   left;apply ac.uAQJ dn
   have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
  ·subst j
   exact uCDD data input J e Jn en gPow dPow df₂ f df hf dlog bc tw
  left;exact uD2G data input j J e Jn en gPow dPow df₂ jh f df hf tw
 ·left;apply Bill.hPayYes73
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    let ax:=ord x (ext (planeMap (D.gj 2)))
    0≤(162)*i+(-154)*v+(76)*k+(49)*t+(-24)*y+(-2)*w+(-75)*g+(29)*d+(47)*(twcost a P x)+(2)*(ord x l)+(ax-ax%2):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   have sp9:=uBOC data input x
   rw[ai,av] at ft md
   rw[ai] at sp9
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAV2 data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
    rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
    omega
   have fee:=(uAFB data x J₃ e₃ gp dp df hf pr dlog).2 bc
   have res:=payHighY78 ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee
      (show -((ord x (ext (A.terminalY B))+ord x f)%4)≤twcost a P x by rw[ey];exact ((tw_local yn fn x a).2 zero).2)
      (by rw[ey];intro hu;exact tw_near yn fn (add_one df) x a hu ty zero) sp9
   rw[me]
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero,Int.cast_neg] at pp dd
  have yg:(∑x∈S₀,twcost a P x)≤0:=tw_sum a P S₀ (by dsimp only[S₀];intro x hx;simp[hx])
  have hh:=Int.cast_le (R:=ℚ).mpr yg
  simp only[Int.cast_zero] at hh
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,pp,dd,ql,hh]
end
section
section
variable {F:Type*} [Field F] [CharP F 2]
private theorem hasseDegreeAux (M J Ep source:F[X]) (j i:ℕ)
  (hlin:∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2 ^ r)
  (hloc:J ^ (2 ^ (j+2))=M*Ep ^ (2 ^ (j+2))+source)
  (lead:(2 ^ (j+2))*Ep.natDegree≤source.natDegree) :
  4*(2 ^ j*(hasseD i J Ep).natDegree)≤4*(2 ^ j*Ep.natDegree)+source.natDegree:=by
 let ℓ:=2 ^ (j+2)
 have hℓ:ℓ=4*2 ^ j:=by unfold ℓ; rw[pow_add]; ring
 have hid:=uAAy M J Ep source (j+2) i hloc
 change (hasseD i J Ep) ^ ℓ=_ at hid
 have hdeg_lhs:((hasseD i J Ep) ^ ℓ).natDegree=ℓ*(hasseD i J Ep).natDegree :=
  natDegree_pow _ _
 have hdeg1:(Ep ^ ℓ*hasseDeriv (i*ℓ) source).natDegree≤ℓ*Ep.natDegree+source.natDegree:=by
  calc
   (Ep ^ ℓ*hasseDeriv (i*ℓ) source).natDegree
    ≤ (Ep ^ ℓ).natDegree+(hasseDeriv (i*ℓ) source).natDegree:=natDegree_mul_le
   _≤ℓ*Ep.natDegree+source.natDegree:=by
     rw[natDegree_pow]; exact Nat.add_le_add_left (ufC.natDegree_hasseDeriv_le _ _) _
 have hdeg2:((hasseDeriv i Ep) ^ ℓ*source).natDegree≤ℓ*Ep.natDegree+source.natDegree:=by
  calc
   ((hasseDeriv i Ep) ^ ℓ*source).natDegree
    ≤ ((hasseDeriv i Ep) ^ ℓ).natDegree+source.natDegree:=natDegree_mul_le
   _=ℓ*(hasseDeriv i Ep).natDegree+source.natDegree:=by rw[natDegree_pow]
   _≤ℓ*Ep.natDegree+source.natDegree :=
     Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (ufC.natDegree_hasseDeriv_le i Ep)) _
 have hdeg_sum :
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree ≤
    ℓ*Ep.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=u2G M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) Ep) ^ ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) Ep).natDegree:=by
     rw[natDegree_pow]; exact Nat.add_le_add_right hM0 _
   _≤ℓ*Ep.natDegree:=by
     rw[zero_add]; exact Nat.mul_le_mul_left ℓ (ufC.natDegree_hasseDeriv_le _ Ep)
 have hdeg3 :
   (Ep ^ ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree ≤
    2*(ℓ*Ep.natDegree):=by
  calc
   _≤(Ep ^ ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) Ep) ^ ℓ).natDegree :=
     natDegree_mul_le
   _≤ℓ*Ep.natDegree+ℓ*Ep.natDegree:=by
     rw[natDegree_pow]; exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*Ep.natDegree):=by ring
 have htot:((hasseD i J Ep) ^ ℓ).natDegree≤ℓ*Ep.natDegree+source.natDegree:=by
  change ℓ*Ep.natDegree≤source.natDegree at lead
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (Ep ^ ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i Ep) ^ ℓ*source)).trans (max_le hdeg1 hdeg2)
  exact max_le ha (hdeg3.trans (by omega))
 rw[hdeg_lhs,hℓ] at htot
 have hl1:4*(2 ^ j*(hasseD i J Ep).natDegree)=4*2 ^ j*(hasseD i J Ep).natDegree:=by ring
 have hl2:4*(2 ^ j*Ep.natDegree)=4*2 ^ j*Ep.natDegree:=by ring
 omega
private theorem hasseDegreeBound (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (i:ℕ) :
  4*(2 ^ j*(hasseD i J e).natDegree) ≤
   4*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have hpowEq:(2:ℕ) ^ (j+2)=2 ^ j*4:=by rw[pow_add]; rfl
 have hloc:J ^ (2 ^ (j+2))=Ndom*e ^ (2 ^ (j+2))+source:=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← hpowEq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin:∀ n:ℕ,Ndom.coeff n≠0 → ∃ r:ℕ,n=2 ^ r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have hden:B.den.natDegree=2 ^ j*e.natDegree:=by rw[ed,natDegree_pow]
 have Ybound:=uAZZ (C A.eta) B.num B.den (natDegree_C _) B.den_ne
 have lead:4*B.den.natDegree≤Y₁.natDegree:=
  (Nat.mul_le_mul_left 4 (le_max_right _ _)).trans Ybound
 rw[hden,← sd] at lead ⊢
 apply hasseDegreeAux Ndom J e source j i hlin hloc
 rw[hpowEq, mul_comm (2 ^ j) 4, mul_assoc]
 exact lead
private theorem thirdHasseBound (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0)
  (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (root:EL) (rn:root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (sites:Finset L)
  (hR_sub:terminalSupport (hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) ⊆ sites)
  (hroot_sub:terminalSupport root ⊆ sites) :
  4*((2 ^ j:ℕ):ℤ) *
   (∑ x∈sites,(ord x (hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom) -
    |ord x root|)) ≤
   4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJn:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have hrel:=utr root rn
 obtain ⟨hPn,hQn,hcop,hord,_,_,_⟩:=hrel
 have hP_sub:P.roots.toFinset ⊆ sites:=Finset.subset_union_left.trans hroot_sub
 have hQ_sub:Q.roots.toFinset ⊆ sites:=Finset.subset_union_right.trans hroot_sub
 have hsum:=uCNW JL eL P Q hJn hPn hQn hcop hRn sites hR_sub hP_sub hQ_sub
 have hcongr:(∑ x∈sites,(ord x (hasseR JL eL P Q) - |ord x root|)) =
   ∑ x∈sites,(ord x (hasseR JL eL P Q) - |(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)|):=by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw[hord x]
 rw[hcongr]
 have hcap1:=hasseDegreeBound A B j J e gd ed 1
 have hcap2:=hasseDegreeBound A B j J e gd ed 2
 have hd1:(hasseD 1 JL eL).natDegree=(hasseD 1 J e).natDegree:=by
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
 have hd2:(hasseD 2 JL eL).natDegree=(hasseD 2 J e).natDegree:=by
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
 rw[hd1,hd2] at hsum
 have h4H:(0:ℤ)≤4*((2 ^ j:ℕ):ℤ):=by positivity
 have hmul:=mul_le_mul_of_nonneg_left hsum h4H
 have hmax:4*((2 ^ j:ℕ):ℤ) *
   max ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ) ≤
   4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rcases le_total ((hasseD 1 J e).natDegree:ℤ) ((hasseD 2 J e).natDegree:ℤ) with h | h
  ·rw[max_eq_right h,mul_assoc]; exact_mod_cast hcap2
  ·rw[max_eq_left h,mul_assoc]; exact_mod_cast hcap1
 exact hmul.trans hmax

end

set_option maxHeartbeats 4500000 in
theorem third_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^1)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let m:=hasseR (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let S:=((((basicSites A B ∪ (mpol ((alphaY (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset) ∪ terminalSupport (ext (planeMap B.den))) ∪ ((alphaY (C A.eta) B.num B.den).map (algebraMap K L)).roots.toFinset) ∪ terminalSupport (rationalDerivative f/f)) ∪
  (terminalSupport m ∪ terminalSupport f)
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S
  (by intro x hx;dsimp only[S];simp[hx])
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤2 by decide)
  (log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left))
 have hp:=at_frame data input 3 1 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have gm (x:L):ord x (ext (planeMap (A.secondG B)))=8*((J.map jK).rootMultiplicity x:ℤ):=by
  rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),ucj];rfl
 have em (x:L):ord x (ext (planeMap B.den))=8*((e.map jK).rootMultiplicity x:ℤ):=by
  rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),ucj];rfl
 have aux (x:L):=hpass x (J.map jK) (e.map jK)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df _ _ (gm x) (em x)
 have dz:=denSum74 A B r S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
 by_cases mz:m=0
 ·have rise (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=8) (eh:ord x (ext (planeMap B.den))=0)
      (div:ord x f%4=0):2≤ord x (rationalDerivative f/f):=by
   obtain ⟨pn,qn,cop,ofr,lr,_⟩:=utr f fn
   obtain ⟨wn,wo⟩:=lr df
   have gj:(J.map jK).rootMultiplicity x=1:=by have :=gm x;clear * - this gh;omega
   have ge:(e.map jK).rootMultiplicity x=0:=by have :=em x;clear * - this eh;omega
   rw[wo,ofr]
   rw[ofr] at div
   exact ufC.uCEE x
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
    pn qn cop wn mz gj ge (Int.dvd_iff_emod_eq_zero.mpr div)
  rcases uBT4 input J e Jn en gPow dPow df₂ S with ⟨high,extra9⟩|fee
  ·have nn (x:L):0≤u4H D x:=by unfold u4H;split <;> decide
   have evD (x:L) (zero:ord x f=0):ord x (rationalDerivative f / f)%2=0:=by
    have nn:rationalOdd f≠0:=by
     intro z
     apply df
     rw[rationalDerivative,z,zero_pow (by decide)]
    rw[ord_div x df fn,zero,sub_zero,rationalDerivative,ord_pow x nn]
    norm_num
    <;>omega
   have vm (x:L):udQ D x=1 → ord x (ext (planeMap (D.gj 2)))=1:=by
    obtain ⟨kind,atx⟩:=ujT D input.cap x
    obtain ⟨m0,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
    rw[atx.site_values.2.2]
    intro he
    exact pr.three_leading (by clear * - he;cases kind <;> simp [TerminalSiteKind.threeCredit] at he ⊢)
   let wt (x:L):ℤ:=8*(((J*e).derivative.map jK).rootMultiplicity x:ℤ)
   have cap9:((∑ x∈S,wt x:ℤ):ℚ)≤(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2+
      yDegree (terminalCoordinates A B r)/4:=by
    rw[←umx (A:=A) (B:=B) (r:=r),←uqq (A:=A) (B:=B) (r:=r)]
    have hd:=hasseDegreeBound A B 3 J e gPow dPow 1
    have h1:hasseD 1 J e=(J*e).derivative:=by
     simp only[hasseD,derivative_mul,hasseDeriv_one];ring
    rw[h1] at hd
    have hs:=uj9 ((J*e).derivative.map jK) S
    rw[natDegree_map] at hs
    have hs1:4*(∑ x∈S,wt x:ℤ)≤
      4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
     unfold wt
     rw[←Finset.mul_sum,←Nat.cast_sum]
     norm_num only [show (2:ℕ)^3=8 by decide] at hd
     clear * - hd hs
     omega
    have hq:=Int.cast_le (R:=ℚ).mpr hs1
    push_cast at hq ⊢
    linarith only[hq]
   have sep9 (x:L):ord x (ext (planeMap (A.secondG B)))≤8 ∨ 248≤ord x (ext (planeMap (A.secondG B))):=by
    rw[gm x]
    have :=(extra9 x).1
    clear * - this
    omega
   have hu9 (x:L):let g:=ord x (ext (planeMap (A.secondG B)));g-g%16≤wt x:=by
    dsimp only[wt]
    rw[gm x,←derivative_map,Polynomial.map_mul]
    have dn9:(J.map jK*e.map jK).derivative≠0:=by
     rw[←Polynomial.map_mul,derivative_map];exact Polynomial.map_ne_zero df₂
    have nn9:=mul_ne_zero (Polynomial.map_ne_zero (f:=jK) Jn) (Polynomial.map_ne_zero (f:=jK) en)
    have hu:=(uAc0 x _ nn9 dn9).1
    rw[rootMultiplicity_mul nn9] at hu
    push_cast at hu
    clear * - hu
    omega
   have hx9 (x:L) (g0:ord x (ext (planeMap (A.secondG B)))=0)
       (e1:ord x (ext (A.terminalY B))=1):16≤wt x:=by
    rw[gm x] at g0
    have ey:ord x (ext (A.terminalY B))=
     (((alphaY (C A.eta) B.num B.den).map jK).rootMultiplicity x:ℤ):=ucj _ _
    rw[ey] at e1
    have hu:=(extra9 x).2 (by omega) (by omega)
    unfold wt
    clear * - hu
    omega
   have hp9:=flex_frame false data input 3 1 (by decide) (by decide) (by decide) J e Jn en gPow dPow f df hf
   have pt (x:L):=payJet9 (hp x) (uqy data input x (hp x)) (uBOC data input x) (uBBw data input x)
    (uBN3 (hp x) (u26 data input x)) (vm x) (uAXn data input x (hp9 x)).node (evD x) (rise x)
    (nn x) (uACD data input x) (sep9 x) (hu9 x) (hx9 x) ((aux x).2 mz)
   have kap:=ac.ik
   have rr:terminalCoordinates A B r 10+6≤2*terminalCoordinates A B r 1 ∨ 2*terminalCoordinates A B r 1≤terminalCoordinates A B r 10+4:=by
    rw[←kap]
    change _≤2*(((D.W_F:ℤ)-5242874:ℤ):ℚ) ∨ 2*(((D.W_F:ℤ)-5242874:ℤ):ℚ)≤_
    exact_mod_cast (show 2*(∑x∈S,ord x (ext A.terminalK))+6≤2*((D.W_F:ℤ)-5242874) ∨ 2*((D.W_F:ℤ)-5242874)≤2*(∑x∈S,ord x (ext A.terminalK))+4 by omega)
   apply ac.uAQF dn ⟨high,rr⟩ (uAsh (A:=A) (B:=B) (r:=r) S) cap9
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
  ·have pt (x:L):=payF9G (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).2 mz)
   have flat (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=8) (eh:ord x (ext (planeMap B.den))=0)
     (zero:ord x f=0):2≤ord x (rationalDerivative f/f) ∧ (4≤ord x (f+1) → 6≤ord x (rationalDerivative f/f)):=by
    refine ⟨rise x gh eh (by rw[zero];decide),?_⟩
    intro nn
    have a0:=((aux x).2 mz zero (by omega) eh gh).2 nn
    clear * - a0;omega
   have jy:=(uDCN input J e Jn en gPow dPow S).1
   have alt:((0≤12*((terminalCoordinates A B r) 10/2)+4*uDegree (terminalCoordinates A B r)-16*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6*qDegree (terminalCoordinates A B r)+41*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-20*(terminalCoordinates A B r) 5-19*(terminalCoordinates A B r) 6+4*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+19*yDegree (terminalCoordinates A B r) ∧ 0≤12*((terminalCoordinates A B r) 10/2)+4*uDegree (terminalCoordinates A B r)-16*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6*qDegree (terminalCoordinates A B r)+41*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-20*(terminalCoordinates A B r) 5-19*(terminalCoordinates A B r) 6+4*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+19*((2097152+33*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/96))):=by
    apply ac.pz3 dn dz jy fee
    have pt (x:L):=xz374 (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   apply ac.uAQG alt dn fee (uDCN input J e Jn en gPow dPow S).2
   ·have pt78 (x:L):=flatG78 (hp x) ((aux x).2 mz)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt78 x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
    exact pay
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   simpa only [sub_eq_add_neg,neg_mul] using! pay
 have cp:=thirdHasseBound A B 3 J e Jn gPow dPow f fn mz S
  (Finset.subset_union_left.trans Finset.subset_union_right)
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have ym:(32:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ) ≤
    2*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
  have h:=Int.cast_le (R:=ℚ).mpr cp
  rw[Finset.sum_sub_distrib] at h
  push_cast at h ⊢
  rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at h
  unfold m
  linarith only[h]
 have extra (x:L) (gz:ord x (ext (planeMap (A.secondG B)))=0) (hu:ord x f%4=3) :
     -1≤ord x m-|ord x f|:=by
  obtain ⟨pn,qn,cop,ofr,_⟩:=utr f fn
  have gj:(J.map jK).rootMultiplicity x=0:=by have :=gm x;clear * - this gz;omega
  rw[ofr] at hu ⊢
  exact ufC.uCNX x
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz gj hu
 rcases uCAS75 input J e Jn en gPow dPow S with ⟨high,h75⟩|fee
 ·have pt (x:L):=uCHJ (uBOC data input x) (uqy data input x (hp x)) (hp x) ((aux x).1 mz) (extra x)
  have mid9 (x:L):=uCHK (uBOC data input x) (uqy data input x (hp x)) (hp x) ((aux x).1 mz) (extra x)
  apply ac.u3hi63 dn ym high ((uBT4 input J e Jn en gPow dPow df₂ S).imp_left (fun h => le_trans (show (8:ℚ)*65351≤8*65937 by norm_num) h.1))
  ·have pay:=Finset.sum_le_sum (s:=S) (fun x _ => mid9 x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·obtain ⟨dFee,cFee⟩:=uDCN input J e Jn en gPow dPow S
  have pt (x:L):=uCHK (uBOC data input x) (uqy data input x (hp x)) (hp x) ((aux x).1 mz) (extra x)
  have alt:((0≤287*((terminalCoordinates A B r) 10/2)+217*uDegree (terminalCoordinates A B r)-236*yDegree (terminalCoordinates A B r)-143*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-168*qDegree (terminalCoordinates A B r)+852*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-243*(terminalCoordinates A B r) 5-597*(terminalCoordinates A B r) 6+5*(terminalCoordinates A B r) 8-5*((uby.denominator (D.gj 2)).natDegree:ℚ)+90*0+46*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+54*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+162*((4*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/32)+259*yDegree (terminalCoordinates A B r)+35*0 ∧ 0≤287*((terminalCoordinates A B r) 10/2)+217*uDegree (terminalCoordinates A B r)-236*yDegree (terminalCoordinates A B r)-143*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-168*qDegree (terminalCoordinates A B r)+852*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-243*(terminalCoordinates A B r) 5-597*(terminalCoordinates A B r) 6+5*(terminalCoordinates A B r) 8-5*((uby.denominator (D.gj 2)).natDegree:ℚ)+90*0+46*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+54*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+162*((4*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/32)+259*((2097152+33*yDegree (terminalCoordinates A B r)+8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/96)+35*0 ∧ 0≤(1000009)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-240617)*((terminalCoordinates A B r) 5)+(-711393)*((terminalCoordinates A B r) 6)+(341864)*((terminalCoordinates A B r) 10/2)+(257976)*(uDegree (terminalCoordinates A B r))+(-176328)*(yDegree (terminalCoordinates A B r))+(-169881)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-200290)*(qDegree (terminalCoordinates A B r))+(106962)*(0)+(54635)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(204005)*((ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℚ))+(192951)*((2*((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)+yDegree (terminalCoordinates A B r))/32)+(41946)*(0) ∧ 0≤(280)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-88)*((terminalCoordinates A B r) 5)+(-199)*((terminalCoordinates A B r) 6)+(92)*((terminalCoordinates A B r) 10/2)+(75)*(uDegree (terminalCoordinates A B r))+(-167)*(yDegree (terminalCoordinates A B r))+(-53)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-52)*(qDegree (terminalCoordinates A B r))+(28)*(0)+(13)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(199)*((ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℚ))+(64)*((2*((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)+yDegree (terminalCoordinates A B r))/32)+(0)*(0)+(33)*((terminalCoordinates A B r) 25)) ∨ (0≤(1179)*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-412)*((terminalCoordinates A B r) 5)+(-857)*((terminalCoordinates A B r) 6)+(350)*((terminalCoordinates A B r) 10/2)+(372)*(uDegree (terminalCoordinates A B r))+(-699)*(yDegree (terminalCoordinates A B r))+(-220)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-253)*(qDegree (terminalCoordinates A B r))+(189)*(0)+(98)*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2+yDegree (terminalCoordinates A B r)/4)+(1106)*((ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℚ))+(171)*((2*((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)+yDegree (terminalCoordinates A B r))/32) ∧ 0≤10009*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+(-2284)*(terminalCoordinates A B r) 5+(-7241)*(terminalCoordinates A B r) 6+2794*((terminalCoordinates A B r) 10/2)+3303*uDegree (terminalCoordinates A B r)+(-4907)*yDegree (terminalCoordinates A B r)+(-2284)*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)+(-1622)*qDegree (terminalCoordinates A B r)+1096*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6537*yDegree (terminalCoordinates A B r)+2807*((4*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/32))):=by
   have vm (x:L):udQ D x=1 → ord x (ext (planeMap (D.gj 2)))=1:=by
    obtain ⟨kind,atx⟩:=ujT D input.cap x
    obtain ⟨m0,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
    rw[atx.site_values.2.2]
    intro he
    exact pr.three_leading (by clear * - he;cases kind <;> simp [TerminalSiteKind.threeCredit] at he ⊢)
   have more9 (x:L):ord x (ext (planeMap (A.secondG B)))≤8*(ord x m-|ord x f|)+24:=by
    obtain ⟨pn,qn,cop,ofr,_⟩:=utr f fn
    have j9:=ufC.hRise9 x
      ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz
    rw[gm x,ofr]
    unfold m
    omega
   have four9 (x:L) (hu:4∣ord x f):ord x (ext (planeMap (A.secondG B)))≤8*(ord x m-|ord x f|)+16:=by
    obtain ⟨pn,qn,cop,ofr,_⟩:=utr f fn
    rw[ofr] at hu
    have j9:=ufC.hFour9 x
      ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz hu
    rw[gm x,ofr]
    unfold m
    omega
   rcases inverse74 A B f df S ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
   ·right
    constructor
    ·apply ac.sumU9b dn ym dFee
     have pt (x:L):=payU9B (hp x) (uBOC data input x) (uqy data input x (hp x)) ((aux x).1 mz) (extra x) (uBN3 (hp x) (u26 data input x)) (vm x) (more9 x) (tw4 x)
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     exact pay
    apply ac.pu3b dn ym dFee
    have pt (x:L):=R75x171 (hp x) (uBOC data input x) (uqy data input x (hp x)) ((aux x).1 mz) (extra x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·left
    refine ⟨?_,?_,?_,?_⟩
    ·apply (ac.pu3a dn dz ym dFee fee tcap ?_).1
     have pt (x:L):=xu3a74 (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     exact pay
    ·apply (ac.pu3a dn dz ym dFee fee tcap ?_).2
     have pt (x:L):=xu3a74 (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     exact pay
    ·apply ac.pu3a75 dn dz ym dFee fee tcap
     have pt (x:L):=R75x167 (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2 (uBN3 (hp x) (u26 data input x)) (vm x)
     have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
     simp only[←eq] at pay
     simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
     exact pay
    apply ac.sumU9P (uCdN (A:=A) (B:=B) (r:=r) S) dn dz ym dFee fee tcap
    have pt (x:L):=payU9P (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2 (uBN3 (hp x) (u26 data input x)) (vm x) (more9 x) (four9 x)
     (show 0≤out72 D x by unfold out72;split <;> decide) (outerR9 data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
  apply ac.u3lo63 alt dn ym fee dFee cFee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem alternatives (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) :
  (Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∨ uoJ A B r) ∨
    (4≤j∧∃ f:EL,rho data=f^(2^(j-2))):=by
 by_cases low:j≤1
 ·left;exact .inl (small_all data input j J e Jn en gPow dPow df₂ (.inl low))
 by_cases mid:j=2
 ·subst j
  left;left
  by_cases z:rationalDerivative (rho data)=0
  ·exact small_all data input 2 J e Jn en gPow dPow df₂
    (.inr ⟨rfl,(uh9 _).mp z⟩)
  exact sum_f2 data input J e Jn en gPow dPow df₂ _ z (by simp)
 have j3:3≤j:=by omega
 rcases uDHu data j j3 with h|h|⟨l,hl,f,fd,hf⟩
 ·obtain ⟨rfl,f,hf⟩:=h
  left;left
  by_cases der:rationalDerivative f=0
  ·obtain ⟨g,hg⟩:=(uh9 _).mp der
   exact sum_d8 data input J e Jn en gPow dPow df₂ g (by rw[hf,hg,←pow_mul])
  exact sum_e8 data input J e Jn en gPow dPow df₂ f der hf
 ·exact .inr h
 left
 by_cases l0:l=0
 ·subst l
  by_cases h:j=3
  ·subst j;left;exact sum_f3 data input J e Jn en gPow dPow df₂ f fd hf
  exact high_all data input j J e Jn en gPow dPow df₂ (by omega) f fd hf
 rcases hl with ok|⟨rfl,rfl⟩
 ·exact sum_ll data input j J e Jn en gPow dPow df₂ l (by omega) ok f fd hf
 left;exact third_all data input J e Jn en gPow dPow df₂ f fd hf
