import ProximityPrize.SubmissionBinaryLower.TThird60
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial B6407NativePlace
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative

/-- Retain only the low terms of the locator when bounding the degree
of a derivative. The other summand can be absorbed into a square. -/
structure Split (Y₀ : E) : Prop where
 nz : Y₀ ≠ 0
 dy : ∂ Y₀ ≠ 0
 simple : ∀ l : ℕ, l < 4 → ∃ V : E, ∂ V = 0 ∧ ∂ Y₀ = V^(2^l)
 split : ∀ l : ℕ, l < 4 → ∃ P V : E, P ≠ 0 ∧ (∀ x, 0 ≤ ord x P) ∧
   spatialDegree P < 2*(2:ℤ)^l ∧ Y₀/∂ Y₀ = P + (V^2)^(2^l)

lemma nz {A:E} (d : ∂ A ≠ 0) : A ≠ 0 := by
 intro h
 apply d
 rw[h, general_derivative_zero]

lemma square_zero (A:E) : ∂ (A^2) = 0 := by
 rw[pow_two, rationalDerivative_mul, mul_comm A, CharTwo.add_self_eq_zero]

lemma add_zero (A:E) : A + A = 0 := CharTwo.add_self_eq_zero _

lemma unit_order {A:E} (an:A≠0) (x:F) : ord x A ≤ 0 ∨ 1 ≤ ord x A := by omega

lemma cancel_pow (a b:E) (d:ℕ) :
 (a+b)^(2^d) = a^(2^d)+b^(2^d) :=
 add_pow_char_pow _ _ 2 d

lemma ds_shift {A V:E} (dv:∂ V=0) : ∂ (A+V)=∂ A := by
 rw[rationalDerivative_add,dv, _root_.add_zero]

lemma round16 {l:ℕ} (small:l<4) {p n a b:ℤ} (power:p=(2:ℤ)^l)
 (low:n-n%2 ≤ p*a) (hi:a-a%2 ≤ b) : n-n%16 ≤ p*b := by
 subst p
 interval_cases l <;> norm_num at * <;> omega

lemma neg2 {u v:ℤ} (lo:u-u%2≤v) (h:u<0) : 2*u≤v := by omega

lemma ratio_order {A:E} (an:A≠0) (da:∂ A≠0) (x:F) :
 ord x (A/∂ A)≤ord x A%2 := by
 rw[ord_div x an da]
 have:=rational_derivative_lower_order x an da
 omega

lemma ratio_degree {A:E} (an:A≠0) (da:∂ A≠0) :
 1 ≤ spatialDegree (A/∂ A) := by
 rw[spatialDegree_div an da]
 have:=rational_derivative_spatial_degree_le A da
 omega

variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}

lemma shifted (s:Split Y₀) (A:E) (sm:l<4)
 (eq:A+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 ∃ P W:E, P≠0 ∧ (∀x,0≤ord x P) ∧ spatialDegree P<2*(2:ℤ)^l ∧
  W≠0 ∧ ∂ W=∂ U ∧ A+P=W^(2^l) := by
 obtain ⟨P,V,pn,reg,hd,de⟩:=s.split l sm
 have ds:∂ (U+V^2)=∂ U:=by rw[rationalDerivative_add,square_zero,_root_.add_zero]
 refine ⟨P,U+V^2,pn,reg,hd,nz (by rw[ds];exact du),ds,?_⟩
 rw[cancel_pow,←eq,de,←add_assoc,add_assoc (A+P),add_zero,_root_.add_zero]

lemma ratio_at_infty (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) :
 spatialDegree ((∂ U)^(2^l)/(M/∂ M)^2) ≤ 0 := by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=spatialDegree_add_le sn
 rw[e,spatialDegree_pow wn,Nat.cast_pow,Nat.cast_ofNat] at deg
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=rational_derivative_spatial_degree_le W dw'
 rw[dw] at b
 have lo:=ratio_degree mn dm
 rw[spatialDegree_div (pow_ne_zero _ du) (pow_ne_zero _ an),spatialDegree_pow du,
   spatialDegree_pow an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm hd deg b lo
 interval_cases l <;> norm_num at * <;> omega

lemma ratio_at_point (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0) (sm:l<4)
 (eq:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F) :
 -2*(ord x M%2) ≤ ord x ((∂ U)^(2^l)/(M/∂ M)^2) := by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=shifted s _ sm eq du
 have an:=div_ne_zero mn dm
 have sn:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have tr:=min_le_ord_add x an pn sn
 rw[e,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at tr
 have dw':∂ W≠0:=by rw[dw];exact du
 have b:=rational_derivative_lower_order x wn dw'
 rw[dw] at b
 have lo:=ratio_order mn dm x
 have r:=reg x
 rw[ord_div x (pow_ne_zero _ du) (pow_ne_zero _ an),ord_pow x du,
   ord_pow x an,Nat.cast_pow,Nat.cast_ofNat]
 clear * - sm tr b lo r
 interval_cases l <;> norm_num at * <;> omega

variable {f:FractionRing (Polynomial F)}

lemma derivative_one : ∂ (1:E) = 0 := by
 rw[←one_pow (2:ℕ),square_zero]

lemma near_order (df:∂ f≠0) (x:F) :
 ord x (f+1)-ord x (f+1)%2 ≤ ord x (∂ f) := by
 have dz:∂ (f+1)=∂ f:=ds_shift derivative_one
 have dn:∂ (f+1)≠0:=by rw[dz];exact df
 have b:=rational_derivative_lower_order x (nz dn) dn
 rwa[dz] at b

lemma near_unit (s:Split Y₀) (df:∂ f≠0) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:16≤ord x (f+1)) :
 ord x (∂ (Y₀*f))=0 := by
 have lo:=near_order df x
 have h:=ord_add_of_lt x (mul_ne_zero s.dy (nz df)) (mul_ne_zero s.nz df) (by
   rw[ord_mul x s.dy (nz df),ord_mul x s.nz df]
   omega)
 rw[rationalDerivative_mul,h.2,ord_mul x s.dy (nz df),uy,fu,_root_.add_zero]

lemma near_ratio (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:16≤ord x (f+1)) :
 ord x (f+1)-ord x (f+1)%2 ≤ ord x (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) := by
 have eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=Y₀^2*∂ f/(∂ (Y₀*f)*∂ Y₀):=by
  rw[div_add_div _ _ dm s.dy]
  congr 1
  rw[rationalDerivative_mul]
  linear_combination (Y₀*f*∂ Y₀)*CharTwo.two_eq_zero (R:=E)
 have b:=near_order df x
 have zn:=near_unit s df x ey uy fu nh
 rw[eq,ord_div x (mul_ne_zero (pow_ne_zero 2 s.nz) df) (mul_ne_zero dm s.dy),
   ord_mul x (pow_ne_zero 2 s.nz) df,ord_pow x s.nz,ord_mul x dm s.dy,zn,uy]
 norm_num
 omega

lemma ratio_near (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<4)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) :
 ord x (f+1)-ord x (f+1)%16-2*ord x Y₀ ≤
 ord x ((∂ U)^(2^l)/(Y₀*f/∂ (Y₀*f))^2) := by
 have mn:=mul_ne_zero s.nz (nz df)
 by_cases small:ord x (f+1)<16
 ·have a:=ratio_at_point s mn dm sm eq du x
  rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at a
  omega
 have zn:=near_unit s df x ey uy fu (by omega)
 have h:=near_ratio s df dm x ey uy fu (by omega)
 rw[eq,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at h
 have a:=round16 sm rfl h (rational_derivative_lower_order x (nz du) du)
 have an:=div_ne_zero mn dm
 rw[ord_div x (pow_ne_zero _ du) (pow_ne_zero _ an),ord_pow x du,ord_pow x an,
   Nat.cast_pow,Nat.cast_ofNat,ord_div x mn dm,ord_mul x s.nz (nz df),fu,zn]
 omega

lemma shifted_log (s:Split Y₀) (df:∂ f≠0) (sm:l<4)
 (eq:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (nh:16≤ord x (f+1)) :
 ord x (f+1)-ord x (f+1)%16 ≤ (2:ℤ)^l*ord x (∂ U) := by
 obtain ⟨V,dv,hv⟩:=s.simple l sm
 have de:∂ (Y₀*(f+1))=(U+V)^(2^l):=by
  rw[cancel_pow,←hv,←eq,mul_add,mul_one,rationalDerivative_add]
 have dz:∂ (U+V)=∂ U:=ds_shift dv
 have dn:∂ (U+V)≠0:=by rw[dz];exact du
 have fn:∂ (f+1)≠0:=by rw[rationalDerivative_add,derivative_one,_root_.add_zero];exact df
 have nn:=nz dn
 have d0:∂ (Y₀*(f+1))≠0:=by rw[de];exact pow_ne_zero _ nn
 have h:=rational_derivative_lower_order x (mul_ne_zero s.nz (nz fn)) d0
 rw[de,ord_pow x nn,Nat.cast_pow,Nat.cast_ofNat,ord_mul x s.nz (nz fn)] at h
 have q:=rational_derivative_lower_order x nn dn
 rw[dz] at q
 exact round16 sm rfl (by omega:ord x (f+1)-ord x (f+1)%2 ≤ (2:ℤ)^l*ord x (U+V)) q

lemma sixteenth_finite (s:Split Y₀) (A R:E) (eq:A+Y₀/∂ Y₀=R^(16:ℕ))
 (an:A≠0) (x:F) (neg:ord x A<0) : 16 ∣ ord x A := by
 obtain ⟨P,V,pn,reg,_,de⟩:=s.split 3 (by decide)
 have h:A+P=(R+V)^(2^4):=by
  rw[cancel_pow,show 2^4=(16:ℕ) by decide,←eq,de,←add_assoc,
   add_assoc (A+P),←pow_mul,show 2*2^3=(16:ℕ) by decide,add_zero,_root_.add_zero]
 have z:=ord_add_of_lt x an pn (neg.trans_le (reg x))
 have n:R+V≠0:=by
  intro hn; apply z.1
  rw[h,hn,zero_pow (by decide : 2^4≠(0:ℕ))]
 rw[←z.2,h,ord_pow x n]
 norm_num

def tariff (m:ℤ):ℤ := if 8≤m%16 then -8 else if 4≤m%16 then -4 else 0

lemma floor_log {a b t p:ℤ} (pos:0<l) (sm:l<4) (hp:p=(2:ℤ)^l) (h:t%4≤1)
 (lo:a-a%2≤b) (bd:t-p*a≤t%2) (dv:t-p*a<0 → 16 ∣ t-p*a) :
 tariff t≤p*(b-a) := by
 have alt:t-p*a=0 ∨ t-p*a=1 ∨ 16 ∣ t-p*a:=by
  by_cases n:t-p*a<0
  ·exact .inr (.inr (dv n))
  omega
 clear dv
 unfold tariff
 subst p
 interval_cases l <;> norm_num at * <;> split_ifs <;> omega

lemma log_at_point (s:Split Y₀) (mn:M≠0) (dm:∂ M≠0)
 (R:E) (eq:M/∂ M+Y₀/∂ Y₀=R^(16:ℕ)) (sm:l<4) (de:∂ M=U^(2^l)) (du:∂ U≠0)
 (x:F) (tw:ord x M%4≤1) :
 tariff (ord x M) ≤ ord x ((∂ U/U)^(2^l)) := by
 have un:=nz du
 have b:=ratio_order mn dm x
 have d:=sixteenth_finite s _ R eq (div_ne_zero mn dm) x
 rw[ord_div x mn dm,de,ord_pow x un,Nat.cast_pow,Nat.cast_ofNat] at b d
 rw[ord_pow x (div_ne_zero du un),ord_div x du un,Nat.cast_pow,Nat.cast_ofNat]
 have pos:0<l:=by
  by_contra! h
  have zl:l=0:=by omega
  rw[zl,pow_zero,pow_one] at de
  apply du
  rw[←de]
  exact square_zero (rationalOdd M)
 exact floor_log pos sm rfl tw (rational_derivative_lower_order x un du) b d

lemma log_near (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<4)
 (de:∂ (Y₀*f)=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (eu:ord x Y₀≤1) (uy:ord x (∂ Y₀)=0)
 (fu:ord x f=0) (nh:0<ord x (f+1))
 (lo:tariff (ord x (Y₀*f))≤ord x ((∂ U/U)^(2^l))) :
 ord x (f+1)-ord x (f+1)%16≤ord x ((∂ U/U)^(2^l)) := by
 by_cases h:ord x (f+1)<16
 ·rw[ord_mul x s.nz (nz df),fu,_root_.add_zero] at lo
  unfold tariff at lo
  split_ifs at lo <;> omega
 have q:=shifted_log s df sm de du x ey (by omega)
 have z:=near_unit s df x ey uy fu (by omega)
 rw[de,ord_pow x (nz du),Nat.cast_pow,Nat.cast_ofNat] at z
 rw[ord_pow x (div_ne_zero du (nz du)),ord_div x du (nz du),Nat.cast_pow,Nat.cast_ofNat,mul_sub,z,sub_zero]
 exact q

lemma no41 (mn:M≠0) (R:E) (de:∂ M=R^(2^4)) (x:F) : ord x M≠41 := by
 intro e
 have h:=rational_derivative_odd_order x mn (by omega)
 have rn:R≠0:=by
  intro z; apply h.1; rw[de,z,zero_pow (by decide : 2^4≠(0:ℕ))]
 rw[de,ord_pow x rn] at h
 norm_num at h
 omega

def Near (Y₀ f:E) (x:F) : Prop :=
  0≤ord x Y₀ ∧ ord x Y₀≤1 ∧ ord x (∂ Y₀)=0 ∧ ord x f=0 ∧ 0<ord x (f+1)

def First (Y₀ f T:E) : Prop :=
  (∀x:F,-2*(ord x (Y₀*f)%2)≤ord x T) ∧
  ∀x:F, Near Y₀ f x → ord x (f+1)-ord x (f+1)%16-2*ord x Y₀≤ord x T

def Second (Y₀ f T:E) : Prop :=
  (∀x:F,tariff (ord x (Y₀*f))≤ord x T) ∧
  ∀x:F, Near Y₀ f x → ord x (f+1)-ord x (f+1)%16≤ord x T

/-- Three alternatives for the fifth power-of-two level. Removing the
simple locator contribution from the reciprocal logarithmic derivative
lets us distinguish the two charges without a degree loss at infinity. -/
theorem three (s:Split Y₀) (df:∂ f≠0) (tw:∀x:F,ord x (Y₀*f)%4≤1) :
 (∀x:F,ord x (Y₀*f)≠41) ∨
 ∃ T:E, spatialDegree T≤0 ∧ (First Y₀ f T ∨ Second Y₀ f T) := by
 have mn:=mul_ne_zero s.nz (nz df)
 rcases terminal_power_or_derivative (∂ (Y₀*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 ·exact Or.inl (no41 mn R dr)
 have dm:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases terminal_power_or_derivative (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 ·have bound:=terminal_log_degree (nz dw) dw
  have wn:=div_ne_zero dw (nz dw)
  have pay:=fun x=>log_at_point s mn dm R dr sm de dw x (tw x)
  refine ⟨_,?_,Or.inr ⟨pay,?_⟩⟩
  ·rw[spatialDegree_pow wn]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩
  exact log_near s df dm sm de dw x ey eu uy fu nh (pay x)
 refine ⟨_,ratio_at_infty s mn dm hs eq du,Or.inl ⟨ratio_at_point s mn dm hs eq du,?_⟩⟩
 rintro x ⟨ey,_,uy,fu,nh⟩
 exact ratio_near s df dm hs eq du x ey uy fu nh
end ProximityPrize.SubmissionBinaryLower.T60.Z5
