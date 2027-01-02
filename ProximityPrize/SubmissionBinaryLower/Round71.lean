import ProximityPrize.SubmissionBinaryLower.SingleRatio72
set_option Elab.async false
set_option linter.all false
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative


variable {Y₀ M f W:FractionRing (Polynomial F)} {l:ℕ}
def usl (EV:Bool) (m q:ℤ):Prop:=
 if EV then m%2=0\/(m-1)%8=0 else
 max (m-m%8) (m+2-(m+2)%8-4) ≤ q

private lemma mlj {m a b:ℤ} (e:l<3)
 (c:m-m%2≤(2:ℤ)^l*a) (d:a-a%2≤b):
 max (m-m%8) (m+2-(m+2)%8-4) ≤ (2:ℤ)^l*b:= by
 rw[max_le_iff]
 interval_cases l <;> norm_num at * <;> omega

private lemma hRE (f:M≠0) (m:l<4)
 (c:∂ M=W^(2^l)) (e:∂ W≠0) (x:F):
 usl (decide (l=3)) (ord x M) ((2:ℤ)^l * ord x (∂ W)):= by
 have b:=nz e
 have g:∂ M≠0:=by rw[c];exact pow_ne_zero _ b
 unfold usl
 split
 ·rename_i h
  have d:l=3:=of_decide_eq_true h
  by_cases j:ord x M%2=0
  ·exact Or.inl j
  have a:=(uq2 x f (by omega)).2
  rw[c,tI x b,d] at a
  norm_num at a
  omega
 ·rename_i h
  have k:l≠3:=by intro d;exact h (decide_eq_true d)
  have a:=ugV x f g
  rw[c,tI x b,Nat.cast_pow,Nat.cast_ofNat] at a
  exact mlj (by omega:l<3) a (ugV x b e)

def hDw (a f:E):Prop:=
 ∃ (EV:Bool) (zh:E),jO zh≤0 ∧
  (∀ x:F,usl EV (ord x (a*f)) (ord x zh+ord x (a*f))) ∧
  (∀ x:F,aqf a f x->usl EV (ord x a+ord x (f+1)) (ord x zh+ord x a)) ∧
  (EV=true->ec3 a f\/bHp a f)

private lemma uju (s:Split Y₀) (m:∂ f≠0) (n:l<4)
 (h:∂ (Y₀*f)=W^(2^l)) (c:∂ W≠0)
 (g:l=3->ec3 Y₀ f\/bHp Y₀ f):hDw Y₀ f:= by
 have r:=nz c
 have j:=mul_ne_zero s.nz (nz m)
 have t:∂ (Y₀*f)≠0:=by rw[h];exact pow_ne_zero _ r
 have d:=pow_ne_zero (2^l) c
 refine⟨decide (l=3),(∂ W)^(2^l)/(Y₀*f),?_,?_,?_,fun q=>g (of_decide_eq_true q)⟩
 ·have a:=ujh (Y₀*f) t
  have b:=ujh W c
  rw[h,El r] at a
  rw[ufz d j,El c]
  exact sub_nonpos.mpr (le_trans (mul_le_mul_of_nonneg_left (by omega:jO (∂ W)≤jO W) (by positivity)) (by omega))
 ·intro x
  rw[Xq x d j,sub_add_cancel,tI x c,Nat.cast_pow,Nat.cast_ofNat]
  exact hRE j n h c x
 rintro x ⟨_,_,_,w,_⟩
 obtain⟨V,v,y⟩:=s.simple l n
 have k:∂ (Y₀*(f+1))=(W+V)^(2^l):=by
  rw[bcE,←y,←h,mul_add,mul_one,ufR]
 have o:∂ (W+V)=∂ W:=bmD v
 have u:∂ (W+V)≠0:=by rw[o];exact c
 have p:∂ (f+1)≠0:=by rw[ufR,derivative_one,_root_.add_zero];exact m
 have e:=hRE (mul_ne_zero s.nz (nz p)) n k u x
 rw[sC x s.nz (nz p),o] at e
 rw[Xq x d j,sC x s.nz (nz m),w,_root_.add_zero,sub_add_cancel,
    tI x c,Nat.cast_pow,Nat.cast_ofNat]
 exact e

def fFP (a f T:E):Prop:=
 ((∀x:F, -4≤ord x T)/\jO T≤ -2) ∨
 ((∀x:F,ord x (a*f)%8≤1)/\jO T≤ -8)

private lemma imD (s:Split Y₀) (q:Y₀*f≠0) (n:∂ (Y₀*f)≠0)
    (R:E) (t:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=R^(16:ℕ))
    (z:l<4) (m:∂ (Y₀*f)=W^(2^l)) (g:∂ W≠0):
    fFP Y₀ f ((∂ W/W)^(2^l)):=by
 have j:=nz g
 have r:=div_ne_zero g j
 have e:=utG j g
 have v:0<l:=by
  by_contra! h
  have w:l=0:=by omega
  rw[w,pow_zero,pow_one] at m
  apply g
  rw[←m]
  exact uzS (Hj (Y₀*f))
 have a:jO ((∂ W/W)^(2^l))≤ -((2:ℤ)^l):=by
  rw[El r,Nat.cast_pow,Nat.cast_ofNat]
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left e (show 0≤(2:ℤ)^l by positivity)
 by_cases o:l=3
 ·subst l
  right
  constructor
  ·intro x
   have b:=dsB q n x
   have d:=hWw s _ R t (div_ne_zero q n) x
   rw[Xq x q n,m,tI x j,Nat.cast_pow,Nat.cast_ofNat] at b d
   norm_num at b d
   by_cases u:ord x (Y₀*f)-8*ord x W<0
   ·obtain⟨k,y⟩:=d (by omega)
    omega
   omega
  ·norm_num at a ⊢
   exact a
 left
 have c:l=1\/l=2:=by omega
 constructor
 ·intro x
  have p:=ugV x j g
  rw[tI x r,Xq x g j,Nat.cast_pow,Nat.cast_ofNat]
  rcases c with h|h <;> rw[h] <;> norm_num <;> omega
 ·rcases c with h|h <;> subst l <;> norm_num at a ⊢ <;> omega

lemma jd2 (s:Split Y₀) (d:∂ f≠0) (w:∀x:F,ord x (Y₀*f)%4≤1):
 (∃R:E,∂ (Y₀*f)=R^(2^4)) ∨
 ∃ T:E,jO T≤0 ∧
   ((eGW Y₀ f T/\hDw Y₀ f)\/(f7f Y₀ f T/\fFP Y₀ f T)):= by
 have p:=mul_ne_zero s.nz (nz d)
 rcases u84 (∂ (Y₀*f)) 4 with ⟨R,e⟩|⟨l,r,W,a,c⟩
 ·exact Or.inl ⟨R,e⟩
 have b:∂ (Y₀*f)≠0:=by rw[c];exact pow_ne_zero _ (nz a)
 right
 rcases u84 (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,e⟩|⟨h,o,U,j,k⟩
 ·have u:=utG (nz a) a
  have y:=div_ne_zero a (nz a)
  have g:=fun x=>hAT s p b R e r c a x (w x)
  refine⟨_,?_,Or.inr ⟨⟨g,?_⟩,imD s p b R e r c a⟩⟩
  ·rw[El y]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨m,v,t,n,q⟩
  refine⟨hAU s d b R e x m t n q,?_⟩
  rw[add_comm (ord x (f+1))]
  exact fTm s d b r c a x m v t n q (g x)
 refine⟨_,ejv s p b o k j,Or.inl ⟨⟨cNm s p b o k j,?_⟩,uju s d r c a (by intro z;subst l;exact i8s s d c a o k j)⟩⟩
 rintro x ⟨m,_,t,n,q⟩
 exact epK s d b o k j x m t n q
