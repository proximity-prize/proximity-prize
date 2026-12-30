import ProximityPrize.SubmissionBinaryLower.SingleRatio72
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {Y₀ M f W : FractionRing (Polynomial F)} {l : ℕ}
def usl (big:Bool)(m q:ℤ) : Prop :=
 if big then m%2=0 \/ (m-1)%8=0 else
 max (m-m%8) (m+2-(m+2)%8-4) <= q
private lemma uDIS {m a b:ℤ}(e:l<3)(c:m-m%2<=(2:ℤ)^l*a)(d:a-a%2<=b) :
 max (m-m%8) (m+2-(m+2)%8-4) <= (2:ℤ)^l*b:=by
 rw[max_le_iff]
 interval_cases l <;> norm_num at * <;> omega
private lemma uBFC (f:M≠0)(k:l<4)(c:∂ M=W^(2^l))(e:∂ W≠0)(x:F) :
 usl (decide (l=3)) (ord x M) ((2:ℤ)^l * ord x (∂ W)):=by
 have b:=nz e;have g:∂ M≠0:=by rw[c];exact pow_ne_zero _ b
 unfold usl
 split
 .rename_i h
  have d:l=3:=of_decide_eq_true h
  by_cases i:ord x M%2=0
  .exact Or.inl i
  have a:=(uq2 x f (by omega)).2
  rw[c,ord_pow x b,d] at a;norm_num at a;omega
 .rename_i h
  have j:l≠3:=by intro d;exact h (decide_eq_true d)
  have a:=ugV x f g;rw[c,ord_pow x b,Nat.cast_pow,Nat.cast_ofNat] at a;exact uDIS (by omega:l<3) a (ugV x b e)
def uAn4 (a f:E) : Prop :=
 ∃ (big:Bool) (zh:E),spatialDegree zh<=0 /\
  (∀ x:F,usl big (ord x (a*f)) (ord x zh+ord x (a*f))) /\
  (∀ x:F,Near a f x -> usl big (ord x a+ord x (f+1)) (ord x zh+ord x a)) /\
  (big=true -> uAQw a f \/ Hard72 a f)
private lemma uju (s:Split Y₀)(h:∂ f≠0)(i:l<4)(d:∂ (Y₀*f)=W^(2^l))(c:∂ W≠0)(o:l=3 -> uAQw Y₀ f \/ Hard72 Y₀ f) : uAn4 Y₀ f:=by
 have n:=nz c;have e:=mul_ne_zero s.nz (nz h);have r:∂ (Y₀*f)≠0:=by rw[d];exact pow_ne_zero _ n
 have g:=pow_ne_zero (2^l) c;refine ⟨decide (l=3),(∂ W)^(2^l)/(Y₀*f),?_,?_,?_,fun q=>o (of_decide_eq_true q)⟩
 .have a:=ujh (Y₀*f) r
  have b:=ujh W c;rw[d,udA n] at a;rw[ufz g e,udA c];exact sub_nonpos.mpr (le_trans (mul_le_mul_of_nonneg_left (by omega:spatialDegree (∂ W)<=spatialDegree W) (by positivity)) (by omega))
 .intro x
  rw[ord_div x g e,sub_add_cancel,ord_pow x c,Nat.cast_pow,Nat.cast_ofNat];exact uBFC e i d c x
 rintro x ⟨_,_,_,hu,_⟩;obtain ⟨V,dv,hv⟩:=s.simple l i
 have p:∂ (Y₀*(f+1))=(W+V)^(2^l):=by
  rw[cancel_pow,<-hv,<-d,mul_add,mul_one,ufR]
 have k:∂ (W+V)=∂ W:=ds_shift dv;have t:∂ (W+V)≠0:=by rw[k];exact c
 have m:∂ (f+1)≠0:=by rw[ufR,derivative_one,_root_.add_zero];exact h
 have j:=uBFC (mul_ne_zero s.nz (nz m)) i p t x;rw[ord_mul x s.nz (nz m),k] at j
 rw[ord_div x g e,ord_mul x s.nz (nz h),hu,_root_.add_zero,sub_add_cancel,
    ord_pow x c,Nat.cast_pow,Nat.cast_ofNat]
 exact j
def SecondSplit76 (a f T:E) : Prop :=
 ((∀x:F,-4<=ord x T) /\ spatialDegree T<= -2) \/
 ((∀x:F,ord x (a*f)%8<=1) /\ spatialDegree T<= -8)
private lemma secondSplit76 (s:Split Y₀)(j:Y₀*f≠0)(i:∂ (Y₀*f)≠0)(R:E)(o:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=R^(16:ℕ))(t:l<4)(g:∂ (Y₀*f)=W^(2^l))(a:∂ W≠0) :
    SecondSplit76 Y₀ f ((∂ W/W)^(2^l)):=by
 have c:=nz a;have n:=div_ne_zero a c;have bound:=utG c a
 have r:0<l:=by
  by_contra! h
  have zl:l=0:=by omega
  rw[zl,pow_zero,pow_one] at g;apply a;rw[<-g];exact uzS (rationalOdd (Y₀*f))
 have e:spatialDegree ((∂ W/W)^(2^l))<= -((2:ℤ)^l):=by
  rw[udA n,Nat.cast_pow,Nat.cast_ofNat];simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left bound (show 0<=(2:ℤ)^l by positivity)
 by_cases p:l=3
 .subst l
  right
  constructor
  .intro x
   have b:=uAk3 j i x;have d:=uDPn s _ R o (div_ne_zero j i) x;rw[ord_div x j i,g,ord_pow x c,Nat.cast_pow,Nat.cast_ofNat] at b d;norm_num at b d
   by_cases neg:ord x (Y₀*f)-8*ord x W<0
   .obtain ⟨k,hk⟩:=d (by omega)
    omega
   omega
  .norm_num at e ⊢
   exact e
 left
 have m:l=1 \/ l=2:=by omega
 constructor
 .intro x
  have q:=ugV x c a;rw[ord_pow x n,ord_div x a c,Nat.cast_pow,Nat.cast_ofNat];rcases m with h|h <;> rw[h] <;> norm_num <;> omega
 .rcases m with h|h <;> subst l <;> norm_num at e ⊢ <;> omega
lemma uDij76 (s:Split Y₀)(b:∂ f≠0)(d:∀x:F,ord x (Y₀*f)%4<=1) :
 (∃R:E,∂ (Y₀*f)=R^(2^4)) \/
 ∃ T:E,spatialDegree T<=0 /\
   ((First Y₀ f T /\ uAn4 Y₀ f) \/ (Second Y₀ f T /\ SecondSplit76 Y₀ f T)):=by
 have c:=mul_ne_zero s.nz (nz b);rcases u84 (∂ (Y₀*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 .exact Or.inl ⟨R,dr⟩
 have a:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases u84 (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 .have bound:=utG (nz dw) dw
  have e:=div_ne_zero dw (nz dw);have pay:=fun x=>uA8P s c a R dr sm de dw x (d x)
  refine ⟨_,?_,Or.inr ⟨⟨pay,?_⟩,secondSplit76 s c a R dr sm de dw⟩⟩
  .rw[udA e]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩;refine ⟨uA8Q s b a R dr x ey uy fu nh,?_⟩;rw[add_comm (ord x (f+1))];exact log_near s b a sm de dw x ey eu uy fu nh (pay x)
 refine ⟨_,uBDf s c a hs eq du,Or.inl ⟨⟨uAkz s c a hs eq du,?_⟩,uju s b sm de dw (by intro g;subst l;exact fork72 s b de dw hs eq du)⟩⟩
 rintro x ⟨ey,_,uy,fu,nh⟩;exact ratio_near s b a hs eq du x ey uy fu nh
