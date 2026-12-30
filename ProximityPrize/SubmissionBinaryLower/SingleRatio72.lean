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
variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}
lemma uDF1 (s:Split Y₀)(d:M≠0)(c:∂ M≠0)(f:l<4)(i:M/∂ M+Y₀/∂ Y₀=U^(2^l))(a:∂ U≠0) :
 spatialDegree ((∂ U)^(2^l)/(M/∂ M)) <= 0:=by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=shifted s _ f i a;have h:=div_ne_zero d c;have k:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=ukm k;rw[e,udA wn,Nat.cast_pow,Nat.cast_ofNat] at deg;have g:∂ W≠0:=by rw[dw];exact a
 have b:=ujh W g;rw[dw] at b;have j:=uAk0 d c
 rw[ufz (pow_ne_zero _ a) h,udA a,
   Nat.cast_pow,Nat.cast_ofNat]
 clear*-f hd deg b j
 interval_cases l <;> norm_num at * <;> omega
lemma uBDg (s:Split Y₀)(d:M≠0)(c:∂ M≠0)(k:l<3)(j:M/∂ M+Y₀/∂ Y₀=U^(2^l))(a:∂ U≠0)(x:F)(h8:8∣ord x (∂ M)) :
 -(ord x M%8) <= ord x ((∂ U)^(2^l)/(M/∂ M)):=by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=shifted s _ (by omega:l<4) j a
 have g:=div_ne_zero d c;have m:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have f:=ulG x g pn m;rw[e,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at f;have i:∂ W≠0:=by rw[dw];exact a
 have b:=ugV x wn i;rw[dw] at b;have h:=uAk3 d c x;have r:=reg x
 rw[ord_div x (pow_ne_zero _ a) g,ord_pow x a,
   Nat.cast_pow,Nat.cast_ofNat]
 rw[ord_div x d c] at f h ⊢;clear*-k f b h r h8
 interval_cases l <;> norm_num at * <;> omega
variable {f:FractionRing (Polynomial F)}
lemma uDF2 (s:Split Y₀)(b:∂ f≠0)(c:∂ (Y₀*f)≠0)(j:l<3)(i:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^l))(a:∂ U≠0)(x:F)(o:0<=ord x Y₀)(n:ord x Y₀<=1)(uy:ord x (∂ Y₀)=0)(d:ord x f=0)(p:0<ord x (f+1))(h8:8∣ord x (∂ (Y₀*f))) :
 let y:=ord x ((∂ U)^(2^l)/(Y₀*f/∂ (Y₀*f)));let D:=ord x (∂ f/f);let e:=ord x Y₀
 ∀g:ℤ,32∣g -> D+e-4<=y /\ (g-e<=y \/ 2*D-g+3*e<=y):=by
 dsimp only;intro g gd;have h:=mul_ne_zero s.nz (nz b)
 by_cases m:0<ord x Y₀+ord x (∂ f/f)
 .obtain ⟨unit,ord⟩:=uAWf s b c x uy d m
  rw[i,ord_pow x (nz a),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[ord_div x (pow_ne_zero _ a) (div_ne_zero h c),
     ord_pow x a,ord_div x h c,unit,
     ord_mul x s.nz (nz b),d,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  have k:=ugV x (nz a) a;clear*-j ord k gd
  interval_cases l <;> norm_num at * <;> omega
 have lo:=near_D b x d;have bound:=uBDg s h c j i a x h8;rw[ord_mul x s.nz (nz b),d,_root_.add_zero] at bound;omega
def uAQw (a f:E) : Prop :=
 ∃ L:E,spatialDegree L<=0 /\
   (∀x:F,-((ord x (a*f))%8) <= ord x L) /\
   (∀x:F,Near a f x ->
     let D:=ord x (∂ f/f);let e:=ord x a
     ∀g:ℤ,32∣g -> D+e-4<=ord x L /\ (g-e<=ord x L \/ 2*D-g+3*e<=ord x L))
def Hard72 (a f:E) : Prop :=
 ∃ W U:E,∂ (a*f)=W^8 /\ ∂ W≠0 /\ (a*f)/∂ (a*f)+a/∂ a=U^8 /\ ∂ U≠0
lemma fork72 {W:E} {h:ℕ}(s:Split Y₀)(e:∂ f≠0)(c:∂ (Y₀*f)=W^8)(g:∂ W≠0)(l:h<4)(b:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^h))(a:∂ U≠0) :
 uAQw Y₀ f \/ Hard72 Y₀ f:=by
 by_cases h3:h=3
 .subst h
  exact Or.inr ⟨W,U,c,g,b,a⟩
 have j:h<3:=by omega
 have k:=nz g;have i:=mul_ne_zero s.nz (nz e);have d:∂ (Y₀*f)≠0:=by rw[c];exact pow_ne_zero _ k
 have h8 (x:F):8∣ord x (∂ (Y₀*f)):=by
  rw[c,ord_pow x k];norm_num
 left
 refine ⟨_,uDF1 s i d l b a,fun x=>uBDg s i d j b a x (h8 x),?_⟩
 rintro x ⟨ey,eu,uy,fu,nh⟩;exact uDF2 s e d j b a x ey eu uy fu nh (h8 x)
