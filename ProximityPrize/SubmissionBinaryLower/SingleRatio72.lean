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
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative

variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}

lemma miU (s:Split Y₀) (g:M≠0) (d:∂ M≠0) (h:l<4)
 (m:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0):
 jO ((∂ U)^(2^l)/(M/∂ M)) ≤ 0:= by
 obtain⟨P,W,q,_,n,j,f,e⟩:=Xd s _ h m du
 have k:=div_ne_zero g d
 have p:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ j
 have a:=ukm p
 rw[e,El j,Nat.cast_pow,Nat.cast_ofNat] at a
 have c:∂ W≠0:=by rw[f];exact du
 have b:=ujh W c
 rw[f] at b
 have o:=eiV g d
 rw[ufz (pow_ne_zero _ du) k,El du,
   Nat.cast_pow,Nat.cast_ofNat]
 clear*-h n a b o
 interval_cases l <;> norm_num at * <;> omega

lemma hPO (s:Split Y₀) (d:M≠0) (a:∂ M≠0) (p:l<3)
 (n:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F) (h8:8∣ord x (∂ M)):
 -(ord x M%8) ≤ ord x ((∂ U)^(2^l)/(M/∂ M)):= by
 obtain⟨P,W,o,f,_,h,k,e⟩:=Xd s _ (by omega:l<4) n du
 have j:=div_ne_zero d a
 have q:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ h
 have g:=ulG x j o q
 rw[e,tI x h,Nat.cast_pow,Nat.cast_ofNat] at g
 have c:∂ W≠0:=by rw[k];exact du
 have b:=ugV x h c
 rw[k] at b
 have m:=dsB d a x
 have r:=f x
 rw[Xq x (pow_ne_zero _ du) j,tI x du,
   Nat.cast_pow,Nat.cast_ofNat]
 rw[Xq x d a] at g m ⊢
 clear*-p g b m r h8
 interval_cases l <;> norm_num at * <;> omega


variable {f:FractionRing (Polynomial F)}
lemma miV (s:Split Y₀) (df:∂ f≠0) (dm:∂ (Y₀*f)≠0) (sm:l<3)
 (eq:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0) (x:F)
 (ey:0≤ord x Y₀) (eu:ord x Y₀≤1) (uy:ord x (∂ Y₀)=0) (fu:ord x f=0)
 (nh:0<ord x (f+1)) (h8:8∣ord x (∂ (Y₀*f))) :
 let y:=ord x ((∂ U)^(2^l)/(Y₀*f/∂ (Y₀*f)))
 let D:=ord x (∂ f/f)
 let e:=ord x Y₀
 ∀g:ℤ, 32∣g → D+e-4≤y ∧ (g-e≤y ∨ 2*D-g+3*e≤y):=by
 dsimp only
 intro g gd
 have mn:=mul_ne_zero s.nz (nz df)
 by_cases pos:0<ord x Y₀+ord x (∂ f/f)
 ·obtain ⟨unit,ord⟩:=cNb s df dm x uy fu pos
  rw[eq,tI x (nz du),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[Xq x (pow_ne_zero _ du) (div_ne_zero mn dm),
     tI x du,Xq x mn dm,unit,
     sC x s.nz (nz df),fu,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  have low:=ugV x (nz du) du
  clear * - sm ord low gd
  interval_cases l <;> norm_num at * <;> omega
 have lo:=bdY df x fu
 have bound:=hPO s mn dm sm eq du x h8
 rw[sC x s.nz (nz df),fu,_root_.add_zero] at bound
 omega


def ec3 (a f:E):Prop:=
 ∃ L:E,jO L≤0 ∧
   (∀x:F, -((ord x (a*f))%8) ≤ ord x L) ∧
   (∀x:F,aqf a f x →
     let D:=ord x (∂ f/f)
     let e:=ord x a
     ∀g:ℤ,32∣g->D+e-4≤ord x L/\(g-e≤ord x L\/2*D-g+3*e≤ord x L))

def bHp (a f:E):Prop:=
 ∃ W U:E, ∂ (a*f)=W^8 ∧ ∂ W≠0/\(a*f)/∂ (a*f)+a/∂ a=U^8 ∧ ∂ U≠0

lemma i8s {W:E} {h:ℕ} (s:Split Y₀) (d:∂ f≠0)
 (b:∂ (Y₀*f)=W^8) (e:∂ W≠0) (p:h<4)
 (a:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^h)) (du:∂ U≠0):
 ec3 Y₀ f\/bHp Y₀ f:= by
 by_cases t:h=3
 ·subst h
  exact Or.inr ⟨W,U,b,e,a,du⟩
 have k:h<3:=by omega
 have l:=nz e
 have j:=mul_ne_zero s.nz (nz d)
 have c:∂ (Y₀*f)≠0:=by rw[b];exact pow_ne_zero _ l
 have g (x:F):8∣ord x (∂ (Y₀*f)):=by
  rw[b,tI x l]
  norm_num
 left
 refine⟨_,miU s j c p a du,fun x=>hPO s j c k a du x (g x),?_⟩
 rintro x ⟨n,m,r,o,q⟩
 exact miV s d c k a du x n m r o q (g x)

end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
