import ProximityPrize.SubmissionBinaryLower.AffineRatio72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60
open jig Polynomial ubQ
open scoped Classical
namespace cc8
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {y f G e₀ U W T V:FractionRing F[X]}

/-- Keep both W factors. One handles poles of U after translation by T^8.
The other absorbs the possible one-unit Di on taking a derivative. -/
def charge (y f G a U W:E):E:=
 (∂ G * a^2)^2229 * ((∂ U * W^2)^8 / (y*f)^2)^100

lemma gk4 (x:F) (dg:∂ G≠0) (d:e₀≠0) (du:∂ U≠0) (g:W≠0) (e:y*f≠0):
 ord x (charge y f G e₀ U W)=2229*(ord x (∂ G)+2*ord x e₀)
   +100*(8*(ord x (∂ U)+2*ord x W)-2*ord x (y*f)):=by
 have a:=mul_ne_zero dg (pow_ne_zero 2 d)
 have b:=mul_ne_zero du (pow_ne_zero 2 g)
 have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 e)
 rw[charge,sC x (pow_ne_zero 2229 a) (pow_ne_zero 100 c),tI x a,tI x c,
    sC x dg (pow_ne_zero 2 d),tI x d,
    Xq x (pow_ne_zero 8 b) (pow_ne_zero 2 e),tI x b,tI x e,
    sC x du (pow_ne_zero 2 g),tI x g]
 simp only[Nat.cast_ofNat]

lemma atTop (sp:Z5.Split y) (m:∂ f≠0) (dg:∂ G≠0) (j:e₀≠0) (du:∂ U≠0) (e:W≠0)
 (h:∂ (y*f)=W^8) (n:y*f/∂ (y*f)+y/∂ y=U^8)
 (o:128*jO (∂ G)≤1024+jO y):
 128*jO (charge y f G e₀ U W)≤2229*(1024+jO y+256*jO e₀):=by
 have d:=mul_ne_zero sp.nz (Z5.nz m)
 have g:∂ (y*f)≠0:=by rw[h];exact pow_ne_zero 8 e
 have k:=Z5.hUS sp d g (by decide:3<4) (U:=U) n du
 rw[ufz (pow_ne_zero _ du) (div_ne_zero d g),El du,
    ufz d g,h,El e] at k
 have l:=ujh _ g
 rw[h,El e] at l
 have a:=mul_ne_zero dg (pow_ne_zero 2 j)
 have b:=mul_ne_zero du (pow_ne_zero 2 e)
 have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 d)
 rw[charge,EU (pow_ne_zero 2229 a) (pow_ne_zero 100 c),El a,El c,
    EU dg (pow_ne_zero 2 j),El j,
    ufz (pow_ne_zero 8 b) (pow_ne_zero 2 d),El b,El d,
    EU du (pow_ne_zero 2 e),El e]
 simp only[Nat.cast_ofNat] at k l ⊢
 clear*-k l o
 omega

lemma Sp (sp:Z5.Split y) (n:∂ f≠0) (dg:∂ G≠0) (o:e₀≠0) (du:∂ U≠0) (l:W≠0)
 (a:cPw y f (U*W) W T V) (x:F):
 let j:=ord x G
 let m:=ord x (y*f)
 m%8≤1/\2229*(j-j%2+2*ord x e₀)-200*(m%8)≤ord x (charge y f G e₀ U W):=by
 have e:∂ (U+T^8)=∂ U:=by
   apply Z5.bmD
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have d:∂ (U+T^8)≠0:=by rw[e];exact du
 have k:=Z5.nz d
 obtain⟨b,g,p⟩:=a.site x
 rw[←add_mul,sC x k l] at g
 have c:=ugV x (Z5.nz dg) dg
 have h:=ugV x k d
 rw[e] at h
 refine⟨b,?_⟩
 rw[gk4 x dg o du l (mul_ne_zero sp.nz (Z5.nz n))]
 clear*-g p c h
 omega

lemma bAx (sp:Z5.Split y) (b:∂ f≠0) (dg:∂ G≠0) (r:e₀≠0) (du:∂ U≠0) (k:W≠0)
 (p:∂ (y*f)=W^8) (s:y*f/∂ (y*f)+y/∂ y=U^8)
 (a:cPw y f (U*W) W T V) (x:F) (l:Z5.aqf y f x):
 let j:=ord x G
 let n:=ord x y+ord x (f+1)
 n%8≤1/\(ord x (∂ f/f)+ord x y≤0\/8∣ord x (∂ f/f)+2*ord x y) ∧
 2229*(j-j%2+2*ord x e₀)+800*(n/8-(n/8)%2)-200*ord x y≤ord x (charge y f G e₀ U W):=by
 obtain⟨h,m,_⟩:=a.KI x l
 have o:=(a.site x).2.2
 obtain⟨t,_,v,e,_⟩:=l
 rw[sC x (Z5.nz du) k] at m
 rw[sC x sp.nz (Z5.nz b),e,add_zero] at o
 refine⟨h,?_,?_⟩
 ·by_cases g:0<ord x y+ord x (∂ f/f)
  ·have q:∂ (y*f)≠0:=by rw[p];exact pow_ne_zero 8 k
   have d:=(Z5.cNb sp b q x v e g).2
   rw[s,tI x (Z5.nz du)] at d
   simp only[Nat.cast_ofNat] at d
   exact .inr ⟨ord x U,d.symm⟩
  left;omega
 have c:=ugV x (Z5.nz dg) dg
 have u:=ugV x (Z5.nz du) du
 rw[gk4 x dg r du k (mul_ne_zero sp.nz (Z5.nz b)),sC x sp.nz (Z5.nz b),e]
 clear*-c u t o m
 omega
lemma iUR (sp:Z5.Split y) (m:∂ f≠0) (dg:∂ G≠0) (j:e₀≠0) (du:∂ U≠0) (e:W≠0)
 (h:∂ (y*f)=W^8) (n:y*f/∂ (y*f)+y/∂ y=U^8)
 (o:128*jO (∂ G)≤1024+jO y):
 128*jO (∂ G * e₀^2)≤1024+jO y+256*jO e₀ ∧
 jO ((∂ U * W^2)^8 / (y*f)^2)≤0:=by
 have d:=mul_ne_zero sp.nz (Z5.nz m)
 have g:∂ (y*f)≠0:=by rw[h];exact pow_ne_zero 8 e
 have k:=Z5.hUS sp d g (by decide:3<4) (U:=U) n du
 rw[ufz (pow_ne_zero _ du) (div_ne_zero d g),El du,
    ufz d g,h,El e] at k
 have l:=ujh _ g
 rw[h,El e] at l
 have a:=mul_ne_zero dg (pow_ne_zero 2 j)
 have b:=mul_ne_zero du (pow_ne_zero 2 e)
 have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 d)
 rw[
    EU dg (pow_ne_zero 2 j),El j,
    ufz (pow_ne_zero 8 b) (pow_ne_zero 2 d),El b,El d,
    EU du (pow_ne_zero 2 e),El e]
 simp only[Nat.cast_ofNat] at k l ⊢
 clear*-k l o
 omega

lemma iKH (sp:Z5.Split y) (e:∂ f≠0) (dg:∂ G≠0) (k:e₀≠0) (du:∂ U≠0) (c:W≠0)
 (a:cPw y f (U*W) W T V) (x:F):
 let j:=ord x G
 let m:=ord x (y*f)
 m%8≤1/\j-j%2+2*ord x e₀≤ord x (∂ G * e₀^2) ∧
 -2*(m%8)≤ord x ((∂ U * W^2)^8 / (y*f)^2):=by
 have h:∂ (U+T^8)=∂ U:=by
   apply Z5.bmD
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have g:∂ (U+T^8)≠0:=by rw[h];exact du
 have o:=Z5.nz g
 obtain⟨b,l,p⟩:=a.site x
 rw[←add_mul,sC x o c] at l
 have d:=ugV x (Z5.nz dg) dg
 have n:=ugV x o g
 rw[h] at n
 refine⟨b,?_⟩
 rw[sC x dg (pow_ne_zero 2 k),tI x k,
    Xq x (pow_ne_zero 8 (mul_ne_zero du (pow_ne_zero 2 c))) (pow_ne_zero 2 (mul_ne_zero sp.nz (Z5.nz e))),
    tI x (mul_ne_zero du (pow_ne_zero 2 c)),tI x (mul_ne_zero sp.nz (Z5.nz e)),
    sC x du (pow_ne_zero 2 c),tI x c]
 simp only[Nat.cast_ofNat]
 clear*-l p d n
 omega

lemma iKG (sp:Z5.Split y) (c:∂ f≠0) (dg:∂ G≠0) (v:e₀≠0) (du:∂ U≠0) (b:W≠0)
 (p:∂ (y*f)=W^8) (r:y*f/∂ (y*f)+y/∂ y=U^8)
 (a:cPw y f (U*W) W T V) (x:F) (l:Z5.aqf y f x):
 let j:=ord x G
 let n:=ord x y+ord x (f+1)
 n%8≤1/\(ord x (∂ f/f)+ord x y≤0\/8∣ord x (∂ f/f)+2*ord x y) ∧
 8*(n/8-(n/8)%2)-2*ord x y≤ord x ((∂ U * W^2)^8 / (y*f)^2):=by
 obtain⟨k,m,_⟩:=a.KI x l
 have o:=(a.site x).2.2
 obtain⟨s,_,u,g,_⟩:=l
 rw[sC x (Z5.nz du) b] at m
 rw[sC x sp.nz (Z5.nz c),g,add_zero] at o
 refine⟨k,?_,?_⟩
 ·by_cases h:0<ord x y+ord x (∂ f/f)
  ·have q:∂ (y*f)≠0:=by rw[p];exact pow_ne_zero 8 b
   have d:=(Z5.cNb sp c q x u g h).2
   rw[r,tI x (Z5.nz du)] at d
   simp only[Nat.cast_ofNat] at d
   exact .inr ⟨ord x U,d.symm⟩
  left;omega
 have e:=ugV x (Z5.nz dg) dg
 have t:=ugV x (Z5.nz du) du
 rw[Xq x (pow_ne_zero 8 (mul_ne_zero du (pow_ne_zero 2 b))) (pow_ne_zero 2 (mul_ne_zero sp.nz (Z5.nz c))),
    tI x (mul_ne_zero du (pow_ne_zero 2 b)),tI x (mul_ne_zero sp.nz (Z5.nz c)),
    sC x du (pow_ne_zero 2 b),tI x b,sC x sp.nz (Z5.nz c),g]
 simp only[Nat.cast_ofNat]
 clear*-e t s o m
 omega
end cc8
open ucl
open Polynomial ubl lY Fl ubQ
open jZ ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
set_option maxHeartbeats 3600000 in
lemma lOB (data:A.OR B r) (w:aeF A r)
  (J e:K[X]) (i:J≠0) (l:e≠0)
  (g:A.tA B=J^(2^5)) (d:B.den=e^(2^5))
  (k:(J*e).derivative≠0)
  (f:EL) (o:rationalDerivative f≠0) (F:rho data=f^(2^0))
  (h3:Z5.bHp (ext (A.Rq B)) f):
  let y:=ext (A.Rq B)
  let G:=ext (ji J)/ext (ji e)
  let a:=ext (ji e)
  ∃ δ:EL,128*jO δ ≤ 2229*(1024+jO y+256*jO a) ∧
   (∀ x:L,let j:=ord x G
           let m:=ord x (y*f)
           m%8≤1/\2229*(j-j%2+2*ord x a)-200*(m%8)≤ord x δ) ∧
   (∀ x:L,Z5.aqf y f x->0<ord x G →
     let j:=ord x G
     let n:=ord x y+ord x (f+1)
     n%8≤1/\(ord x (rationalDerivative f/f)+ord x y≤0\/8∣ord x (rationalDerivative f/f)+2*ord x y) ∧
     2229*(j-j%2+2*ord x a)+800*(n/8-(n/8)%2)-200*ord x y≤ord x δ)
 :=by
 intro y G a
 obtain⟨W,U,u,s,v,q⟩:=h3
 have t:=cpH J e l g d
 obtain⟨⟨P,z,Q,R,O,S⟩,c,M⟩:=hWo J e l g d
 have V:0≤jO y:=by
   unfold y
   rw[uec _ _ (A.ulL B)]
   unfold CQ.Rq
   rw[spatialDegree_algebraMap]
   exact Int.natCast_nonneg _
 have T:rationalDerivative y=((ext (ji e)^2)^8)^8:=by
   unfold y
   rw[aZU,d,map_pow,map_pow,←pow_mul,←pow_mul,←pow_mul]
   rfl
 have b:=hWC t o u s v q Q R O S T
 have p:rationalDerivative G≠0:=by
   unfold G
   rw[uv7 _ _ (agf l),←TA,←map_mul,←map_mul]
   apply div_ne_zero _ (pow_ne_zero 2 (agf l))
   change rationalDerivative (ext (algebraMap K[X] E (J*e)))≠0
   rw[uh8,ufU]
   exact agf k
 have D:rationalDerivative (G+c^8)=rationalDerivative G:=by
   apply Z5.bmD
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have C:rationalDerivative (G+c^8)≠0:=by rw[D];exact p
 have H:=M (Z5.nz C)
 have I:=ujh _ C
 rw[D] at I
 have h:128*jO (rationalDerivative G)≤1024+jO y:=by
   change 128*jO (G+c^8)≤max 1023 (jO y) at H
   clear*-I H V;omega
 exact⟨_,cc8.atTop t o p (agf l) q (Z5.nz s) u v h,
  cc8.Sp t o p (agf l) q (Z5.nz s) b,
  fun x N _=> cc8.bAx t o p (agf l) q (Z5.nz s) u v b x N⟩
set_option maxHeartbeats 3600000 in
lemma iZ5 (data:A.OR B r) (z:aeF A r)
  (J e:K[X]) (F:J≠0) (l:e≠0)
  (g:A.tA B=J^(2^5)) (c:B.den=e^(2^5))
  (k:(J*e).derivative≠0)
  (f:EL) (p:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (h3:Z5.bHp (ext (A.Rq B)) f):
  let y:=ext (A.Rq B)
  let G:=ext (ji J)/ext (ji e)
  let d:=ext (ji e)
  ∃ δ₁ δ₂:EL,128*jO δ₁ ≤ 1024+jO y+256*jO d/\jO δ₂≤0 ∧
   (∀ x:L,let j:=ord x G
           let m:=ord x (y*f)
           m%8≤1/\j-j%2+2*ord x d≤ord x δ₁ ∧ -2*(m%8)≤ord x δ₂) ∧
   (∀ x:L,Z5.aqf y f x->0<ord x G →
     let j:=ord x G
     let n:=ord x y+ord x (f+1)
     n%8≤1/\(ord x (rationalDerivative f/f)+ord x y≤0\/8∣ord x (rationalDerivative f/f)+2*ord x y) ∧
     8*(n/8-(n/8)%2)-2*ord x y≤ord x δ₂)
 :=by
 intro y G d
 obtain⟨W,U,v,t,w,s⟩:=h3
 have u:=cpH J e l g c
 obtain⟨⟨P,C,R,S,Q,T⟩,b,N⟩:=hWo J e l g c
 have i:0≤jO y:=by
   unfold y
   rw[uec _ _ (A.ulL B)]
   unfold CQ.Rq
   rw[spatialDegree_algebraMap]
   exact Int.natCast_nonneg _
 have V:rationalDerivative y=((ext (ji e)^2)^8)^8:=by
   unfold y
   rw[aZU,c,map_pow,map_pow,←pow_mul,←pow_mul,←pow_mul]
   rfl
 have a:=hWC u p v t w s R S Q T V
 have q:rationalDerivative G≠0:=by
   unfold G
   rw[uv7 _ _ (agf l),←TA,←map_mul,←map_mul]
   apply div_ne_zero _ (pow_ne_zero 2 (agf l))
   change rationalDerivative (ext (algebraMap K[X] E (J*e)))≠0
   rw[uh8,ufU]
   exact agf k
 have H:rationalDerivative (G+b^8)=rationalDerivative G:=by
   apply Z5.bmD
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have D:rationalDerivative (G+b^8)≠0:=by rw[H];exact q
 have I:=N (Z5.nz D)
 have M:=ujh _ D
 rw[H] at M
 have h:128*jO (rationalDerivative G)≤1024+jO y:=by
   change 128*jO (G+b^8)≤max 1023 (jO y) at I
   clear*-M I i;omega
 have o:=cc8.iUR u p q (agf l) s (Z5.nz t) v w h
 exact⟨_,_,o.1,o.2,
  cc8.iKH u p q (agf l) s (Z5.nz t) a,
  fun x O _=> cc8.iKG u p q (agf l) s (Z5.nz t) v w a x O⟩
