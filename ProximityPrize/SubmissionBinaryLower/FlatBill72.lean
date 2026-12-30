import ProximityPrize.SubmissionBinaryLower.AffineRatio72
import ProximityPrize.SubmissionBinaryLower.SingleRatio72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60
open Oct72 Polynomial ubQ
open scoped Classical
namespace FlatAux
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {y f G e₀ U W T V:FractionRing F[X]}
def charge (y f G a U W:E):E:=
 (∂ G * a^2)^2229 * ((∂ U * W^2)^8 / (y*f)^2)^100
lemma atOrd (x:F)(h:∂ G≠0)(d:e₀≠0)(i:∂ U≠0)(g:W≠0)(e:y*f≠0) :
 ord x (charge y f G e₀ U W)=2229*(ord x (∂ G)+2*ord x e₀)
   +100*(8*(ord x (∂ U)+2*ord x W)-2*ord x (y*f)):=by
 have a:=mul_ne_zero h (pow_ne_zero 2 d);have b:=mul_ne_zero i (pow_ne_zero 2 g);have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 e)
 rw[charge,ord_mul x (pow_ne_zero 2229 a) (pow_ne_zero 100 c),ord_pow x a,ord_pow x c,
    ord_mul x h (pow_ne_zero 2 d),ord_pow x d,
    ord_div x (pow_ne_zero 8 b) (pow_ne_zero 2 e),ord_pow x b,ord_pow x e,
    ord_mul x i (pow_ne_zero 2 g),ord_pow x g]
 simp only[Nat.cast_ofNat]
lemma atTop (sp:Z5.Split y)(m:∂ f≠0)(l:∂ G≠0)(j:e₀≠0)(g:∂ U≠0)(e:W≠0)(i:∂ (y*f)=W^8)(n:y*f/∂ (y*f)+y/∂ y=U^8)(o:128*spatialDegree (∂ G)<=1024+spatialDegree y) :
 128*spatialDegree (charge y f G e₀ U W)<=2229*(1024+spatialDegree y+256*spatialDegree e₀):=by
 have d:=mul_ne_zero sp.nz (Z5.nz m);have h:∂ (y*f)≠0:=by rw[i];exact pow_ne_zero 8 e
 have um:=Z5.uBTJ sp d h (by decide:3<4) (U:=U) n g
 rw[ufz (pow_ne_zero _ g) (div_ne_zero d h),udA g,
    ufz d h,i,udA e] at um
 have k:=ujh _ h;rw[i,udA e] at k;have a:=mul_ne_zero l (pow_ne_zero 2 j);have b:=mul_ne_zero g (pow_ne_zero 2 e);have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 d)
 rw[charge,uc8 (pow_ne_zero 2229 a) (pow_ne_zero 100 c),udA a,udA c,
    uc8 l (pow_ne_zero 2 j),udA j,
    ufz (pow_ne_zero 8 b) (pow_ne_zero 2 d),udA b,udA d,
    uc8 g (pow_ne_zero 2 e),udA e]
 simp only[Nat.cast_ofNat] at um k ⊢;clear*-um k o;omega
lemma atSite (sp:Z5.Split y)(i:∂ f≠0)(a:∂ G≠0)(k:e₀≠0)(c:∂ U≠0)(e:W≠0)(g:SupplyOct72 y f (U*W) W T V)(x:F) :
 let j:=ord x G;let m:=ord x (y*f)
 m%8<=1 /\ 2229*(j-j%2+2*ord x e₀)-200*(m%8)<=ord x (charge y f G e₀ U W):=by
 have d:∂ (U+T^8)=∂ U:=by
   apply Z5.ds_shift;rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have b:∂ (U+T^8)≠0:=by rw[d];exact c
 have un:=Z5.nz b;obtain ⟨mod8,lo,wt⟩:=g.site x;rw[<-add_mul,ord_mul x un e] at lo;have h:=ugV x (Z5.nz a) a;have ud:=ugV x un b;rw[d] at ud;refine ⟨mod8,?_⟩;rw[atOrd x a k c e (mul_ne_zero sp.nz (Z5.nz i))];clear*-lo wt h ud;omega
lemma atNear (sp:Z5.Split y)(b:∂ f≠0)(c:∂ G≠0)(p:e₀≠0)(a:∂ U≠0)(e:W≠0)(m:∂ (y*f)=W^8)(q:y*f/∂ (y*f)+y/∂ y=U^8)(g:SupplyOct72 y f (U*W) W T V)(x:F)(h:Z5.Near y f x) :
 let j:=ord x G;let n:=ord x y+ord x (f+1)
 n%8<=1 /\ (ord x (∂ f/f)+ord x y<=0 \/ 8∣ord x (∂ f/f)+2*ord x y) /\
 2229*(j-j%2+2*ord x e₀)+800*(n/8-(n/8)%2)-200*ord x y<=ord x (charge y f G e₀ U W):=by
 obtain ⟨rem,uq,_⟩:=g.near x h;have i:=(g.site x).2.2;obtain ⟨ey,_,uy,fu,_⟩:=h;rw[ord_mul x (Z5.nz a) e] at uq;rw[ord_mul x sp.nz (Z5.nz b),fu,add_zero] at i;refine ⟨rem,?_,?_⟩
 .by_cases l:0<ord x y+ord x (∂ f/f)
  .have o:∂ (y*f)≠0:=by rw[m];exact pow_ne_zero 8 e
   have d:=(Z5.uAWf sp b o x uy fu l).2;rw[q,ord_pow x (Z5.nz a)] at d;simp only[Nat.cast_ofNat] at d;exact .inr ⟨ord x U,d.symm⟩
  left;omega
 have k:=ugV x (Z5.nz c) c;have ud:=ugV x (Z5.nz a) a;rw[atOrd x c p a e (mul_ne_zero sp.nz (Z5.nz b)),ord_mul x sp.nz (Z5.nz b),fu];clear*-k ud ey i uq;omega
lemma atTop75 (sp:Z5.Split y)(m:∂ f≠0)(l:∂ G≠0)(j:e₀≠0)(g:∂ U≠0)(e:W≠0)(i:∂ (y*f)=W^8)(n:y*f/∂ (y*f)+y/∂ y=U^8)(o:128*spatialDegree (∂ G)<=1024+spatialDegree y) :
 128*spatialDegree (∂ G * e₀^2)<=1024+spatialDegree y+256*spatialDegree e₀ /\
 spatialDegree ((∂ U * W^2)^8 / (y*f)^2)<=0:=by
 have d:=mul_ne_zero sp.nz (Z5.nz m);have h:∂ (y*f)≠0:=by rw[i];exact pow_ne_zero 8 e
 have um:=Z5.uBTJ sp d h (by decide:3<4) (U:=U) n g
 rw[ufz (pow_ne_zero _ g) (div_ne_zero d h),udA g,
    ufz d h,i,udA e] at um
 have k:=ujh _ h;rw[i,udA e] at k;have a:=mul_ne_zero l (pow_ne_zero 2 j);have b:=mul_ne_zero g (pow_ne_zero 2 e);have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 d)
 rw[
    uc8 l (pow_ne_zero 2 j),udA j,
    ufz (pow_ne_zero 8 b) (pow_ne_zero 2 d),udA b,udA d,
    uc8 g (pow_ne_zero 2 e),udA e]
 simp only[Nat.cast_ofNat] at um k ⊢;clear*-um k o;omega
lemma atSite75 (sp:Z5.Split y)(d:∂ f≠0)(c:∂ G≠0)(h:e₀≠0)(b:∂ U≠0)(a:W≠0)(i:SupplyOct72 y f (U*W) W T V)(x:F) :
 let j:=ord x G;let m:=ord x (y*f)
 m%8<=1 /\ j-j%2+2*ord x e₀<=ord x (∂ G * e₀^2) /\
 -2*(m%8)<=ord x ((∂ U * W^2)^8 / (y*f)^2):=by
 have g:∂ (U+T^8)=∂ U:=by
   apply Z5.ds_shift;rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have e:∂ (U+T^8)≠0:=by rw[g];exact b
 have un:=Z5.nz e;obtain ⟨mod8,lo,wt⟩:=i.site x;rw[<-add_mul,ord_mul x un a] at lo;have k:=ugV x (Z5.nz c) c;have ud:=ugV x un e;rw[g] at ud;refine ⟨mod8,?_⟩
 rw[ord_mul x c (pow_ne_zero 2 h),ord_pow x h,
    ord_div x (pow_ne_zero 8 (mul_ne_zero b (pow_ne_zero 2 a))) (pow_ne_zero 2 (mul_ne_zero sp.nz (Z5.nz d))),
    ord_pow x (mul_ne_zero b (pow_ne_zero 2 a)),ord_pow x (mul_ne_zero sp.nz (Z5.nz d)),
    ord_mul x b (pow_ne_zero 2 a),ord_pow x a]
 simp only[Nat.cast_ofNat];clear*-lo wt k ud;omega
lemma atNear75 (sp:Z5.Split y)(c:∂ f≠0)(g:∂ G≠0)(q:e₀≠0)(a:∂ U≠0)(b:W≠0)(m:∂ (y*f)=W^8)(p:y*f/∂ (y*f)+y/∂ y=U^8)(e:SupplyOct72 y f (U*W) W T V)(x:F)(h:Z5.Near y f x) :
 let j:=ord x G;let n:=ord x y+ord x (f+1)
 n%8<=1 /\ (ord x (∂ f/f)+ord x y<=0 \/ 8∣ord x (∂ f/f)+2*ord x y) /\
 8*(n/8-(n/8)%2)-2*ord x y<=ord x ((∂ U * W^2)^8 / (y*f)^2):=by
 obtain ⟨rem,uq,_⟩:=e.near x h;have i:=(e.site x).2.2;obtain ⟨ey,_,uy,fu,_⟩:=h;rw[ord_mul x (Z5.nz a) b] at uq;rw[ord_mul x sp.nz (Z5.nz c),fu,add_zero] at i;refine ⟨rem,?_,?_⟩
 .by_cases l:0<ord x y+ord x (∂ f/f)
  .have o:∂ (y*f)≠0:=by rw[m];exact pow_ne_zero 8 b
   have d:=(Z5.uAWf sp c o x uy fu l).2;rw[p,ord_pow x (Z5.nz a)] at d;simp only[Nat.cast_ofNat] at d;exact .inr ⟨ord x U,d.symm⟩
  left;omega
 have k:=ugV x (Z5.nz g) g;have ud:=ugV x (Z5.nz a) a
 rw[ord_div x (pow_ne_zero 8 (mul_ne_zero a (pow_ne_zero 2 b))) (pow_ne_zero 2 (mul_ne_zero sp.nz (Z5.nz c))),
    ord_pow x (mul_ne_zero a (pow_ne_zero 2 b)),ord_pow x (mul_ne_zero sp.nz (Z5.nz c)),
    ord_mul x a (pow_ne_zero 2 b),ord_pow x b,ord_mul x sp.nz (Z5.nz c),fu]
 simp only[Nat.cast_ofNat];clear*-k ud ey i uq;omega
end FlatAux
open ucl
open Polynomial ubl ubY ucB ubQ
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
set_option maxHeartbeats 3600000 in
lemma uCD0 (data:A.TerminalData B r)(s:NativeInputs A r)(J e:K[X])(t:J≠0)(a:e≠0)(i:A.secondG B=J^(2^5))(g:B.den=e^(2^5))(p:(J*e).derivative≠0)(f:EL)(c:rationalDerivative f≠0)(v:rho data=f^(2^0))(h3:Z5.Hard72 (ext (A.terminalY B)) f) :
  let y:=ext (A.terminalY B);let G:=ext (planeMap J)/ext (planeMap e);let b:=ext (planeMap e)
  ∃ δ:EL,128*spatialDegree δ <= 2229*(1024+spatialDegree y+256*spatialDegree b) /\
   (∀ x:L,let j:=ord x G
           let m:=ord x (y*f)
           m%8<=1 /\ 2229*(j-j%2+2*ord x b)-200*(m%8)<=ord x δ) /\
   (∀ x:L,Z5.Near y f x -> 0<ord x G ->
     let j:=ord x G;let n:=ord x y+ord x (f+1)
     n%8<=1 /\ (ord x (rationalDerivative f/f)+ord x y<=0 \/ 8∣ord x (rationalDerivative f/f)+2*ord x y) /\
     2229*(j-j%2+2*ord x b)+800*(n/8-(n/8)%2)-200*ord x y<=ord x δ)
 :=by
 intro y G b;obtain ⟨W,U,d8,dw,eq,du⟩:=h3;have sp:=uAX9 J e a i g;obtain ⟨⟨P,T₀,pn,pr,pd,pt⟩,L₀,jl⟩:=uDL2 J e a i g
 have yn:0<=spatialDegree y:=by
   unfold y;rw[uec _ _ (A.ulL B)];unfold NativeAlphaData.terminalY;rw[spatialDegree_algebraMap];exact Int.natCast_nonneg _
 have q:rationalDerivative y=((ext (planeMap e)^2)^8)^8:=by
   unfold y;rw[z5dy67,g,map_pow,map_pow,<-pow_mul,<-pow_mul,<-pow_mul]
   rfl
 have h:=uDhE sp c d8 dw eq du pn pr pd pt q
 have d:rationalDerivative G≠0:=by
   unfold G;rw [uv7 _ _ (extN5 a),<-ugO,<-map_mul,<-map_mul];apply div_ne_zero _ (pow_ne_zero 2 (extN5 a));change rationalDerivative (ext (algebraMap K[X] E (J*e)))≠0;rw [uh8,ufU];exact extN5 p
 have l:rationalDerivative (G+L₀^8)=rationalDerivative G:=by
   apply Z5.ds_shift;rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have k:rationalDerivative (G+L₀^8)≠0:=by rw[l];exact d
 have o:=jl (Z5.nz k);have hi:=ujh _ k;rw[l] at hi
 have bound:128*spatialDegree (rationalDerivative G)<=1024+spatialDegree y:=by
   change 128*spatialDegree (G+L₀^8)<=max 1023 (spatialDegree y) at o;clear*-hi o yn;omega
 exact ⟨_,FlatAux.atTop sp c d (extN5 a) du (Z5.nz dw) d8 eq bound,
  FlatAux.atSite sp c d (extN5 a) du (Z5.nz dw) h,
  fun x nx _=>FlatAux.atNear sp c d (extN5 a) du (Z5.nz dw) d8 eq h x nx⟩
set_option maxHeartbeats 3600000 in
lemma uCD0_75 (data:A.TerminalData B r)(s:NativeInputs A r)(J e:K[X])(t:J≠0)(a:e≠0)(i:A.secondG B=J^(2^5))(d:B.den=e^(2^5))(p:(J*e).derivative≠0)(f:EL)(b:rationalDerivative f≠0)(v:rho data=f^(2^0))(h3:Z5.Hard72 (ext (A.terminalY B)) f) :
  let y:=ext (A.terminalY B);let G:=ext (planeMap J)/ext (planeMap e);let g:=ext (planeMap e)
  ∃ δ₁ δ₂:EL,128*spatialDegree δ₁ <= 1024+spatialDegree y+256*spatialDegree g /\ spatialDegree δ₂<=0 /\
   (∀ x:L,let j:=ord x G
           let m:=ord x (y*f)
           m%8<=1 /\ j-j%2+2*ord x g<=ord x δ₁ /\ -2*(m%8)<=ord x δ₂) /\
   (∀ x:L,Z5.Near y f x -> 0<ord x G ->
     let j:=ord x G;let n:=ord x y+ord x (f+1)
     n%8<=1 /\ (ord x (rationalDerivative f/f)+ord x y<=0 \/ 8∣ord x (rationalDerivative f/f)+2*ord x y) /\
     8*(n/8-(n/8)%2)-2*ord x y<=ord x δ₂)
 :=by
 intro y G g;obtain ⟨W,U,d8,dw,eq,du⟩:=h3;have sp:=uAX9 J e a i d;obtain ⟨⟨P,T₀,pn,pr,pd,pt⟩,L₀,jl⟩:=uDL2 J e a i d
 have yn:0<=spatialDegree y:=by
   unfold y;rw[uec _ _ (A.ulL B)];unfold NativeAlphaData.terminalY;rw[spatialDegree_algebraMap];exact Int.natCast_nonneg _
 have q:rationalDerivative y=((ext (planeMap e)^2)^8)^8:=by
   unfold y;rw[z5dy67,d,map_pow,map_pow,<-pow_mul,<-pow_mul,<-pow_mul]
   rfl
 have h:=uDhE sp b d8 dw eq du pn pr pd pt q
 have c:rationalDerivative G≠0:=by
   unfold G;rw [uv7 _ _ (extN5 a),<-ugO,<-map_mul,<-map_mul];apply div_ne_zero _ (pow_ne_zero 2 (extN5 a));change rationalDerivative (ext (algebraMap K[X] E (J*e)))≠0;rw [uh8,ufU];exact extN5 p
 have l:rationalDerivative (G+L₀^8)=rationalDerivative G:=by
   apply Z5.ds_shift;rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have k:rationalDerivative (G+L₀^8)≠0:=by rw[l];exact c
 have o:=jl (Z5.nz k);have hi:=ujh _ k;rw[l] at hi
 have bound:128*spatialDegree (rationalDerivative G)<=1024+spatialDegree y:=by
   change 128*spatialDegree (G+L₀^8)<=max 1023 (spatialDegree y) at o;clear*-hi o yn;omega
 have top:=FlatAux.atTop75 sp b c (extN5 a) du (Z5.nz dw) d8 eq bound
 exact ⟨_,_,top.1,top.2,
  FlatAux.atSite75 sp b c (extN5 a) du (Z5.nz dw) h,
  fun x nx _=>FlatAux.atNear75 sp b c (extN5 a) du (Z5.nz dw) d8 eq h x nx⟩
end ProximityPrize.SubmissionBinaryLower.T60
end
