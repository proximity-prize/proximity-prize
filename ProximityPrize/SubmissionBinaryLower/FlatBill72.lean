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
local notation "∂" => Ou
variable {y f G AeD U W T V:FractionRing F[X]}
def charge (y f G AeD U W:E):E:=
 (∂ G*AeD^2)^2229*((∂ U*W^2)^8/(y*f)^2)^100
theorem Lcw (x:F) (dg:∂ G≠0) (en:AeD≠0) (du:∂ U≠0) (wn:W≠0) (mn:y*f≠0):
 ord x (charge y f G AeD U W)=2229*(ord x (∂ G)+2*ord x AeD)
   +100*(8*(ord x (∂ U)+2*ord x W)-2*ord x (y*f)):=by
 have a:=mul_ne_zero dg (pow_ne_zero 2 en)
 have b:=mul_ne_zero du (pow_ne_zero 2 wn)
 have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 mn)
 rw[charge,Tp x (pow_ne_zero 2229 a) (pow_ne_zero 100 c),Vj x a,Vj x c,
    Tp x dg (pow_ne_zero 2 en),Vj x en,
    AOi x (pow_ne_zero 8 b) (pow_ne_zero 2 mn),Vj x b,Vj x mn,
    Tp x du (pow_ne_zero 2 wn),Vj x wn]
 simp only [Nat.cast_ofNat]
theorem atTop (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:AeD≠0) (du:∂ U≠0) (wn:W≠0)
 (d8:∂ (y*f)=W^8) (eq:y*f/∂ (y*f)+y/∂ y=U^8)
 (gl:128*Mb (∂ G)<=1024+Mb y):
 128*Mb (charge y f G AeD U W)<=2229*(1024+Mb y+256*Mb AeD):=by
 have mn:=mul_ne_zero sp.nz (Z5.nz df)
 have dm:∂ (y*f)≠0:=by rw[d8];exact pow_ne_zero 8 wn
 have um:=Z5.M7N sp mn dm (by decide:3<4) (U:=U) eq du
 rw[ufz (pow_ne_zero _ du) (div_ne_zero mn dm),udA du,
    ufz mn dm,d8,udA wn] at um
 have wm:=ujh _ dm
 rw[d8,udA wn] at wm
 have a:=mul_ne_zero dg (pow_ne_zero 2 en)
 have b:=mul_ne_zero du (pow_ne_zero 2 wn)
 have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 mn)
 rw[charge,uc8 (pow_ne_zero 2229 a) (pow_ne_zero 100 c),udA a,udA c,
    uc8 dg (pow_ne_zero 2 en),udA en,
    ufz (pow_ne_zero 8 b) (pow_ne_zero 2 mn),udA b,udA mn,
    uc8 du (pow_ne_zero 2 wn),udA wn]
 simp only [Nat.cast_ofNat] at um wm ⊢
 clear * - um wm gl
 omega
theorem AGx (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:AeD≠0) (du:∂ U≠0) (wn:W≠0)
 (B9P:GSM y f (U*W) W T V) (x:F):
 let j:=ord x G
 let m:=ord x (y*f)
 m%8<=1/\ 2229*(j-j%2+2*ord x AeD)-200*(m%8)<=ord x (charge y f G AeD U W):=by
 have dz:∂ (U+T^8)=∂ U:=by
   apply Z5.Dz5
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have dn:∂ (U+T^8)≠0:=by rw[dz];exact du
 have un:=Z5.nz dn
 obtain ⟨Gzm,lo,wt⟩:=B9P.site x
 rw[<-add_mul,Tp x un wn] at lo
 have K2:=ugV x (Z5.nz dg) dg
 have ud:=ugV x un dn
 rw[dz] at ud
 refine ⟨Gzm,?_⟩
 rw[Lcw x dg en du wn (mul_ne_zero sp.nz (Z5.nz df))]
 clear * - lo wt K2 ud
 omega
theorem D1q (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:AeD≠0) (du:∂ U≠0) (wn:W≠0)
 (d8:∂ (y*f)=W^8) (eq:y*f/∂ (y*f)+y/∂ y=U^8)
 (B9P:GSM y f (U*W) W T V) (x:F) (nx:Z5.BHH y f x):
 let j:=ord x G
 let n:=ord x y+ord x (f+1)
 n%8<=1/\ (ord x (∂ f/f)+ord x y<=0 \/8∣ord x (∂ f/f)+2*ord x y)/\
 2229*(j-j%2+2*ord x AeD)+800*(n/8-(n/8)%2)-200*ord x y<=ord x (charge y f G AeD U W):=by
 obtain ⟨rem,uq,_⟩:=B9P.Wu x nx
 have wt:=(B9P.site x).2.2
 obtain ⟨ey,_,uy,fu,_⟩:=nx
 rw[Tp x (Z5.nz du) wn] at uq
 rw[Tp x sp.nz (Z5.nz df),fu,add_zero] at wt
 refine ⟨rem,?_,?_⟩
 .by_cases pos:0<ord x y+ord x (∂ f/f)
  .have dm:∂ (y*f)≠0:=by rw[d8];exact pow_ne_zero 8 wn
   have d:=(Z5.HCx sp df dm x uy fu pos).2
   rw[eq,Vj x (Z5.nz du)] at d
   simp only [Nat.cast_ofNat] at d
   exact .inr ⟨ord x U,d.symm⟩
  left;omega
 have K2:=ugV x (Z5.nz dg) dg
 have ud:=ugV x (Z5.nz du) du
 rw[Lcw x dg en du wn (mul_ne_zero sp.nz (Z5.nz df)),Tp x sp.nz (Z5.nz df),fu]
 clear * - K2 ud ey wt uq
 omega
theorem Org (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:AeD≠0) (du:∂ U≠0) (wn:W≠0)
 (d8:∂ (y*f)=W^8) (eq:y*f/∂ (y*f)+y/∂ y=U^8)
 (gl:128*Mb (∂ G)<=1024+Mb y):
 128*Mb (∂ G*AeD^2)<=1024+Mb y+256*Mb AeD/\
 Mb ((∂ U*W^2)^8/(y*f)^2)<=0:=by
 have mn:=mul_ne_zero sp.nz (Z5.nz df)
 have dm:∂ (y*f)≠0:=by rw[d8];exact pow_ne_zero 8 wn
 have um:=Z5.M7N sp mn dm (by decide:3<4) (U:=U) eq du
 rw[ufz (pow_ne_zero _ du) (div_ne_zero mn dm),udA du,
    ufz mn dm,d8,udA wn] at um
 have wm:=ujh _ dm
 rw[d8,udA wn] at wm
 have a:=mul_ne_zero dg (pow_ne_zero 2 en)
 have b:=mul_ne_zero du (pow_ne_zero 2 wn)
 have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 mn)
 rw[
    uc8 dg (pow_ne_zero 2 en),udA en,
    ufz (pow_ne_zero 8 b) (pow_ne_zero 2 mn),udA b,udA mn,
    uc8 du (pow_ne_zero 2 wn),udA wn]
 simp only [Nat.cast_ofNat] at um wm ⊢
 clear * - um wm gl
 omega
theorem OlG (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:AeD≠0) (du:∂ U≠0) (wn:W≠0)
 (B9P:GSM y f (U*W) W T V) (x:F):
 let j:=ord x G
 let m:=ord x (y*f)
 m%8<=1/\ j-j%2+2*ord x AeD<=ord x (∂ G*AeD^2)/\
 -2*(m%8)<=ord x ((∂ U*W^2)^8/(y*f)^2):=by
 have dz:∂ (U+T^8)=∂ U:=by
   apply Z5.Dz5
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have dn:∂ (U+T^8)≠0:=by rw[dz];exact du
 have un:=Z5.nz dn
 obtain ⟨Gzm,lo,wt⟩:=B9P.site x
 rw[<-add_mul,Tp x un wn] at lo
 have K2:=ugV x (Z5.nz dg) dg
 have ud:=ugV x un dn
 rw[dz] at ud
 refine ⟨Gzm,?_⟩
 rw[Tp x dg (pow_ne_zero 2 en),Vj x en,
    AOi x (pow_ne_zero 8 (mul_ne_zero du (pow_ne_zero 2 wn))) (pow_ne_zero 2 (mul_ne_zero sp.nz (Z5.nz df))),
    Vj x (mul_ne_zero du (pow_ne_zero 2 wn)),Vj x (mul_ne_zero sp.nz (Z5.nz df)),
    Tp x du (pow_ne_zero 2 wn),Vj x wn]
 simp only [Nat.cast_ofNat]
 clear * - lo wt K2 ud
 omega
theorem OlF (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:AeD≠0) (du:∂ U≠0) (wn:W≠0)
 (d8:∂ (y*f)=W^8) (eq:y*f/∂ (y*f)+y/∂ y=U^8)
 (B9P:GSM y f (U*W) W T V) (x:F) (nx:Z5.BHH y f x):
 let j:=ord x G
 let n:=ord x y+ord x (f+1)
 n%8<=1/\ (ord x (∂ f/f)+ord x y<=0 \/8∣ord x (∂ f/f)+2*ord x y)/\
 8*(n/8-(n/8)%2)-2*ord x y<=ord x ((∂ U*W^2)^8/(y*f)^2):=by
 obtain ⟨rem,uq,_⟩:=B9P.Wu x nx
 have wt:=(B9P.site x).2.2
 obtain ⟨ey,_,uy,fu,_⟩:=nx
 rw[Tp x (Z5.nz du) wn] at uq
 rw[Tp x sp.nz (Z5.nz df),fu,add_zero] at wt
 refine ⟨rem,?_,?_⟩
 .by_cases pos:0<ord x y+ord x (∂ f/f)
  .have dm:∂ (y*f)≠0:=by rw[d8];exact pow_ne_zero 8 wn
   have d:=(Z5.HCx sp df dm x uy fu pos).2
   rw[eq,Vj x (Z5.nz du)] at d
   simp only [Nat.cast_ofNat] at d
   exact .inr ⟨ord x U,d.symm⟩
  left;omega
 have K2:=ugV x (Z5.nz dg) dg
 have ud:=ugV x (Z5.nz du) du
 rw[AOi x (pow_ne_zero 8 (mul_ne_zero du (pow_ne_zero 2 wn))) (pow_ne_zero 2 (mul_ne_zero sp.nz (Z5.nz df))),
    Vj x (mul_ne_zero du (pow_ne_zero 2 wn)),Vj x (mul_ne_zero sp.nz (Z5.nz df)),
    Tp x du (pow_ne_zero 2 wn),Vj x wn,Tp x sp.nz (Z5.nz df),fu]
 simp only [Nat.cast_ofNat]
 clear * - K2 ud ey wt uq
 omega
end FlatAux
open ucl
open Polynomial ubl ubY ucB ubQ
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
set_option maxHeartbeats 3600000 in
theorem SDR (data:A.AFC B r) (input:AaX A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
  (Aw0:(J*e).derivative≠0)
  (f:EL) (df:Ou f≠0) (hf:rho data=f^(2^0))
  (h3:Z5.EHh (ext (A.AHp B)) f):
  let y:=ext (A.AHp B)
  let G:=ext (KT J)/ext (KT e)
  let AeD:=ext (KT e)
  ∃ δ:EL,128*Mb δ<=2229*(1024+Mb y+256*Mb AeD)/\
   (∀ x:L,let j:=ord x G
           let m:=ord x (y*f)
           m%8<=1/\ 2229*(j-j%2+2*ord x AeD)-200*(m%8)<=ord x δ)/\
   (∀ x:L,Z5.BHH y f x ->0<ord x G ->
     let j:=ord x G
     let n:=ord x y+ord x (f+1)
     n%8<=1/\ (ord x (Ou f/f)+ord x y<=0 \/8∣ord x (Ou f/f)+2*ord x y)/\
     2229*(j-j%2+2*ord x AeD)+800*(n/8-(n/8)%2)-200*ord x y<=ord x δ)
 :=by
 intro y G AeD
 obtain ⟨W,U,d8,dw,eq,du⟩:=h3
 have sp:=GBh J e en lB Zm
 obtain ⟨⟨P,tP,pn,pr,pd,pt⟩,L₀,jl⟩:=M8d J e en lB Zm
 have yn:0<=Mb y:=by
   unfold y
   rw[uec _ _ (A.ulL B)]
   unfold Ym.AHp
   rw[AAJ]
   exact Int.natCast_nonneg _
 have vt:Ou y=((ext (KT e)^2)^8)^8:=by
   unfold y
   rw[EYt,Zm,map_pow,map_pow,<-pow_mul,<-pow_mul,<-pow_mul]
   rfl
 have B9P:=M8v sp df d8 dw eq du pn pr pd pt vt
 have dg:Ou G≠0:=by
   unfold G
   rw [uv7 _ _ (At2 en),<-ugO,<-map_mul,<-map_mul]
   apply div_ne_zero _ (pow_ne_zero 2 (At2 en))
   change Ou (ext (algebraMap K[X] E (J*e)))≠0
   rw [uh8,ufU]
   exact At2 Aw0
 have dz:Ou (G+L₀^8)=Ou G:=by
   apply Z5.Dz5
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have dn:Ou (G+L₀^8)≠0:=by rw[dz];exact dg
 have gl:=jl (Z5.nz dn)
 have hi:=ujh _ dn
 rw[dz] at hi
 have bound:128*Mb (Ou G)<=1024+Mb y:=by
   change 128*Mb (G+L₀^8)<=max 1023 (Mb y) at gl
   clear * - hi gl yn;omega
 exact ⟨_,FlatAux.atTop sp df dg (At2 en) du (Z5.nz dw) d8 eq bound,
  FlatAux.AGx sp df dg (At2 en) du (Z5.nz dw) B9P,
  fun x nx _=>FlatAux.D1q sp df dg (At2 en) du (Z5.nz dw) d8 eq B9P x nx⟩
set_option maxHeartbeats 3600000 in
theorem OvJ (data:A.AFC B r) (input:AaX A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
  (Aw0:(J*e).derivative≠0)
  (f:EL) (df:Ou f≠0) (hf:rho data=f^(2^0))
  (h3:Z5.EHh (ext (A.AHp B)) f):
  let y:=ext (A.AHp B)
  let G:=ext (KT J)/ext (KT e)
  let AeD:=ext (KT e)
  ∃ δ₁ δ₂:EL,128*Mb δ₁<=1024+Mb y+256*Mb AeD/\ Mb δ₂<=0/\
   (∀ x:L,let j:=ord x G
           let m:=ord x (y*f)
           m%8<=1/\ j-j%2+2*ord x AeD<=ord x δ₁/\ -2*(m%8)<=ord x δ₂)/\
   (∀ x:L,Z5.BHH y f x ->0<ord x G ->
     let j:=ord x G
     let n:=ord x y+ord x (f+1)
     n%8<=1/\ (ord x (Ou f/f)+ord x y<=0 \/8∣ord x (Ou f/f)+2*ord x y)/\
     8*(n/8-(n/8)%2)-2*ord x y<=ord x δ₂)
 :=by
 intro y G AeD
 obtain ⟨W,U,d8,dw,eq,du⟩:=h3
 have sp:=GBh J e en lB Zm
 obtain ⟨⟨P,tP,pn,pr,pd,pt⟩,L₀,jl⟩:=M8d J e en lB Zm
 have yn:0<=Mb y:=by
   unfold y
   rw[uec _ _ (A.ulL B)]
   unfold Ym.AHp
   rw[AAJ]
   exact Int.natCast_nonneg _
 have vt:Ou y=((ext (KT e)^2)^8)^8:=by
   unfold y
   rw[EYt,Zm,map_pow,map_pow,<-pow_mul,<-pow_mul,<-pow_mul]
   rfl
 have B9P:=M8v sp df d8 dw eq du pn pr pd pt vt
 have dg:Ou G≠0:=by
   unfold G
   rw [uv7 _ _ (At2 en),<-ugO,<-map_mul,<-map_mul]
   apply div_ne_zero _ (pow_ne_zero 2 (At2 en))
   change Ou (ext (algebraMap K[X] E (J*e)))≠0
   rw [uh8,ufU]
   exact At2 Aw0
 have dz:Ou (G+L₀^8)=Ou G:=by
   apply Z5.Dz5
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have dn:Ou (G+L₀^8)≠0:=by rw[dz];exact dg
 have gl:=jl (Z5.nz dn)
 have hi:=ujh _ dn
 rw[dz] at hi
 have bound:128*Mb (Ou G)<=1024+Mb y:=by
   change 128*Mb (G+L₀^8)<=max 1023 (Mb y) at gl
   clear * - hi gl yn;omega
 have top:=FlatAux.Org sp df dg (At2 en) du (Z5.nz dw) d8 eq bound
 exact ⟨_,_,top.1,top.2,
  FlatAux.OlG sp df dg (At2 en) du (Z5.nz dw) B9P,
  fun x nx _=>FlatAux.OlF sp df dg (At2 en) du (Z5.nz dw) d8 eq B9P x nx⟩
end ProximityPrize.SubmissionBinaryLower.T60
end
