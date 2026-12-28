import ProximityPrize.SubmissionBinaryLower.BinPack32
import ProximityPrize.SubmissionBinaryLower.BinPack26
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60
open Oct72 Polynomial ubQ
open scoped Classical
namespace FlatAux
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {y f G e₀ U W T V : FractionRing F[X]}

/-- Keep both W factors. One handles poles of U after translation by T^8.
The other absorbs the possible one-unit loss on taking a derivative. -/
def charge (y f G e₀ U W:E):E:=
 (∂ G * e₀^2)^2229 * ((∂ U * W^2)^8 / (y*f)^2)^100

theorem atOrd (x:F) (dg:∂ G≠0) (en:e₀≠0) (du:∂ U≠0) (wn:W≠0) (mn:y*f≠0) :
 ord x (charge y f G e₀ U W)=2229*(ord x (∂ G)+2*ord x e₀)
   +100*(8*(ord x (∂ U)+2*ord x W)-2*ord x (y*f)):=by
 have a:=mul_ne_zero dg (pow_ne_zero 2 en)
 have b:=mul_ne_zero du (pow_ne_zero 2 wn)
 have c:=div_ne_zero (pow_ne_zero 8 b) (pow_ne_zero 2 mn)
 rw[charge,ord_mul x (pow_ne_zero 2229 a) (pow_ne_zero 100 c),ord_pow x a,ord_pow x c,
    ord_mul x dg (pow_ne_zero 2 en),ord_pow x en,
    ord_div x (pow_ne_zero 8 b) (pow_ne_zero 2 mn),ord_pow x b,ord_pow x mn,
    ord_mul x du (pow_ne_zero 2 wn),ord_pow x wn]
 simp only [Nat.cast_ofNat]

theorem atTop (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:e₀≠0) (du:∂ U≠0) (wn:W≠0)
 (d8:∂ (y*f)=W^8) (eq:y*f/∂ (y*f)+y/∂ y=U^8)
 (gl:128*spatialDegree (∂ G)≤1024+spatialDegree y) :
 128*spatialDegree (charge y f G e₀ U W)≤2229*(1024+spatialDegree y+256*spatialDegree e₀):=by
 have mn:=mul_ne_zero sp.nz (Z5.nz df)
 have dm:∂ (y*f)≠0:=by rw[d8];exact pow_ne_zero 8 wn
 have um:=Z5.uBTJ sp mn dm (by decide:3<4) (U:=U) eq du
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

theorem atSite (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:e₀≠0) (du:∂ U≠0) (wn:W≠0)
 (supply:SupplyOct72 y f (U*W) W T V) (x:F) :
 let j:=ord x G
 let m:=ord x (y*f)
 m%8≤1 ∧ 2229*(j-j%2+2*ord x e₀)-200*(m%8)≤ord x (charge y f G e₀ U W):=by
 have dz:∂ (U+T^8)=∂ U:=by
   apply Z5.ds_shift
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have dn:∂ (U+T^8)≠0:=by rw[dz];exact du
 have un:=Z5.nz dn
 obtain ⟨mod8,lo,wt⟩:=supply.site x
 rw[←add_mul,ord_mul x un wn] at lo
 have dg0:=ugV x (Z5.nz dg) dg
 have ud:=ugV x un dn
 rw[dz] at ud
 refine ⟨mod8,?_⟩
 rw[atOrd x dg en du wn (mul_ne_zero sp.nz (Z5.nz df))]
 clear * - lo wt dg0 ud
 omega

theorem atNear (sp:Z5.Split y) (df:∂ f≠0) (dg:∂ G≠0) (en:e₀≠0) (du:∂ U≠0) (wn:W≠0)
 (d8:∂ (y*f)=W^8) (eq:y*f/∂ (y*f)+y/∂ y=U^8)
 (supply:SupplyOct72 y f (U*W) W T V) (x:F) (nx:Z5.Near y f x) :
 let j:=ord x G
 let n:=ord x y+ord x (f+1)
 n%8≤1 ∧ (ord x (∂ f/f)+ord x y≤0 ∨ 8∣ord x (∂ f/f)+2*ord x y) ∧
 2229*(j-j%2+2*ord x e₀)+800*(n/8-(n/8)%2)-200*ord x y≤ord x (charge y f G e₀ U W):=by
 obtain ⟨rem,uq,_⟩:=supply.near x nx
 have wt:=(supply.site x).2.2
 obtain ⟨ey,_,uy,fu,_⟩:=nx
 rw[ord_mul x (Z5.nz du) wn] at uq
 rw[ord_mul x sp.nz (Z5.nz df),fu,add_zero] at wt
 refine ⟨rem,?_,?_⟩
 ·by_cases pos:0<ord x y+ord x (∂ f/f)
  ·have dm:∂ (y*f)≠0:=by rw[d8];exact pow_ne_zero 8 wn
   have d:=(Z5.uAWf sp df dm x uy fu pos).2
   rw[eq,ord_pow x (Z5.nz du)] at d
   simp only [Nat.cast_ofNat] at d
   exact .inr ⟨ord x U,d.symm⟩
  left;omega
 have dg0:=ugV x (Z5.nz dg) dg
 have ud:=ugV x (Z5.nz du) du
 rw[atOrd x dg en du wn (mul_ne_zero sp.nz (Z5.nz df)),ord_mul x sp.nz (Z5.nz df),fu]
 clear * - dg0 ud ey wt uq
 omega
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
theorem uCD0 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (h3:Z5.Hard72 (ext (A.terminalY B)) f) :
  let y:=ext (A.terminalY B)
  let G:=ext (planeMap J)/ext (planeMap e)
  let e₀:=ext (planeMap e)
  ∃ δ:EL, 128*spatialDegree δ ≤ 2229*(1024+spatialDegree y+256*spatialDegree e₀) ∧
   (∀ x:L, let j:=ord x G
           let m:=ord x (y*f)
           m%8≤1 ∧ 2229*(j-j%2+2*ord x e₀)-200*(m%8)≤ord x δ) ∧
   (∀ x:L, Z5.Near y f x → 0<ord x G →
     let j:=ord x G
     let n:=ord x y+ord x (f+1)
     n%8≤1 ∧ (ord x (rationalDerivative f/f)+ord x y≤0 ∨ 8∣ord x (rationalDerivative f/f)+2*ord x y) ∧
     2229*(j-j%2+2*ord x e₀)+800*(n/8-(n/8)%2)-200*ord x y≤ord x δ)
 :=by
 intro y G e₀
 obtain ⟨W,U,d8,dw,eq,du⟩:=h3
 have sp:=uAX9 J e en gPow dPow
 obtain ⟨⟨P,T₀,pn,pr,pd,pt⟩,L₀,jl⟩:=uDL2 J e en gPow dPow
 have yn:0≤spatialDegree y:=by
   unfold y
   rw[uec _ _ (A.ulL B)]
   unfold NativeAlphaData.terminalY
   rw[spatialDegree_algebraMap]
   exact Int.natCast_nonneg _
 have vt:rationalDerivative y=((ext (planeMap e)^2)^8)^8:=by
   unfold y
   rw[z5dy67,dPow,map_pow,map_pow,←pow_mul,←pow_mul,←pow_mul]
   rfl
 have supply:=uDhE sp df d8 dw eq du pn pr pd pt vt
 have dg:rationalDerivative G≠0:=by
   unfold G
   rw [uv7 _ _ (extN5 en),←ugO,←map_mul,←map_mul]
   apply div_ne_zero _ (pow_ne_zero 2 (extN5 en))
   change rationalDerivative (ext (algebraMap K[X] E (J*e)))≠0
   rw [uh8,ufU]
   exact extN5 df₂
 have dz:rationalDerivative (G+L₀^8)=rationalDerivative G:=by
   apply Z5.ds_shift
   rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
 have dn:rationalDerivative (G+L₀^8)≠0:=by rw[dz];exact dg
 have gl:=jl (Z5.nz dn)
 have hi:=ujh _ dn
 rw[dz] at hi
 have bound:128*spatialDegree (rationalDerivative G)≤1024+spatialDegree y:=by
   change 128*spatialDegree (G+L₀^8)≤max 1023 (spatialDegree y) at gl
   clear * - hi gl yn;omega
 exact ⟨_, FlatAux.atTop sp df dg (extN5 en) du (Z5.nz dw) d8 eq bound,
  FlatAux.atSite sp df dg (extN5 en) du (Z5.nz dw) supply,
  fun x nx _ => FlatAux.atNear sp df dg (extN5 en) du (Z5.nz dw) d8 eq supply x nx⟩
end ProximityPrize.SubmissionBinaryLower.T60
end
end
section
set_option maxRecDepth 5500
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60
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
theorem uAvA (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (h3:Z5.Hard72 (ext (A.terminalY B)) f) :
  let y:=ext (A.terminalY B)
  let g₀:=ext (planeMap (A.secondG B))
  let den:=ext (planeMap B.den)
  ∃ δ:EL, 128*spatialDegree δ ≤ 2229*(1024+spatialDegree y+8*spatialDegree den) ∧
   ∀ x:L, let g:=ord x g₀
          let z:=ord x den
          let E₀:=ord x y
          let u:=ord x f
          let n:=ord x (f+1)
          let l:=ord x (rationalDerivative f/f)
          let j:=(g-z)/32
          let pay:=2229*(j-j%2+2*(z/32))
          (E₀+u)%8≤1 ∧
          (u=0 → 0<n → 0<g → n-n%2≤l ∧ (l+E₀≤0 ∨ 8∣l+2*E₀)) ∧
          pay-200*((E₀+u)%8)≤ord x δ ∧
          (u=0 → 0<n → 0<g → (n+E₀)%8≤1 ∧
            pay+800*((n+E₀)/8-((n+E₀)/8)%2)-200*E₀≤ord x δ):=by
 intro y g₀ den
 obtain ⟨δ,top,site,near⟩:=uCD0 data input J e Jn en gPow dPow df₂ f df hf h3
 have sp:=uAX9 J e en gPow dPow
 refine ⟨δ,?_,?_⟩
 ·have ed:spatialDegree den=32*spatialDegree (ext (planeMap e)):=by
    dsimp only[den]
    rw[dPow,map_pow,map_pow,udA (extN5 en)]
    norm_num
  rw[ed]
  change 128*spatialDegree δ ≤ 2229*(1024+spatialDegree y+256*spatialDegree (ext (planeMap e))) at top
  clear * - top;omega
 intro x
 let G:=ext (planeMap J)/ext (planeMap e)
 have jp:ord x G=(ord x g₀-ord x den)/32:=by
   dsimp only[G,den,g₀]
   rw[ord_div x (extN5 Jn) (extN5 en),gPow,dPow,map_pow,map_pow,map_pow,map_pow,
       ord_pow x (extN5 Jn),ord_pow x (extN5 en)]
   norm_num;omega
 have ep:ord x (ext (planeMap e))=ord x den/32:=by
   dsimp only[den]
   rw[dPow,map_pow,map_pow,ord_pow x (extN5 en)]
   norm_num <;> omega
 have mo:ord x (y*f)=ord x y+ord x f:=ord_mul x sp.nz (Z5.nz df)
 have st:=site x
 dsimp only at st ⊢
 rw[mo,jp,ep] at st
 have np (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x g₀):=
  have t:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf x
  have gz:ord x den=0:=by
   rcases t.cases with h|h
   ·exact False.elim ((ne_of_gt hg) h.1)
   exact h.2.1
  have nx:Z5.Near y f x:=by
   refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
   have nn:B.den≠0:=by rw[dPow];exact pow_ne_zero _ en
   dsimp only[y]
   rw[z5dy67,ord_pow x (extN5 nn),gz,mul_zero]
  have gp:0<ord x G:=by
   have gm:32∣ord x g₀:=by
    dsimp only[g₀];rw[gPow,map_pow,map_pow,ord_pow x (extN5 Jn)]
    norm_num
   clear * - gm gz jp hg;omega
  near x nx gp
 refine ⟨st.1,fun hu hn hg=>⟨Z5.near_D df x hu,(np hu hn hg).2.1⟩,st.2,?_⟩
 intro hu hn hg
 have n₁:=np hu hn hg
 dsimp only at n₁
 rw[jp,ep,add_comm (ord x y) (ord x (f+1))] at n₁
 exact ⟨n₁.1,n₁.2.2⟩
end ProximityPrize.SubmissionBinaryLower.T60
end
end
