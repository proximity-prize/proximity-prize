import ProximityPrize.SubmissionBinaryLower.FlatBill72
set_option Elab.async false
set_option linter.all false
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
  ∃ δ:EL, 128*spatialDegree δ <= 2229*(1024+spatialDegree y+8*spatialDegree den) /\
   ∀ x:L, let g:=ord x g₀
          let z:=ord x den
          let E₀:=ord x y
          let u:=ord x f
          let n:=ord x (f+1)
          let l:=ord x (rationalDerivative f/f)
          let j:=(g-z)/32
          let pay:=2229*(j-j%2+2*(z/32))
          (E₀+u)%8<=1 /\
          (u=0 -> 0<n -> 0<g -> n-n%2<=l /\ (l+E₀<=0 \/ 8∣l+2*E₀)) /\
          pay-200*((E₀+u)%8)<=ord x δ /\
          (u=0 -> 0<n -> 0<g -> (n+E₀)%8<=1 /\
            pay+800*((n+E₀)/8-((n+E₀)/8)%2)-200*E₀<=ord x δ):=by
 intro y g₀ den
 obtain ⟨δ,top,site,near⟩:=uCD0 data input J e Jn en gPow dPow df₂ f df hf h3
 have sp:=uAX9 J e en gPow dPow
 refine ⟨δ,?_,?_⟩
 .have ed:spatialDegree den=32*spatialDegree (ext (planeMap e)):=by
    dsimp only[den]
    rw[dPow,map_pow,map_pow,udA (extN5 en)]
    norm_num
  rw[ed]
  change 128*spatialDegree δ <= 2229*(1024+spatialDegree y+256*spatialDegree (ext (planeMap e))) at top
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
   .exact False.elim ((ne_of_gt hg) h.1)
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
set_option maxHeartbeats 3600000 in
theorem uAvA75 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0))
  (h3:Z5.Hard72 (ext (A.terminalY B)) f) :
  let y:=ext (A.terminalY B)
  let g₀:=ext (planeMap (A.secondG B))
  let den:=ext (planeMap B.den)
  ∃ δ₁ δ₂:EL, 128*spatialDegree δ₁ <= 1024+spatialDegree y+8*spatialDegree den /\ spatialDegree δ₂<=0 /\
   ∀ x:L, let g:=ord x g₀
          let z:=ord x den
          let E₀:=ord x y
          let u:=ord x f
          let n:=ord x (f+1)
          let l:=ord x (rationalDerivative f/f)
          let j:=(g-z)/32
          (E₀+u)%8<=1 /\
          (u=0 -> 0<n -> 0<g -> n-n%2<=l /\ (l+E₀<=0 \/ 8∣l+2*E₀)) /\
          j-j%2+2*(z/32)<=ord x δ₁ /\
          -2*((E₀+u)%8)<=ord x δ₂ /\
          (u=0 -> 0<n -> 0<g -> (n+E₀)%8<=1 /\
            8*((n+E₀)/8-((n+E₀)/8)%2)-2*E₀<=ord x δ₂):=by
 intro y g₀ den
 obtain ⟨δ₁,δ₂,top,top2,site,near⟩:=uCD0_75 data input J e Jn en gPow dPow df₂ f df hf h3
 have sp:=uAX9 J e en gPow dPow
 refine ⟨δ₁,δ₂,?_,top2,?_⟩
 .have ed:spatialDegree den=32*spatialDegree (ext (planeMap e)):=by
    dsimp only[den]
    rw[dPow,map_pow,map_pow,udA (extN5 en)]
    norm_num
  rw[ed]
  change 128*spatialDegree δ₁ <= 1024+spatialDegree y+256*spatialDegree (ext (planeMap e)) at top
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
   .exact False.elim ((ne_of_gt hg) h.1)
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
 refine ⟨st.1,fun hu hn hg=>⟨Z5.near_D df x hu,(np hu hn hg).2.1⟩,st.2.1,st.2.2,?_⟩
 intro hu hn hg
 have n₁:=np hu hn hg
 dsimp only at n₁
 rw[add_comm (ord x y) (ord x (f+1))] at n₁
 exact ⟨n₁.1,n₁.2.2⟩
end ProximityPrize.SubmissionBinaryLower.T60
end
