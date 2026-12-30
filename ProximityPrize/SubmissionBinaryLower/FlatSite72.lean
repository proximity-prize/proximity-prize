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
theorem MyG (data:A.AFC B r) (input:AaX A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
  (Aw0:(J*e).derivative≠0)
  (f:EL) (df:Ou f≠0) (hf:rho data=f^(2^0))
  (h3:Z5.EHh (ext (A.AHp B)) f):
  let y:=ext (A.AHp B)
  let BGU:=ext (KT (A.WT B))
  let den:=ext (KT B.den)
  ∃ δ:EL,128*Mb δ<=2229*(1024+Mb y+8*Mb den)/\
   ∀ x:L,let g:=ord x BGU
          let z:=ord x den
          let AS6:=ord x y
          let u:=ord x f
          let n:=ord x (f+1)
          let l:=ord x (Ou f/f)
          let j:=(g-z)/32
          let KX:=2229*(j-j%2+2*(z/32))
          (AS6+u)%8<=1/\
          (u=0 ->0<n ->0<g ->n-n%2<=l/\ (l+AS6<=0 \/8∣l+2*AS6))/\
          KX-200*((AS6+u)%8)<=ord x δ/\
          (u=0 ->0<n ->0<g ->(n+AS6)%8<=1/\
            KX+800*((n+AS6)/8-((n+AS6)/8)%2)-200*AS6<=ord x δ):=by
 intro y BGU den
 obtain ⟨δ,top,site,Wu⟩:=SDR data input J e Jn en lB Zm Aw0 f df hf h3
 have sp:=GBh J e en lB Zm
 refine ⟨δ,?_,?_⟩
 .have ed:Mb den=32*Mb (ext (KT e)):=by
    dsimp only[den]
    rw[Zm,map_pow,map_pow,udA (At2 en)]
    norm_num
  rw[ed]
  change 128*Mb δ<=2229*(1024+Mb y+256*Mb (ext (KT e))) at top
  clear * - top;omega
 intro x
 let G:=ext (KT J)/ext (KT e)
 have jp:ord x G=(ord x BGU-ord x den)/32:=by
   dsimp only[G,den,BGU]
   rw[AOi x (At2 Jn) (At2 en),lB,Zm,map_pow,map_pow,map_pow,map_pow,
       Vj x (At2 Jn),Vj x (At2 en)]
   norm_num;omega
 have ep:ord x (ext (KT e))=ord x den/32:=by
   dsimp only[den]
   rw[Zm,map_pow,map_pow,Vj x (At2 en)]
   norm_num<;>omega
 have mo:ord x (y*f)=ord x y+ord x f:=Tp x sp.nz (Z5.nz df)
 have st:=site x
 dsimp only at st ⊢
 rw[mo,jp,ep] at st
 have np (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x BGU):=
  have t:=CWZ data input 5 0 (by decide) (.inr (by decide)) J e Jn en lB Zm f df hf x
  have gz:ord x den=0:=by
   rcases t.cases with h|h
   .exact False.elim ((ne_of_gt hg) h.1)
   exact h.2.1
  have nx:Z5.BHH y f x:=by
   refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
   have nn:B.den≠0:=by rw[Zm];exact pow_ne_zero _ en
   dsimp only[y]
   rw[EYt,Vj x (At2 nn),gz,mul_zero]
  have gp:0<ord x G:=by
   have gm:32∣ord x BGU:=by
    dsimp only[BGU];rw[lB,map_pow,map_pow,Vj x (At2 Jn)]
    norm_num
   clear * - gm gz jp hg;omega
  Wu x nx gp
 refine ⟨st.1,fun hu hn hg=>⟨Z5.DE8 df x hu,(np hu hn hg).2.1⟩,st.2,?_⟩
 intro hu hn hg
 have LG:=np hu hn hg
 dsimp only at LG
 rw[jp,ep,add_comm (ord x y) (ord x (f+1))] at LG
 exact ⟨LG.1,LG.2.2⟩
set_option maxHeartbeats 3600000 in
theorem LYq (data:A.AFC B r) (input:AaX A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
  (Aw0:(J*e).derivative≠0)
  (f:EL) (df:Ou f≠0) (hf:rho data=f^(2^0))
  (h3:Z5.EHh (ext (A.AHp B)) f):
  let y:=ext (A.AHp B)
  let BGU:=ext (KT (A.WT B))
  let den:=ext (KT B.den)
  ∃ δ₁ δ₂:EL,128*Mb δ₁<=1024+Mb y+8*Mb den/\ Mb δ₂<=0/\
   ∀ x:L,let g:=ord x BGU
          let z:=ord x den
          let AS6:=ord x y
          let u:=ord x f
          let n:=ord x (f+1)
          let l:=ord x (Ou f/f)
          let j:=(g-z)/32
          (AS6+u)%8<=1/\
          (u=0 ->0<n ->0<g ->n-n%2<=l/\ (l+AS6<=0 \/8∣l+2*AS6))/\
          j-j%2+2*(z/32)<=ord x δ₁/\
          -2*((AS6+u)%8)<=ord x δ₂/\
          (u=0 ->0<n ->0<g ->(n+AS6)%8<=1/\
            8*((n+AS6)/8-((n+AS6)/8)%2)-2*AS6<=ord x δ₂):=by
 intro y BGU den
 obtain ⟨δ₁,δ₂,top,Ef4,site,Wu⟩:=OvJ data input J e Jn en lB Zm Aw0 f df hf h3
 have sp:=GBh J e en lB Zm
 refine ⟨δ₁,δ₂,?_,Ef4,?_⟩
 .have ed:Mb den=32*Mb (ext (KT e)):=by
    dsimp only[den]
    rw[Zm,map_pow,map_pow,udA (At2 en)]
    norm_num
  rw[ed]
  change 128*Mb δ₁<=1024+Mb y+256*Mb (ext (KT e)) at top
  clear * - top;omega
 intro x
 let G:=ext (KT J)/ext (KT e)
 have jp:ord x G=(ord x BGU-ord x den)/32:=by
   dsimp only[G,den,BGU]
   rw[AOi x (At2 Jn) (At2 en),lB,Zm,map_pow,map_pow,map_pow,map_pow,
       Vj x (At2 Jn),Vj x (At2 en)]
   norm_num;omega
 have ep:ord x (ext (KT e))=ord x den/32:=by
   dsimp only[den]
   rw[Zm,map_pow,map_pow,Vj x (At2 en)]
   norm_num<;>omega
 have mo:ord x (y*f)=ord x y+ord x f:=Tp x sp.nz (Z5.nz df)
 have st:=site x
 dsimp only at st ⊢
 rw[mo,jp,ep] at st
 have np (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x BGU):=
  have t:=CWZ data input 5 0 (by decide) (.inr (by decide)) J e Jn en lB Zm f df hf x
  have gz:ord x den=0:=by
   rcases t.cases with h|h
   .exact False.elim ((ne_of_gt hg) h.1)
   exact h.2.1
  have nx:Z5.BHH y f x:=by
   refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
   have nn:B.den≠0:=by rw[Zm];exact pow_ne_zero _ en
   dsimp only[y]
   rw[EYt,Vj x (At2 nn),gz,mul_zero]
  have gp:0<ord x G:=by
   have gm:32∣ord x BGU:=by
    dsimp only[BGU];rw[lB,map_pow,map_pow,Vj x (At2 Jn)]
    norm_num
   clear * - gm gz jp hg;omega
  Wu x nx gp
 refine ⟨st.1,fun hu hn hg=>⟨Z5.DE8 df x hu,(np hu hn hg).2.1⟩,st.2.1,st.2.2,?_⟩
 intro hu hn hg
 have LG:=np hu hn hg
 dsimp only at LG
 rw[add_comm (ord x y) (ord x (f+1))] at LG
 exact ⟨LG.1,LG.2.2⟩
end ProximityPrize.SubmissionBinaryLower.T60
end
