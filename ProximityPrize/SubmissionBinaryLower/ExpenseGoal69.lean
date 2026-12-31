import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.TJoin60
import ProximityPrize.SubmissionBinaryLower.TEdgePaid70
set_option Elab.async false
set_option linter.all false
section UnitJClose53
set_option maxHeartbeats 2700000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN}{s:ubh D}{p q:K[X]}{R T:E}
private theorem uoB80(j i:ℕ)(h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
private def cert80uv:uk4.Certificate 6 6 high10:=
 ⟨[elt 1154356084658894917,elt 7803041922856968922,elt 13517816449237285189,elt 16017613935964703868,elt 11204787830698418761,elt 6601219405628462201],
  [elt 12152883203188407272,elt 11557819043246752205,elt 16877044667407965217,elt 11702544710156748711,elt 6510054810306864726,elt 8761922110760267498],by decide,by decide,by decide+kernel,by decide+kernel⟩
theorem cap1024x80(A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X])(jn:J≠0)(en:e≠0)
  (gd:A.secondG B=J^(2^10))(ed:B.den=e^(2^10))
  (num:2^10*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  let y:ℤ:=(U.natDegree:ℤ)
  let m:ℤ:=Mass (A.secondG B) U sites
  y=6144->m<=196:=by
 intro U y m hy
 obtain⟨S,a,f,dy,dz,bound⟩:=prepare A B 10 J e jn en gd ed num sites low10 high10 512
  (by decide) (udv emb low10 11 (by decide) (by decide+kernel)) uBOD
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U sites<=(M:ℤ) at bound
 have t:S.U.natDegree=max (4096*S.e.natDegree+2048) (4096*a.natDegree):=f.top
 have htop:S.U.natDegree=6144:=by unfold y at hy;omega
 have e1:S.e.natDegree=1:=by omega
 have hp:a.natDegree<=1:=by omega
 have hd:(linear emb high10).natDegree=512:=udv emb high10 9 (by decide) (by decide+kernel)
 have w:=bound _ (f.witness (Frame.uv6 emb cert80uv f hd (by omega) 63 63 1 126 4095 196 (by decide) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)))
 exact w
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJClose53
set_option Elab.async false
set_option linter.all false
section ProofsExpenseGoal69
section UnitExpenseGoal69
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
class ExpenseProof69:Prop where
 settle {x:ℕ->ℚ}{z:ℚ}(row:DegreeRows x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=320179000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=324074000+1145*x 6)
  (extra65:StableGuard63 x z)
  (e8gate:uqt x z)
  (log:Bill x z):terminalPrices x z
end ProximityPrize.SubmissionBinaryLower.ucl
end
end UnitExpenseGoal69
end ProofsExpenseGoal69
section ProofsTEdgeEnd70
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube ufC
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:ubN}{s:ubh D}{p q r:K[X]}{R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] Ndom
theorem uCAL(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (input:NativeInputs A r)(j:ℕ)(level:4<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)
 (gPow:A.secondG B=J^(2^j))(dPow:B.den=e^(2^j))(sites:Finset L) :
 let H:ℤ:=((2^j:ℕ):ℤ)
 let ySrc:=alphaY (C A.eta) B.num B.den
 uAn2 H ySrc.natDegree (ucG.Mass (A.secondG B) ySrc sites):=by
 intro H ySrc
 have bn:=input.bn
 have width:=input.width
 have num:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps:=ucG.usJ A B j J e Jn en gPow dPow num sites
 have levels:H=16\/H=32\/H=64\/H=128\/H=256\/H=512\/1024<=H:=by
  by_cases up:10<=j
  ·have b:(2:ℕ)^10<=2^j:=Nat.pow_le_pow_right (by decide) up
   unfold H;omega
  unfold H
  clear*-level up
  interval_cases j<;>norm_num
 let y:ℤ:=ySrc.natDegree
 let m:=ucG.Mass (A.secondG B) ySrc sites
 have rows:(H=16) \/
   (H=32/\y<=18560/\3*m<=17408+1*y) \/
   (H=32/\18624<=y) \/
   (H=64/\y<=2560) \/
   (H=64/\2560<=y/\y<=9344/\20*m<=0+11*y) \/
   (H=64/\9472<=y/\y<=11904/\25*m<=0+13*y) \/
   (H=64/\12032<=y/\y<=14208/\255*m<=13056+128*y) \/
   (H=64/\14336<=y) \/
   (H=128/\256<=y/\y<=8192/\5*m<=400+2*y) \/
   (H=128/\8448<=y) \/
   (H=256/\512<=y/\y<=3584/\3*m<=0+1*y) \/
   (H=256/\4096<=y) \/
   (H=512/\1024<=y/\y<=3072/\8*m<=y-1016) \/
   (H=512/\4096<=y) \/
   (H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y) \/
   (1024<=H/\4096<=y):=by
  rcases levels with h|h|h|h|h|h|h
  ·exact Or.inl h
  ·have b:=(ucG.caps46 A B j J e Jn en gPow dPow num sites).level32_50 h
   have c:=caps.p32 h
   rw[h]
   clear*-b c y m
   unfold y m ySrc at *
   norm_num<;>omega
  ·have b:=ucG.uCWy A B j J e Jn en gPow dPow num sites h
   rw[h]
   clear*-b y m
   unfold y m ySrc at *
   norm_num<;>omega
  ·have b:=ucG.uCWw A B j J e Jn en gPow dPow num sites h
   rw[h]
   clear*-b y m
   unfold y m ySrc at *
   norm_num<;>omega
  ·have b:=caps.p256 h
   rw[h]
   clear*-b y m
   unfold y m ySrc at *
   norm_num<;>omega
  ·have b:=caps.p512 h
   rw[h]
   clear*-b y m
   unfold y m ySrc at *
   norm_num<;>omega
  have highY:2*H<=y:=by
   have hj:=A.uAA8 B bn width j J e gPow dPow
   obtain⟨low,high,ld,_,split⟩:=uABM j hj
   have deg:=A.u0d B j J e gPow dPow low high ld split
   have val:y=max (2*H+4*(B.den.natDegree:ℤ)) (4*H*((J+high*e).natDegree:ℤ)):=by
    unfold y ySrc H
    rw[deg,pow_add]
    push_cast
    ring_nf
   omega
  have last:(H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y)\/(1024<=H/\4096<=y):=by
   by_cases equal:H=1024
   ·have b:=caps.p1024 equal
    unfold y m ySrc at *
    omega
   have high:=caps.pow (show 1024<H by omega)
   omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (last))))))))))))))
 exact rows
private theorem uAuH{v:K[X]}(vn:v≠0)(S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
   (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
private theorem highSplit79{H y z w:ℤ}(hH:1024<=H)(hi:6144<=y)
 (hp:H<=2048\/4096<=H)(pow:1024<H->2048<=H)
 (zn:0<=z)(dz:H∣z)(val:y=max (2*H+4*z) (4*H*w)) :
 8192<=y\/1024<=z:=by
 by_cases pos:0<z
 ·exact .inr (hH.trans (Int.le_of_dvd pos dz))
 have z0:z=0:=by omega
 subst z
 rcases hp with small|big
 ·by_cases eq:H=1024
  ·subst H;omega
  have eq2:H=2048:=by have:=pow (by omega);omega
  subst H;omega
 left
 have ge:=le_max_left (2*H+4*0) (4*H*w)
 omega
private theorem tallNumbers6{H z y m c:ℤ}(caps:ucG.Joint53 H z y m)
 (A:1024<=H)(B:4096<=y)(C:y<6144)(hp:H<=2048\/4096<=H)
 (mn:4*z+2*H<=y)(zn:0<=z)(cc:4*c<=4*z+y)
 (dz:H∣z)(dy:2*H∣y)(dc:2*H∣c) :
 ((H=1024/\m<=267)\/(H=2048/\m<=1))/\c<=0:=by
 by_cases low:H=1024
 ·have u:=caps.half1024x77 low
  subst H
  clear caps
  omega
 have v:=caps.pow (by omega)
 have u:=caps.eleven73 v
 have he:H=2048:=by omega
 subst H
 clear caps
 omega
theorem uAuG(data:A.TerminalData B r)(input:NativeInputs A r)
 (j:ℕ)(level:4<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j))(dPow:B.den=e^(2^j))(root:EL)
 (hf:rho data=root^(2^(j-2)))(hdr:rationalDerivative root≠0)
 (hRz:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0) :
 uoJ A B r:=by
 intro cut pole T₀ tn cn pn moved
 right
 right
 let l:=j-2
 let h:ℤ:=2^l
 let H:ℤ:=((2^j:ℕ):ℤ)
 let ySrc:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=ySrc.natDegree
 let log:=rationalDerivative root/root
 let sites:=(((basicSites A B∪terminalSupport (ext (planeMap cut))) ∪
       terminalSupport (ext (planeMap pole)))∪terminalSupport (ext (planeMap B.den))) ∪
       terminalSupport log
 let m:=ucG.Mass (A.secondG B) ySrc sites
 have lj:l+2=j:=by dsimp only[l];omega
 have hl:2<=l:=by omega
 have hh:H=4*h:=by dsimp only[H,h];rw[<-lj,Nat.cast_pow,Nat.cast_ofNat,pow_add];ring
 have rn:root≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:h*(∑ x∈sites,ord x log)<=-h:=by
  rw[ucW _ sites Finset.subset_union_right]
  have ld:spatialDegree log<=-1:=utG rn hdr
  have:=mul_le_mul_of_nonneg_left ld (show 0<=h by dsimp only[h];positivity)
  rwa[mul_neg_one] at this
 have ac:=account data input j J e Jn en gPow dPow df sites (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans
     (Finset.subset_union_left.trans Finset.subset_union_left)))
 have cs:=uAuH cn sites (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
 have ps:=uAuH pn sites (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
 obtain⟨bonus,bcap,bp⟩:=uCAK data input j l level lj J e Jn en df gPow dPow root hdr hRz
       sites (Finset.subset_union_right.trans Finset.subset_union_left)
 have ye:(y:ℚ)=yDegree (terminalCoordinates A B r):=by
  dsimp only[y,ySrc];rw[Int.cast_natCast,umx (A:=A) (B:=B) (r:=r)]
 have ht:2*H<=y:=by
  have ly:=uAVH (B:=B) input j J e gPow dPow (r:=r)
  rw[<-ye] at ly
  dsimp only[H];exact_mod_cast ly
 have bc:8*((∑ x∈sites,bonus x:ℤ):ℚ)<=
     6*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
  have pp:=Int.cast_le (R:=ℚ).mpr bcap
  push_cast at pp
  rw[uqq (A:=A) (B:=B) (r:=r),
     umx (A:=A) (B:=B) (r:=r)] at pp
  push_cast
  linarith only[pp]
 have ledger:EdgeLedger70 (terminalCoordinates A B r) h H y m cut.natDegree pole.natDegree (ujD D cut pole):=by
  have num:2^j*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.uln B input.bn input.width).2
   rw[gPow,natDegree_pow] at d
   exact d
  have cap75:=ucG.usJ A B j J e Jn en gPow dPow num sites
  have gap9:h<=256\/512<=h:=by
   rcases le_or_gt l 8 with lo|hi
   ·left;exact show (2:ℤ)^l<=2^8 from pow_le_pow_right₀ (by decide) lo
   ·right;exact show (2:ℤ)^9<=2^l from pow_le_pow_right₀ (by decide) (by omega)
  have cap16x79:H=16->65536<=y\/4*m<=4500+3*y:=by
   intro h16
   have band:=cap75.upper16x74 h16
   have mm:m<=y:=ucG.uA2h _ _ _
   clear*-band mm y m
   unfold y m ySrc at *
   omega
  have cap32y79:H=32->18624<=y->256*m<=33826+129*y:=by
   intro h32 hy
   have b:=cap75.refined32x77 h32
   clear*-b hy y m
   unfold y m ySrc at *
   omega
  have cap64a79:H=64->2560<=y->512*m<=18237+257*y:=by
   intro h64 hy
   have b:=cap75.refined64x76 h64
   clear*-b hy y m
   unfold y m ySrc at *
   omega
  have cap64b79:H=64->8193<=y->y<=11904->128*m<=262144+33*y:=by
   intro h64 hl79 hh79
   have b:=(cap75.joint64v2 h64).1
   clear*-b hl79 hh79 y m
   unfold y m ySrc at *
   omega
  refine⟨?_,?_,ye,hh,ht,ucG.uA2h _ _ _,?_,?_,?_,?_,?_,?_,gap9,?_,?_,?_,cap16x79,cap32y79,cap64a79,cap64b79⟩
  case refine_9 =>
   intro hH hy
   let den6:ℤ:=B.den.natDegree
   let c:ℤ:=∑ x∈sites,uf0 j J x
   have hj:=A.uAA8 B input.bn input.width j J e gPow dPow
   obtain⟨lo,hi,ld,_,split⟩:=uABM j hj
   have deg:=A.u0d B j J e gPow dPow lo hi ld split
   have val:y=max (2*H+4*den6) (4*H*((J+hi*e).natDegree:ℤ)):=by
    unfold y ySrc H den6
    rw[deg,pow_add]
    push_cast
    ring_nf
   have dz:H∣den6:=by
    refine⟨e.natDegree,?_⟩
    dsimp only[H,den6]
    rw[dPow,natDegree_pow,Nat.cast_mul]
   have dy:2*H∣y:=by
    rw[val]
    rcases le_total (4*H*((J+hi*e).natDegree:ℤ)) (2*H+4*den6) with a|a
    ·rw[max_eq_left a]
     obtain⟨q,hq⟩:=dz
     exact⟨1+2*q,by rw[hq];ring⟩
    rw[max_eq_right a]
    exact⟨2*((J+hi*e).natDegree:ℤ),by ring⟩
   have dc:2*H∣c:=by
    apply Finset.dvd_sum
    intro x _
    let n:ℤ:=(J.map jK).rootMultiplicity x
    change 2*H∣H*(n-n%2)
    refine⟨n/2,?_⟩
    rw[show n-n%2=2*(n/2) by omega]
    ring
   have cc:4*c<=4*den6+y:=by
    have hq:4*(c:ℚ)<=4*(den6:ℚ)+y:=by
     dsimp only[den6]
     rw[Int.cast_natCast,uqq (A:=A) (B:=B) (r:=r),ye]
     have hc:4*(c:ℚ)<=2*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=ac.ic
     linarith only[hc]
    exact_mod_cast hq
   have hp:H<=2048\/4096<=H:=by
    dsimp only[H]
    rw[Nat.cast_pow,Nat.cast_ofNat]
    rcases le_or_gt j 11 with a|a
    ·left;exact show (2:ℤ)^j<=2^11 from pow_le_pow_right₀ (by decide) a
    right;exact show (2:ℤ)^12<=2^j from pow_le_pow_right₀ (by decide) (by omega)
   refine And.intro ?_ ?_
   swap
   ·
    intro yl yu
    have he:H=1024:=by
     by_contra ne
     have h2:=cap75.pow (show 1024<H by omega)
     have e2:H=2048:=by omega
     rw[e2] at dy
     omega
    have hy6:y=6144:=by rw[he] at dy;omega
    have mm:m<=196:=by
     have hj10:j=10:=ucG.uoB80 _ 10 he
     exact ucG.cap1024x80 A B J e Jn en (by simpa only[hj10] using gPow) (by simpa only[hj10] using dPow) (by simpa only[hj10] using num) sites hy6
    have cz:c<=2048:=by rw[he] at dc;omega
    refine⟨by omega,mm,?_⟩
    intro q price proof
    refine⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈sites,(uhB D cut pole x:ℤ)),_,ac,cz,dn,bc,?_,?_⟩
    ·exact_mod_cast usT D cut pole sites
    have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
      edgePayWide6 data input cut pole T₀ (moved data) j l q price proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
    simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      <- Finset.mul_sum,cs,ps] at pp
    exact pp
   by_cases high:6144<=y
   ·left
    refine⟨high,?_⟩
    rcases highSplit79 (z:=den6) hH high hp cap75.pow (by dsimp only[den6];positivity) dz val with hy79|hz79
    ·exact .inl hy79
    right
    have zz:=Int.cast_le (R:=ℚ).mpr hz79
    dsimp only[den6] at zz
    rw[Int.cast_natCast,uqq (A:=A) (B:=B) (r:=r)] at zz
    push_cast at zz
    linarith only[zz]
   obtain⟨band,cz⟩:=tallNumbers6 (H:=H) (y:=y) (z:=den6) (m:=m) cap75 hH hy (lt_of_not_ge high) hp
     (by omega) (by dsimp only[den6];positivity) cc dz dy dc
   refine Or.inr ⟨band,?_⟩
   intro q price proof
   refine⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈sites,(uhB D cut pole x:ℤ)),_,ac,cz,dn,bc,?_,?_⟩
   ·exact_mod_cast usT D cut pole sites
   have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
     edgePayWide6 data input cut pole T₀ (moved data) j l q price proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
   simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     <- Finset.mul_sum,cs,ps] at pp
   exact pp
  case refine_3 =>
   intro h64
   refine⟨?_,cap75.triple64x73 h64⟩
   intro yl
   have c:=cap75.low6471 h64
   have b:=cap75.refined64x76 h64
   change 2304<y\/2*m<=y+8\/(768<=y/\256*m<=8768+129*y) at c
   change y<=2304\/(32768<=y/\_)\/_ at b
   clear*-b c y m yl ht h64
   unfold y m ySrc at *
   omega
  case refine_4 =>
   intro h128 hy
   have low:=cap75.uBOe h128
   have tail:=cap75.wedge73 h128
   by_cases short:y<=768
   ·exact Or.inl short
   by_cases band:y<=2048
   ·exact Or.inr (Or.inl ⟨by omega,band,by
      clear*-low short band y m
      unfold y m ySrc at *
      omega⟩)
   right;right
   by_cases medium:y<=3840
   ·exact Or.inl ⟨by omega,medium,by
      clear*-low medium band y m
      unfold y m ySrc at *
      omega⟩
   right
   by_cases large:y<=6144
   ·exact Or.inl ⟨by omega,large,by
      clear*-low large medium y m
      unfold y m ySrc at *
      omega⟩
   exact Or.inr ⟨by omega,by
    clear*-tail large hy y m
    unfold y m ySrc at *
    omega⟩
  case refine_5 =>
   intro h128 hy yu
   have c:=cap75.shape73 h128
   have fit:1000*m<=899376+246*y-276*(B.den.natDegree:ℤ):=by
    clear*-c hy yu y m B
    unfold y m ySrc at *
    omega
   have cast:=Int.cast_le (R:=ℚ).mpr fit
   push_cast at cast
   rw[uqq (A:=A) (B:=B) (r:=r)] at cast
   exact cast
  case refine_6 =>
   intro h256 hy yu
   have c:=cap75.p256 h256
   clear*-c hy yu y m
   unfold y m ySrc at *
   omega
  case refine_7 =>
   intro h64 hy yu
   have c:=(cap75.quad76 h64).1.1
   clear*-c hy yu y m
   unfold y m ySrc at *
   omega
  ·intro q proof
   refine⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ac,dn,bc,?_⟩
   have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
     uCAI data input cut pole T₀ (moved data) j l q proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
   simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     <- Finset.mul_sum,cs,ps] at pp
   exact pp
  ·intro q price proof
   refine⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈sites,(uhB D cut pole x:ℤ)),_,ac,dn,bc,?_,?_⟩
   ·exact_mod_cast usT D cut pole sites
   have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
     uCAJ data input cut pole T₀ (moved data) j l q price proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
   simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     <- Finset.mul_sum,cs,ps] at pp
   exact pp
  ·intro q price proof
   refine⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈sites,(uhB D cut pole x:ℤ)),_,ac,dn,bc,?_,?_⟩
   ·exact_mod_cast usT D cut pole sites
   have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
     edgePayG9 data input cut pole T₀ (moved data) j l q price proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
   simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     <- Finset.mul_sum,cs,ps] at pp
   exact pp
  ·rcases(ucl.uBkx data input).1 with ⟨ht6,_⟩|⟨ht6,_⟩|⟨_,ht6⟩
   ·exact Or.inl (le_of_eq ht6)
   ·exact Or.inr (le_of_eq ht6)
   ·exact Or.inl ht6
  ·intro q price proof
   refine⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈sites,(uhB D cut pole x:ℤ)),_,ac,dn,bc,?_,?_⟩
   ·exact_mod_cast usT D cut pole sites
   have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
     edgePayWide6 data input cut pole T₀ (moved data) j l q price proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
   simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     <- Finset.mul_sum,cs,ps] at pp
   exact pp
 exact uB9I ledger (uCAL B input j level J e Jn en gPow dPow sites)
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeEnd70
