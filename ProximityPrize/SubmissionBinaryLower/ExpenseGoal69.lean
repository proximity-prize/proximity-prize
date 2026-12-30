import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.TJoin60
import ProximityPrize.SubmissionBinaryLower.TEdgePaid70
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
class ExpenseProof69 : Prop where
 settle {x:ℕ -> ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=318958000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=322680000+1145*x 6)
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] Ndom
theorem uCAL (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (input:NativeInputs A r) (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (sites:Finset L) :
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
 have levels:H=16 \/ H=32 \/ H=64 \/ H=128 \/ H=256 \/ H=512 \/ 1024<=H:=by
  by_cases up:10<=j
  .have b:(2:ℕ)^10<=2^j:=Nat.pow_le_pow_right (by decide) up
   unfold H;omega
  unfold H
  clear * - level up
  interval_cases j <;> norm_num
 let y:ℤ:=ySrc.natDegree
 let m:=ucG.Mass (A.secondG B) ySrc sites
 have rows:(H=16) \/
   (H=32 /\ y<=18560 /\ 3*m<=17408+1*y) \/
   (H=32 /\ 18624<=y) \/
   (H=64 /\ y<=2560) \/
   (H=64 /\ 2560<=y /\ y<=9344 /\ 20*m<=0+11*y) \/
   (H=64 /\ 9472<=y /\ y<=11904 /\ 25*m<=0+13*y) \/
   (H=64 /\ 12032<=y /\ y<=14208 /\ 255*m<=13056+128*y) \/
   (H=64 /\ 14336<=y) \/
   (H=128 /\ 256<=y /\ y<=8192 /\ 5*m<=400+2*y) \/
   (H=128 /\ 8448<=y) \/
   (H=256 /\ 512<=y /\ y<=3584 /\ 3*m<=0+1*y) \/
   (H=256 /\ 4096<=y) \/
   (H=512 /\ 1024<=y /\ y<=3072 /\ 8*m<=y-1016) \/
   (H=512 /\ 4096<=y) \/
   (H=1024 /\ 2048<=y /\ y<=2048 /\ 1*m<=1+0*y) \/
   (1024<=H /\ 4096<=y):=by
  rcases levels with h|h|h|h|h|h|h
  .exact Or.inl h
  .have b:= (ucG.caps46 A B j J e Jn en gPow dPow num sites).level32_50 h
   have c:=caps.p32 h
   rw[h]
   clear * - b c y m
   unfold y m ySrc at *
   norm_num <;> omega
  .have b:=ucG.uCWy A B j J e Jn en gPow dPow num sites h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  .have b:=ucG.uCWw A B j J e Jn en gPow dPow num sites h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  .have b:=caps.p256 h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  .have b:=caps.p512 h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  have highY:2*H<=y:=by
   have hj:=A.uAA8 B bn width j J e gPow dPow
   obtain ⟨low,high,ld,_,split⟩:=uABM j hj
   have deg:=A.u0d B j J e gPow dPow low high ld split
   have val:y=max (2*H+4*(B.den.natDegree:ℤ)) (4*H*((J+high*e).natDegree:ℤ)):=by
    unfold y ySrc H
    rw[deg,pow_add]
    push_cast
    ring_nf
   omega
  have last:(H=1024 /\ 2048<=y /\ y<=2048 /\ 1*m<=1+0*y) \/ (1024<=H /\ 4096<=y):=by
   by_cases equal:H=1024
   .have b:=caps.p1024 equal
    unfold y m ySrc at *
    omega
   have high:=caps.pow (show 1024<H by omega)
   omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (last))))))))))))))
 exact rows
private theorem uAuH {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
   (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
private theorem kCharge9 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (input:NativeInputs A r) (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (sites:Finset L) :
  4*(∑ x∈sites,uf0 j J x)+2*((2^j:ℕ):ℤ) <=
   4*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ) ^ j
 let Y₁:=alphaY (C A.eta) B.num B.den
 obtain ⟨low,high,ld,lin,split⟩:=uABM j (A.uAA8 B input.bn input.width j J e gd ed)
 let P:=J+high*e
 have de:Y₁.natDegree=max (2*H+4*B.den.natDegree) (4*(H*P.natDegree)):=by
  unfold Y₁ P H
  rw[A.u0d B j J e gd ed low high ld split,pow_add]
  ring_nf
 have hden:B.den.natDegree=H*e.natDegree:=by rw[ed,natDegree_pow]
 have h4cap:4*(H*(J*e).derivative.natDegree)+2*H<=4*B.den.natDegree+Y₁.natDegree:=by
  have eq:(J*e).derivative=high.derivative*e^2+(P*e).derivative:=by
   have exp:P*e=J*e+high*e^2:=by unfold P;ring
   rw[exp,derivative_add,derivative_mul (f:=high),show (e^2).derivative=0 by rw[derivative_pow];simp [CharTwo.two_eq_zero (R:=K)],mul_zero,add_zero]
   linear_combination -CharTwo.two_eq_zero (R:=K[X])*high.derivative*e^2
  have h:(high.derivative*e^2).natDegree<=2*e.natDegree:=
   natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have t:(P*e).derivative.natDegree<=P.natDegree+e.natDegree-1:=
   (natDegree_derivative_le (P*e)).trans (Nat.sub_le_sub_right natDegree_mul_le 1)
  have sum:=natDegree_add_le (high.derivative*e^2) (P*e).derivative
  rw[<-eq] at sum
  by_cases s1:(J*e).derivative.natDegree<=2*e.natDegree
  .have bl:=Nat.mul_le_mul_left H s1
   rw[mul_left_comm H 2] at bl
   omega
  have b:(J*e).derivative.natDegree+1<=P.natDegree+e.natDegree:=by omega
  have bl:=Nat.mul_le_mul_left H b
  rw[mul_add,mul_one,mul_add] at bl
  omega
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have J0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have e0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[<- Polynomial.map_mul,derivative_map]
 have nz:(J.map jK*e.map jK).derivative≠0:=by
  rw[diff]; exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have hmass:=uAd5 (J.map jK) (e.map jK) J0 e0 nz sites
 rw[diff,natDegree_map_eq_of_injective hjK] at hmass
 have hsum_eq :
   (∑ x∈sites,uf0 j J x) =
    ((H:ℤ)*(∑ x∈sites,(((J.map jK).rootMultiplicity x:ℤ) -
     ((J.map jK).rootMultiplicity x:ℤ) % 2))):=by
  unfold uf0
  rw[<- Finset.mul_sum]
 rw[hsum_eq]
 have h4capZ:4*((H:ℤ)*((J*e).derivative.natDegree:ℤ))+2*(H:ℤ) <=
   4*(B.den.natDegree:ℤ)+(Y₁.natDegree:ℤ):=by
  exact_mod_cast h4cap
 have hstep:4*((H:ℤ)*(∑ x∈sites,(((J.map jK).rootMultiplicity x:ℤ) -
   ((J.map jK).rootMultiplicity x:ℤ) % 2))) <=
   4*((H:ℤ)*((J*e).derivative.natDegree:ℤ)):=by
  have h4H:(0:ℤ)<=4*(H:ℤ):=by positivity
  have h:=mul_le_mul_of_nonneg_left hmass h4H
  linarith only[h]
 exact (add_le_add_left hstep (2*(H:ℤ))).trans h4capZ
open ucP in
private theorem windTri78 (data:A.TerminalData B r) (input:NativeInputs A r):
 TriK78 (terminalCoordinates A B r):=by
 let Kd:=udG p q r
 let E₀:=planeMap q*ud5 s q r
 let b:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
 have cn':=plane_ne (C_ne_zero.mpr ue4.2.1)
 have an:=plane_ne D.ucc
 have rn:R≠0:=by rw[data.R_eq];exact mul_ne_zero (plane_ne data.secondG_ne) data.direction_ne
 have rel:E₀=Kd+b:=utn s p q r input.p2 input.q2 input.r2 R T input.norm
 have rel':Kd=E₀+b:=by rw[rel,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have bdeg:spatialDegree b=2*((D.gj 2).natDegree:ℤ)+4*spatialDegree R:=by
  unfold b
  rw[uc8 (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ rn),
    uc8 cn' (pow_ne_zero _ an),udA an,udA rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  norm_num
 have kn:Kd≠0:=data.det_ne
 have hd:=ukm (rel' ▸ kn)
 rw[<-rel',bdeg] at hd
 change (spatialDegree Kd:ℚ)≤(spatialDegree E₀:ℚ) ∨ (spatialDegree Kd:ℚ)≤2*(((D.gj 2).natDegree:ℤ):ℚ)+4*(spatialDegree R:ℚ)
 exact_mod_cast le_max_iff.mp hd
theorem uAuG (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (root:EL)
 (hf:rho data=root^(2^(j-2))) (hdr:rationalDerivative root≠0)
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
 let sites:=((((basicSites A B ∪ terminalSupport (ext (planeMap T₀))) ∪ terminalSupport (ext (planeMap cut))) ∪
       terminalSupport (ext (planeMap pole))) ∪ terminalSupport (ext (planeMap B.den))) ∪
       terminalSupport log
 let m:=ucG.Mass (A.secondG B) ySrc sites
 have lj:l+2=j:=by dsimp only[l];omega
 have hl:2<=l:=by omega
 have hh:H=4*h:=by dsimp only[H,h];rw[<-lj,Nat.cast_pow,Nat.cast_ofNat,pow_add];ring
 have rn:root≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:h*(∑ x∈sites,ord x log)<= -h:=by
  rw[ucW _ sites Finset.subset_union_right]
  have ld:spatialDegree log<= -1:=utG rn hdr
  have :=mul_le_mul_of_nonneg_left ld (show 0<=h by dsimp only[h];positivity)
  rwa[mul_neg_one] at this
 have ac:=account data input j J e Jn en gPow dPow df sites (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))))
 have ts:=uAuH tn sites (Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))))
 have cs:=uAuH cn sites (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
 have ps:=uAuH pn sites (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
 obtain ⟨bonus,bcap,bp⟩:=uCAK data input j l level lj J e Jn en df gPow dPow root hdr hRz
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
 have charge9:4*((∑ x∈sites,uf0 j J x:ℤ):ℚ)+8*h<=
     2*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
  have f:=kCharge9 A B input j J e Jn en df gPow dPow sites
  rw[show ((2^j:ℕ):ℤ)=4*h from hh] at f
  have pp:=Int.cast_le (R:=ℚ).mpr f
  push_cast at pp
  rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at pp
  push_cast
  linarith only[pp]
 have ledger:EdgeLedger70 (terminalCoordinates A B r) h H y m cut.natDegree pole.natDegree (ujD D cut pole):=by
  have num:2^j*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.uln B input.bn input.width).2
   rw[gPow,natDegree_pow] at d
   exact d
  have cap75:=ucG.usJ A B j J e Jn en gPow dPow num sites
  have gap9:h<=256 \/ 512<=h:=by
   rcases le_or_gt l 8 with lo|hi
   .left;exact show (2:ℤ)^l<=2^8 from pow_le_pow_right₀ (by decide) lo
   .right;exact show (2:ℤ)^9<=2^l from pow_le_pow_right₀ (by decide) (by omega)
  refine ⟨?_,?_,ye,hh,ht,ucG.uA2h _ _ _,?_,?_,?_,?_,?_,?_,gap9⟩
  case refine_3 =>
   intro h64
   refine ⟨?_,cap75.triple64x73 h64⟩
   intro yl
   have c:=cap75.low6471 h64
   have b:=cap75.refined64x76 h64
   change 2304<y \/ 2*m<=y+8 \/ (768<=y /\ 256*m<=8768+129*y) at c
   change y<=2304 \/ (32768<=y /\ _) \/ _ at b
   clear * - b c y m yl ht h64
   unfold y m ySrc at *
   omega
  case refine_4 =>
   intro h128 hy
   have low:=cap75.uBOe h128
   have tail:=cap75.wedge73 h128
   have hj:=A.uAA8 B input.bn input.width j J e gPow dPow
   obtain ⟨low9,high9,ld9,_,split9⟩:=uABM j hj
   have deg:=A.u0d B j J e gPow dPow low9 high9 ld9 split9
   have val:y=max (2*H+4*(B.den.natDegree:ℤ)) (4*H*((J+high9*e).natDegree:ℤ)):=by
    unfold y ySrc H
    rw[deg,pow_add]
    push_cast
    ring_nf
   have de:(B.den.natDegree:ℤ)=H*(e.natDegree:ℤ):=by
    rw[dPow,natDegree_pow,Nat.cast_mul]
   rw[de,h128] at val
   by_cases short:y<=768
   .left
    refine ⟨short,?_⟩
    have env9:=(cap75.envelope128 h128).1
    have init9:=cap75.p128 h128
    clear * - val low short env9 init9 m y ySrc
    unfold y m ySrc at *
    omega
   by_cases band:y<=2048
   .exact Or.inr (Or.inl ⟨by omega,band,by
      clear * - low short band y m
      unfold y m ySrc at *
      omega⟩)
   right;right
   by_cases medium:y<=3840
   .exact Or.inl ⟨by omega,medium,by
      clear * - low medium band y m
      unfold y m ySrc at *
      omega⟩
   right
   by_cases large:y<=6144
   .exact Or.inl ⟨by omega,large,by
      obtain ⟨_,p9,q9,r9,s9,t9⟩:=cap75.joint128v3 h128
      clear * - low large medium y m val p9 q9 r9 s9 t9 de B h128
      rw[h128] at de
      unfold y m ySrc at *
      omega⟩
   exact Or.inr ⟨by omega,by
    clear * - tail large hy y m
    unfold y m ySrc at *
    omega⟩
  case refine_5 =>
   intro h128 hy yu
   have c:=cap75.shape73 h128
   have fit:1000*m<=899376+246*y-276*(B.den.natDegree:ℤ):=by
    clear * - c hy yu y m B
    unfold y m ySrc at *
    omega
   have cast:=Int.cast_le (R:=ℚ).mpr fit
   push_cast at cast
   rw[uqq (A:=A) (B:=B) (r:=r)] at cast
   exact cast
  case refine_6 =>
   intro h256 hy
   have c:=cap75.p256 h256
   clear * - c hy y m
   unfold y m ySrc at *
   omega
  case refine_7 =>
   intro h64 hy yu
   have c:=(cap75.quad76 h64).1.1
   clear * - c hy yu y m
   unfold y m ySrc at *
   omega
  .intro q proof
   refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ac,dn,bc,?_⟩
   have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
     uCAI data input cut pole T₀ (moved data) j l q proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
   simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     <- Finset.mul_sum,cs,ps] at pp
   exact pp
  .intro q price proof
   refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈sites,(uhB D cut pole x:ℤ)),_,ac,dn,bc,?_,?_⟩
   .exact_mod_cast usT D cut pole sites
   have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
     uCAJ data input cut pole T₀ (moved data) j l q price proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
   simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     <- Finset.mul_sum,cs,ps] at pp
   exact pp
  intro q price proof
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈sites,(uhB D cut pole x:ℤ)),_,ac,charge9,dn,bc,?_,?_⟩
  .exact_mod_cast usT D cut pole sites
  have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
    edgePayG9 data input cut pole T₀ (moved data) j l q price 0 (EdgeRate70.freeP9 proof) hl lj J e Jn en gPow dPow root hdr hf x (bp x))
  simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    zero_mul,add_zero,<- Finset.mul_sum,cs,ps] at pp
  exact pp
 have po:PoleLedger9 (terminalCoordinates A B r) h H y m cut.natDegree pole.natDegree (ujD D cut pole) T₀.natDegree:=by
  refine ⟨?_,?_,?_⟩
  .intro h128 hy yu
   have num:2^j*J.natDegree=524288+B.den.natDegree:=by
    have deg:=(A.uln B input.bn input.width).2
    rw[gPow,natDegree_pow] at deg
    exact deg
   have cap75:=ucG.usJ A B j J e Jn en gPow dPow num sites
   have c:=cap75.shape73 h128
   have fit:1000*m<=899376+246*y-276*(B.den.natDegree:ℤ):=by
    clear * - c hy yu y m B
    unfold y m ySrc at *
    omega
   have cast:=Int.cast_le (R:=ℚ).mpr fit
   push_cast at cast
   rw[uqq (A:=A) (B:=B) (r:=r)] at cast
   exact cast
  .intro h128 hy
   have hj:=A.uAA8 B input.bn input.width j J e gPow dPow
   obtain ⟨low9,high9,ld9,_,split9⟩:=uABM j hj
   have deg:=A.u0d B j J e gPow dPow low9 high9 ld9 split9
   have val:y=max (2*H+4*(B.den.natDegree:ℤ)) (4*H*((J+high9*e).natDegree:ℤ)):=by
    unfold y ySrc H
    rw[deg,pow_add]
    push_cast
    ring_nf
   have de:(B.den.natDegree:ℤ)=H*(e.natDegree:ℤ):=by
    rw[dPow,natDegree_pow,Nat.cast_mul]
   rw[de,h128] at val
   rw[h128] at de
   have step:139264<=16*y+2*(B.den.natDegree:ℤ):=by
    clear * - val de hy
    omega
   have cast:=Int.cast_le (R:=ℚ).mpr step
   push_cast at cast
   rw[uqq (A:=A) (B:=B) (r:=r)] at cast
   linarith only[cast]
  intro q price wt proof
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈sites,(uhB D cut pole x:ℤ)),_,ac,charge9,dn,bc,?_,?_⟩
  .exact_mod_cast usT D cut pole sites
  have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
    edgePayG9 data input cut pole T₀ (moved data) j l q price wt proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
  simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    <- Finset.mul_sum,cs,ps,ts] at pp
  exact pp
 have wind:WindLedger78 (terminalCoordinates A B r) h m cut.natDegree pole.natDegree (ujD D cut pole):=by
  refine ⟨windTri78 data input,?_⟩
  intro q price wc proof
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈sites,(uhB D cut pole x:ℤ)),_,ac,charge9,dn,bc,?_,?_⟩
  .exact_mod_cast usT D cut pole sites
  have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
    edgePayW78 data input cut pole T₀ (moved data) j l q price wc proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
  simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    <- Finset.mul_sum,cs,ps] at pp
  exact pp
 exact uB9I ledger po (uCAL B input j level J e Jn en gPow dPow sites) wind
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeEnd70
